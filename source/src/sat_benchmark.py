#!/usr/bin/env python3
"""Capture one SAT attack workload and replay it on selected SAT builds."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


def solver_argument(value):
    name, separator, executable = value.partition("=")
    if not separator or not name or not executable:
        raise argparse.ArgumentTypeError("solver must be NAME=PATH")
    return name, Path(executable).resolve()


def expected_results(trace_path):
    expected = []
    with trace_path.open(encoding="utf-8") as trace:
        header = trace.readline().split()
        if len(header) != 4 or header[:2] != ["SATTRACE", "1"]:
            raise ValueError(f"unsupported SAT trace: {trace_path}")
        for line in trace:
            fields = line.split()
            if not fields:
                continue
            if fields[0] != "Q":
                continue
            if len(fields) < 4:
                raise ValueError(f"malformed query in {trace_path}")
            count = int(fields[1])
            if len(fields) != count + 5:
                raise ValueError(f"malformed query in {trace_path}")
            expected.append(fields[count + 2])
    return header[2], expected


def json_lines(output):
    if isinstance(output, bytes):
        output = output.decode("utf-8", errors="replace")
    lines = [line for line in output.splitlines() if line.strip()]
    rows = []
    for index, line in enumerate(lines):
        try:
            rows.append(json.loads(line))
        except json.JSONDecodeError:
            if index != len(lines) - 1:
                raise
    return rows


def run_benchmark(sld, encrypted, original, solvers, timeout, output):
    report = {
        "format_version": 1,
        "timeout_seconds": timeout,
        "workload": {
            "encrypted": str(encrypted),
            "original": str(original),
        },
        "runs": [],
    }

    with tempfile.TemporaryDirectory(prefix="sat-workload-") as temp_dir:
        env = os.environ.copy()
        env["SAT_TRACE_DIR"] = temp_dir
        capture_start = time.monotonic()
        capture = subprocess.run(
            [str(sld), str(encrypted), str(original)],
            capture_output=True,
            text=True,
            timeout=timeout,
            env=env,
            check=False,
        )
        report["workload"]["capture_seconds"] = time.monotonic() - capture_start
        if capture.returncode != 0:
            raise RuntimeError(
                "SAT attack capture failed: " + capture.stderr.strip()
            )

        traces = sorted(Path(temp_dir).glob("*.sattrace"))
        if not traces:
            raise RuntimeError("SAT attack produced no traces; verify SAT_TRACE_DIR support")

        for trace in traces:
            source_backend, expected = expected_results(trace)
            trace_hash = hashlib.sha256(trace.read_bytes()).hexdigest()
            for solver_name, executable in solvers:
                started = time.monotonic()
                status = "ok"
                error = None
                try:
                    replay = subprocess.run(
                        [str(executable), str(trace)],
                        capture_output=True,
                        text=True,
                        timeout=timeout,
                        check=False,
                    )
                    rows = json_lines(replay.stdout)
                    run_header = next((row for row in rows if row.get("type") == "run"), None)
                    summary = next((row for row in rows if row.get("type") == "summary"), None)
                    if replay.returncode != 0:
                        status = "incorrect" if any(
                            row.get("correct") is False for row in rows
                        ) else "error"
                        error = replay.stderr.strip() or f"exit code {replay.returncode}"
                    elif run_header is None or summary is None:
                        status = "error"
                        error = "replay executable returned no complete JSON summary"
                    elif summary.get("queries") != len(expected):
                        status = "error"
                        error = "replay query count did not match the captured trace"
                    elif summary.get("status") != "ok":
                        status = "incorrect"
                        error = "replay reported an incorrect result"
                except subprocess.TimeoutExpired as exc:
                    rows = json_lines(exc.stdout or "")
                    status = "timeout"

                query_rows = [row for row in rows if row.get("type") == "query"]
                started_query = max(
                    (row["index"] for row in rows if row.get("type") == "query_start"),
                    default=0,
                )
                for index, result in enumerate(expected[len(query_rows):], len(query_rows) + 1):
                    query_rows.append({
                        "type": "query",
                        "index": index,
                        "expected": result,
                        "actual": "timeout" if status == "timeout" and index == started_query else "not_run",
                        "correct": False,
                    })
                run_header = next((row for row in rows if row.get("type") == "run"), {})
                report["runs"].append({
                    "solver": solver_name,
                    "solver_executable": str(executable),
                    "backend": run_header.get("backend", solver_name),
                    "source_backend": source_backend,
                    "trace": trace.name,
                    "trace_sha256": trace_hash,
                    "status": status,
                    "elapsed_seconds": time.monotonic() - started,
                    "error": error,
                    "queries": query_rows,
                })

    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for run in report["runs"]:
        solved = sum(query["actual"] in ("sat", "unsat") for query in run["queries"])
        print(f"{run['solver']:<18} {run['trace']:<32} {run['status']:<10} {solved} queries")
    print(f"Results: {output}")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sld", type=lambda p: Path(p).resolve(), default=Path("./sld").resolve())
    parser.add_argument("--encrypted", required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--original", required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--solver", action="append", type=solver_argument, required=True,
                        metavar="NAME=PATH", help="replay executable; repeat to compare builds")
    parser.add_argument("--timeout", type=float, default=600, help="seconds per capture or replay")
    parser.add_argument("--output", type=lambda p: Path(p).resolve(),
                        default=Path("sat-benchmark-results.json").resolve())
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    for executable in [args.sld] + [path for _, path in args.solver]:
        if not executable.is_file():
            parser.error(f"executable not found: {executable}")
    if not args.encrypted.is_file() or not args.original.is_file():
        parser.error("encrypted and original benchmark files must exist")
    run_benchmark(args.sld, args.encrypted, args.original, args.solver, args.timeout, args.output)


if __name__ == "__main__":
    main()
