#!/usr/bin/env python3
"""Behavior tests for incremental SAT trace replay."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

import sat_benchmark


SRC = Path(__file__).resolve().parent
REPLAYER = SRC / "sat-benchmark"
CAPTURE_TEST = SRC / "sat-benchmark-capture-test"


def test_incremental_replay():
    result = subprocess.run(
        [str(REPLAYER), str(SRC / "fixtures" / "incremental.sattrace")],
        check=True,
        capture_output=True,
        text=True,
    )
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    queries = [row for row in rows if row["type"] == "query"]

    assert [row["actual"] for row in queries] == ["sat", "unsat", "sat"]
    assert [row["assumptions"] for row in queries] == [[-1], [-1], [1]]
    assert all(row["correct"] for row in queries)
    assert all(row["elapsed_ms"] >= 0 for row in queries)


def test_capture_and_replay():
    with tempfile.TemporaryDirectory() as temp_dir:
        env = os.environ.copy()
        env["SAT_TRACE_DIR"] = temp_dir
        subprocess.run([str(CAPTURE_TEST)], check=True, env=env)
        traces = list(Path(temp_dir).glob("*.sattrace"))
        assert len(traces) == 1
        result = subprocess.run(
            [str(REPLAYER), str(traces[0])],
            check=True,
            capture_output=True,
            text=True,
        )
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        queries = [row for row in rows if row["type"] == "query"]
        assert [row["actual"] for row in queries] == ["sat", "unsat", "sat"]
        assert [row["assumptions"] for row in queries] == [[-1], [-1], [1]]
        assert all(row["correct"] for row in queries)


def test_timeout_is_not_reported_as_sat_or_unsat():
    with tempfile.TemporaryDirectory() as temp_dir:
        temp = Path(temp_dir)
        sld = temp / "fake-sld"
        sld.write_text(
            "#!/usr/bin/env python3\n"
            "import os, pathlib\n"
            "pathlib.Path(os.environ['SAT_TRACE_DIR'], 'fixture.sattrace').write_text("
            "'SATTRACE 1 lingeling fixture\\nV 0\\nF 1\\nC 1 1\\nQ 1 1 sat 0 0\\nQ 1 -1 unsat 0 0\\n')\n",
            encoding="utf-8",
        )
        replayer = temp / "fake-replayer"
        replayer.write_text(
            "#!/usr/bin/env python3\n"
            "import json, time\n"
            "print(json.dumps({'type':'run','backend':'fake'}), flush=True)\n"
            "print(json.dumps({'type':'query_start','index':1}), flush=True)\n"
            "time.sleep(2)\n",
            encoding="utf-8",
        )
        sld.chmod(0o755)
        replayer.chmod(0o755)
        output = temp / "results.json"
        report = sat_benchmark.run_benchmark(
            sld, temp / "encrypted.bench", temp / "original.bench",
            [("fake", replayer)], 0.1, output,
        )

    run = report["runs"][0]
    assert run["solver_executable"].endswith("fake-replayer")
    assert run["status"] == "timeout"
    assert [query["actual"] for query in run["queries"]] == ["timeout", "not_run"]


def test_incompatible_replayer_is_reported_as_error():
    with tempfile.TemporaryDirectory() as temp_dir:
        temp = Path(temp_dir)
        sld = temp / "fake-sld"
        sld.write_text(
            "#!/usr/bin/env python3\n"
            "import os, pathlib\n"
            "pathlib.Path(os.environ['SAT_TRACE_DIR'], 'fixture.sattrace').write_text("
            "'SATTRACE 1 lingeling fixture\\nV 0\\nF 1\\nC 1 1\\nQ 1 1 sat 0 0\\n')\n",
            encoding="utf-8",
        )
        replayer = temp / "incompatible-replayer"
        replayer.write_text("#!/usr/bin/env python3\nprint('not a replay result')\n", encoding="utf-8")
        sld.chmod(0o755)
        replayer.chmod(0o755)
        report = sat_benchmark.run_benchmark(
            sld, temp / "encrypted.bench", temp / "original.bench",
            [("incompatible", replayer)], 1, temp / "results.json",
        )

    assert report["runs"][0]["status"] == "error"
    assert "no complete JSON summary" in report["runs"][0]["error"]


if __name__ == "__main__":
    test_incremental_replay()
    test_capture_and_replay()
    test_timeout_is_not_reported_as_sat_or_unsat()
    test_incompatible_replayer_is_reported_as_error()
    print("PASS incremental SAT trace replay")
