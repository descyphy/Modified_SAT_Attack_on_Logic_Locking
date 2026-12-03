## Problem Statement

The SAT attack uses a long-lived incremental solver and calls it repeatedly with assumptions as the attack adds clauses. The repository currently has no repeatable way to compare solver performance on those real query sequences. Choosing a portfolio order or changing solvers before collecting representative measurements could regress runtime or break incremental behavior.

## Solution

Add a reproducible benchmark path around the existing SAT interface. Capture representative incremental workloads from real runs, replay each workload against compatible solver backends, and report correctness, runtime, timeout, and available solver statistics. Keep production solver selection unchanged until the measurements support a later decision.

## User Stories

1. As a SAT attack developer, I want to capture the actual clause additions and assumption queries from a representative run, so that solver comparisons reflect the workload the application produces.
2. As a SAT attack developer, I want a captured workload to include enough information to replay the same incremental sequence, so that measurements preserve the effects of query order and accumulated clauses.
3. As a benchmark runner, I want to select compatible solver backends and a time limit, so that I can compare them under the same conditions.
4. As a benchmark runner, I want each replay to use a fresh solver context, so that results from one run do not contaminate another.
5. As a benchmark runner, I want SAT, UNSAT, timeout, and error outcomes reported distinctly, so that a timeout is not mistaken for a proof result.
6. As a benchmark runner, I want correctness checked against the recorded query outcomes, so that a fast but incorrect backend cannot appear to win.
7. As a developer, I want per-query and per-run elapsed time and available solver counters recorded, so that I can inspect where performance differs.
8. As a developer, I want a machine-readable result format, so that I can aggregate measurements and calculate PAR10 or other metrics later.
9. As a developer, I want a human-readable summary of completed runs and timeouts, so that I can compare configurations without writing a separate analysis tool.
10. As a benchmark runner, I want repeatable workload and solver identifiers recorded with each result, so that measurements can be traced to the exact inputs and build configuration.
11. As a developer, I want the existing SAT attack to keep using its current solver selection, so that collecting benchmark data does not silently change production results.
12. As a maintainer, I want unsupported solver capabilities or unavailable backends reported clearly, so that assumptions and incremental replay are never silently omitted.

## Implementation Decisions

- Instrument the existing SAT interface as the single workload capture and replay seam. Record variable creation, clause additions, solve calls, and assumptions in order.
- A workload represents a sequence on one persistent solver context, not independent CNF snapshots. Replay the sequence in order so each backend retains its own learned state between queries.
- Keep workload capture opt-in and separate from normal SAT attack output and behavior.
- Benchmark only backends that are available in the build and can correctly implement the existing assumptions and incremental clause-addition contract. Report unsupported or unavailable backends instead of silently substituting another solver.
- Do not alter the production solver choice or add prediction-based selection, pre-solvers, fallback switching, feature extraction, or XOR-specific ranking in this change.
- Record solver identity/build configuration, workload identity, query index, assumptions, expected and actual result, elapsed time, timeout status, and solver counters when the backend exposes them.
- Treat timeout as a distinct outcome. A timeout must not be represented as SAT or UNSAT.
- Use the existing command-line/build conventions for running the benchmark alongside the current SAT attack tools.

## Testing Decisions

- Tests should exercise the external capture/replay behavior: a known short query sequence must serialize, replay with the same SAT/UNSAT results, and produce a result record with the documented status and timing fields.
- Include a sequence with clauses added between solve calls and more than one assumption set, to verify incremental order is preserved.
- Include an unavailable or incompatible backend case and verify the runner reports it without claiming a valid comparison.
- Include a timeout case if the backend exposes a reliable timeout mechanism; verify it remains distinct from SAT/UNSAT.
- Test the benchmark runner and SAT-interface boundary. Keep the existing end-to-end smoke test as regression coverage for attack and recovered-key verification.
- Existing prior art is the repository's `test.py` short/all end-to-end runner and the Makefile `test`/`testall` targets; there is no current benchmark replay test.

## Out of Scope

- Changing solver order or selecting a solver dynamically in the incremental attack loop.
- Training a runtime prediction model or extracting SAT features.
- Adding CaDiCaL, Glucose, Kissat, or other new solver dependencies and adapters unless separately scoped after backend compatibility is audited.
- Migrating or transferring learned clauses between solver implementations.
- Choosing final time-budget percentages or claiming one portfolio is best before measuring representative workloads.
- Modifying the attack algorithm, CNF encoding, or recovered-key behavior.

## Further Notes

The repository currently wraps Lingeling by default and has a compile-time CryptoMiniSat path; the SAT interface exposes assumptions and decision counts, while the attack maintains long-lived solver instances. The available source tree also includes MiniSat code, but it is not currently exposed through the active SAT wrapper. Benchmark results must identify the actual compiled backend. PAR10 and portfolio ordering are follow-up decisions based on collected data.
