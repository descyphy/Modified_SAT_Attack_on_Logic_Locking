# SAT workload benchmark

The benchmark captures the incremental calls made during an SAT attack, then replays each solver context against separately built backends. Normal runs are unchanged unless `SAT_TRACE_DIR` is set; the driver sets it only for its capture run.

## Build

Build the dependencies listed in `../../COMPILING.md`, then build the tool and Lingeling replayer:

```sh
cd source/src
make SAT_BACKEND=lingeling
```

The only replayers supported by this checkout are Lingeling and the existing optional CryptoMiniSat adapter. To build a CryptoMiniSat replayer, CryptoMiniSat must first be built as described in `COMPILING.md`:

```sh
make clean
make SAT_BACKEND=cryptominisat sat-benchmark
cp sat-benchmark /tmp/sat-benchmark-cryptominisat
make clean
make SAT_BACKEND=lingeling
```

Save the Lingeling replayer before switching backends if you want to compare both builds:

```sh
cp sat-benchmark /tmp/sat-benchmark-lingeling
```

Each backend build must use a clean object tree so the compile-time adapter matches the executable.

## Run

From `source/src`, capture and compare one real attack workload:

```sh
python3 sat_benchmark.py \
  --encrypted ../../benchmarks/rnd/c880_enc50.bench \
  --original ../../benchmarks/original/c880.bench \
  --solver lingeling=./sat-benchmark \
  --solver cryptominisat=/tmp/sat-benchmark-cryptominisat \
  --timeout 600 \
  --output sat-benchmark-results.json
```

`--timeout` is a wall-clock limit in seconds for the whole replay of one solver context. The JSON report contains per-query elapsed time, result, correctness, decision count, run time, timeouts, workload hash, and backend identity. A timeout marks the query that was running and leaves later queries as `not_run`.

Each trace records variable creation, freeze operations, clause additions, and solve assumptions in order. The replayer uses one fresh incremental solver per trace and verifies every result against the capture. The benchmark does not change the solver used by production attack runs. Add further solver adapters only after their assumptions and incremental behavior are verified.
