# Python `loads` experiment: checks and measurement

This directory holds the checks and measurement for the independent CPython
experiment. It contains **no prototype parser**. It contains the harness, the
deterministic corpus, the type-sensitive correctness suite, the replay sink,
the paired benchmark, and the recorded incumbent baseline. The decision
threshold and the declared comparison policy are in `decision-record.md`; that
record was written before any candidate existed.

Base revision: `fb9124eb915362a75183d57b22c6e8fdc4149ed2`.

## Layout

```
bench/canonical.py     type-strict value digest used by every check
bench/corpus.py        deterministic generator, manifest, verification
bench/records.py       PYJSONR1 record stream and encoder
bench/sink.py          sink contract and Python replay implementation
bench/adapters.py      orjson / msgspec / yjson / candidate arms
bench/cases.py         declared policy and correctness cases
bench/case_runner.py   one decoder call in a child process
bench/correctness.py   correctness report
bench/benchrun.py      paired benchmark and summaries
bench/native.py        native traversal driver contract
bench/env.py           host, interpreter and source identity
bench/cli.py           command line
manifest.tsv           corpus manifest: bytes, sha256, value digest, seed
decision-record.md     policy, held-out set, threshold, gates
baseline/              recorded incumbent sessions, raw rows, native status
```

The corpus itself is generated and ignored; `manifest.tsv` pins it. Regeneration
is byte-for-byte deterministic.

## Environment

The recorded interpreter is CPython 3.12.3. The incumbent versions and wheel
hashes are pinned in `requirements.txt`:

```
orjson==3.13.0
msgspec==0.23.0
yjson==0.3.3
```

A fresh environment:

```bash
cd experiments/python-loads
uv venv --python /usr/bin/python3 .venv
uv pip install --python .venv/bin/python --require-hashes -r requirements.txt
```

Every session records the interpreter sha256, the installed extension and
`__init__` sha256 values, the CPU model and flags, the affinity, the corpus
manifest sha256 and the harness source sha256. The recorded baseline is
`baseline/incumbent-baseline.json`; its raw rows are under `baseline/raw/`.

## Corpus

```bash
python -m bench.corpus generate --out corpus --manifest manifest.tsv
python -m bench.corpus verify   --out corpus --manifest manifest.tsv
```

`manifest.tsv` has one row per document: relative file, set, shape, target
bytes, actual bytes, sha256, record count, maximum depth, the type-strict
sha256 of the value the document must decode to, `ensure_ascii`, and seed.
Verification regenerates every document and checks every column, so a changed
generator fails rather than silently producing a new corpus.

The six held-out files that form the threshold aggregate are listed in
`decision-record.md`; they are exactly the `heldout/` manifest rows. The
`bench/` shapes are for per-shape reporting. The `small/` rows are latency
messages published separately.

## Correctness

```bash
python -m bench.cli check \
  --candidate-module <module> --candidate-path <wheel-or-build-dir> \
  --json-out <report.json>
```

The command verifies the corpus, runs every universal case against the three
incumbents, runs the full declared-policy suite against the candidate, and
checks the held-out and small documents against their pinned value digests.
Each decoder call runs in a child process, so a segfault, abort or timeout is a
recorded failure instead of a dead session. Any value/type mismatch, wrong
acceptance or wrong rejection fails the command. Incumbent edge answers outside
the universal cases are not adopted as the reference.

Add `--leak-iterations 200` for a diagnostic RSS-growth stress over malformed
inputs. It is reported, not gated; a diagnostic refcount build remains the
producer's check.

## Paired benchmark

Incumbent baseline (reproduce the recorded artifact):

```bash
python -m bench.cli bench \
  --set all --rounds 7 --reps 15 --small-rounds 3 --small-reps 500 \
  --sessions 2 --session baseline \
  --raw baseline/raw/rows.jsonl \
  --summary-out baseline/summary.json \
  --combined-out baseline/incumbent-baseline.json
```

A candidate session:

```bash
python -m bench.cli bench \
  --set all --rounds 7 --reps 15 --small-rounds 3 --small-reps 500 \
  --sessions 2 --session candidate \
  --candidate-module <module> --candidate-path <wheel-or-build-dir> \
  --raw <results>/raw.jsonl \
  --summary-out <results>/summary.json \
  --combined-out <results>/candidate.json
```

The command pins one core with `sched_setaffinity`, warms every arm and every
document outside the clock, rotates arm order every round and reverses it on
alternate rounds, rotates document order, times `reps` calls per arm/document/
round, takes the median, and repeats for `rounds`. After each timed block,
outside the clock, it computes the type-strict digest of the returned value and
aborts on any mismatch. Raw per-repetition rows, including losses, are written
as JSONL. `--sessions 2` runs two separate child processes and records the
cross-session spread of every arm's geometric mean.

The aggregate metric and the 0.90 threshold are defined in
`decision-record.md`. The summary prints every held-out per-document median,
every `bench/` shape, and every small-message latency row, so an aggregate win
never hides a losing shape or a small-message regression.

The `diagnostic:replay-sink` arm builds Python objects from `PYJSONR1` records
prepared outside the timed region. It measures construction only — no parser,
no traversal — and is excluded from the incumbent comparison and the threshold.

A native traversal driver is optional on the same command:

```bash
python -m bench.cli bench --set all ... --native-driver <native-driver>
```

When supplied, the driver runs once per selected document before the timed
rounds and its internal traversal medians are printed and stored under
`native` in the session summary, beside the replay and installed-`loads` rows.
When absent, the session records the arm as unavailable. The baseline has no
native driver because none exists at the base revision: `baseline/native.json`
records that. `bench/native.py` is the contract the producer implements.

## Native traversal arm

The native traversal belongs to the producer. `bench/native.py` defines the
driver contract; the harness supplies no native source and builds nothing:

```bash
python -m bench.cli native --driver <native-driver> --set all --json-out <rows.json>
```

Contract version 1:

```
<native-driver> run --input FILE --records OUT --stats OUT --reps N
```

`OUT` is a `PYJSONR1` stream. `STATS` is JSON with the driver's internal
`traversal_ns` list, `records_sha256`, `input_sha256` and an
`implementation` label. The harness checks the record digest, replays the
records through the Python sink, and requires the replayed value to equal the
manifest digest. With no driver supplied the command reports the arm
unavailable rather than inventing a number. Placement of record emission in
the native timing is the producer's labelled choice; the row keeps that label.

## Reading a run

`summary.json` is one session. `combined.json` is the two-session summary with
`threshold.passes_each_session`, `threshold.passes_all_sessions` and
`reproducibility.max_over_min_geomean` per arm. The baseline has no candidate,
so its threshold fields are empty and its purpose is the incumbent geomeans,
per-shape rows and session spread. Candidate runs are compared only against
incumbents measured in the same session; the baseline is the independently
measured reference for drift, not a substitute for pairing.
