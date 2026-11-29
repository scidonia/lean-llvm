# Python `loads` experiment: checks and measurement decision record

Status: **threshold predeclared, incumbent baseline measured, no candidate exists
at the time this record was written.**

- Base revision: `fb9124eb915362a75183d57b22c6e8fdc4149ed2`.
- Branch: `exp/python-bench` — harness, corpus, correctness suite and
  incumbent baseline. This directory contains no prototype parser and no
  prototype source.
- Record written: 2026-11-29T08:54:58Z.
- Corpus manifest: `manifest.tsv`, sha256
  `768dd0081f6219ecf95304c0e54164d441c276de3dba21f4529c01be3b6469ae`.

This record fixes the funding threshold, the document set the threshold is
computed over, the comparison policy, and the gates a candidate must pass. It
was written before any candidate wheel or candidate timing existed. A later
change to any of these terms is a new decision, not a clarification.

## Declared callable and comparison policy

The candidate is an importable module with a module-level
`loads(data: bytes) -> object`. The sink and record contract is in
`bench/sink.py` and `bench/records.py`; the harness only calls `loads`, and the
replay arm exercises the same sink in Python.

The comparison policy for this experiment:

| Question | Declared answer |
|---|---|
| Integral lexeme without fraction/exponent | exact Python `int`, arbitrary precision, bounded only by the input-size limit; the harness probes 1000 digits and makes no refusal claim for longer integral lexemes |
| Fraction or exponent | finite binary64 Python `float`; a non-finite result is a refusal |
| `1e400` | refusal, not infinity |
| `-0` / `-0.0` | `0` (int) / `-0.0` (float; sign bit preserved) |
| Duplicate names | last occurrence wins, including names equal after escape decoding |
| Strings | UTF-8 only; raw control bytes, invalid UTF-8 and unpaired surrogate escapes are refusals |
| Depth | at most 128 nested containers; 129 is a refusal |
| Trailing data | refusal |
| Error mode | a JSON decode error; no partial value is returned |

The policy is encoded in `bench/cases.py` (`Policy`, `EXACT`) and in the
type-strict digest in `bench/canonical.py`. A candidate that returns a value of
the wrong Python type is a correctness failure even when the JSON text maps to
the same mathematical number.

Incumbents are not treated as the reference. They run the universal cases and
the held-out corpus. Cases that depend on this declared integer or depth policy
run against the candidate only; the incumbents' differing edge answers are
recorded by the correctness report rather than silently adopted.

## Predeclared held-out workloads

The threshold aggregate is the geometric mean of elapsed time over exactly
these six files. They were generated from the fixed held-out seeds in
`manifest.tsv` before the threshold was written; their bytes and expected
type-strict digests are pinned in that manifest.

| File | Shape | Bytes | Depth |
|---|---|---|---|
| `heldout/api-64k.json` | record array, strings, nested metadata | 67047 | 4 |
| `heldout/config-16k.json` | nested configuration object | 17302 | 3 |
| `heldout/geo-64k.json` | numeric arrays of coordinates | 65797 | 2 |
| `heldout/log-64k.json` | log-record array, escaped text, nested context | 65618 | 3 |
| `heldout/escaped-32k.json` | escape-heavy strings (`\u` form) | 32845 | 2 |
| `heldout/unicode-32k.json` | raw multi-byte UTF-8 strings | 33454 | 2 |

They use a different seed and different builders from the `bench/` synthetic
shapes. The `bench/` shapes exist for profiling and per-shape reporting; they
are not part of the aggregate. The `small/` messages are published separately
as latency rows and are not part of the aggregate.

## Funding threshold

**Win** when a candidate's geometric-mean elapsed time over the six held-out
documents is at most **0.90×** the geometric mean of the best single incumbent
on the same six documents, and the result is reproduced in a second independent
session.

The baseline in `baseline/` is provenance for the recorded host. It is never a
denominator: a candidate is compared only with incumbents re-measured in the
candidate's own sessions, on the same host, through the same `loads(bytes)`
call path and per-call harness overhead.

Operationally, for each session the harness computes:

1. per arm and held-out document: the median of the per-round median elapsed
   times over all timed repetitions;
2. per arm: the geometric mean of those six document medians;
3. the best single incumbent: the incumbent (`orjson`, untyped `msgspec`,
   `yjson`) with the smallest geometric mean in that same session;
4. `candidate_ratio = candidate_geomean / best_incumbent_geomean`.

The threshold passes in a session only when `candidate_ratio <= 0.90`. The
funding decision is positive only when it passes in **both** predeclared
sessions, with the same candidate artifact (module source and installed-file
digests recorded), the same corpus manifest, and the same comparison policy.
The second session must be a separate process invocation, not a repetition
inside the first. A candidate comparison therefore requires `--sessions 2`;
the harness refuses a single-session candidate run.

## Adjudicability on the timing host

Before a candidate result is believed, the two sessions must show that the
host can resolve a 10% effect. For every incumbent, the harness compares its
held-out geomean in session 1 with the same arm in session 2. If any incumbent
varies by more than 2% between sessions (`max/min > 1.02`), the run is
**inconclusive by measurement**, not a pass or a failure, and no threshold
number is reported. Per-document cross-session spread is published alongside
the geomean so a noisy document is visible; the gate is the aggregate geomean
because the threshold is an aggregate effect.

The sessions must also agree on host identity, corpus manifest sha256 and
harness source digests; the combined summary refuses to combine sessions that
disagree.

## Build and invocation condition

The timing phase uses the producer's **release** build with counters disabled.
Candidates and incumbents are invoked identically through the same harness
call (`loads(doc.data)` for every arm), including per-call overhead; the
threshold is about the product call, not a scan. A candidate run supplies
`--build-metadata <file>` with:

```json
{"mode": "release", "counters": "disabled",
 "compiler": "...", "flags": "...", "artifact_sha256": "..."}
```

The harness records the file and its sha256. If `mode` is not `release` or
`counters` is not disabled, or the file is absent, the combined result is
`candidate-build-not-attested` and the threshold is not adjudicated.

The threshold is a proposed investment gate for this experiment. It is not an
existing project benchmark and it does not replace the Lean release criteria.

## Publication obligation

Every run publishes, even when the aggregate wins:

- the six held-out per-document medians for every arm, in milliseconds;
- every `bench/` shape's per-document median (dense 4 KiB, 64 KiB and 256 KiB,
  escaped, numeric, nested, unicode, mixed);
- every small-message row (per-message median nanoseconds, separately from the
  aggregate);
- the replay-sink row, labelled diagnostic and excluded from the incumbent
  comparison;
- raw per-repetition timings, including rows where the candidate loses.

## Correctness gates; a mismatch is a failure

Before any timing, every compared arm must agree with the manifest's expected
type-strict digest on every document. During the benchmark the digest is
recomputed outside the timed region at every round; a mismatch aborts the
session. The correctness command additionally requires:

- type-sensitive checks: `int` versus `float` where the API distinguishes
  them, exact integers beyond 2^53, and the declared exact-integer policy
  beyond 64 bits;
- duplicate keys, including escaped-equivalent names;
- every short escape, `\u` escape, surrogate pair, raw UTF-8, and the refusal
  of invalid UTF-8, raw controls and unpaired surrogates;
- depth 128 accepted and 129 refused;
- malformed input after partially built containers (array elements, object
  keys, object values, nested arrays/objects), unclosed containers, trailing
  commas, missing punctuation and trailing data;
- number grammar and overflow refusals;
- the held-out corpus, every document checked against its pinned digest.

A rejection where a value is required, a value where a rejection is required,
a wrong type, a crash, an abort or a timeout is a correctness failure. It is
not downgraded to a warning. Incumbents must pass the universal cases; a
failure there is a harness or corpus defect and fails the run.

## Measurement protocol

- One core: `sched_setaffinity` pins the process to one CPU before timing; the
  chosen CPU and the before/after affinity are recorded.
- Warm pass: every arm decodes every document once outside the clock, and the
  digest is checked before the first timed round.
- Rotation: arm order rotates every round and reverses on odd rounds; document
  order rotates every round.
- Repetitions: each arm/document/round is `reps` timed calls reduced to the
  median; the set is repeated `rounds` times. Small messages use their own
  `small_reps` and `small_rounds`.
- Output checks: the digest is computed after the timed block, never inside it.
- Versions: `requirements.txt` pins `orjson==3.13.0`, `msgspec==0.23.0` and
  `yjson==0.3.3` with wheel sha256 hashes; the session record additionally
  stores interpreter sha256, installed extension/`__init__` sha256, CPU model
  and flags, affinity, corpus manifest sha256 and harness source sha256.
- Replay: records are prepared outside the timed region; the replay arm times
  only record iteration and Python object construction through the sink.

The incumbent baseline is `baseline/incumbent-baseline.json` with its raw rows
under `baseline/raw/`. The baseline contains no candidate. Candidate runs use
the commands in `README.md`; the threshold is evaluated from the candidate's
own session summaries and the same manifest. The combined outcome is one of
`pass`, `fail`, `inconclusive-by-measurement`, `candidate-build-not-attested`
or `no-candidate`.

## Decision

No candidate exists yet. The threshold above is fixed and may not be moved
after a candidate timing is seen. Once a candidate exists, the decision is
`win` only if correctness passes, the threshold passes in two sessions, and the
per-shape and small-message rows are published alongside the aggregate.
Otherwise the experiment is `inconclusive` or `uncompetitive` and the wheel,
measurements and branch are archived without a new Python correctness claim.

## Producer build

| item | value |
|---|---|
| built source commit | `3405bd21abc499bb181fb7c7b73a9ea5ec93c1c1` |
| branch tip | `6799259d2633d22cd2e5b2899cc31b9729a7e7d0` (tests and records after the built commit; extension sources unchanged) |
| wheel | `leanllvm_json_loads-0.0.1-cp312-cp312-linux_x86_64.whl`, 89 547 bytes |
| sha256 | `f3ea08a9175a0ef0ebfce85d0aa7f6b9986254876c22f4c466a1cf67647f7e9e` |
| record | `build-record.md`, with the build and check transcripts under `tests/` |

The recorded evidence: the policy suite passes 50 of 50 under
`PYTHONMALLOC=debug -X dev` (one locale test skips because the host has no
`de_DE.UTF-8`; independence is structural through `PyOS_string_to_double`); the
C limits and transport suite passes; the ASan+UBSan C suite passes; a pydebug
CPython 3.12.3 build runs 50 of 50 with a total refcount delta of 1 over 3,000
refusals and 1 over 3,000 acceptances; and a differential over 300,000 random
byte strings and 120,000 generated or mutated documents against the stdlib
decoder found only the named deltas. No policy in `README.md` §3 was
unimplementable.

The wheel is not byte-reproducible: three builds of the same sources produced
three digests because zip members carry build times. The digest identifies the
retained artifact, and the built source commit identifies the source; the
digest is not a reproducibility proof.

Four findings are binding on this record:

1. **The token limit cannot bind through `loads()` at the frozen defaults.**
   Every sink call costs at least one document byte, so events ≤ bytes ≤
   `max_tokens`. The limit is a guard for smaller custom configurations at the
   C entry, exercised there; it is not a bound the Python callable can reach,
   and this record does not claim it as one.
2. **Integers beyond 4,300 digits are a value delta from the stdlib decoder**,
   which raises its decimal-string cap. The contract's exact-any-length policy
   is met by chunked conversion; msgspec and the contract are the reference for
   these lexemes.
3. **The wheel digest is an artifact identity, not a reproducibility claim**,
   as above.
4. **The pinned `b8` emitter (`walk/entry.c`) evaluates `ctz(0)` in unused tail
   slots.** It is x86-defined, C-UB, and the pinned text is not edited; the
   diagnostic build instruments pinned units with ASan only. This is a
   pre-existing pinned-unit finding surfaced by this experiment and handed to
   the Lean side as well.

## Frozen interface this record measures

The callable was frozen at `5fa466a`, before this record was merged into the
integration branch, and is described in `README.md`: module
`leanllvm_json_loads`, `loads(data: bytes, /)`, the sink in
`include/loads_sink.h`, and the policies in `README.md` §3. The policy table
above agrees with that contract; where the contract is silent, it governs.

Alignment notes, none of which changes a predeclared term:

- Noncharacters are accepted by the contract. No corpus document contains one
  and no case asserts a refusal, so this run neither exercises nor contradicts
  the contract's one acceptance delta from the Lean reference.
- The integer policy is the contract's: exact, arbitrary precision, bounded by
  `max_input_bytes`. The 1000-digit probe is a probe, not a refusal boundary.
- The harness's replay sink (`bench/sink.py`) mirrors the C sink's event
  grammar in Python: every body is valid only for its callback call, and a
  number span is the source lexeme.
- The venv `prefix` in `baseline/*.json` is normalised to
  `/…/<recording-host-venv>`; it is environment metadata, and reproduction uses
  a fresh venv.

## Evidence at integration

| item | value |
|---|---|
| harness commit | `25fca94b71fd8c4e1bc42178a27819cac96ae635` |
| corpus verify | `python -m bench.corpus verify` → 24 documents verified |
| raw rows, session 1 | sha256 `e22cc02605f8fc0f6c436ec18967ac12b5f1eeb92976808a4ea6ac42922bf6fd`, matches `incumbent-baseline.json` |
| raw rows, session 2 | sha256 `ca8da82c666555d6d034d83f93e79ae1637f6fbe65eeeff886dd8e538060cdda`, matches |
| incumbent correctness | `baseline/correctness-incumbents.json`, zero failures |
| native traversal | unavailable at `fb9124e`; recorded, not invented |
| session gate | a single-session candidate run is refused (`--sessions >= 2`), exit 1 |
| producer wheel | `f3ea08a9175a0ef0ebfce85d0aa7f6b9986254876c22f4c466a1cf67647f7e9e`, 89 547 bytes; `build-record.md` |
| negative control, final run | orjson as candidate, two sessions with a synthetic release attestation: 5 correctness failures (four exact-integer probes and depth 129); session ratios `1.0853` and `1.1085`, both above 0.90 |
| noise gate | two control runs bracket the gate: spread `1.0235` → `inconclusive-by-measurement`; final run spread `1.0112` → `fail`. Both runs report `passes_each_session = [false, false]` |
| tree hygiene | no virtualenv, no `__pycache__` and no `.pyc` in the tree; `.venv/` in `.gitignore`; host paths normalised in the transcripts |

The negative control was run on the merged branch with the pinned venv and CPU 2.
Its synthetic `release-build.json` attests the installed orjson wheel, not a
producer build; `build_attested` is true. Both session ratios exceed 0.90 in
both runs. The first run's 2.35% incumbent spread put the verdict at
`inconclusive-by-measurement` and published no pass or fail; the final run at
1.11% spread adjudicated `fail`. That is the gate working as declared: a noisy
host cannot adjudicate the 10% threshold, and a quiet one can.

## Sign-off

| step | value |
|---|---|
| threshold and corpus frozen | 2026-11-29T08:54:58Z |
| incumbent baseline measured | 2026-11-29, two sessions |
| first candidate timing | `<open>` |
| second independent session | `<open>` |
| decision | `<open>` |

## Outcome: not competitive (measured 2026-11-29)

The candidate is **about 2.1x slower than the fastest incumbent** on the predeclared
held-out documents, on one host, in two sessions, with correctness clean:

| arm | session 1 | session 2 |
|---|---:|---:|
| candidate `loads(bytes)` | 0.2690 ms | 0.2634 ms |
| best incumbent (yjson) | 0.1232 ms | 0.1240 ms |
| ratio | 2.18x slower | 2.12x slower |

The candidate is slower on every held-out document, on every synthetic shape except
`numeric-64k` against msgspec, and on every small message. The exact threshold verdict
is **not adjudicable on the timing host**: the incumbent geomean spread passed (max
1.018 against a 2% gate) but per-document spread reached 17% on one document, so the
harness reports `inconclusive-by-measurement`. The magnitude of the loss is far outside
that wobble, which is why the outcome is stated as uncompetitive rather than
inconclusive.

Per the runbook, the uncompetitive branch is taken: the wheel, the measurements and the
branch are archived; the Lean release proceeds on its own criteria. What the experiment
bought, for the record:

- a C-API builder driven from the validated walk **closes most of the gap** that the
  replay diagnostic exposed: replay was ~20x the incumbent, this builder is ~2.1x;
- **construction, not traversal, is the remaining cost** - the walk is stage 1 in
  microseconds and the objects dominate;
- the contract's extra promises are real work the incumbents skip: exact integers at any
  length (chunked conversion beyond CPython's decimal cap), correctly rounded binary64
  with overflow refused, surrogate refusal;
- the token limit in the frozen contract is unreachable through `loads()` at the
  default limits, so it guards custom C configurations only.
