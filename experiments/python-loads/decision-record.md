# Decision record: experimental Python `loads()`

| field | value |
|---|---|
| id | `py-loads-1` |
| status | open |
| opened | 2026-11-29 |
| upstream | `fb9124eb915362a75183d57b22c6e8fdc4149ed2` |
| pins | [`run-manifest.md`](run-manifest.md), revision 1 |
| contract | [`README.md`](README.md) |

This record is a skeleton. Nothing in it is a result; the contract it measures
is frozen, the threshold is not yet set, and no timing has been taken.

## 1. Question

Can an installed CPython extension that traverses the native walk and builds
ordinary Python objects decode the predeclared held-out corpus with a
geometric-mean elapsed ratio `R` at least the predeclared threshold against the
best single incumbent, with the result reproduced in a second independent
session?

## 2. Predeclared threshold

Filled before the first candidate timing, by the measurement harness. After that
moment the field is frozen; a later change opens a new record.

* `threshold_ratio`: `<open: fill before the first candidate timing>`.
* Statistic: `R = score(best single incumbent) / score(candidate)`, where a
  score is the geometric mean over the predeclared workloads of the
  per-workload median elapsed seconds.
* Best single incumbent: the incumbent arm with the lowest score, chosen by the
  same statistic without reference to the candidate.
* Workloads: `<open: names and corpus manifest sha256>`.
* Rounds and order: `<open: rounds per arm, rotated arm order, pinned core>`.
* Reproduction: the whole paired comparison repeated in a second independent
  session; both sessions must meet the threshold.
* Small messages: tiny-message latency is reported separately and is not folded
  into the geometric mean.
* Peak memory: reported separately; not part of the threshold.

Proposal on the table, **not** this record's threshold: the programme guidance
proposes a 10% lower geometric mean than the best single incumbent
(`R ≥ 1.10`). The measurement harness may adopt it, tighten it, or replace it,
once, before the first candidate timing.

## 3. Arms

Product arms, all installed and invoked from outside the source tree, all on
identical bytes, each returning ordinary Python values:

1. stdlib `json.loads`
2. `orjson.loads` 3.13.0
3. `msgspec.json.decode` 0.23.0, untyped
4. `yjson.loads` 0.3.3
5. `leanllvm_json_loads.loads` at the manifest's wheel sha256

Diagnostic arms, not competitors:

* native traversal alone: `loads_run` with a no-op sink, so the walk is timed
  without Python object construction;
* Python construction from replayed records: the same builder driven by a sink
  that replays a recorded event sequence, isolating allocation from parsing.

## 4. Correctness gates, before any timing

A failure here stops the comparison; a timing of an arm that fails these gates
is not evidence.

* Install the candidate wheel in a fresh environment, invoke it from outside the
  source tree, and assert `git rev-parse HEAD` equals the manifest commit.
* Values: for every predeclared corpus document, compare type and value against
  each incumbent that accepts it. `bool` and `int` are distinguished by type;
  `-0.0` compares equal to `0.0` under `==`, so compare sign bits as well.
* Acceptance: the reference parser (`parseBytes` at `Limits.default`, upstream
  `fb9124e`) decides accept/refuse for inputs within all three limits and free
  of noncharacters, where the languages agree.
* Named policy deltas are recorded, not failed: noncharacters (§3.1),
  `float_overflow` (§3.4), exact large integers (§3.3), duplicate keys (§3.2),
  and the token-limit accounting (§3.5). Any other acceptance, type or value
  mismatch is a correctness failure.
* Negative cases: integers beyond 2⁵³; duplicate keys; escapes including
  surrogate pairs; the depth boundary at 128 and 129; malformed input after a
  partially built container; a lone surrogate escape; a noncharacter; a float
  that overflows; a leading BOM; trailing data; empty input.
* Diagnostics in a diagnostic build: reference-count and allocation checks
  across success, refusal and `MemoryError` paths; no leak of a partial
  container.
* Output is checked outside the timed region, and rechecked for every round.
  Raw rows are preserved, including losses and failed arms.

## 5. Outcomes, predeclared

* **Win**: `R` meets the threshold in both sessions, with the correctness gates
  passed. Authorise an independent certification plan for this backend; its
  parent theorem quantifies over arbitrary bytes, and the Python object builder
  and its runtime assumptions stay explicit.
* **Traversal wins, complete parsing loses**: use the replay arm to attribute
  the gap to string/key creation, numeric conversion or containers; fund another
  iteration only if a measured component offers enough headroom.
* **Inconclusive or uncompetitive**: archive the wheel, the measurements and the
  branch. The Lean release proceeds on its own criteria.

Publish individual shape results and tiny-message results even on a win.

## 6. Evidence to attach

| item | value |
|---|---|
| manifest revision | |
| wheel sha256 | |
| dependency wheel hashes | |
| compiler version and compile/link lines | |
| CPU model and feature flags | |
| kernel, glibc, interpreter version | |
| affinity and arm order per round | |
| corpus manifest sha256 | |
| correctness results per arm and per document class | |
| raw timing rows sha256 | |
| peak memory per arm | |

## 7. Policy deltas measured at freeze

Appendix A of [`README.md`](README.md) records the eight probes that fixed the
policy: overflow, underflow, lone surrogate escape, raw noncharacter, a 30-digit
integer, 2⁶³, duplicate keys, and signed zero. They are inputs to the contract,
not measurements of the candidate. The measurement harness re-runs the same
probes on the pinned interpreter and records any change.

## 8. Sign-off

| step | value |
|---|---|
| threshold and corpus frozen (measurement harness, date) | |
| first candidate timing (date) | |
| second independent session (date) | |
| correctness gates (pass/fail, evidence path) | |
| decision (win / traversal wins / inconclusive) | |
| decision date | |
