# Lean delivery, materialisation against materialisation: 1.06, not 1.88

**30 November 2026 · base `f994f8e` · host EPYC 9B45 · corpus manifest `890bda80…`.**
The 1.88 in the older pages compared our materialising path against simdjson's parse+walk arm,
which builds no Lean value. This run builds the **same Lean `Spec.Value` on both sides**, with the
converter inside the clock on both, and verifies it: every timed round rebuilds the reference
(`parseBytes` + `decodeTape`), our native path and simdjson's, and requires equal `valueDigest`
before timing — **180/180 document-verifications agreed** across three sessions.

## The pair, and why ondemand is the fair comparator

`Value.number` keeps the **exact lexeme**, so a DOM cannot feed the materialiser: simdjson's
`dom::element` number is already decoded (`1e3` -> DOUBLE 1000), with no raw-token accessor. The
fair comparator is simdjson's **ondemand** parser, whose `raw_json_token()` returns the exact source
token; both arms then run one shared materialiser over packed records, so a builder difference is
impossible by construction. This is conservative: the DOM parse-only row is cheaper than
ondemand iterate+walk, yet it could not produce this `Value` without an extra lexical scan.

## Result (session 1; sessions 2-3 repeat within ~2%)

| population | ours / simdjson |
|---|---:|
| held-out six | **1.0645** (1.0623, 1.0580) |
| four shapes | **1.0666** (1.0632, 1.0634) |
| `nested-1m` | **0.868** — ours faster |
| `numeric-1m` | 1.251 |
| `escaped-1m` | 1.118 |

## The term, and it is not boxing

Held-out sums (µs): parse 372.1 vs 225.7; materialiser 2,285.5 vs 2,277.7; delivery 2,657.6 vs
2,503.4.

| component | gap | share of the 154.3 µs |
|---|---:|---:|
| **parser / record stream** | **+146.4** | **95%** |
| shared Lean materialiser | +7.8 | 5% (equal within 0.34%) |
| FFI boundary | none measurable | — |

The materialiser is **86% of our delivery and 91% of theirs** — which is exactly why the ratio sits
near 1.0 rather than at the parse gap. Inside the parser term:

- **`numeric-1m` 1.251**: our producer validates number lexemes (2.29 ms against 0.86 ms); the
  ondemand walk only slices the raw token.
- **`escaped-1m` 1.118**: our producer validates string bodies **and** the materialiser decodes them
  again — the body is validated twice, where simdjson slices and the materialiser validates once.
- **`nested-1m` 0.868**: simdjson's walk+emit costs 5.84 ms for 1.05 M records against our whole
  parse at 2.79 ms.

## What this settles, and what it opens

**Settles:** the 1.88 is superseded; materialisation against materialisation is **1.06**, and the
shared construction cost — not FFI, not representation — is what compresses the gap. A Lean program
that wants a document pays the same boxing on both sides.

**Opens:** the remaining 6% is two producer behaviours that exist for the *certified* contract and
are redundant on this path — number-lexeme validation where a token slice would do, and double
string-body validation. Both are bounded, both are in our code, and neither is a parse-architecture
problem.

## Verification

Measured exe `f8db760c…`, native-tape archive `0881d367…`, adapter archive `d8b6e615…`, identical in
all three sessions; steal 0 in all 18 rounds; per-document ratios repeat within ~4%.

Harness committed: `probes/bench/ValuePair.lean`, `simdjson-adapter/ll_simdjson_value.cc`,
`value-pair.sh`, `value-pair-summary.py`, `probes/bench/value-pair/run-final{,-2,-3}/`, and both
Lake targets (`leanllvm-json-value-pair` added beside the existing `leanllvm-json-fold-bench`).

## Delivered: held-out 0.9757, and the requirement is met

A **delivery entry** (`leanllvm_json_tape_native_delivery`, backing
`parseBytesNativeTapeDelivery`) now gives Lean delivery its own producer while the certified entry,
the record layout and the materialiser are untouched. The change is *one validation per item*:
a body is validated from the escape list **without materialising its decoded bytes**, and a number
lexeme is checked in the pass that finds its span, through a 16-bit bitmap grammar.

| population | committed, this host | delivered (three sessions) |
|---|---:|---|
| held-out six | 1.0295 | **0.9757 / 0.9821 / 0.9753** |
| four shapes | 1.0296 | **0.9703 / 0.9811 / 0.9769** |

Per document (median of three sessions, ours/simdjson): api 0.974, config 0.955, escaped-32k 1.013,
geo 0.971, log 0.971, unicode 0.987, dense 0.956, escaped-1m 1.050, nested 0.825, numeric 1.095.

**Refusals: 278/278 documents agree** on acceptance and on the whole `ParseError` (constructor,
position, payload) across the corpus, the refusal set, the 372-document native-tape corpus and the
error corpus. That was the disqualifying condition and it is clean.

### What the bracket said, before anything was built

| ablation | effect |
|---|---|
| number grammar removed | held-out 1.0295 -> 1.0097; `numeric-1m` 1.224 -> **0.978** |
| body materialisation removed | held-out -> 0.9827; `escaped-1m` 1.094 -> **1.004** |
| both removed | held-out **0.9611** — the floor, and they do not add |

**Moving the checks into the materialiser was measured and rejected**: a separate record pass plus a
C validator cost 1.2 ms on `numeric-1m` (1.27), and a per-node `Except` builder cost ~2.9 ns per
value. The version that ships validates once, where the work already is.

### The two shapes that still miss, with their floors

- **`numeric-1m` 1.095**: any correct check of 117,004 lexemes costs ~0.9 ms (bitmap grammar 0.93 ms,
  scalar 1.42, separate pass 1.2), against ~0.4 ms of headroom over simdjson. **Not reachable
  without changing the verdicts.**
- **`escaped-1m` 1.050**: even a producer that validates nothing is 1.010 — its stage 1 and
  structural walk are not enough faster than simdjson's ondemand walk to absorb the escape list.
  **Not reachable.**

So the requirement "faster at delivery in Lean than simdjson" is met on the held-out six and the
shape geomean, and on eight of ten documents; two shapes carry a documented, measured floor.

## The comparison corrected: number grammar validated on both arms

The delivered pair compared our validating producer against simdjson's **ondemand raw-token** arm,
which validates no number lexeme (`docs/json-correctness-advantages.md`). The check now lives in the
**shared materialiser**, where both arms already read the lexeme, and the delivery producer no longer
performs it — so the pair is like-for-like on number grammar.

| population | delivered | **corrected** |
|---|---:|---:|
| held-out six | 0.9757 | **0.9646** (0.9598 / 0.9646 / 0.9648) |
| four shapes | 0.9703 | **0.9424** (0.9428 / 0.9424 / 0.9404) |
| `numeric-1m` | 1.095 | **0.939** (0.940 / 0.939 / 0.937) |

Per document (median of three sessions): api 0.961, config 0.956, escaped-32k 1.007, geo 0.905,
log 0.975, unicode 0.982, dense 0.949, escaped-1m 1.043, nested **0.845**, numeric **0.939**.
Same-machine control at the base commit: held-out 0.9734, shapes 0.9925, numeric 1.178.

**Two documents still above 1.0**: `escaped-1m` 1.043 and `escaped-32k` 1.007 — string work, not
numbers.

## What the move costs, measured

Ablating only the lexeme check: **972 µs for 117,004 lexemes (8.3 ns each)**; the bitmap producer
check it replaces was 861 µs, so the materialiser check is **+13%** — and cheaper than the base's
scalar form (1,270 µs). The refusal sentinel costs ~3.6 ns per record, visible on number-sparse
`nested` (build 16.6 → 20.4 ms) but paid equally by both arms. If delivery time rather than the
comparison is the goal, the per-record test should become a direct failure channel.

## A defect the lane found in our own committed tree

`tape_flat.h` at `a18c13e` did **not declare** `leanllvm_json_tape_flat_delivery`, so `tape_abi.c`
did not compile: the committed C build was broken from `f1c9eec` until this fix. The archive now
builds — 12 objects, `2aa700ef…` — and the certified objects hash identically to the base, so the
break was in the delivery declaration only.

`parseBytesNativeTapeDelivery`'s docstring now states the contract it actually has: **it does not
check number lexemes**; the consumer does, and replays the reference for the certified error. Its
acceptance alone is wider than the reference on malformed numbers, by design.

Verification: 282-document differential, **0 divergences**; the malformed set (26 + 7 extra + a valid
exponent document), **0 divergences**, whole-`ParseError` equality on every refusal.

## Correction: the two escape documents are closed

The paragraph above that calls `escaped-1m` "not reachable" measured a producer that still
validated each string body from the escape list while the materialiser decoded the same body. That
second walk was removable without moving the check off the call: the materialiser's own decode
already validates the body, and it now reports a refusal instead of swallowing it, exactly as its
number read already did. The delivery staging no longer builds the escape list.

On the changed tree both documents are below 1.0 in three sessions: `escaped-32k` 0.981 / 0.990 /
0.985, `escaped-1m` 0.999 / 0.990 / 0.990; held-out geomean 0.9513 / 0.9537 / 0.9526, shape
geomean 0.9332 / 0.9261 / 0.9308. The bracket, the change and the evidence are in
`docs/json-escape-delivery.md`. `numeric-1m` remains a number-grammar result, not a string one.
