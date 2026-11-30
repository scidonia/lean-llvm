# The digest: 3.8x available, and it is a different function

**30 November 2026 · base `fe46400` · host EPYC 9B45.** Fold-only, tag streams from an independent
Python walk that reproduces all ten corpus digests; parse outside the clock.

## What the fold costs, corrected

| variant | ns/tag (held-out geomean) | cycles/tag at 3.766 GHz |
|---|---:|---:|
| serial FNV-1a (shipped) | **1.047** | 3.94 |
| 2 lanes | 0.527 | 1.98 |
| **4 lanes** | **0.276** | **1.04** |
| 8 lanes | 0.391 | 1.47 (worse: the knee is 4) |

**The floor claim in this record was wrong.** FNV-1a's serial dependence is `xor` then `imul`:
**4 core cycles per tag**, not 3. At the measured core clock (3.77 GHz, not the 2.695 GHz TSC the
earlier pages used) the serial fold is **0.985x its true floor** — it is already there, and the
"1.25-1.62x its floor" figure in `json-endpoint-parity.md` and `json-fold-spike-result.md` measured
against a floor the function cannot reach. The 4-lane floor is multiplier throughput, 1 cycle/tag;
measured 1.00-1.12.

## What it would be worth at the endpoint — a bracket, not a number

| document | A ns | fold share | projected A/B |
|---|---:|---:|---:|
| api-64k | 58,583 | 31.0% | 0.745 |
| config-16k | 13,184 | 31.6% | 0.739 |
| escaped-32k | 25,353 | 16.9% | 1.004 |
| geo-64k | 83,320 | 18.6% | 0.754 |
| log-64k | 51,111 | 22.9% | 0.818 |
| unicode-32k | 21,497 | 26.8% | 0.819 |

Held-out **0.9200 -> 0.8085** if the chain saving is additive with the fold's load/dispatch
remainder (12% of the call); **0.7317** if the entire remainder vanished (unrealistic); **0.9200**
if the loop is dispatch-bound and the out-of-order core already hides the chain. That last case is
not a straw man: the generated Lean loop is a jump-table dispatch of ~14-15 uops per tag against a
4-cycle chain, and the current fold runs at 5.2-6.8 cycles/tag. **Only a bracketed endpoint build
distinguishes additive from absorbed**, and the tag-array bench cannot.

## Why it is a contract change and not an optimisation

The 4-lane digest is a **different function**, not a faster evaluation of the same one. Adopting it
means:

1. **`StructuralFoldCorrect`'s theorem becomes false.** `summaryOfTapeFast_eq` no longer typechecks
   against a redefined implementation; the fast fold would need a new specification and a new
   equality theorem, or it regresses to differential-only evidence. This is the largest cost.
2. **Every digest value re-pinned**: `Summary`'s `seed`/`prime`/`push`/`foldTags`/`empty`/
   `summaryOfTokens`/`expectedSummary`/`stepRecord`/`summaryLoop`/`summaryOfTape`, the ten
   `goldens`, the C folds (`tape_fused.c`, `tape_variants.c`, `fused-bench.c`, `fold_ref.c`), and
   all three comparator arms must implement the new function in lockstep.
3. **The oracle and manifest**: `structural-oracle.py`, `simdjson-adapter/oracle.py`,
   `yyjson/oracle-samples.py`, `flat/corpus/gen.py`, the manifest's ten digest cells and therefore
   its own sha256 (`890bda80…`), every `--expect` file, and **75 committed evidence files** whose
   rows or tables carry a digest.
4. **Docs whose numbers become false** must be re-measured, not hex-edited.

## Recommendation

**Do not change the digest on this evidence.** The ceiling is 12% of the call, the floor of the
bracket is zero, and the price is an observable value plus a proof that must be rebuilt.

The cheap sequence, if margin is wanted: define `Summary.v2` with its own specification and proof,
build the 4-lane Lean fold behind it, and **bracket the endpoint first**. Only if the endpoint moves
materially is the shipped digest the user's value to change.

## Evidence

Worker `~/digestpot/{foldbench.c,run1.txt,run2.txt,run3.txt,run-o2.txt,tags/*.tags}`; analysis in
`/tmp/digestpot/`. No repository file was written by that lane.

## The bracket: the chain is hidden, and the change loses

Built as two binaries differing **only** in the Lean fold (`StructuralSummary.lean`); the producer
archive `a70d5f01…` and `structural_ptr.o` `ea8b4463…` are byte-identical.

| document | serial 4-cycle fold | 4-lane fold | endpoint delta | achieved vs predicted |
|---|---:|---:|---:|---:|
| api-64k | 19,450 | 26,830 | **+12.8%** | -95% |
| config-16k | 5,378 | 7,342 | +14.4% | -86% |
| escaped-32k | 2,108 | 3,546 | +7.4% | -105% |
| geo-64k | 17,787 | 30,972 | +14.1% | -124% |
| log-64k | 10,336 | 15,418 | +13.0% | -95% |
| unicode-32k | 4,922 | 7,566 | +11.9% | -92% |

Held-out geomean: serial 31,155 ns, 4-lane 34,962 ns — **the 4-lane endpoint is 12.2% slower**,
6 of 6 rounds slower on every held-out document, and the 2-lane diagnostic is 6.3% slower too. The
fold itself is 52.6% slower in the 4-lane form: the per-tag lane-selection branch chain costs
0.67-0.96 ns/tag against the 0.77 ns/tag the shorter dependency chain could save.

**Why:** the Lean fold is **not chain-bound**. Its generated loop is a jump-table dispatch of ~14-15
uops per tag; the 4-cycle `xor`/`imul` chain is already hidden behind it. The tag-array bench that
predicted 3.80x measured the chain in isolation, which is exactly the composition error this
programme has spent the day correcting.

**Decision: the digest does not change.** The projected 12% was an upper bound that assumed
additivity, the measured effect is -12%, and the proof (`summaryOfTapeFast_eq`), ten corpus digests,
three comparator arms, every `--expect` file and 75 evidence rows stay as they are. The 3.80x is
real for a chain-bound fold and irrelevant for this one.
