# Can Python delivery reach ~1.00? The fusion experiment says: not by fusion

**30 November 2026 · base `7612bff` · worker `pyfusion-01a21253` · corpus `890bda80…`.** The proof
question was waived for this experiment; the correctness gate was not, and it passed.

## What was built

A **per-block descriptor** fusion: stage 1 keeps its per-block entry mask word and **skips the
emitter**; the `ep` event array is never allocated, written or read; the walk's position cursor is a
64-bit mask iterator (`ctz` + `blsr`, one mask reload per block). The walk's grammar is unchanged:
it read only a monotone sequence of byte offsets from `ep`, never a kind, and every one of those reads
becomes a cursor operation. Escape list and string spans are untouched.

Gates: object digest equal across **stdlib / certified / staged / fused / yyjson** on all ten;
16/16 refusals three ways; and — stronger than the Python gate — a C comparator over **outcome words,
count, every record word and the arena**, agreeing on 26 corpus/refusal files and **240,000 fuzz
mutations** aimed at grammar paths the corpus never reaches. The certified archive is byte-identical.

## The result

| | staged | fused | ratio |
|---|---:|---:|---:|
| all ten, three sessions | 1.041 / 1.071 / 1.075 | 1.036 / 1.068 / 1.070 | **0.995 / 0.997 / 0.995** |
| parse | 1.78-1.81 | 1.80-1.82 | 1.011 |
| build | 0.90-0.93 | 0.90-0.93 | 1.000 |

**The fusion is worth 0.3-0.5 points**, and the reason is in the producer bracket: the mask iterator
costs *more* per entry than the emitter it replaces (api 39.5 vs 35.0 µs walk; dense 1019 vs 845), so
the win is only the staging allocation shrinking from ~8n to ~4n bytes. Producer geomean
fused/staged **0.9998** — neutral.

## The ceiling, which answers the question

If the entry stream were entirely free — a position source costing nothing — the full call would be
`full_staged − emit` = **1.012 all ten**. Emission is 2.8% of the full call and 6-19% of the producer.
**No correct fusion can beat 1.012**, because the emitter's cost is the whole of what removing the
array can recover.

And the term that binds is not stage 1 at all:

| | relative to yyjson |
|---|---:|
| stage 1 alone (masks + entry emission) | **0.16-0.71×** — we are faster |
| our walk alone (grammar, records, carried numbers) | **0.85-2.13×**, geomean **1.32×** |
| the builder | 0.90× |

So the producer's remaining cost is a **walk** that is 1.32× yyjson's *entire DOM parse*, and it is
64-88% of the producer. Removing the event array cannot bring delivery to 1.00: parity needs the
walk's per-entry work to fall, which is a different programme from any rearrangement of the stages.

## Verdict

**~1.00 is reachable only by a zero-cost position source (ceiling 1.012) and not by a real fusion
(1.036-1.070).** The best measured Python position remains the staged tree at **1.070**, and the
fusion is **not adopted**: 0.3-0.5 points do not buy a new contract, and the entry it would replace is
not the binding term. Evidence: `probes/bench/python-delivery/fusion-evidence/` (comparator and
fuzzer, not built) and `results-fused-*`.
