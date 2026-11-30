# Python delivery: 1.34x behind yyjson, and 95% of it is one term

**30 November 2026 · base `5679958` · host EPYC 9B45 · same corpus manifest `890bda80…`.**
The requirement is delivery — bytes to ordinary Python objects — faster than yyjson. Measured
through one CPython extension holding both arms, the same builder helpers and the same object
shape, with a type-strict digest over the delivered objects agreeing on all ten documents:
**ours is 1.339x yyjson's time** (second session 1.335; held-out six 1.370, shapes 1.294).

## Where the loss is

| term | share of the absolute gap |
|---|---:|
| **scalar conversion deferred to build** (lexeme -> `int`/`float`) | **95.1%** |
| parse | 11.7% |
| object-graph construction itself | ~0 |

Per document (ours/yyjson, full call):

| document | full | parse | build |
|---|---:|---:|---:|
| geo-64k | **2.333** | 1.467 | **2.714** |
| numeric-1m | **1.600** | 1.162 | **2.014** |
| escaped-1m | 1.332 | **0.951** | 1.528 |
| dense-1m | 1.290 | 1.559 | 1.212 |
| api-64k | 1.238 | 1.472 | 1.232 |
| nested-1m | **1.019** | **0.985** | 1.043 |

**The mechanism, not a guess:** yyjson converts numbers to binary64 *during parse*; we keep the
lexeme and convert at build, so every number on `geo` and `numeric` pays a `strtod`/big-int parse in
the builder. Escape-heavy documents pay expansion at build for the same reason. `nested-1m`, which
constructs ~1.04 M Python lists and defers no scalar work, is **at parity** — object construction
is not the problem.

**Our parse is not the problem either**: 0.95x on `escaped-1m` and 0.985x on `nested-1m`; the parse
geomean of 1.27 comes from mixed documents where the builder's per-token work leaks into the arm.

## What this means for the requirement

Not met: **1.34x slower**. But the deficit is two converter terms — number conversion and escape
expansion — not the parser, the tape, or Python's object model. Both are C-side work that the
producer could do in its own mode, which is a different and bounded problem from the parse gap.

## Verification

`yyjson.o` byte-identical to the repo arm's recorded object; tape objects byte-identical to the
three-actor archive at `5679958`; digest of delivered objects equal across stdlib, ours and yyjson
on all ten; steal 0 in every round; two sessions reproduce the geomean to 0.3%.

Harness committed at `probes/bench/python-delivery/` (`pdjson.c`, `build.sh`, `driver.py`, results).

## Second iteration: 1.335 -> 1.2318, and the measured floor

The fast number path (8-byte word parse, Clinger's exact-power rule for decimals, general fallback) has
**fallback rate 0** on the corpus — 117,004 numbers on `numeric-1m`, 6,886 on `geo`, 32,605 on
`dense`, all fast — and 41/41 adversarial vectors agree with the stdlib. Word-at-a-time escape
expansion is honest but **neutral** (−3% to +1.6%, within the spread of the other shapes tried).

Full call **1.2318** (run `run-e`; 1.2328 confirmation), build 1.2587, parse 1.2601, digests equal on
all ten. The bar (≤1.0) is missed.

**The floor is measured, not argued.** With every number lexeme short-circuited, our `geo` build is
120 µs against yyjson's 139 µs in the same process; restoring the 6,886 unavoidable `PyFloat`
allocations gives ~181 µs, and with our 80 µs parse that is **~1.25x yyjson's 209 µs before a single
lexeme is read**. `numeric`'s equivalent floor is ~1.10. Object construction itself is at parity where
it dominates (`nested` build 0.993).

What remains is structural to the producer's output:

1. **the parse term** — slower than yyjson's on nine of ten documents (`+354k` dense, `+354k` numeric);
2. **punctuation records** — the walk visits a comma/colon record per separator that a DOM never
   materialises (~599k on `dense`, ~35k on `api`);
3. **escape decode** on the two escaped documents (~1.03 ms on `escaped-1m`).

So Python delivery cannot reach 1.0 by converter work alone; the next step is a **delivery-shaped
producer** (no punctuation records, numbers already typed), which is a new tape contract rather than
a tuning change.
