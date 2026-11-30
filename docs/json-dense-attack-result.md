# dense-1m: 0.897 of baseline, and still behind yyjson — not shipped

**30 November 2026 · base `46e2a2c` · same-session baseline (archive `a70d5f01…`) · host EPYC 9B45.**
The target was 1.25x of the recorded 1,830,924 ns for `dense-1m`. The best integrated build reaches
**1,344,047 ns (0.897 of its same-session baseline)** — the bar is cleared — but it **regresses two
held-out documents** and remains **1.33x same-session yyjson**. On those two facts it is not a
candidate.

## Best integrated build (six paired rounds)

| document | baseline | new | ratio |
|---|---:|---:|---:|
| dense-1m | 1,498,658 | **1,344,047** | **0.897** |
| numeric-1m | 2,059,605 | 1,238,834 | 0.601 |
| nested-1m | 2,691,828 | 2,402,039 | 0.892 |
| api-64k | 55,718 | 49,880 | 0.895 |
| log-64k | 36,204 | 33,376 | 0.922 |
| unicode-32k | 21,342 | 20,621 | 0.966 |
| escaped-1m | 929,720 | 902,379 | 0.971 |
| config-16k | 13,620 | 13,014 | 0.956 |
| **geo-64k** | 86,730 | 89,775 | **1.035** |
| **escaped-32k** | 16,705 | 17,392 | **1.041** |

Digests equal on every document; the differential agrees on 221 corpus documents, 4 suite documents
and 16 refusal documents. The two regressions are consistent per round, not noise.

## What the win actually is

Feature isolation says the dense gain tracks **one thing: the empty-escape-list walk** (`nxp == 0`
selects walk instances with no escape list). The `pos8` emitter, the padded base and the vector
digit scan are neutral to negative at the endpoint — the digit scan even pays geo's cost. A runtime
version of the same skip recovers only 2%, because `form` stops constant-folding.

Gating the empty-list instance on `nquote != 0` **removes the geo/escaped regressions and the dense
win together** — the two are the same switch.

## The number I will not claim

An 8-round interleaved run measured dense **0.854** (numeric 0.602, nested 0.897, geo +3.1%,
escaped +1.4%). A later rebuild differing only in dead code did **not** reproduce it (parse 947k
against 800k) although the dispatch condition held at runtime. The difference is code layout and
inlining of a 3.3 KB state machine. That is build-sensitive, so it is recorded as a lead, not a
result.

## Why the floor is where it is

Endpoint decomposition on dense: parse ~976,000 ns, fold ~515,000-570,000 ns. The fold is
`summaryOfTapeFast`, proved equal to the specification, at its serial-FNV floor, and the recorded
digest decision forbids changing it. Reaching **1.238 ms** (the originally recorded yyjson figure)
would need the fold, which is outside this ticket. Note the same-session yyjson figure here is
**1,009,636-1,022,772 ns** — this host was ~20% faster this session across every document, which is
why the ratio, not the absolute, is the number to quote.

## Recommendation

**Ship nothing.** The next honest step is to make the empty-list walk a **separate,
position-stable function** — its gain is real (dense ~15% in the C build) and the instability is
layout — then re-measure all ten documents before adopting. A build that wins dense by 10% and loses
geo by 3.5% is not an optimisation; it is a trade made without the measurement that would justify it.

Evidence copies: `probes/bench/dense-attack/` (the two modified kernel sources, for reading, not
built); worktree `~/.omp/wt/dense-attack` (branch `dense-attack`, uncommitted); remote rows under
`~/pair-*/` on the worker.
