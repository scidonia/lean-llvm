# The competitor numbers on the current tree, and what actually moved them

**30 November 2026 · base `f01a4a0` · fresh worker `remeasure-01a21253` · corpus `890bda80…`.**
The headline table in `docs/json-cross-library-result.md` was measured before the producer gained the
fast-number scan, the empty-walk/padded-base bundle and the per-block emitter. This re-measures it on
the tree as committed, with each cause separated.

## Result (median of two six-round sessions; run1/run2 within 1.5%)

|population|ours/simdjson|ours/yyjson digest|recorded|
|---|---:|---:|---|
|**held-out six**|**0.910**|**0.895**|0.937 / 0.925|
|**four shapes**|**0.718**|**0.828**|0.879 / 1.015|

**The shapes loss to yyjson is now a win** (1.015 → 0.828). Held-out widens on both comparators.
Per document: `numeric-1m` flips to **0.673** against yyjson (was 1.084) and **0.578** against
simdjson; `dense-1m` flips against simdjson (1.043 → **0.907**) and narrows its yyjson loss
(1.479 → **1.279**); `escaped-1m` against simdjson 1.020 → **0.985**. Two document-level ties tip the
wrong way on yyjson: `escaped-32k` 1.031 → **1.060** and `geo-64k` 1.002 → **1.029**.

**Still losing**: `dense-1m` to yyjson at 1.279 (stated plainly), `unicode-32k` to simdjson at 1.105,
and the two documents above.

## Attribution, each measured

| candidate | finding |
|---|---|
| **corpus** | zero — same manifest hash and the same ten document hashes |
| **fold placement** | **not the cause**: every measured exe places `summaryOfTapeFast` at `0x415f0`/`0x407f0`, **mod 64 `0x30`** — the fast slot — at 2.16-2.24 µs |
| **emitter** | ≤1.5% and sign-inconsistent, measured **same-binary** (one exe, runtime switch): auto/pos8 = 0.998 held, 1.016 shapes, 1.005 all ten |
| **producer bundle** | **the movement**: against the recorded producer configuration, 0.985 held and **0.883 shapes**; `numeric-1m` 0.659, `dense-1m` 0.927, `geo` 0.965, `nested` 0.977 |

The fast-number scan alone is `numeric-1m` −34.7%, `nested` −6.6%, `geo` −5.0%, `config` −4.8%, at a
cost of 2.7% on `log` and ~1% elsewhere. The dense gain against simdjson is the empty-walk/padded-base
bundle, not the emitter.

## The instrument lesson, stated by the data

Absolute times are **not transportable**: both comparators are uniformly **1.19-1.22x** slower in the
recorded run, and **the same delivery exe ran ~16% faster in session B than session A** with steal 0
and a fixed clock. Session-level host drift of 15-20% swamps any absolute cross-build comparison.

- **same-binary ratios** (the delivery pair, the emitter switch) carry no link or host uncertainty;
- **cross-exe ratios** (ours vs a comparator) still carry a few percent of link/host uncertainty;
- only same-session ratios carry at all, and this page's numbers are same-session.

## Lean delivery is unchanged

Two sessions of the like-for-like pair: held-out **0.9576 / 0.9677** and shapes **0.9515 / 0.9382**,
bracketing the recorded 0.9646 / 0.9424; every per-document delta ≤1.5 points, session B reproducing
the recorded figures almost exactly. `escaped-1m` (1.038-1.050) and `escaped-32k` (0.996-1.010)
remain the two at-or-above-1 documents, exactly as recorded.

## Superseded

`docs/json-cross-library-result.md`'s table is **superseded** by this one for any claim about the
current tree. Its attribution sections remain valid for the tree they measured.
