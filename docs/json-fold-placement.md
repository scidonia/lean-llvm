# The shipped fold moves 25% with its link position — and that contaminates cross-commit ratios

**30 November 2026 · base `a372209`.** Found while re-measuring a merged patch on the tree that
would be committed, which is the only reason it was found at all.

## The effect

| build | `summaryOfTapeFast` address mod 64 | fold cost, escaped-32k |
|---|---:|---:|
| baseline `46e2a2c` (`a70d5f01…`) | `0x30` | **2.02 µs** |
| plain `a372209`, before this work | `0x10` | **2.63 µs** |
| merged candidate | `0x10` | 2.53 µs |

The fold's source is **byte-identical** between `46e2a2c` and `a372209` — the branch changed
`ParseNative.lean` and a refinement file, not the fold. Its code simply moved, and with it 25% of
its cost. On `unicode-32k`: 4.54 → 5.89 µs.

Consequence, measured: **plain `a372209` reads escaped 1.037, unicode 1.063, dense 1.040, api 1.066,
geo 1.025 against the old baseline, with parse at 1.00-1.02.** Those are not regressions in work;
they are the fold landing badly. And on the same tree, with the emitter disabled, escaped is still
1.027 — so the emitter is being blamed for a relink.

## Why this matters beyond one patch

Every ratio in this record compares two trees, and the fold is in the compared path. A 25% swing in a
term that is 17-32% of the call is **±4-8% of the total**, which is the size of most of the effects
this day has been arguing about. The same-session discipline was necessary and **not sufficient**:
the two arms must be in the **same binary**, not merely built on the same machine.

This is the second placement effect found today — the empty walk had a 5.9% link swing, fixed by a
dedicated page-aligned section. The fold needs the same treatment, and until it has it, a
cross-commit ratio is evidence about the linker as much as the code.

## What the merged patch is, honestly

Against **live main** (`a372209`), the merged tree improves every document — dense 0.863, api 0.860,
geo 0.937, unicode 0.959 of main, escaped 0.998 — and passes all correctness checks (60/60 digests,
4/4 suite, 221/221 corpus, 103/103 refusals, byte-identical rows). Against the **old baseline** it
misses escaped (1.030) and unicode (1.020) because that baseline carried the lucky fold placement.

So the patch is adopted **as an improvement over main**, and the bars it was measured against are
recorded as **unreliable until the fold is position-stable** — which is the next lane.
