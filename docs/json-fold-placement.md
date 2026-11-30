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

## The fix: pin the hot loop's 64-byte phase

The mechanism is narrower than the first report: it is the **hot loop's phase within a 64-byte fetch
window**, not 4 KiB aliasing.

| word-loop phase | address mod 64 | escaped-32k | unicode-32k |
|---|---:|---:|---:|
| 0x00 | 0x00 | 2.458 µs | 5.348 |
| 0x10 | 0x10 | 2.494 | 5.393 |
| **0x20** | **0x20** | **2.023** | **4.446** |
| 0x30 | 0x30 | 2.293 | 5.002 |

A sweep across sixteen 4 KiB pages at a fixed phase moved the fold by **<0.5%**; the phase moves it by
**23%**. So the page is second-order and the phase is everything.

Lean compiles generated C with `-ffunction-sections`, so each definition is its own input section and
the linker chooses its phase. `kernel/json/structural-fold.ld` places the two fold sections in a
4 KiB-aligned section at phase `0x20`, applied through `lakefile.toml`'s `moreLinkArgs` **only to the
five exes that link the fold**. No Lean recompilation, no other exe affected (verified: the depth-check
exe has no such section).

Failure is loud, not silent: the script `ASSERT`s that the `KEEP` patterns matched — tested with both
patterns broken and with the loop alone broken — and `endpoint-build.sh` checks the resulting address
with `nm` and fails with `SETUP: fold is not pinned`.

### Perturbation test, which is the point

| | escaped-32k | unicode-32k |
|---|---:|---:|
| pin A / pin B (two builds) | 2.023 / 2.023 | 4.451 / 4.441 |
| max deviation with 16 / 4096 / 12345-byte pads before it | **+0.25%** | **−0.33%** |
| endpoint (parse+fold − parse-only), two builds + a 12345-byte pad | 2.003 / 1.993 / 2.003 µs | 4.502 / 4.496 / 4.471 µs |

Against 2.02–2.49 µs (23%) unpinned for the same bytes. The deliverable was ±2%; the measurement is
±0.9% at worst on the endpoint, and ≤0.33% on the fold alone.

### Ten documents, six interleaved rounds

| document | unpinned/baseline | **pinned/baseline** |
|---|---:|---:|
| escaped-32k | 1.035 | **1.003** |
| unicode-32k | 1.023 | **0.959** |
| dense-1m | 0.902 | **0.869** |
| log-64k | 0.967 | **0.913** |
| api-64k | 0.928 | **0.896** |
| **geomean** | 0.9253 | **0.8997** |

`numeric-1m` is 2.1% worse by total (0.614 → 0.621) although its fold-only cost improves 11% (257 →
228 µs): the pinned section's position interacts with the rest of that call, and that is an
interaction worth knowing about rather than hiding.

**Correctness**: 221/221 corpus, 16/16 refusals, 4/4 suite, rows identical to the baseline; ten-document
session 1,080 rows, 540 agree, 0 mismatch. Digest and fold source/proof untouched.

## What this does to the record

Ratios measured **before** the pin, on builds at other phases, still need the rebase note. The pinned
build's phase matches the pre-pin baseline's, so it is **directly comparable to the recorded table** —
and under that comparison the "regressions" attributed to `a372209` (escaped 1.035, unicode 1.023)
are gone, which confirms they were the fold's address and not the branch.
