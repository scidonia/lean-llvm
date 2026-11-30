# The dense win, made position-stable — and the one document it costs

**30 November 2026 · base `46e2a2c` · baseline archive `a70d5f01…` · candidate `3d309021…` · host EPYC 9B45.**
The previous dense attempt won 10% and lost `geo` 3.5% and `escaped-32k` 4.1%, and its 0.854 run was
layout-dependent. This one isolates the empty-escape-list walk in its own translation unit, page
aligned, and the layout dependence disappears.

## Placement is no longer a variable

| empty walk | dense | nested | geo | escaped-32k |
|---|---:|---:|---:|---:|
| unpinned | 750,539 → 753,939 | 1,216,227 → **1,288,031 (+5.9%)** | 62,860 → 62,582 | 14,018 → 13,978 |
| `.text.flat_walk_empty` 4 KiB | 755,002 → 753,326 | 1,218,969 → 1,222,123 (+0.26%) | 62,654 → 62,763 | 14,008 → 14,018 |
| 64 KiB | 751,354 → 750,077 | 1,213,712 → 1,215,287 (+0.13%) | 62,806 → 62,768 | 13,993 → 13,989 |

The 5.9% swing the earlier lane could not reproduce **is** the empty walk moving under link changes.
A dedicated page-aligned section holds every document to ≤0.3%; 4 KiB is enough, 64 KiB buys nothing.

## Ten documents, six interleaved rounds (ratio = median of per-round candidate/baseline)

| document | baseline | candidate | ratio |
|---|---:|---:|---:|
| **dense-1m** | 1,406,746 | 1,253,646 | **0.891** (parse 0.823) |
| **geo-64k** | 81,782 | 79,654 | **0.972** |
| **escaped-32k** | 15,759 | 16,144 | **1.024** |
| api-64k | 52,244 | 46,064 | 0.882 |
| config-16k | 12,690 | 11,422 | 0.902 |
| log-64k | 34,181 | 31,437 | 0.920 |
| nested-1m | 2,520,598 | 2,347,238 | 0.928 |
| numeric-1m | 1,916,922 | 1,737,919 | 0.905 |
| unicode-32k | 20,135 | 19,238 | 0.958 |
| escaped-1m | 872,670 | 842,114 | 0.962 |

**Dense's bar (≤0.90) is met and stable; geo is fixed; nine of ten documents improve.** `escaped-32k`
misses at 1.024, and the cause is not placement: it has a non-empty escape list, so it never enters
the empty walk — the cost is the **pos8 emitter** that dense needs. The frontier says no combination
clears all three: pos8+padded gives 0.884/0.969/1.018 (dense/geo/escaped), padded only gives
0.956/0.995/**0.999**, pos8 only 0.922/0.958/1.022.

## Correctness

Candidate against the ten-document manifest: 60/60 arms agree, digests equal; the 221-document corpus
row-identical to baseline; `--suite` exits 0; the 103-document refusal/corpus list identical. The
certified tape, its encoding and the digest are untouched.

## Not adopted, and what is next

The build regresses our **worst** document while improving nine, so it is not a candidate as-is. The
next step the measurement names is a **per-block emitter choice** — pos8 where the masks are dense,
b8/b3 where sparse — measured on its own rather than as a document-size threshold fitted to the
corpus. That is the remaining path to dense ≤0.90 *and* escaped ≤1.01 together.

Evidence: `probes/bench/dense-attack/run-pos-20261130/` (720 paired rows, frontier, placement matrix).


## Rebase note (later the same day)

Re-measured on `a372209`, this result's `escaped-32k 1.024` is a **fold-placement artefact**, not an
emitter cost: plain `a372209`, with none of this work, already reads escaped 1.037 against the old
baseline, and the merged tree with the emitter disabled reads 1.027. See
`docs/json-fold-placement.md`. Against live main the merged tree improves every document.
