# Tagged walk entries: the premise was wrong, and the conversion is the term

**30 November 2026 · base `5e87172` · worker `walkkinds-01a21253` · corpus `890bda80…`.**
The hypothesis was that the walk's ~3.2 ns per entry was the `doc[p]` re-read plus four peek
sites. Tagging the kind at emission and carrying a one-entry lookahead removes both. Measured: **it
costs more than it saves**, and the bracket shows why the hypothesis was wrong.

## The bracket, per entry (`walk = full − stage-1 only`)

| doc | entries | walk ns/e | tagged ns/e | of which **number conv.** | **rest** |
|---|---:|---:|---:|---:|---:|
| geo-64k | 20,660 | 4.40 | 4.56 | **3.59** | 0.81 |
| numeric-1m | 234,010 | 6.09 | 6.26 | **5.33** | 0.75 |
| dense-1m | 293,447 | 2.97 | 3.22 | 0.42 | 2.55 (strings) |
| escaped-32k | 1,778 | 10.35 | 10.40 | 0.26 | 10.09 (strings) |
| escaped-1m | 55,986 | 16.80 | 16.68 | 0.26 | 16.53 (strings) |
| nested-1m | 1,048,452 | 1.00 | **0.85** | 0.04 | 0.95 |

The tagged walk is measurably faster where the grammar is the whole walk — `nested-1m` **0.895 →
0.765** of yyjson — but on the two documents that carry the loss, the entire non-number remainder is
**≤0.81 ns/entry**, less than a quarter of what a 25% cut would need. Tagging also costs a **second
staged stream** (~1.0 ns/entry, +1.07 ms on `nested`), so:

| | walk geomean / yyjson | full delivery |
|---|---:|---:|
| baseline | 1.411 | **1.0537** |
| tagged | 1.448 | 1.1352 |

**Rejected**: at 1.077× worse on the full call, the mechanism loses even with its own speedups intact.

## What the walk actually costs

- **geo**: 3.59 of 4.40 ns/entry is number conversion — 10.7 ns per number against yyjson's ~2.2.
- **numeric**: 5.33 of 6.09 — the same term.
- **escaped-1m / escaped-32k**: 16.53 and 10.09 ns/entry are string-body decode and scan, which no
  entry encoding reaches.
- **dense**: 2.55 ns/entry of string work.

So "faster than yyjson in Python" needs a **number conversion ~5× faster** (10.7 → ~2 ns/number) on
geo and numeric, and **cheaper string-body work** on the escaped and dense documents — not a
rearranged entry stream. Gates held throughout: certified archive byte-identical, 10/10 digests,
16/16 refusals, and the C comparator over records and arena across 240,000 fuzz mutations.
