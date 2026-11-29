# The public entry's phase profile

**29 November 2026 · source `2e9bb0c` · implementation scalar · no native kernel**

The body of this page is the `2e9bb0c` profile. Its closing section, "The native
entry, measured against the scalar one", was re-taken later, at `7654ea1` plus
the counter change, and names its own tree, host and artifacts.

Milestone C of the generic JSON programme: profile the public entry
`parseBytes Limits.default bs`, choose the largest cost that can be changed while
preserving the returned tape, and set a numerical target for the change. The
event route's phase shares are not used here: every figure below is measured on
this entry, on its own corpora, in its own binary.

The answer, in one paragraph: **about four fifths of the entry's time is
allocation of intermediate structures, and the largest single changeable cost is
the token list's `List.append` assembly, 38% of the four-document total and 58%
of the nested document.** The `Value` tree that `parseBytes` builds and discards
is next, 25% of the total and 60% of dense. A difference-list assembly and a
value-free descent together measure 216 ms against the reference's 592 ms on the
same inputs and the same output digest. The byte scans that native kernels can
replace account for at most 8.5% of the total, so the programme's kernel
substitutions cannot spend this entry's time.

## The entry and the corpus

The measured call is `parseBytes Limits.default bs` from
`LeanLLVM/JSON/Parse.lean`, exposed by `LeanLLVM/JSON/Public.lean`. The result is
a `Tape` — the input bytes and a `List Token` of spans and kinds — so the
caller's artefact contains no `Value`. `parseValue` nevertheless builds a `Value`
tree on every call, and `parseBytes` drops it when it constructs the tape.

`probes/bench/PublicProfile.lean` generates the same nine documents as
`probes/bench/PublicBench.lean`, byte for byte: five small inputs and the four
1 MiB shapes, each exactly `maxInput` bytes. The document digests agree with the
baseline instrument's:

| document | bytes | doc_fnv | tokens |
|---|---:|---|---:|
| dense-1m | 1048576 | bcd5ab5502d0dfe1 | 489329 |
| escaped-1m | 1048576 | 053cccdd65b066a1 | 110377 |
| numeric-1m | 1048576 | 2d32298fcae7fa5a | 74899 |
| nested-1m | 1048576 | dfeecf68eaa5ec45 | 1048451 |
| small-1k-dense | 1024 | 4989b9b7a0a6ba21 | 477 |

The reference row's `out_fnv`, identical for `tape` and `tape-acc` on every
document: dense `beb444efce00e5c7`, escaped `b96e2ca8343f025b`, numeric
`f07ada5db228d12d`, nested `4b73c1d7626fd228`.

The output digest `out_fnv` is FNV-1a over the document bytes and the token spans
and kinds in order. Every rewritten parser below prints the same `out_fnv` as
`parseBytes` before its time is used; the `same_out` column of the raw rows is
`true` for all four documents.

## Method

One recursive descent is written three times, with the `Value` tree absent and
the token accumulator fixed:

| variant | accumulator | what it isolates |
|---|---|---|
| `ref` | none — `parseBytes` itself | the entry |
| `tape` | `List Token`, `++` at every node | `ref` minus the discarded `Value` tree |
| `tape-acc` | difference list of tokens | `tape` minus the repeated list copies |
| `count` | a token count only | `tape-acc` minus every token constructor |

`ref − tape` is the `Value` tree's construction. `tape − tape-acc` is the
`List.append` copying. `tape-acc − count` is token construction — the cons cells
and `Span` allocations the returned `Tape` requires. `count` is everything else:
control flow, cursor arithmetic and the byte scans.

The scans are then replayed in isolation over the reference tape's own spans:
one `scanCharsEnd` per string token, one `numRunFrom`+`numLexB` per number token,
`skipFrom` at every token boundary, and a rebuild of the token list from its
descriptors. The string and number replays call exactly what the descent calls,
once per occurrence. The skip replay calls at every token start and stop, which
is a superset of the descent's call sites, so its value is an upper bound on the
whitespace scan.

Timing is one `IO` action per repetition, bracketed by `IO.monoNanosNow`, with
the force value bound before the second clock read. The loop that calls the
action is a non-inlined definition taking the action as an argument, and all
parse measurements run before any parsed tape is bound in the driver, so no
earlier result is live across a timed region. A warmup call precedes the timed
repetitions. Each row below is nine repetitions after that warmup.

## The reference, and the baseline instrument's retained tape

The published baseline for this entry records dense 342 ms, escaped 54 ms,
numeric 45 ms and nested 708 ms. Those figures are not the entry alone. The
baseline instrument, `probes/bench/PublicBench.lean`, binds a second parse after
its timing loop and takes a digest of it:

```lean
let r := parseBytes Limits.default doc
let outFnv := hex (resultDigest doc r)
```

Lean floats that pure `let` ahead of the loop. In the generated
`PublicBench.c` of the recorded build, `runRow` evaluates
`parseBytes(Limits_default, doc)` and only then calls the repetition loop; the
result, a `Tape` whose token list holds 489 329 tokens for dense, stays live for
every timed repetition. The GC therefore scans a live token tape on each parse.
The instrument's warmup is also dead — `let warm := …; let _ := warm` is
eliminated, and the generated code contains only two `parseBytes` calls where the
source has three — so the timed rows have no warmup at all.

The `ref-live` row reproduces that condition directly: the same call, with one
earlier parsed tape held live across it and read after the clock. It reproduces
the published figures for the rows where the retained tape dominates:

| document | published baseline | `ref-live` (recorded run) | `ref` (entry alone) |
|---|---:|---:|---:|
| dense-1m | 342 ms | 338.8 ms | 160.8 ms |
| escaped-1m | 54 ms | 95.4 ms | 23.9 ms |
| numeric-1m | 45 ms | 46.5 ms | 35.9 ms |
| nested-1m | 708 ms | 712.7 ms | 371.8 ms |

Dense, numeric and nested agree with the published values. The escaped row is the
noisiest measurement in this profile (95.4 ms here, 42.2 ms in a repeat run): its
retired tape is the smallest, so the retained-tape contribution is the smallest
and GC timing noise dominates the row. The mechanism is not inferred from the
match: the ordering above is read from the instrument's own generated code.

**The comparable reference is `ref`: 160.8 / 23.9 / 35.9 / 371.8 ms, whose four
medians sum to 592.4 ms.** The baseline document's numbers should not be used to set targets
until `PublicBench.runRow` keeps its digest parse out of the timed state, for
example by forcing it through an `IO` action after the loop. The corrected
figures are 1.9–2.1× lower on the two heaviest documents.

## Phase medians

Nine repetitions after one warmup; milliseconds; `spread` is `max − min`.
Machine: 8 vCPU AMD EPYC 9B45, 62 GiB, NixOS, glibc 2.44, Lean 4.35.0 and Lake
5.0.0 from the flake. Artifact: `leanllvm-json-public-profile`, 3 589 016 bytes,
sha256 `388372cd07ae66da1db071f1d248a91bfc0366ba81f05fd8ca399577b17aa377`.

| document | variant | median | p25 | p75 | spread |
|---|---|---:|---:|---:|---:|
| dense-1m | `ref` | 160.8 | 159.4 | 162.7 | 12.9 |
| dense-1m | `tape` | 64.8 | 63.4 | 65.3 | 7.3 |
| dense-1m | `tape-acc` | 53.5 | 53.4 | 55.7 | 3.7 |
| dense-1m | `count` | 27.4 | 27.1 | 27.4 | 3.7 |
| dense-1m | `ref-live` | 338.8 | 336.7 | 342.5 | 16.8 |
| escaped-1m | `ref` | 23.9 | 23.4 | 24.6 | 2.2 |
| escaped-1m | `tape` | 18.9 | 18.6 | 18.9 | 0.7 |
| escaped-1m | `tape-acc` | 20.0 | 19.7 | 20.1 | 1.1 |
| escaped-1m | `count` | 15.6 | 15.4 | 15.6 | 0.8 |
| escaped-1m | `ref-live` | 95.4 | 91.5 | 97.9 | 35.0 |
| numeric-1m | `ref` | 35.9 | 35.8 | 36.0 | 0.7 |
| numeric-1m | `tape` | 35.6 | 35.3 | 36.3 | 4.1 |
| numeric-1m | `tape-acc` | 35.9 | 35.8 | 35.9 | 0.7 |
| numeric-1m | `count` | 33.0 | 32.9 | 33.3 | 1.3 |
| numeric-1m | `ref-live` | 46.5 | 45.4 | 47.1 | 5.1 |
| nested-1m | `ref` | 371.8 | 370.2 | 375.5 | 10.3 |
| nested-1m | `tape` | 323.3 | 307.9 | 325.8 | 23.4 |
| nested-1m | `tape-acc` | 107.0 | 106.4 | 109.3 | 3.2 |
| nested-1m | `count` | 38.5 | 38.4 | 38.6 | 3.7 |
| nested-1m | `ref-live` | 712.7 | 709.3 | 716.0 | 94.5 |

The phase deltas derived from those medians, and their share of `ref`:

| document | `ref` | `Value` tree | `List.append` copies | token constructors | scan/control |
|---|---:|---:|---:|---:|---:|
| dense-1m | 160.8 | 96.0 (60%) | 11.3 (7%) | 26.1 (16%) | 27.4 (17%) |
| escaped-1m | 23.9 | 5.0 (21%) | −1.1 (−5%) | 4.4 (18%) | 15.6 (65%) |
| numeric-1m | 35.9 | 0.3 (1%) | −0.3 (−1%) | 2.9 (8%) | 33.0 (92%) |
| nested-1m | 371.8 | 48.5 (13%) | 216.3 (58%) | 68.5 (18%) | 38.5 (10%) |
| **sum of medians** | **592.4** | **149.9 (25%)** | **226.1 (38%)** | **102.0 (17%)** | **114.4 (19%)** |

A negative copy delta is real: on one-token elements the difference-list
closure costs slightly more than appending the token, so the assembly rewrite is
not universal. It is decisive where a node's token list is long, which is the
nested shape.

The replayed scans, within the `count` column:

| document | string decode | number lexeme | whitespace skip (upper bound) | token rebuild |
|---|---:|---:|---:|---:|
| dense-1m | 3.11 ms (104 856 strings) | 4.08 ms (34 952 numbers) | 3.58 ms | 31.16 ms |
| escaped-1m | 6.75 ms (55 188 strings) | 0 ms | 0.81 ms | 6.13 ms |
| numeric-1m | 0 ms | 23.20 ms (37 449 numbers) | 0.55 ms | 1.47 ms |
| nested-1m | 0 ms | 0.42 ms (8 065 numbers) | 7.75 ms | 31.19 ms |
| **sum of medians** | **9.9 ms** | **27.7 ms** | **12.7 ms** | **69.9 ms** |

The token rebuild is an independent check on the constructor delta: 69.9 ms
rebuilt from pre-made descriptors against 102.0 ms inside the descent, the
difference being the descent's own span arithmetic.

At 1 KiB the picture is different in scale but not in direction: `ref` 39.8 µs,
`tape` 35.4 µs, `tape-acc` 33.7 µs, `count` 25.8 µs. The `Value` tree is 4.4 µs
(11%), the copies 1.7 µs (4%) and token constructors 7.9 µs (20%) — allocation is
35% of the total, not 81%. The allocation share grows with document size because
the GC's work grows with the live and retired object graph; the 1 MiB rows are
the ones the release is about.

## What the numbers say

**Allocation is four fifths of the entry.** The `Value` tree, the list copies and
the token constructors total 478.0 ms of 592.4 ms (81%). The returned artefact is
a `Tape`; the `Value` tree is not in it and the entry never reads it.

**The largest single changeable cost is the token list's assembly**, 226.1 ms
(38% of the suite, 58% of nested). The descent writes the token list of every
node with `List.append`, which copies the left operand at each node; in a
64-deep chain of one-element arrays each element's token list is copied again at
every level, so nested spends 216 ms there against 8 ms of actual token payload.
A difference list — the singleton `fun acc => token :: acc`, composed instead of
appended — emits the same tokens in the same order and reduces nested from 323.3 ms to
107.0 ms (3.0×) and the suite from 442.5 ms to 216.4 ms (2.0×) in the value-free
parser.

**The second cost is a computation the result does not contain.** Removing the
`Value` tree takes dense from 160.8 ms to 64.8 ms (2.5×), escaped from 23.9 to
18.9 (1.3×), and nested from 371.8 to 323.3 (1.15×). Numeric barely moves (0.3
ms) because a number's `Value` is a span-sharing lexeme, not a tree. The change
is result-preserving by inspection: `parseBytes` returns `⟨bs, p.tokens⟩` and
never reads `p.value`.

**The scans a native kernel can replace are small on this entry.** Replayed at
their exact call sites, string decoding is 9.9 ms (1.7%), numeric lexeme handling
27.7 ms (4.7%), and whitespace skipping at most 12.7 ms (2.1%). The three
together are 50.2 ms of 592.4 ms (8.5%). A native skip kernel is therefore not
where this entry's time is; the entry's time is in what Lean does around the
scan, not in the scan.

**Per document, the dominant cost differs, and the target must say so:** dense is
dominated by the discarded `Value` tree (60%); nested by list copying (58%);
numeric by the number lexeme path (23.2 ms of 35.9, 65%); escaped by string
decoding (6.75 ms of 23.9, 28%) and by the control/UTF-8 validation around it.
No single substitution is the largest on all four, and the suite total names the
assembly while the dense total names the tree.

## Recommendation and predeclared target

Change the token assembly from `List.append` at every node to an accumulator
that emits each token once — a difference list applied at the entry, or an
equivalent accumulator — and stop constructing the `Value` tree that
`parseBytes` discards. Both changes preserve the returned `Tape` exactly: the
rewritten parsers emit the identical token stream on every corpus document
(`out_fnv` equal), and the `Value` tree is unreachable from the public result.
The proof obligation moves rather than disappears: the soundness and completeness
theorems relate the parsed tokens to the value through `decodeTape`, so the
value-free descent must re-discharge the token correspondence that the parser's
internal `value` used to carry.

**Primary target, for the assembly change alone:** on these corpora and the
release configuration, the four medians' sum must fall from 592.4 ms to **≤ 380 ms for the four 1 MiB
documents summed**, with **nested ≤ 165 ms** (from 371.8) and **dense ≤ 155 ms**
(from 160.8), at identical `doc_fnv` and `out_fnv`. The measured value-free
difference-list parser is 216.4 ms for the suite and 107.0 ms for nested, so the
assembly-only budget is the reference minus the copy column: 366.3 ms, 155.5 ms
and 149.5 ms. The target leaves 3–6% headroom on those figures.

**Combined target, assembly plus the discarded tree:** **≤ 230 ms for the four
medians' sum** (from 592.4, 2.6×), **nested ≤ 115 ms** (3.3×), **dense ≤ 58 ms** (2.8×),
escaped ≤ 22 ms, numeric ≤ 37 ms. The measured `tape-acc` rows are 216.4,
107.0, 53.5, 20.0 and 35.9 ms, so every bound is met by a parser that has already
been timed on these documents. If only one of the two changes is funded, the
assembly is the larger single cost on the suite and the tree is the larger one on
dense; the target table above keeps both.

**The number operation, measured.** `0310948` routes the number path through an
operation that walks the constituent run without materialising a lexeme. Paired on one
host, two revisions, arms alternating, three rounds of 21 repetitions:

| shape | before | after | ratio |
|---|---:|---:|---:|
| **numeric** | 48.12 ms | **20.46** | **2.35x** |
| dense | 71.40 | 65.53 | 1.09x |
| escaped | 26.45 | 26.57 | 1.00x |
| nested | 120.74 | 128.29 | 0.94x |
| sum | 266.71 | 240.86 | 1.11x |

The numeric gain is 27.66 ms against a cross-round spread of at most 2.04 ms, and the
corpus digests are unchanged. The predeclared budget required numeric ≥5% and no shape
more than 2% slower: the first is met by a factor of ten, **the second is not met as
measured** - nested reads 6.25% slower, but its per-round ratios are 0.994 / 0.933 /
0.993, the gap sits in one round, and each arm's cross-round spread (9-10 ms) exceeds
the 7.55 ms difference; paired per round nested is 0.7% slower. That is a budget missed
for want of resolving power, not a regression established, and it is recorded as the
former.

Carried to the recorded host, the 2.35x projects numeric 36.22 to about 15.4 ms and the
sum 238.87 to about 218 ms - below the 230 target, leaving nesting as the only bound the
entry still misses. It is a projection from a ratio, not a re-adjudication.

**The byte-level fixes, paired on the gate-class host.** `01153b9` against its parent
`3d76486`, one checkout, arms alternating, three rounds of 21 repetitions, digests equal:

| shape | before | after | ratio |
|---|---:|---:|---:|
| dense | 42.09 | **26.07** | 1.61 |
| escaped | 18.43 | **11.80** | 1.56 |
| numeric | 15.33 | **9.58** | 1.60 |
| nested | 91.23 | **40.94** | 2.23 |
| sum | 167.09 | **88.40** | **1.89** |

Every declared ceiling is met with margin on this instance: dense 26.07 <= 58, escaped 11.80
<= 22, numeric 9.58 <= 37, nested 40.94 <= 115, sum 88.40 <= 230. The cause is two source
defects removed, not a representation change: a BOM check that consed the whole input to
compare three bytes, and punctuation tests that allocated an `Option` per byte test. The
tape is unchanged by this commit, and the native tape pipeline (`3d76486`) measures 9.9x
against this fixed entry.

**The combined target, met and measured.** `9d976f8` was built and timed against
`7654ea1` in one checkout on an `n4d-highmem-8` (AMD EPYC 9B45) instance, arms
alternating, three rounds of 21 repetitions. It is faster on **every shape in every
round**, and it meets every declared bound on that instance:

| bound | shipped arm | `9d976f8` | limit | margin |
|---|---:|---:|---:|---:|
| dense | 47.11 | **41.23** | 58 | -16.8 |
| escaped | 20.15 | **19.73** | 22 | -2.3 |
| numeric | 38.94 | **16.78** | 37 | -20.2 |
| nested | 144.62 | **94.18** | 115 | -20.8 |
| sum | 250.82 | **171.93** | 230 | -58.1 |

Paired ratios: 1.14 / 1.02 / 2.32 / 1.54 / 1.46. Every margin is at least ten times
the tip's cross-round spread; escaped is the tightest at 10% headroom.

Two corrections belong beside it. First, the instance is not the recorded one and its
absolute rows are up to 8.6% slower than the recorded shipped rows - the *paired* ratio
is the like-for-like quantity, and the absolute pass is on an instance of the declared
shape. Second, `9d976f8`'s own message projected nested near 118 by carrying the
Xeon-measured 1.15 onto this class; on the gate shape the count's effect is 1.54, so
nested lands at 94.18. The band labelled a projection, and the measurement overrode it.

**Outcome against the combined target.** The shipped entry's rows on the host
class the target was declared on are unchanged in
`probes/bench/public-profile-shipped.txt` (artifact `a8159ce0…`, 21
repetitions): dense 48.05, escaped 18.56, numeric 36.22, nested 136.04 and
238.87 ms for the four medians' sum. Dense, escaped and numeric meet their
bounds; **nested misses 115 by 21.0 ms and the sum misses 230 by 8.9 ms**, so
the combined target is not met and the nesting-assembly ticket stays open. What the ticket measured is worth keeping beside that sentence: two attempts
replaced the reverse accumulator with a forward one carrying its count, and on one
host, interleaved against the shipped entry, that reaches nested **106.60 against
151.70 ms** and the suite sum 226.61 against 265.30, while paying escaped **22.93
against 20.98**, dense 55.05 against 51.77 and numeric 42.03 against 40.85. It meets
the two bounds the shipped entry misses and breaks the escaped bound it meets, which
a conjunctive gate refuses. Two facts for a later attempt: the cost is the forward
representation's boundary application rather than closure count (fusing the branches'
closures left every ratio unchanged), and the carried count is what wins nested (the
variant without it reaches 117.9, with it 104.6). Keeping both the nested win and the
flat-document rows would need a per-input accumulator, whose selection pre-scan is a
new cost to measure - a new ticket, not a variation. An
earlier record - the implementation commit's message - said all three targets
were met; that statement referred to the assembly-only target above, which is
indeed met, and not to this combined one. The 2.28× headline divided 544.0 ms
by the shipped 238.9 ms, a reference recorded in that message; the reference
has no transcript in the tree, and the reproduced pair
(`probes/bench/public-profile-revisions.sh`, `672728b` → `7654ea1`, archived in
`probes/bench/public-profile-revisions.txt`) measures **1.98× on its host**, so
the 2.28× is retired rather than carried.
**Nested input: the reverse accumulator with a carried count.** The
forward-plus-count trial above won nested and lost escaped because the forward
representation applies its count at every container boundary. The narrower
change the nesting ticket asks for keeps the shipped reverse accumulator and
adds the count to it: each cons increments a carried `Nat`, and `parseBytesRev`'s
tape boundary tests `p.count ≤ l.maxTokens` instead of walking the finished
token list. The three accumulator records carry the count; `Parsed.toRev_count`
is the proof view's side of the invariant, `parseValueRev_count` with the two
tail lemmas states it for every prefix of the descent, and `parseBytesRev_eq`
consumes the value lemma for the capacity branch. At this tree the number leaf is
the frozen `numScan` operation, which conses its one token the same way
(`count := accCount + 1`), and its parse-level theorem is re-lifted through
`numScan_some_parseNumber`/`numScan_none_parseNumber`. The outcome priority —
input length, byte-order mark, syntax, then capacity — is untouched, and
`tests/json-api.lean`'s bound-versus-syntax witnesses (`maxInput`, `maxDepth`
and `maxTokens` set against a malformed input) still pass.

Three executables were built from the same driver source and timed in one
interleaved pass on one host at the shipped entry's own scenarios (`ref` rows),
9 repetitions a round and 3 rounds, pinned to one CPU: the shipped tree at
`0310948`; a control that carries the count in the accumulator but still walks
the token list at the boundary, which separates carrying it from reading it; and
the change itself, with the boundary check on `p.count`. `out_fnv` agreed on
every scenario and every arm. The runner is
`probes/bench/public-profile-pair.sh`; its transcript and summary are
`probes/bench/public-profile-count-pair.txt` and `-summary.txt`.

| scenario | shipped | carried, walked | count read | carried/shipped | count/shipped |
| --- | --- | --- | --- | --- | --- |
| dense | 73.74 | 72.19 | 66.64 | 1.02 | 1.11 |
| escaped | 32.76 | 32.57 | 31.44 | 1.01 | 1.04 |
| numeric | 23.88 | 22.56 | 22.45 | 1.06 | 1.06 |
| nested | 159.34 | 153.10 | 138.94 | 1.04 | 1.15 |
| **sum** | **289.72** | **280.41** | **259.46** | **1.03** | **1.12** |

*Rows in ms; host Xeon Platinum 8581C at 2.10 GHz, 8 vCPU, 2026-11-29T10:55Z.
The recorded gate's absolute rows are from an EPYC 9B45 where the shipped nested
row is 136.04 ms; this host's shipped nested row is 159.34 ms, so the ratios,
not the absolutes, carry this comparison.*

**Per-shape verdict.** Dense: 1.11, of which the carried record is 1.02 and
reading it the rest — merge. Escaped: 1.04, carried 1.01, so the forward trial's
escaped regression does not appear under the reverse accumulator — merge.
Numeric: 1.06, carried 1.06 — the row still moves under the frozen `numScan`
leaf, and it moves because of the carried record rather than the removed lexeme
path (the base's scanner is what took this row from 66.04 ms to 23.88 ms; the
count then removes a further 1.4 ms) — merge. Nested: 1.15, carried 1.04 —
merge. The four-median sum moves 1.12. Every shape is faster and none regresses,
so the conjunctive gate has no shape to refuse.

The pre-scanner pair of this change, on the same host class, read nested 1.34 and
numeric 1.04 with a 1.18 sum. The base's number scanner is what moved those
shares: shipped numeric fell from 66.04 to 23.88 ms, the carried record's nested
share fell from 1.20 to 1.04, and the count's own boundary read now carries most
of the nested gain (1.04 → 1.15). The numeric row's improvement survives the
change of number path, so it was not an artefact of the old lexeme validation.

The representation trial below pairs two executables instead of two commits: the
shipped one built at this tree, the count-carrying one from the same driver
source, and `public-profile.sh` is invoked on them alternately — the shipped arm
first on odd rounds, the count arm first on even ones — pinned to one CPU. The
runner records both artifact digests, the host, the governor and the affinity,
derives each scenario's median of the rounds' medians, and exits non-zero if an
arm's `ref` row is missing or the two arms disagree on `out_fnv`. Both arms are
in the tree's own driver, so the token stream comparison is the usual one.

That pair is on a different host class (Xeon 8581C at 2.10 GHz) from the EPYC
9B45 whose absolute rows the gate uses; the performance record states both.

**If the numeric lane is funded separately:** the number lexeme path is 23.2 ms
of the numeric document's 35.9 ms. `parseNumber` builds a fresh `Bytes` with
`numRunFrom` and then validates it by converting it to a `List UInt8` in
`numLexB`; an in-place validator over the same index run has 23.2 ms of measured
headroom on that document, against 0.3 ms for its `Value` tree and 2.9 ms for its
token constructors.

## Reproduction

The build and the profile, in the dev shell at the repository root:

```
nix develop -c env CC=leanc lake build leanllvm-json-public-profile
# exit 0

nix develop -c bash probes/bench/public-profile.sh \
  .lake/build/bin/leanllvm-json-public-profile --reps 9
# exit 0, nine rows per scenario including ref-live
```

`CC=leanc` is required on the build image: its `CC=gcc` puts `-lLean` before
`-lLeanExport` and the link misses the Lean runtime. The driver computes the
artifact digest and byte size once and passes them to every row, so each row's
`artifact_sha256` names the exact linked binary that produced it.

Both revisions on one host, interleaved:

```bash
bash probes/bench/public-profile-revisions.sh --base 672728b --tip 7654ea1
# exit 0; writes probes/bench/public-profile-revisions.txt and -summary.txt
```

The base is the last commit whose `parseBytes` has no `implemented_by`, so its
`ref` row builds the `Value` tree and assembles tokens with `List.append`; the
tip is the shipped entry, value-free with the reverse accumulator. The script
builds each revision in one scratch checkout, switched between the two commits,
refuses a pair whose driver source differs, records the host, governor and
affinity, pins every invocation to one CPU, and alternates the arm order each
round. It needs `nix` and `taskset` on `PATH` and enters the dev shell per build
itself.

Repeat runs on the same worker show the machine's variance. The `ref` medians for
dense in three consecutive runs were 135.1, 125.4 and 160.8 ms; nested 379.3,
387.2 and 371.8 ms; escaped 21.5, 29.1 and 23.9 ms; numeric 34.8, 36.1 and
35.9 ms. The phase shares are stable across those runs. Nested, the heaviest, moves by 4%;
dense moves by 28% between its fastest and slowest run; escaped — the smallest
1 MiB row — is the noisiest. The recorded run is the one above, chosen for its
self-contained `doc_fnv` rows rather than for its values; the earlier runs print
the same `out_fnv` for every variant.

## Scope and standing order

Everything measured here is generic in the input: the three specializations
build for every byte string, and their token output agrees with `parseBytes` on
all nine corpus documents, not on a fixture the change was shaped around. No
obligation in this profile holds only after substituting a particular document.
The *shares* are document-dependent, which is why the target is stated per shape
and summed over the four 1 MiB documents; a claim that one substitution is the
largest on every shape would be false, and dense and nested are the
counterexamples.

The event route's phase measurements, including its value-construction share, are
not used as evidence anywhere above; the figures on this page were taken from a
binary that links only the public entry and its descent.

## The native entry, measured against the scalar one

The native substitution was measured on the paired instrument: each document is
timed in one round as scalar (`parseBytes`), op-scalar (`parseBytes_op
SkipOp.scalar`), and native (`parseBytesNative` = `parseBytes_op
maskSkipSelectedOp`), with the order rotated so no arm is always first or last.
Every row agrees on `out_fnv`, `doc_fnv` and the token count with the rows above.

**The three arms are not three implementations of one descent at this tree.**
`parseBytes` is compiled through `parseBytesRev`, the value-free reverse
accumulator that ships; the two `parseBytes_op` arms are the reference descent,
which still builds the `Value` tree it discards and assembles tokens with
`List.append`. So `scalar` is the released implementation, and `op-scalar` and
`native` differ from it by the descent as well as by the skip. The kernel's own
term is `native − op-scalar`, which differ only in the whitespace operation.

The measurement below is the re-run after the adapter's counters were compiled
out of the release object (change 2026-11-29, tree `7654ea1` plus that change).
It was taken on a worker whose CPU is an **Intel Xeon Platinum 8581C** (8 vCPUs,
62 GiB); the shipped rows above and the earlier paired transcript are from an
**AMD EPYC 9B45**. Absolute levels are not comparable across the two host
classes: the shipped entry's four medians here are 111.3 / 35.0 / 70.5 / 217.1
ms (sum 433.9) against 48.0 / 18.6 / 36.2 / 136.0 (sum 238.9) on the EPYC. The
profile binary's dense row reads 111.3 against the paired binary's 122.5 on this
worker — the run-to-run spread this page records for that row — while escaped,
numeric and nested agree within 3% across the two binaries. The ratios are what
this section re-measures, and the paired design makes them host-robust because
all three arms run in the same round.

Paired medians, 21 repetitions per arm, artifact
`8f91b810…` (3,608,256 bytes), `counters_compiled=0`:

| document | scalar (entry) | op-scalar | native | native − scalar | native − op-scalar | skip share |
|---|---:|---:|---:|---:|---:|---:|
| dense-1m | 122.49 | 207.23 | 204.75 | +67.15% | −1.20% | 5.38% |
| escaped-1m | 35.21 | 40.95 | 39.70 | +12.74% | −3.05% | 3.88% |
| numeric-1m | 72.47 | 74.64 | 73.60 | +1.56% | −1.38% | 1.31% |
| nested-1m | 214.67 | 563.11 | 563.68 | +162.58% | +0.10% | 8.28% |
| **sum** | **444.85** | **885.93** | **881.73** | **+65.82%** | **−0.47%** | **6.05%** |

The last column is the same worker's `public-profile` run: that document's
`replay-skip` row over its `ref` row, i.e. an upper bound on the whitespace
scan's share of the shipped entry: 5,983,891 / 111,258,985 ns on dense,
1,357,141 / 34,995,717 on escaped, 921,456 / 70,536,710 on numeric, 17,984,601 /
217,125,378 on nested, and 26,247,089 / 433,916,790 for the suite.

**The null result does not move; the comparison that states it does.** The
kernel's term is −1.20% dense, −3.05% escaped, −1.38% numeric and +0.10% nested,
−0.47% on the suite. Dense, escaped and nested lie inside their own skip shares;
numeric's −1.38% sits 0.07 points outside its 1.31% share, and the adapter is
entered about once per token there while classifying no block (all its entries are
scalar returns), so that row is alignment and median noise, not kernel work.
Where the scan is the document the kernel still earns its keep:
`spaces-4k` −61.9% and `spaces-1m` −68.4% against the op-scalar arm.

The `native − scalar` column is not a kernel effect and is not the older null
result: it is +162.6% on nested because the shipped entry became a different
descent after `cc60f01`. The recorded +0.32% was measured at `d1be70b`, when
`parseBytes` and `parseBytes_op` were the same descent; the instrument's scalar
arm moved under it without a re-measure. Stated at the tree, the null result is
the kernel term above, against the shares above — not the +0.32% against
2.1–2.4%.

**The bound for the shipped entry.** The shipped entry carries no native skip
and links no adapter, so this work does not change its time; the possible gain
from wiring the mask skip into that descent is bounded by its whitespace scan,
which is at most 8.3% of one document and 6.05% of the suite's median sum on
this host (5.5% of the suite on the EPYC shipped rows). A like-for-like test of
the native skip on the released descent needs that descent at the `SkipOp`
interface, which this tree does not have; the selection is proved at the
reference descent (`SkipOp.lean`).

**The counters.** The adapter's three counters were process-global words
incremented on every skip entry and every classified block, so two Lean tasks
calling the parser concurrently raced them. They are now compiled out of the
release adapter (`mask_skip.o`, linked by the timing executable): the skip is a
pure scan and the linked unit holds no mutable C state. A second object from the
same source (`mask_skip_counted.o`, `-DLEANLLVM_MASK_SKIP_COUNTERS`, counters
`_Thread_local`) is linked by the certification executable only, and
`public-native-check.sh` asserts both configurations by the adapter's presence
word, so the certification still counts blocks while the timed build carries
none. The rows above are from the release link, which is why
`counters_compiled=0`; the block counts that certify the skip path are the
bench's, under the same gate.

One instrument defect is recorded here because it changed a conclusion: the first
native bench binds its parse before the timed loop and consumes the result after
it, so its medians are not entry times. It is used for the `out_match` and counter
certification only; every timing row in this section comes from the paired
instrument.
