# The native tape pipeline behind a Lean entry: measured, and bounded

**29 November 2026 · `LeanLLVM/JSON/ParseNative.lean`, `kernel/json/tape_*.c`,
`probes/bench/NativeTapeCheck.lean`, `probes/bench/native-tape.sh`.**
Entry renamed `parseBytesNativeTape` to avoid the mask-skip entry's `parseBytesNative`.

## What it is

The proved stage-1 units (`s1_block`, `entry`, `utf8`, with the escape expander), the
no-event walk driving a sink, a packed record writer, and an `@[extern]` adapter — behind
`parseBytesNativeTape`, returning a status and a packed buffer of 64-bit records
(`kind | start<<4 | stop<<34`), with no copy: the records are the byte array's tail.

ABI: `leanllvm_json_tape_native(ByteArray, maxInput, maxDepth, maxTokens) -> ByteArray`.
Output `[0..8)` status/reason/found/literal, `[8..16)` offset, then records. Status is
`ParseError`'s four outcomes in its order; a staging allocation failure panics the runtime
rather than inventing a fifth outcome. Input is runtime-owned for the call and released by
the adapter; output is caller-owned. Pure C: no runtime entered, no lock, no state.

The entry returns the packed result on success. On a refusal it returns the reference
parser's `ParseError` for the same bytes: the producer's status decides *whether* to
refuse, and the scalar entry names *which* refusal and where (below). A success never
calls the scalar entry, so the replay is not on the timed path.

## The measurement

Paired against the shipped entry on one host, one process per trial, arms alternating,
`taskset -c 0`, five trials of 21 repetitions, digests checked after the timed region,
`steal = 0` on every round:

| shape | bytes | tokens | shipped ms | native ms | ratio |
|---|---:|---:|---:|---:|---:|
| dense | 1,048,576 | 489,329 | 65.869 | **3.595** | 0.055 |
| escaped | 1,048,576 | 110,377 | 31.527 | **3.941** | 0.125 |
| numeric | 1,048,576 | 74,899 | 22.483 | **1.181** | 0.052 |
| nested | 1,048,576 | 1,048,451 | 146.094 | **8.001** | 0.055 |
| **suite** | 4,194,304 | — | 267.526 | **16.799** | **0.063** |

**15.9× on the suite, 4.20 ms/MiB** against the *unfixed* entry (267.53 ms), two runs
agreeing at 16.05–16.80 ms.

Re-measured on a tree that also carries the byte-level fixes, the shipped arm falls to
167.13 ms and the ratio becomes **9.9×**, with the native absolute unchanged:

| shape | shipped, fixed | native | ratio |
|---|---:|---:|---:|
| dense | 48.84 | 3.71 | 13.2x |
| escaped | 21.61 | 4.05 | 5.4x |
| numeric | 12.40 | 1.16 | 10.5x |
| nested | 84.77 | 8.01 | 10.5x |
| suite | 167.13 | 16.92 | 9.9x |

The two levers are partly additive: the fixes halve the shipped arm on that host and the
native path's cost does not move. Projected onto the gate host's speed ratio (171.93 ms
shipped, ~1.55x faster than this Xeon), the native entry lands at **≈10.9 ms** — the first
measurement inside the 9-11 ms range that closing the competitive gap requires, and a
projection, labelled as one, until a gate-host pair exists.

It did **not** reach the ≈3 ms that the tape producer's 1.4 ns/token implies
(3.60 / 3.94 / 1.18 / 8.00 against 0.72 / 0.39 / 0.46 / 1.43): the sink-driven validating
walk costs ~5–6 ns/token in callback dispatch plus an 8 MiB buffer per call, and the
split between those two terms is **inference, not measurement** — no counter isolated
them.

## The differential

372 documents: identical decision, token count, every kind and every span on all 372.
Before the replay below, 317 agreed exactly and 55 differed in the `Reject` constructor
or offset; after it, all 372 return the reference's refusal verbatim. The one
accept/refuse divergence the first run exposed — the reference's noncharacter policy,
absent from that build's walk (13 documents accepted natively) — is closed by the scan
the entry now runs: the sink checks a source body behind the `any_hi` prefilter, and the
walk checks every body the expander decodes. **What is proved about that scan is its Lean
transcription**, `twBodyScan_nonchar_iff` and `twBodyScan_surrogate_iff`
(`JsonTapeBodyScan.lean:984,993`), which state the policy reading. The compiled
`tw_body_scan` is not proved equal to the transcription: the 32-byte candidate finder and
the `TW_BODY_VECTOR_TAIL` block are the mechanical remainder
(`JsonTapeWalkRefine.lean:286-294`). So on the policy's decisions the evidence here is
the model plus this differential, and the C-to-model equality is the owed link.

## The 55 refusals, by first semantic cause

Every one is a refusal: no decision, token count or span differed. Counts are documents.

| cause | n | reference | producer |
|---|---:|---|---|
| invalid UTF-8 in a string | 18 | `badUTF8` at the first bad byte | `badUTF8` at the document length |
| invalid UTF-8 that ends the document | 2 | `unterminatedString` at the opening quote | `badUTF8` at the length |
| invalid UTF-8 outside a string | 1 | `unexpectedByte` at that byte | `badUTF8` at the length, before the walk |
| malformed number | 16 | `badNumber` at the lexeme's first byte | `badNumber` at the first offending index |
| malformed literal | 4 | `badLiteral` at the lexeme's first byte | `badLiteral` at the first differing byte, or the keyword's length |
| scalar followed by a non-whitespace byte | 3 | the valid prefix parses, then `trailingData` at the next byte | the run includes it: `badNumber` or `badLiteral` at that byte |
| `\u` escape truncated by the document | 3 | `unterminatedString` at the opening quote | `badEscape` at the backslash |
| `\u` escape with non-hex digits | 2 | `badEscape` at the first hex digit | `badEscape` at the backslash |
| high surrogate in a body with no closing quote | 2 | `unpairedSurrogate` at the escape | `unterminatedString` at the opening quote |
| missing comma between members or elements | 4 | `expectedCloseBracket`/`expectedCloseBrace` at that byte | `expectedComma` at the same byte |

The UTF-8 rows are the whole-document stage: it answers one error bit and no position,
and it runs before the walk, so it names the length rather than the first bad byte and
can lift a later byte over an earlier syntax refusal. The number, literal and
scalar-trailing rows are the walk's scalar gap: it is delimited by the next entry
position, and its checks report the byte that failed rather than the construct's start.
The escape rows are the expander naming the escape it decoded where the reference's
scanner names the construct, and letting truncation win only when the whole document
ends. The separator rows have the same offset under a different constructor: the
reference's element and member tails stop at a non-comma, and their caller expects the
closer.

## The repair: reference replay on the refusal path

`parseBytesNativeTape` keeps the producer's success and, on any non-zero status, calls
`parseBytes l input` once and returns its `ParseError`. Reason, payload, offset and the
precedence between syntax and the limits are then the reference's by construction. The
producer's own word survives only as the fallback for a refusal the reference does not
share; its noncharacter policy stays, because it is part of what keeps the decisions
equal. A writer patch per row was rejected: the UTF-8 rows need the first bad byte *and*
parse order, the scalar rows need the reference's lexeme boundary and trailing-data rule,
and the escape rows need the scanner's construct position and its truncation precedence.
The one cheap writer change — naming the expected closer instead of `expectedComma` —
would still have left 51 rows and the same replay.

Soundness rests on one hypothesis: the producer accepts exactly the documents the
reference accepts. The entry reaches the replay only on a producer refusal, so that
hypothesis is what makes a reference error exist to return. On the 372-document corpus,
and on 136 refused documents in the row measurement below, the decisions agree. The
lemma shape is

    Hpart : ∀ l bs, producerStatus l bs = 0 ↔ ∃ t, parseBytes l bs = .ok t

from which the entry's refusal observation follows:
`parseBytesNativeTape l bs = .error e ↔ parseBytes l bs = .error e`. `Hpart` is not
proved; it is the walk's acceptance, the writer's policy and the stage-1 units observed
on the corpus. Two release-scope conditions bound it: the producer refuses a container
beyond `min(maxDepth, 520)` nesting and an input of `2^30` bytes or more, so a
configuration above either is outside the claim; `Limits.default` is inside both.

The replay costs a reference parse on rejected inputs only. `NativeTapeCheck.lean`'s
`--reject-cost` measures it: on the 372-document corpus plus one appended 1 MiB refused
document, 136 refusals totalling 1,049,629 bytes cost 20.40 ms of replay in 23.30 ms of
refusal. The 135 corpus refusals are tiny and together cost 0.02 ms; the single 1 MiB
document costs 20.38 ms of replay in 23.26 ms of refusal. The same-host paired success
rows are unchanged: the native suite median was 14.90/14.78/14.95 ms before and
14.60/14.90/14.78 ms after, three trials each, `steal = 0` on every round.
`probes/bench/native-tape-errors/` keeps the minimized documents: one for every row
above, plus two the corpus does not contain and the replay also canonicalises (an
escaped noncharacter after a body byte, and a lone surrogate after a length-changing
escape). All 16 were `diagnostic` before the replay and agree after it;
`native-tape.sh --check-only` gates them as a separate manifest, so the 372-document
series stays comparable.

## The trust boundary, which is the whole evidence

- **proved units**: `s1_block`, `entry`, `utf8`, the escape arithmetic, and the
  source-body scan's transcription against the policy reading (`twBodyScan_nonchar_iff`,
  `twBodyScan_surrogate_iff`, `JsonTapeBodyScan.lean:984,993`);
- **not proved**: the walk (its `Rows` is a hypothesis; the refinement obligation is
  stated over a *pinned body*, not this object), the packed writer, separator recovery,
  the closing-quote scan, the compiled `tw_body_scan`'s equality to its transcription
  (`JsonTapeWalkRefine.lean:286-294`), the staging arithmetic, the `@[extern]` ABI
  (observed at build and run), and `Hpart`, which the replay needs and only the corpus
  observes;
- **no artifact pin**: the archive and exe are reproducible by the script but no
  certificate binds either.

So the accept/token claim is a **differential over 372 documents**, and on no other
input; the refusal claim is the reference's own error by construction once `Hpart`
holds. "The walk is proved" is not a claim of this work; the tape's accepts and tokens
are the walk's behaviour as observed.

The three deliberate differences from a strict reference read — a limit outcome carries
no validity claim, the Python delivery yields values rather than lexemes, and a memoised
key is a shared object — are stated with their evidence in
`docs/json-proof-obligations.md`. The first is visible here: a producer limit outcome is
replayed through the reference; where the replay also refuses, its constructor is
returned, and where it accepts, the producer's
`inputTooLong`/`depthExceeded`/`outOfCapacity` stands as itself, never wrapped in
`invalid` (`ParseNative.lean:155-186`).

## Integration notes

- The name collision is resolved: the new entry is `parseBytesNativeTape`; the mask-skip
  entry keeps `parseBytesNative` in `PublicNative.lean`.
- The walk is the Python experiment's sink derivative (`0f34d61`), because the fold
  version at `kernel/json/stage2_noevent.c` drives no sink.
- `lake` does not treat `moreLinkArgs` as an input, so `native-tape.sh` removes the exe
  before rebuilding; otherwise a rebuilt archive leaves a stale binary and misreports.
- The measured shipped arm **was** `parseBytesRev` (65.87 ms dense matches the 65.53
  measured for that entry elsewhere); a note claimed
  `51be2fd` had no `parseBytesRev`, which is false (`Parse.lean:760`).
