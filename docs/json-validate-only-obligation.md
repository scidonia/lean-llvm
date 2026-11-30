# What the validate-only producer owes, and what is already proved

**30 November 2026 · base `e07e985` · module `LeanLLVM/JSON/Refinement/JsonTapeValidate.lean`.**
The fastest producer in the tree (held-out endpoint 1.105) validates a string's escape
positions instead of materialising its decoded body. That is a change to what the producer must
know: the tape record carries the source span, so only the verdict is observed - but the verdict
must be the certified expander's. This page states the obligation and records what is proved.

## The obligation, in two halves

For a body's escape positions `ps`, at the expander's entry:

    validatePositions bs ps = .ok  ↔  (∃ out k, escapeDecode bs ps = .decoded out k)
                                       ∧ policyPositions bs ps = true

The left half is the *decoder equivalence* - the validator refuses exactly what the certified
expander refuses (a control byte, a malformed escape, a truncated body). The right half is the
*pipeline policy*: a lone surrogate and a noncharacter are accepted by the decoder, which encodes
them, and refused by the pipeline, which scans the decoded body. Separating the two is what lets
each be stated in the vocabulary that already exists.

## Proved

`validatePositions_ok_iff` (strong induction over the position list, for every list and cursor) and
`validateBody_ok_iff` (the same at the body's own positions and the expander's entry). Supporting:
`escapeAtCp_spec` (the code point an escape stands for is `escapeAt` without `utf8Encode`) and
`escapeDecodeGo_step_some` (the expander's general escape arm at arbitrary cursors, including the
surrogate pair's dropped list entry). Footprints `[propext, Quot.sound]` and `[propext]`; no
`sorry`, no `admit`, no `native_decide`.

Nothing in the statement requires `ps` to be sorted or to *be* the body's positions: both sides
walk the list they are given. That the list is the body's escape positions is a caller's premiss,
and it is where the rule excludes a position that is not a backslash.

## What the gates can and cannot deliver (verified bytes `e3532cd…`, 2,088 lines)

The premise the body sentence rests on is `RawSegmentsClean`. Two things are now proved about what
the pipeline's gates deliver, and two counterexamples show which gates are load-bearing:

| fact | status |
|---|---|
| `Utf8Chars -> escapeCodePoints = some cps`, every code point a scalar | **proved** (`escapeCodePoints_of_utf8Chars`) |
| body-level UTF-8 validity **+** the source scan's noncharacter refusal **=> `RawSegmentsClean bs 0 []`** | **proved** (`rawSegmentsClean_nil_of_gates`) |
| `EF B7 90` (U+FDD0) is valid UTF-8, has no raw quote/backslash/control, and is **not** `BodyRawClean` | **counterexample** (`utf8Chars_not_rawBodyClean`) - the source scan is load-bearing |
| `é\n` reads cleanly, but at the non-lane list `[1]` the raw copy `[C3]` does not read | **counterexample** (`segmentsNeedPositions`) - the position list carries the segment step |

**And the segment half is proved too** (`JsonTapeSegment`, `85f8d812…`, 597 lines): a successful
`decodeHead` read of 2+ bytes consumes only continuation bytes (`0x80..0xBF`), so an ASCII lane byte
cannot lie inside a character; with the escape's source bytes shown ASCII and the raw copies of the
walk reading in order, `segmentPremise` follows, and `bodySentence_of_gates` is the assembled form —
the two stage hypotheses and nothing else.

So what is left is named:

| gap | what it needs |
|---|---|
| `SegmentPremise` | **proved** (`segmentPremise`, `JsonTapeSegment`) |
| `tw_body_scan` | a Lean statement relating its verdict to `IsNoncharacter` on the body's raw code points; `hnonchar` stands in as a hypothesis today |
| document -> body transfer | a statement carrying `ValidDocument`'s per-character facts into the body slice |
| `flatValidateBody_refines` | the pinned IR fixture and steps theorem, under the kernel pattern |

The full sentence at `bodyPositions` is **not** claimed: the whole-body half is proved and the
segment half is the named missing premise.

## Observability, which is what bounds the exposure

The tape carries source spans, so the decoded bytes the expander would have written are never
read; the producer's refusal reason and offset are replayed by `decodeNativeOut` against the
reference on any refusal. The differential that stands in today's build: 103 documents,
`accept_diff = 0`, `status_diff = 0`, `limit_diff = 0`, with 17 refusal words differing only in
reason/offset - precisely the class the replay hides.

## Adoptability

**Escape unit: equivalent, proved. Whole body: proved from the two gates. Body at `bodyPositions`:
one boundary lemma away, with the kernel spec and the transfer named.** Certified adoption as the
default producer still waits on those, plus the C refinement. Until then the fast endpoint is a
measured variant, and the materialising build is the one whose certificate the tree holds.
