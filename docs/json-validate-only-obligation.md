# What the validate-only producer owes, and what is already proved

**1 December 2026 · base `970acb9` · module `LeanLLVM/JSON/Refinement/JsonTapeValidate.lean`
(2,089 lines).**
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
them, and refused by the pipeline, which applies the policy to the body it delivers - the source
span at the sink, and the decoded bytes in the walk. Separating the two is what lets each be
stated in the vocabulary that already exists: `policyPositions` is the policy at the escape
positions, and the source scan's noncharacter verdict is the gate `hnonchar` below.

Both sides of the equation are Lean specifications. What it proves is that the validator's rule
and the expander/policy rules agree; it does not say the compiled body check implements
`validatePositions`, nor that the compiled scan implements the policy. `flatValidateBody_refines`
and the compiled `tw_body_scan`'s equality to `twBodyScan` are the two owed links, named below
and at `JsonTapeWalkRefine.lean:277-294`.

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

## What the gates can and cannot deliver (bytes `3ea13710…`, 2,089 lines)

The premise the body sentence rests on is `RawSegmentsClean`. Two things are now proved about what
the pipeline's gates deliver, and two counterexamples show which gates are load-bearing. The gates
are Lean predicates: the noncharacter input to `RawSegmentsClean` is the hypothesis `hnonchar`
below — a proposition about `escapeCodePoints` — not the C scan's return value. `twBodyScan_nonchar_iff`
and `twBodyScan_surrogate_iff` (`JsonTapeBodyScan.lean:984,993`) connect the transcription to that
proposition; the compiled scan's equality to the transcription is still owed.

| fact | status |
|---|---|
| `Utf8Chars -> escapeCodePoints = some cps`, every code point a scalar | **proved** (`escapeCodePoints_of_utf8Chars`) |
| body-level UTF-8 validity **+** the source scan's refusal as the `hnonchar` hypothesis **=> `RawSegmentsClean bs 0 []`** | **proved** (`rawSegmentsClean_nil_of_gates`) |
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
| `tw_body_scan` (compiled) | the transcription is proved against the reading (`twBodyScan_nonchar_iff`, `twBodyScan_surrogate_iff`, `JsonTapeBodyScan.lean:984,993`); what remains is the kernel loop's equality to the transcription - the 32-byte candidate finder and the `TW_BODY_VECTOR_TAIL` block are the mechanical remainder (`JsonTapeWalkRefine.lean:286-294`). `hnonchar` is still a hypothesis of `bodySentence_of_gates`, now reached from the model |
| document -> body transfer | a statement carrying `ValidDocument`'s per-character facts into the body slice |
| `flatValidateBody_refines` | the pinned IR fixture and steps theorem, under the kernel pattern |

The equation at the top of this page is `validateBody_ok_iff`, proved without a gate; the
`bodyPositions` sentence is the gate-derived form (`bodySentence_of_gates`), which takes
`hnonchar` as a hypothesis. What is not claimed is execution by the compiled body check or the
compiled scan - those are the two owed links above.

## Observability, which is what bounds the exposure

The tape carries source spans, so the decoded bytes the expander would have written are never
read. For the native entry, `decodeNativeOut` replays the reference on any refusal, and
returns the reference's error where the replay also refuses; where the replay accepts, the
producer's own constructor stands (`producerRefusal`; the replay-accepts branch, `Hpart`
unproved — `docs/json-proof-obligations.md` §1). The flat producer has no
Lean binding and is not replayed. The differential the tree records
(`probes/bench/flat/run-20261130/accept.txt:104`) compares the flat C entry with the committed
native C entry directly, with no replay (`flat-accept.c:80-86`): 103 documents,
`accept_diff = 0`, `status_diff = 0`, `limit_diff = 0`, and 17 refusal words differing only in
reason or offset. `status_diff = 0` is the counter that would catch a limit outcome reported as
`invalid`; `limit_diff` compares only the depth-exceeded bit inside a status-equal branch and
cannot separate the constructors. The contract sentence and its evidence are
`docs/json-proof-obligations.md` §1.

## Adoptability

**Escape unit: equivalent, proved. Whole body: proved from the two gates. Body at `bodyPositions`:
proved from the two gates at the specification level; the boundary lemma `segmentPremise` is
proved.** Certified adoption as the default producer still waits on the two C refinements -
`flatValidateBody_refines` and the compiled scan's equality to `twBodyScan` - and the
document-to-body transfer. Until then the fast endpoint is a measured variant, and the
materialising build is the one whose certificate the tree holds.
