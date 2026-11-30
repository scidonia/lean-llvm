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

## Still owed

| item | state |
|---|---|
| **R1** `escapeDecodeGo_output_decompose` | named, not proved |
| **R2** `escapeCodePoints_append_raw_encode` | named, not proved |
| `BodyObligation` (`RawBodyClean` -> `DecodedBodyClean`) | stated as a `Prop`, not claimed |
| C refinement `flatValidateBody_refines` over a pinned fixture | owed under the kernel pattern |
| the dead `p[b] != '\\'` arm, `flat_hex4`/`hex4`, `IsNoncharacter`, the `*xj` cursor | named in the module's own docstrings |

## Observability, which is what bounds the exposure

The tape carries source spans, so the decoded bytes the expander would have written are never
read; the producer's refusal reason and offset are replayed by `decodeNativeOut` against the
reference on any refusal. The differential that stands in today's build: 103 documents,
`accept_diff = 0`, `status_diff = 0`, `limit_diff = 0`, with 17 refusal words differing only in
reason/offset - precisely the class the replay hides.

## Adoptability

**Escape-unit level: equivalent, proved.** Certified adoption as the default producer waits on
R1, R2 and the C refinement. Until then the 1.105 endpoint is a measured variant, and the
materialising build (1.88) is the one whose certificate the tree holds.

**Correction (30 November, later).** The 1.88 quoted here compares *our materialising path* with
simdjson's **parse+walk arm**, which materialises no Lean value. It is therefore not a
delivery comparison: the like-for-like measurement - the same Lean structure built on both
sides, conversion counted on both - is `LeanDelivery`, and its result supersedes this row for
any claim of the form "delivery is slower".

