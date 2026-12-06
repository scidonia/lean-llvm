# The validate-only producer: the gate endpoint's default lane, and the release decision

**3 December 2026 · base `e96e8d7` · module `LeanLLVM/JSON/Refinement/JsonTapeValidate.lean`
(2,091 lines, `cbf73e3e…`).**
The validate-only producer is the gate endpoint's default lane: `FLAT_VALIDATE=1` selects the
lane `probes/bench/flat/endpoint-build.sh` builds, and the script refuses to leave that lane
unless the caller declares the build a deviation.  That lane validates a
string's escape positions instead of materialising its decoded body. That is a change to what the
producer must know: the tape record carries the source span, so only the verdict is observed - but
the verdict must be the certified expander's. This page states the obligation, records what is
proved, and ends with the release decision (§9).

The model proof is the IR route: `nativeParserCorrect_IR` gives the public entry's
contract at `Limits.default` from `nativeRunObservableIR` under the single premise
`nativeTapeRunBridge`, with the producer's agreement supplied by the proved
`producerSound`.  The bridge is a `Prop` definition with no inhabitant, and
`NativeRunObservable Limits.default` is itself uninhabited in the tree.  The body check
is proved at the pinned body; its emitted form is stated separately as a conditional
result, not as the release's premise.  The release artifact and its gate rows are
recorded in `docs/json-competitor-remeasure.md`'s top section; §9 is the release
decision and names the theorem, the bridge and the remaining assumptions, with
installation and route remaining `leanllvm_json_pipeline` until the lane is installed.

The old bundle is retired from the certified path: `NativeRunTrust` and its fields
`NativeABI`, `CompiledWalkImplementsModel` and `FlatValidateBodyArtifact`, with the
residual C equalities `flatStageC_eq_kStage`, `flatWalkC_eq_walkRun` and
`nativeTapeRun_packs_producer`, are the superseded C-built route at `649ec5b`.  A page
that still presents them as the certified path's premises is stale until restated for
the IR route.

Nothing here changes the producer.

## 1. The two verdicts

**The validator.**  `flat_validate_body` (`kernel/json/tape_flat_walk.c`, inside
`#if FLAT_VALIDATE_ONLY`) walks the stage-1 escape-position list inside a string
body.  For each listed position it checks, in this order:

| arm | test | refusal |
| --- | --- | --- |
| control byte | `p[b] < 0x20` | `controlCharacter`, at the position |
| not an escape | `p[b] != '\\' \|\| b + 1 >= len` | `badEscape`, at the position |
| simple escape | one of `" \ / b f n r t` | accepted |
| `\u` extent | `c1 == 'u'` and `b + 6 <= len` | `badEscape`, at the position |
| four hex digits | `flat_hex4(p + b + 2)` | `badEscape`, at the position |
| high surrogate | `D800..DBFF` joined with a following low `\u` escape | `unpairedSurrogate`, at the position, when not joined |
| low surrogate | `DC00..DFFF` | `unpairedSurrogate`, at the position |
| noncharacter | `FDD0..FDEF` or `(cp & 0xFFFF) == FFFE/FFFF` | `noncharacter`, at the position |
| surrogate pair | joined at `b + 6`, `k += 1` (the second entry is consumed) | — |

A body whose list has no entry inside it is accepted without visiting any byte:
the tape carries the source span, so no decoded form is produced.

**The certified expander and the policy.**  The committed producer decodes the body
through `leanllvm_json_escape_expand` (`us_dec_x`, `kernel/json/escape.c`), then
scans the decoded bytes (`tw_body_scan`, `kernel/json/tape_bodyscan.h`) for a
surrogate encoding (`ED A0..BF`) and a noncharacter.  At the specification level
that is `escapeDecode` (`JsonEscapeSpec.lean`) plus the policy the reference string
scan applies (`Scan.lean`, `okCons`: `IsNoncharacter`; lone surrogates are refused
by name).  The committed C body is tied to `escapeDecodeGo` by
`JsonStage2StringBodyDecoded.s2StringBodyExpand_decoded_named` and the body contract
`s2StringBodyBody_contract`; the reading of decoded bytes as code points is
`escapeCodePoints`, with `escapeCodePoints_encode` its round trip.

`us_dec_x` itself **accepts** a lone surrogate and a noncharacter: it encodes them
like any other code point.  The validator therefore cannot be equal to the
expander's return value alone; it is equal to the expander *followed by the policy
scan*, which is the verdict the pipeline actually takes.

**What is observable.**  The tape carries spans into the source, never decoded
bytes.  On a refusal, `ParseNative.decodeNativeOut` replays `parseBytes` and returns
the reference's `ParseError` verbatim; the producer's own reason word is only a
fallback for a refusal the reference does not share.  So the obligation is the
accept/refuse *verdict*, not the producer's reason or its offset.  This is what
makes the one reason divergence (§3) harmless.

## 2. The obligation

Let `bs` be a string body's bytes and `ps = bodyPositions bs` — the certified
position rule (`JsonEscapeSpec.lean`: a byte inside a string that is a control byte
or the first backslash of a run) entered in the state a body starts in, inside a
string with an even backslash run.  `bodyPositions` is defined as
`escapePositionsFrom bs ⟨true, false⟩`; the document-level `escapePositions` is the
same rule entered outside a string.  The stage-1 list is exactly
this rule for the committed producer — `escapePositionsFrom_mem`,
`isEscapeLane_eq_escapeWord`, and the sortedness `escapePositionsFrom_pairwise` —
and the escape unit's boundary record `Γ_escape_positions` states that its entry
point writes it.

**Escape-unit obligation (proved).**

```
validatePositions bs ps = .ok
  ↔ (∃ out k, escapeDecode bs ps = .decoded out k) ∧ policyPositions bs ps = true
```

`validatePositions` and `policyPositions` are in
`LeanLLVM/JSON/Refinement/JsonTapeValidate.lean`; `escapeDecode` is the certified
expander's specification.  The statement quantifies over *every* position list and
every cursor, not only sorted in-body lists: both sides are walks over the list
they are given, so the equivalence is their control flow's, and the list contract
(which excludes a position that is not a backslash) is a caller's premiss rather
than a clause of the rule.

**Body obligation (stated in the masked-scan form; proved at the segments'
premise).**

```
RawBodyClean bs →
  (validatePositions bs ps = .ok
     ↔ ∃ out k, escapeDecode bs ps = .decoded out k ∧ DecodedBodyClean out)
```

`RawBodyClean` is the masked-scan form: in `JsonTapeValidate.lean` it is stated as
"the reference scan accepts the body with every backslash masked to `A`", which is
exactly the raw bytes read as characters.  It is **not** the premise the stages can
supply, and §3 records why: the scan stops at a raw quote and the masked text keeps
an escape's payload as ordinary characters, so `rawBodyClean_not_sufficient`
exhibits a body whose masked form scans successfully while its decoded bytes do not
read as code points.  The premise that holds is `RawSegmentsClean` — the raw bytes'
guarantees at the segments the decode actually copies — which the document's UTF-8
gate and the sink's source scan do supply (`rawSegmentsClean_nil_of_gates`).
`DecodedBodyClean` is the pipeline's policy verdict at the decoded bytes, stated
through `escapeCodePoints`:

```
DecodedBodyClean out := ∃ cps, escapeCodePoints out = some cps ∧
  ∀ c ∈ cps, IsSurrogateCp c = false ∧ IsNoncharacter c = false
```

`BodyObligation` is a `Prop` in the module.  The sentence is proved at
`RawSegmentsClean`, the premise that states the raw bytes' guarantees at the
segments the decode actually copies (`bodyObligation_of_rawSegments`), and the step
from the whole body's reading to those segments is `SegmentPremise`, proved for
every byte list in `LeanLLVM/JSON/Refinement/JsonTapeSegment.lean`
(`segmentPremise:506`).  The `RawBodyClean` form is kept as `BodyObligation` but is
**not** a sufficient hypothesis: the reference scan stops at a raw quote and never
reads an escape's payload, so `rawBodyClean_not_sufficient` exhibits a body whose
masked form scans successfully while its decoded bytes do not read as code points.
The counterexample and the replacement are recorded below.

## 3. What is proved

In `LeanLLVM/JSON/Refinement/JsonTapeValidate.lean`, and in
`LeanLLVM/JSON/Refinement/JsonTapeSegment.lean` for the segment step, with no
`sorry`:

* `escapeAtCp_spec` — `escapeAt` is `escapeAtCp` with `utf8Encode` applied; the
  validator and the expander cannot disagree about an escape's advance.  Uses
  `utf8Encode_simpleEscape` (a two-character escape is ASCII).
* `escapeDecodeGo_step_some` — the expander's general escape arm: the advanced byte
  cursor, the `+1`/`+2` position index and the pair's dropped entry, at any
  `(i, k, out)`.  This is the form the validator's recursion matches; the special
  arms are the existing `escapeDecodeGo_step_control`/`_step_refuse` shapes.
* `validatePositions_ok_iff` (`:451`) — the equivalence above, by strong induction
  on the position list's length.  Strong induction, not list induction, because the
  pair arm's continuation is `qs.drop 1`, which is shorter but not a structural
  subterm.
* `validateBody_ok_iff` (`:466`) — the same at `escapeDecode`'s entry and the body's
  own positions.
* `escapeCodePoints_append` — two successful readings compose; the fuel-carrying
  form is `escapeCodePointsGo_append_aux`, with `decodeHead_append_some` the head
  step and `escapeCodePointsGo_seed` the accumulator law.
* `escapeCodePoints_append_raw_encode` — R2, the raw-plus-encodings form.
* `escapePieces`/`rawSegments`/`visitedCps` and `escapeDecodeGo_output_decompose`
  — R1: the walk's output as the list of raw copies and escape encodings, with
  `policyPositions_iff_visited` identifying the policy with the visited code
  points' cleanliness.
* `escapePieces_reading` and `decodedBodyClean_iff_policy` — the decoded body is
  clean exactly when the policy accepts, under `RawSegmentsClean`.
* `bodyObligation_of_rawSegments` (`:1356`) — the body sentence at `RawSegmentsClean`.
* `segmentPremise` (`JsonTapeSegment.lean:506`) — the step from the whole body's
  reading to the raw segments the decode copies.  The boundary lemma it rests on is
  `decodeHead_decompose` (a head step is its lead plus at most three continuation
  bytes, and that prefix reads back as the one code point),
  `escapeCodePoints_split_ascii` (an ASCII byte is a character boundary, so the
  reading splits there), `escapeAt_source_ascii` (an escape's source bytes are
  ASCII) and `escapeCodePoints_drop_ascii_run`; `rawSegments_clean` carries them
  through the walk's recursion, and the position list's spacing is
  `escapePositionsFrom_spaced` (`JsonEscapeSteps`).
* `decodeHead_of_utf8Char` — an RFC 3629 `Utf8Char` reads back through the body
  decoder as the same code point.
* `rawSegmentsClean_nil_of_gates` (`:1974`) — the whole body's premise from the
  UTF-8 gate and the source scan's noncharacter refusal.
* `bodySentence_of_gates` (`JsonTapeSegment.lean:541`) and `bodySentence_at_span`
  (`:816`) — the assembled form with exactly two stage hypotheses, the body's
  `Utf8Chars` and the source scan's noncharacter refusal, and the second derived at
  a string token's span from the document's own gate through
  `utf8Chars_of_stringAt_span` (`:767`).
* `rawBodyClean_not_sufficient` — the counterexample showing that the
  `RawBodyClean` form cannot be the premise.
* `hex4_le`, `surrogateTail_le`, `escapeAtCp_le` — every escape's code point is
  within the Unicode range, so `escapeCodePoints_encode` applies to it.
* Fixtures (`#guard`) pin both walks on the bodies that separate the arms: simple
  escape, `\\`, an unknown escape, a bad fourth hex digit, a lone high and a lone
  low surrogate, a valid pair, `U+FDD0`, a pair to `U+1FFFE`, `\u0000` (an escaped
  control is legal), a backslash before a control byte, and a high surrogate
  followed by a malformed second escape.  The body carry is pinned too
  (`bodyPositions [0x5C, 0x6E] = [0]`, and `[0, 6]` for a surrogate pair), so a
  validator verdict is a statement about a non-empty position list.  These are the
  specification half of the C refinement's fixture: `flat_validate_body` must
  return the verdict and body-relative offset shown there.

Axiom pins (`#print axioms`) are at the end of each module. The escape unit and the
decoded-body decomposition rest on `[propext, Quot.sound]` (`escapeAtCp_spec` on
`[propext]` alone, `bodyObligation_of_rawSegments` and `bodyStep_verdict_agrees` on
that pair); `segmentPremise`, `rawSegmentsClean_nil_of_gates`,
`escapeCodePoints_of_utf8Chars`, `bodySentence_of_gates` and `bodySentence_at_span`
carry `Classical.choice` beside them, and `bodyReads_of_document_between_quotes`
does too.

### The one place the validator looks stronger than the expander

`\uD800\uZZZZ` (a high surrogate followed by a second escape whose digits are not
hexadecimal): the validator reports `unpairedSurrogate`, while `scanCharsL` reports
`badEscape` at the second escape.  Both refuse, which is the whole obligation; the
reason is unobservable because `decodeNativeOut` replays the reference.  The
fixture records the validator's answer and the comment says why the difference
does not matter; `JsonTapeWalkRefine.lean`'s `pairBody` is the same body stated as
the walk refinement's refusal clause.

## 4. The source scan, reduced to the named lane semantics

The sink's source-body scan is `tw_body_scan` (`kernel/json/tape_bodyscan.h`).  Its
model is `LeanLLVM/JSON/Refinement/JsonTapeBodyScan.lean`, and the reduction to the
lane semantics the tree's other kernels are read at is proved there:

* **The candidate word.**  `candWord` is the movemask as `BitLanes.ofLanes` packs a
  lane function, with `candWord_getLsbD` its lane reading and
  `candWord_eq_zero_iff` the "no lane at or above `0xED`" statement.
* **The finder.**  `findGeF_spec` (`:1429`) proves the 32-byte candidate finder —
  full blocks and the `TW_BODY_VECTOR_TAIL` partial block, as one fuel recursion —
  equal to the sequential scan: the cursor bracket, no byte at or above `0xED`
  before the answer, and the answer's own byte.  The phases are named separately
  (`block_no_candidate`, `block_candidate_ge`, `block_before_candidate`,
  `tail_no_candidate`, `tail_candidate_ge`, `tail_before_candidate`).
* **The loop.**  `kScanFrom_reported` (`:1850`) is `tw_body_scan`'s outer loop
  equal to `scanFrom` state for state, and `kBodyScan_reported` (`:1954`) is the
  same at the body.  `kBodyScan_nonchar_iff` (`:1961`) and
  `kBodyScan_surrogate_iff` state the policy verdicts on the kernel's return, and
  `twBodyScan_nonchar_iff`/`twBodyScan_surrogate_iff` (`:985,994`) against
  `escapeCodePoints`.

**What the reduction rests on, and what it does not owe.**  The emitted spellings
are read as lane words — `_mm256_min_epu8`/`_mm256_cmpeq_epi8`/`_mm256_movemask_epi8`
as `umin` and `ofLanes`, the first set bit as `BitLanes.cttz` — which is the named
reading `BitLanes` records for the intrinsic calls the tree's kernels bind — with
`umin_ed_eq_iff` proving `umin` against the constant is the byte test `0xED ≤ b` —
and no axiom is introduced for it here.  So no scan-specific obligation is left:
the equality of the *modelled* loop to the *modelled* transcription is the theorem
above, and the emission-to-lane reading is the tree-wide one.  What stays a premise
is only load definedness: with
`TW_BODY_VECTOR_TAIL=1` the partial block reads 31 bytes past the body, which
`tape_bodyscan.h` makes the caller's guarantee (the padded window for a source span,
the arena's slack for a decoded one), and the model masks those lanes out; the
default lane does not set that macro, so its build does not rest on the
guarantee at all.  `cttz` is applied only to a nonzero mask, which keeps LLVM's
zero-word poison out of the claim.

The policy premise the body sentence consumes — `bodySentence_of_gates`'s second
hypothesis — therefore follows for a body the UTF-8 gate admitted:
`rawSegmentsClean_nil_of_gates` takes the source scan's noncharacter refusal as the
verdict the kernel returns.

## 5. The C refinement, proved at the pinned body

`flat_validate_body` is new text, not the measured escape unit: the escape unit's record
(`Γ_escape_expand`) is about `us_dec_x`, which the validate-only arm does not call.  Under
the kernel pattern (`docs/contract.md` item 6 and the shape of `JsonStage2StringBody`), the
refinement is stated and proved at the pinned body:

1. **The pinned fixture.**  `probes/install/ir/json-tape-validate.ll`
   holds the two definitions `@flat_validate_body` (49 blocks, 129 instructions) and
   `@flat_hex4` (14 blocks, 51), and
   `LeanLLVM/JSON/Refinement/JsonTapeValidateIR.lean` pins the parsed AST against
   literals generated from the fixture's own text (`emit-callee-pins.lean`), with
   `fixture_functions` the tie between the fixture's function list and those
   literals.  What the fixture records is the **lowered** emission: the importer
   models no `switch`, so the simple-escape dispatch is
   `opt -passes=lower-switch`'s chain of compares; the recorded lowering was
   checked on the captured emission and the lowered module by
   `check-switch-lowering.py` — 32 switches, 0 mismatched — and this function's
   two switches are among them.
2. **The steps theorem, `flatValidateBody_refines`.**  `def flatValidateBody_refines : Prop`
   (`JsonTapeValidateBodyIR.lean:394`) is proved by `flatValidateBody_refines_proof`
   (`JsonTapeValidateLoopRun.lean:1796`) on axioms
   `[propext, Classical.choice, Quot.sound]`.  From a memory holding the body
   and `positionsBytes 4 ps` at the caller's cursor, with `ps` the body's escape
   positions (`escapePositionsFrom_pairwise` for sortedness, `mem_escAt` for
   in-body), the pinned body returns 1 or 0 and leaves `*xj`, `*reason` and `*off`
   at the values `validatePositions` names.  Every block is pinned and run, as in
   `JsonStage2StringBody*`; the two loops are `while` guards over `k < nxp` and the
   recursive walk is the one `escapeDecodeGo` has.  Because the pin is the lowered
   body, a reading of the emitted `switch` needs the recorded lowering correspondence,
   packed separately as `flatValidateBody_switchLowering`
   (`JsonTapeValidateLoopRun.lean:1934`); the refinement is about the pinned lowered body.
3. **Three C-side facts the specification deliberately omits**, each a lemma
   inside the steps theorem rather than a separate obligation:
   * `p[b] != '\\'` is dead: under the list contract a position is a control byte
     or a backslash (`isEscapeLane_eq_masks`), and the control arm is taken first;
   * `flat_hex4` is `hex4`'s rule over the four bytes at `b + 2` (both accept
     `0-9a-fA-F` and neither looks at more than four);
   * `(cp & 0xFFFF) == 0xFFFE/FFFF` with the `FDD0..FDEF` range is
     `IsNoncharacter` (`Bytes.lean:439`).
4. **The cursor.**  The pair's `k += 1` is `escapeDecodeGo_step_some`'s
   `qs.drop 1`; the `*xj` the C call leaves is the walk's `k` at exit, the
   existing `*xj` cursor clauses of the escape record.

The emitted form is the same conclusion at the emitted body:
`flatValidateBody_refines_emitted` (`JsonTapeValidateLoopRun.lean:1856`) carries
`flatValidateBody_refines`'s conclusion with `FlatValidateBodyArtifact emit` as its only
extra premise.  That is a conditional result about an emitted body; it is not a premise
of the release.

The equation between the pinned body and any emitted or measured object is not proved by
this theorem: the fixture's source is `kernel/json/tape_flat_walk.c` at `dcfcb07`, source
sha256 `67375b89…`, while the measured C-built build's walk hashed `93bb66f3…` at
`649ec5b`.  That equation is the retired C-built route's `FlatValidateBodyArtifact`
assumption (`JsonTapeValidateLoopRun.lean:1813`), not a theorem and not part of the IR
route's certified path.

## 6. The default lane, and what it refuses

**The default lane.**  `probes/bench/flat/endpoint-build.sh` builds `FLAT_VALIDATE=1`; a
build that sets it to anything else, or that overrides a switch the lane derives, is
refused unless the caller sets `FLAT_UNCERTIFIED=1`, and the script then labels the
result a measurement.  That switch is a
configuration, not a single macro: `native-tape.sh` derives `FLAT_VALIDATE_ONLY=1`,
`FLAT_BODYVAL_TABLE=1` (the table-driven body check), `FLAT_PADDED_BASE=1` (the
walk's base is the staged window of three zero bytes, the document and 128 zero
bytes; the number path's sixteen-byte loads need it, and the walk's own sentinel
read no longer depends on it), `FLAT_EMPTY_WALK=1` and `FLAT_FAST_NUM=1` from it.  The number
switch is not independent of the base: `tape_flat_walk.c` refuses to compile
`FLAT_FAST_NUM=1` without `FLAT_PADDED_BASE` (`#error`), because the number scan
loads sixteen bytes past the token.  Eight switches are the lane's and the build script's guard checks each: those five
plus `FLAT_EMIT_AUTO=1`, `FLAT_RUNTIME_NOESC=0` and `FLAT_PROBE_ANCHOR=0`.  That is
the lane the units above describe; a build assembled from a different set of those
switches is a different decision procedure and is not the default lane.

**What it rests on.**  The units that carry it: the proved stage-1 units
(`s1_block`, `entry`, `utf8`) with the escape expander; the producer's staging,
universally — `kEntryWords_eq`, `kEscapePositions_eq`, `kAnyHi_eq` and `kStage_eq`
(`JsonTapeProducer.lean:433,613,632,642`) with `gate_order_witness` (`:680`); the escape
unit's equivalence (`validatePositions_ok_iff`); the body sentence at the segments
(`bodyObligation_of_rawSegments`, `segmentPremise`); the document transfer
(`utf8Chars_of_stringAt_span`, `bodySentence_at_span`); the source scan at the
named lane semantics (§4); the walk's rank, cursor and token view (`step_rank`,
`step_k_le`, `NativeWords.decode`, `JsonTapeProducer.lean:1244,1270,1193`) and the
producer theorem they feed (`producer_native_refinement`, `:1324`), with the token
view `NativeWords` inhabited by `nativeWords_of_run` (`NativeEntry.lean:481`) from
`NativeRunRefines`;
the record identity of the validated body (`validateOnly_body_record_eq`,
`walkRefinement_spec`); and the native entry's contract
(`NativeContract.NativeParserCorrect`, `nativeParserCorrect_IR`
(`JsonTapeNativeIR.lean:317`) from `nativeRunObservableIR` under `nativeTapeRunBridge`,
`decodeNativeOut_hides_no_false_refusal`, `NativeEntry.lean:325`), with the
producer's agreement with the reference at `Limits.default` decided by
`producerSound` (`ProducerSound.decides`).

**What it refuses.**  The claims the units do not carry: `nativeTapeRunBridge`, which
has no inhabitant and which carries the compiled code's fidelity to the model rather
than proving it; `NativeRunObservable` at `nativeTapeRun`, which has none either; a
refusal's offset, which is why `decodeNativeOut` replays the reference; and the
decision for a limit tuple other than `Limits.default`, proved for `Limits.default`
and for no other tuple.  The emitted text is read through the tree's pinned bodies and
the `s1_masks_refines`/`entry_*_refines`/`escape_positions_satisfies` units.  The
compiled scan's emission-to-lane reading is the lane reading §4 names, and `@[extern]`
is observed at build and run.  Two behaviours are
beyond what these units prove, and no number is quoted for either here: the walk's
sentinel read, which is now bounded — at each of its six end-of-input states
(`value`, `obj_first`, `obj_key`, `expect_colon`, `arr_first`, `after_value`)
`kernel/json/tape_flat_walk.c` compares the sentinel position and refuses without
loading `doc[n]`, so the shipped arm reads the caller's bytes alone
(`NativeEntry.BuildReads.shipped`) — and a record-stream codec, which is being
compared against the build caches.  Neither carries a figure here.

## 7. Observability, which is what bounds the exposure

The tape carries source spans, so the decoded bytes the expander would have written
are never read.  On a refusal the entry replays the reference: `decodeNativeOut`
returns the reference's `ParseError` where the replay also refuses, and where the
replay accepts the producer's own constructor stands (`producerRefusal`), with
`decodeNativeOut_hides_no_false_refusal` (`NativeEntry.lean:325`) showing the replay
cannot pass that disagreement off as a reference error; the replay-accepts branch is
`ProducerSound.decides` at `Limits.default`, proved by `producerSound`
(`docs/json-proof-obligations.md` §1).  The flat producer is
reached through that same entry — at this base `leanllvm_json_tape_native` wraps
`leanllvm_json_tape_flat` (`kernel/json/tape_abi.c:139-145`) — so its refusals are
replayed as well.  What is measured without a replay is the C-to-C comparison below:
`flat-accept.c` calls both C entries directly (`flat-accept.c:80-86`) and exercises
neither the reference nor the replay.  The differential the tree
records compares the flat C entry with the committed native C entry that way: 103
documents, `accept_diff = 0`,
`status_diff = 0`, `limit_diff = 0`, and 17 refusal words differing only in reason
or offset (`probes/bench/flat/run-20261130/accept.txt:104`).

That run's build is in `probes/bench/flat/run-20261130/meta.txt`: `cc=clang version
21.1.8`, AMD EPYC 9B45, eight cores, `taskset -c 0`, `reps=21 rounds=6`, the
executable's `exe_sha256=be9f7d8f…` and the provenances it measured
(`measured_archive_sha256=cfa0c943…`, with the per-arm archives beside it).  The
run record does not carry the commit, so the build is named by its object hashes
rather than by a revision.

Two endpoint records exist for this lane, and both are historical: they were taken
before the walk's read was bounded, which changed the walk's translation unit, so
neither is a measurement of the build this page now defaults to.  What they measured is
the validate-only configuration, **as far as the recipe tells**: the run's own build
record (`probes/bench/flat/run-recon/build.txt`) names the compiler and the kernel flags
and carries no `-DFLAT_` switch at all, so the validation switches are inferred from the
recipe (`FLAT_VALIDATE_ONLY=1` with the table body check) rather than recorded, and the
walk's base switch is not recorded either.  What is recorded is the compiler, clang
21.1.8, on an EPYC 9B45.  The held-out ratio to simdjson is **1.105** at base `01bfb96`
on `walk-fusion-01a21253` (`docs/json-endpoint-reconciled.md`) and **0.920** at base
`f8d9098` on `string-attack-01a21253` (`docs/json-endpoint-parity.md`).  The ratio
for the release build is the measurement recorded in §9 and
`docs/json-competitor-remeasure.md`; the `649ec5b` C-built row there belongs to the
superseded route.  The two values above stay those older builds' record and are not
extended to this population.  The second
page records its own limits as well: the per-round rows are not in the tree and the
held-out corpus is neither in the repository nor generated by a tracked script, so
even the historical ratios are readable but not re-runnable from the checkout.

## 8. Adoptability

**Escape unit: equivalent, proved. Whole body: proved from the two gates. Body at
`bodyPositions`: proved from the two gates at the specification level, transferred
to the tape's span. Source scan: reduced to the named lane semantics. Body check:
proved at the pinned body, conditional at the emitted body.**  The lane is the gate
endpoint's default on that evidence.  Certification is the IR route: the
`nativeParserCorrect_IR` contract under `nativeTapeRunBridge`, with the bridge and
`NativeRunObservable Limits.default` uninhabited, as §9 states; installation and route
remain `leanllvm_json_pipeline` until the lane is installed.

The exposure the bridge bounds is one direction.  A producer refusal reaches the
replay, so its reason and offset are the reference's where the reference also refuses;
what the pinned-body proof does not by itself carry is the equation between that pinned
body and the compiled object, nor the compiled code's implementation of the model — the
model-fidelity content of `nativeTapeRunBridge` — so a body the validator accepts where
the committed producer would refuse is bounded by the bridge and not excluded by the
steps theorem alone.  The flat differential above observes the accept side over 103
documents and no other input, with `accept_diff = 0` unchanged.

## 9. The release decision

**Certified by the IR route.**  The public entry's contract is
`NativeContract.NativeParserCorrect`, reached as `nativeParserCorrect_IR`
(`JsonTapeNativeIR.lean:317`) from `nativeRunObservableIR` (`:271`) under the single
premise `nativeTapeRunBridge` (`:65`).  `nativeRunObservable_default_of_bridge` yields
`NativeRunObservable Limits.default`, which `nativeParserCorrect_of_observable` consumes
together with the proved `producerSound`.  The contract's axiom pin is
`[propext, Classical.choice, Quot.sound]`; the bridge's is `[propext, Quot.sound]`.
`nativeTapeRunBridge` is a `Prop` definition with no inhabitant, and
`NativeRunObservable Limits.default` is itself uninhabited in the tree. The bridge is the
only certified-path route to it; the retired `NativeRunTrust` bundle also implies it through
`nativeRunObservable_of_trust` (`JsonTapeNativeObservable.lean:124`), but neither premise is
inhabited.

**The remaining assumptions.**  The one premise carries four things: the pinned `.ll`'s
translation to machine code, the FFI binding of `leanllvm_json_tape_native` and the
Lean↔C ABI, the runtime's allocation, libc and intrinsic semantics, and the
model-fidelity equation that the linked entry computes `nativeTapeRunIR` (the producer's
outcome packed by `packedObject`).  None is proved here.  The measured gate is
behavioural evidence about the IR-built artifact over the frozen corpus and shapes; it is
not a proof of the bridge and does not stand in for it.

**The body check.**  `flatValidateBody_refines` (`JsonTapeValidateBodyIR.lean:394`) is
proved unconditionally by `flatValidateBody_refines_proof`
(`JsonTapeValidateLoopRun.lean:1796`); `flatValidateBody_refines_emitted`
(`JsonTapeValidateLoopRun.lean:1856`) carries the same conclusion at the emitted body with
`FlatValidateBodyArtifact emit` as its only extra premise.  That emitted form is a
conditional result about an emitted body, not a premise of the release.

**The artifact and the gate.**  The release artifact is capture `20261206T061544Z-PUeeyL` on
worker `lean-prover-01a2475b`, sources at `248b8d4`; its capture manifest is
`e93b7e582df4db922d45d6a5dce7bd0742303ae04a83f71b5f8caac541350e33`, the 13 pinned IR modules
verify against `SHA256SUMS`
(`db75ecbba0122e8381da04c580c687992b9e242f065c551f304a6816028cff3d`), the IR-only build compiles
13 IR modules and 0 C translation units, and the IR-built archive is
`17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562`, 235,632 bytes.  The
measured executable `leanllvm-json-structural-pair` is
`0c7258e82b39c2f6d16dd71040dd259ed325748e18eb883a0587383dfadab93b`, 3,915,056 bytes, linked
with `rm -f .lake/build/bin/leanllvm-json-structural-pair && lake build
leanllvm-json-structural-pair` after the IR archive replaced the C-built one in
`.lake/build/native-tape/libnative_tape.a` (Lake does not treat `moreLinkArgs` as an input).  On
the frozen corpus `remeasure-2026-12` (manifest `7f78a824…`, driver `73a25a05…`) the heldout gate
scored simdjson 5.0.5 at a geomean of **1.0509** with a worst document of **1.1905**
(`locales-24k`), passing the 1.10 aggregate bar and the 1.25 ceiling; its 216 heldout rows
carried 0 mismatches.  yyjson was not re-run on this artifact — its pinned source tarball was
absent from the tree and the store, and the measuring worker could not resolve the fetch host — so
no fresh yyjson pass is claimed; the `0.9793` at `649ec5b` remains that predecessor's historical
value.  The per-document rows and the full artifact table are in
`docs/json-competitor-remeasure.md`'s top section, which is the artifact identity this release
cites and where the gate verdict is scored.  Installation and route remain
`leanllvm_json_pipeline` until the lane is installed.

**The superseded C-built certification (`649ec5b`), kept as history.**  Before the IR
route, the certification recorded here was conditional on the trust bundle:
`NativeRunTrust Limits.default emit` (`JsonTapeNativeRun.lean:221`) and its three fields
— `NativeABI` (`JsonTapeNativeRun.lean:173`), the adapter's packing;
`CompiledWalkImplementsModel` (`JsonTapeNativeRun.lean:212`), the compiled walk
implementing the model; and `FlatValidateBodyArtifact`
(`JsonTapeValidateLoopRun.lean:1813`), the emitted body's relation to the pinned one —
with the residual C equalities `flatStageC_eq_kStage`, `flatWalkC_eq_walkRun` and
`nativeTapeRun_packs_producer` open.  That route is retired from the certified path; a
page that still presents these names as the certified path's premises is stale until
restated for the IR route.  Its record follows as history.

**The model proof (superseded route).**  `nativeParserCorrect_of_trust`
(`JsonTapeNativeRun.lean:303`) gives `NativeParserCorrect` at `Limits.default` from
`NativeRunTrust Limits.default emit` (`JsonTapeNativeRun.lean:221`), on axioms
`[propext, Classical.choice, Quot.sound]`.  It is a model-level contract, not a statement
about the emitted object.

**The finer premise (superseded route).**  `JsonTapeNativeObservable.lean` separates the
observations the contract actually reads: `nativeParserCorrect_of_observable` proves
`NativeParserCorrect` at `Limits.default` from `NativeRunObservable` plus the proved
`producerSound`.  `NativeRunTrust` implies that premise
(`nativeRunObservable_of_trust`), so the then-certified statement was unchanged; the
reduction drops exact record-word equality, accept-side header zeroing and the refusal
classification/allocation shape from the entry's hypotheses.  The premise is not inhabited
in the tree, and the residual C equalities (`flatStageC_eq_kStage`,
`flatWalkC_eq_walkRun`, `nativeTapeRun_packs_producer`) remain open.

**The artifact correspondence (superseded route).**  `flatValidateBody_refines`
(`JsonTapeValidateBodyIR.lean:394`) is proved unconditionally by
`flatValidateBody_refines_proof` (`JsonTapeValidateLoopRun.lean:1796`);
`flatValidateBody_refines_emitted` (`JsonTapeValidateLoopRun.lean:1856`) carries the same
conclusion at the emitted body with `FlatValidateBodyArtifact emit` as its only extra
premise; that emitted form is the superseded route's own conditional premise,
not a premise of the release.  The pinned fixture is `probes/install/ir/json-tape-validate.ll`, from
`kernel/json/tape_flat_walk.c` at `dcfcb07`, source sha256
`67375b89f5bffb1998c8f7c3095b92b1af3a93798b493a24c4c9c1de47d58601`; the measured build's
walk hashes `93bb66f320c71406f7cadc133c3c4fe6e5417555d931560b67ef914bd4160b72` at
`649ec5b3c1e7a2072c5c17715ed41ffda6a07e2a`.  That equation between the pinned body and
the measured object was the `FlatValidateBodyArtifact` assumption, not a theorem.

**The measured binary, one build (superseded route).**  Corpus `remeasure-2026-12`, manifest
`7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`; measured at
`649ec5b3c1e7a2072c5c17715ed41ffda6a07e2a`; `probes/bench/flat/endpoint-build.sh`
produced the six objects for that revision: `tape_flat.o
21d03fc4c0b8be8183a7b94721cd7adde7fa958fb8a3d6ab487069a39745f00b`,
`tape_flat_walk_nopol.o
f5572c6c7ba6b813a498e6a969895451a1cef30ce0be1060d3475c634d9fa950`,
`tape_flat_walk_pol.o
f215a8ebac77fe24540517a4356f5178dd72f81e589b1e28a2fc7cf3967005c9`,
`tape_flat_walk_empty.o
716fd03fe0092c8d00d40fc35621cf1cf089762e51a4ddc77d29fd3bd836d25a`, `tape_abi.o
bb56cbfd3f29a44b23e8a7b6834f064a3cb9e609002ce8e578960b4ea00e61cf`, `tape_native.o
ddc7de9cacad0c4c28d1a1d244cd1508241d3e57c1b7e5e3b5f7fe24364767a4`; native archive
`7ed801002e252d0d248001b6da6fde996b57a67d9ed8cb2333ec9ebbc48e747d`, 232,456 bytes,
13 objects; executable `leanllvm-json-structural-pair`, 3,919,248 bytes, sha256
`5f2d531690e38ad64e87dacd66032f87788e940c8c7d21fb05e07933808fb901`; clang 21.1.8.
`docs/json-competitor-remeasure.md` carries these rows; no re-measurement at `e96e8d7` is
claimed.

**The numbers (superseded route).**  Against simdjson `1.0556` and against yyjson
`0.9793`; the gate is `elapsed ours/comparator ≤ 1.10`, scored separately per comparator.
Both aggregates are under the bar — 1.0556 by 0.0444 and 0.9793 by 0.1207 — and the 1.25
per-document ceiling is met at `locales-24k` 1.2161 against simdjson and `settings-12k`
1.1095 against yyjson.  The speed component was therefore met on that route.

**What is reported individually (superseded route).**  The model proof: the trust-bundle
theorem above.  The artifact correspondence: proved at the pinned body, conditional at the
emitted body.  The measured speed: 1.0556 and 0.9793 above, both under the gate.  The
certification was conditional on the three named assumptions; the measured gate was met
and none of the assumptions was proved.

**Pre-guard history (`736fa4a`), not the guarded lane and not current.**  The earlier
build's rows and numbers, kept verbatim as that run's record:

**The measured binary, one build.**  Corpus `remeasure-2026-12`, manifest
`7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`; measured at
`736fa4a3006b2d83bf6e27539ef3c2f78203e792`; `probes/bench/flat/endpoint-build.sh`
produced the six objects for that revision: `tape_flat.o
baffd2967b2103a992e3ce16791ca7aa32d21ce4eab45410aadedabdd45c94f5`,
`tape_flat_walk_nopol.o
f5572c6c7ba6b813a498e6a969895451a1cef30ce0be1060d3475c634d9fa950`,
`tape_flat_walk_pol.o
f215a8ebac77fe24540517a4356f5178dd72f81e589b1e28a2fc7cf3967005c9`,
`tape_flat_walk_empty.o
716fd03fe0092c8d00d40fc35621cf1cf089762e51a4ddc77d29fd3bd836d25a`, `tape_abi.o
bb56cbfd3f29a44b23e8a7b6834f064a3cb9e609002ce8e578960b4ea00e61cf`, `tape_native.o
ddc7de9cacad0c4c28d1a1d244cd1508241d3e57c1b7e5e3b5f7fe24364767a4`; archive
`dae46dc07964891d062f6330aeb0eb360b4fe53edfba9657d7c178a348a086a0`; executable
`leanllvm-json-structural-pair`, 3,919,248 bytes, sha256
`45f91dde34821b7663546d3d4a47ae2055ecd0690002464e4cb74a53c5890334`; clang 21.1.8.
`docs/json-competitor-remeasure.md` carries these rows; no re-measurement at `e96e8d7` is
claimed.

**The numbers.**  Against simdjson `1.1619` and against yyjson `1.0786`; the gate is
`elapsed ours/comparator ≤ 1.10`, scored separately per comparator.  The simdjson
aggregate is above the bar by 5.6%, so the release gate is missed on it; the yyjson
aggregate is below the bar, but its 1.25 per-workload ceiling is missed (`locales-24k`
at 1.572).  The speed component is therefore not met.
