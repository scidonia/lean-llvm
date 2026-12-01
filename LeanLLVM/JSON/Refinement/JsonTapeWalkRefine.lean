/-
The flat producer's records, and the body step the two arms share.

This module states the walk refinement at the level the specification can see: the
record a body step writes, and the verdict of the body check.  It does not claim a
whole-document theorem — the document walk is C text that no module models — and it
names exactly what such a theorem needs at the end.

## The three record differences

`kernel/json/tape_flat_walk.c` at `FLAT_DELIVER` writes a different record shape
from the committed sink (`tape_native.c`), and at `FLAT_VALIDATE_ONLY` it writes the
committed shape.  The differences, one by one:

* **Separators.**  The flat walk writes `,` and `:` where the grammar consumes
  them; the committed sink recovers them from the gaps between tokens
  (`tape_native.c`, `tw_gap`).  The records are the same words at the same offsets:
  the bytes between two tokens are whitespace and at most one separator, and the
  walk emits exactly that one.  *Representational*, proved as a structural fact
  about the record constructors; that the two C writers place the same word at the
  same offsets is part of the grammar correspondence named at the end.

* **An unescaped body.**  Both arms write `TAPE_REC(10, quote, close + 1)`.  The
  validate-only arm writes it for *every* body; the delivery arm only for a body
  with no escape-list entry, and for an escaped body writes an arena span
  (`TAPE_DELIVER_STRING_ARENA`) instead.  The unescaped record is the same word;
  the escaped one is a different span.  The delivery arm's skip of `s2_string_body`
  is what makes the record possible, and it is an obligation rather than a
  representational remark: an unescaped body is a body the escape list added no
  position to, so it holds no control byte and no backslash; the step from that
  list contract to `s2_string_body` returning form 1 is part of the C
  correspondence named at the end.

* **A number.**  The certification arm writes `TAPE_REC(9, o, o + n)`.  The
  delivery arm writes two words carrying the converted value; for a bigint it falls
  back to the span record.  This is a different stream, so "records byte for byte"
  is false of the delivery entry, whatever the value correctness.  What the
  consumer needs is that the two words decode to the certified value; the
  conversion is `num_carried`, whose value fidelity is `JsonNumFastAssumed`'s
  assumption and not new to this arm.

## The refusal word

The committed entry's `reason` and `offset` are not observable on a refusal:
`ParseNative.decodeNativeOut` replays the reference and returns its `ParseError`
(the tape document, §1).  At the *body* level the two arms can still disagree, and
the disagreement is real here: the validator refuses the surrogate before it reads
the malformed second escape, while the expander refuses the malformed escape.
`pairBody` below is that body; the three `#guard`s beside it are the checked
fixture — `unpairedSurrogate` at 0 against `badEscape` at 6 — and both refuse.  So
the refinement's refusal clause is the verdict, not the reason word.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValidate
import LeanLLVM.JSON.Refinement.JsonTapeSegment
import LeanLLVM.JSON.Refinement.JsonTapeBodyScan

set_option autoImplicit false
set_option maxRecDepth 8000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The record words

`TapePacked.enc tag start stop` is three disjoint fields of one word; the arithmetic
here is the C's `TW_REC`.  The delivery number record is two words instead, and its
second word carries the payload's top nibble beside the source start. -/

/-- One packed record word, `tag | start << 4 | stop << 34`. -/
def twRec (tag start stop : Nat) : Nat :=
  tag ||| (start <<< 4) ||| (stop <<< 34)

/-- The committed sink's string/key record: the source span, quotes included. -/
def certifiedBodyRecord (quote close : Nat) : List Nat :=
  [twRec 10 quote (close + 1)]

/-- The validate-only arm's string/key record: the source span, always. -/
def validateOnlyBodyRecord (quote close : Nat) : List Nat :=
  [twRec 10 quote (close + 1)]

/-- The delivery arm's string/key record: a source span when the body had no
escape-list entry, an arena span otherwise. -/
def deliveryBodyRecord (unescaped : Bool) (quote close off len : Nat) : List Nat :=
  if unescaped then [twRec 10 quote (close + 1)]
  else [twRec 12 off (off + len)]

/-- The certified number record: the lexeme's source span. -/
def certifiedNumberRecord (start len : Nat) : List Nat :=
  [twRec 9 start (start + len)]

/-- The delivery number record: the value's tag and payload in word 0, the payload's
top nibble and the source start in word 1. -/
def deliveryNumberRecord (isFloat : Bool) (start payload : Nat) : List Nat :=
  [ (if isFloat then 13 else 9) ||| (payload <<< 4),
    ((payload >>> 60) &&& 0xF) ||| (start <<< 4) ]

/-- The builder's reconstruction of the payload from the two words. -/
def carriedPayload (w0 w1 : Nat) : Nat :=
  (w0 >>> 4) ||| ((w1 &&& 0xF) <<< 60)

/-! ### What the record comparison is, and is not -/

/-- The validate-only arm's body record **is** the committed one, for every body,
escaped or not: the form only selects the bytes a later reader would take, never
the record. -/
theorem validateOnly_body_record_eq (quote close : Nat) :
    validateOnlyBodyRecord quote close = certifiedBodyRecord quote close := rfl

/-- The delivery arm's unescaped body record is the committed one: the direct
source-span record the arm writes when the escape list has no entry in the body. -/
theorem delivery_unescaped_body_record_eq (quote close off len : Nat) :
    deliveryBodyRecord true quote close off len = certifiedBodyRecord quote close := rfl

/-- A concrete instance: the arena record for a three-byte body at offset 0 is not
the source record for a two-byte body at offset 0. -/
theorem delivery_arena_record_ne_source :
    deliveryBodyRecord false 0 2 0 3 ≠ certifiedBodyRecord 0 2 := by
  decide

/-- **The delivery number record is not the certified one.**  It is two words where
the committed record is one, so the delivery entry's stream is not the committed
stream byte for byte.  Both words are needed: a builder that kept only the span
would lose the value, and one that kept only the value would lose the refusal
offset (`tape_deliver.h`). -/
theorem delivery_number_record_ne_certified (isFloat : Bool) (start len payload : Nat) :
    deliveryNumberRecord isFloat start payload ≠ certifiedNumberRecord start len := by
  intro h
  have hlen := congrArg List.length h
  simp [deliveryNumberRecord, certifiedNumberRecord] at hlen

/-- The payload round trip, checked on the shapes a document carries: a small
integer, a negative integer's two's-complement word, and a binary64 bit pattern.
This is a **fixture**, not the general law — the general 64-bit packing proof is
still owed (see the module's closing note). -/
theorem carriedPayload_fixtures :
    carriedPayload ((9 : Nat) ||| (42 <<< 4)) (((42 >>> 60) &&& 0xF) ||| (7 <<< 4)) = 42 ∧
    carriedPayload ((9 : Nat) ||| ((2 ^ 64 - 1) <<< 4) &&& (2 ^ 64 - 1))
        ((((2 ^ 64 - 1) >>> 60) &&& 0xF) ||| (7 <<< 4)) = 2 ^ 64 - 1 ∧
    carriedPayload ((13 : Nat) ||| (0x3FF0000000000000 <<< 4) &&& (2 ^ 64 - 1))
        (((0x3FF0000000000000 >>> 60) &&& 0xF) ||| (7 <<< 4)) = 0x3FF0000000000000 := by
  decide

/-! ### The body step's verdict is the certified one

`validateBody_ok_iff` is the escape-unit theorem at the body's own positions, and
`bodyObligation_of_rawSegments` carries it to the decoded body.  Stated here as the
walk's body step, the refinement's content is: the validate-only arm accepts exactly
the bodies the expander decodes and the policy passes. -/

/-- The body step's verdict, under the segments' premise. -/
theorem bodyStep_verdict_agrees (bs : List UInt8) (hraw : BodyRawClean bs) :
    validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out :=
  bodyObligation_of_rawSegments bs hraw

/-- The validator accepts only bodies the certified expander accepts, and the
converse under the same premise.  The `→` direction needs no premise: an accepted
body is a decoded one. -/
theorem validator_accept_implies_decoded (bs : List UInt8)
    (hok : validatePositions bs (bodyPositions bs) = .ok) :
    ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k :=
  (validateBody_ok_iff bs).mp hok |>.1

/-! ### The refusal word diverges, and that is checked

`\uD800\uZZZZ`: the high surrogate's first escape is a valid escape whose code unit
is a lone surrogate, and the second escape's digits are not hexadecimal.  The
validator refuses at the first (it never reads the second); the expander decodes
the first and refuses at the second.  Both refuse, so the verdict agrees; the words
do not. -/

/-- The body's source bytes: `\uD800\uZZZZ`. -/
def pairBody : List UInt8 :=
  [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A]

-- The body's own escape positions: the two backslashes.
#guard bodyPositions pairBody = [0, 6]

-- The validator's answer: a lone surrogate at the first escape.
#guard validatePositions pairBody (bodyPositions pairBody) =
    .refuse (.unpairedSurrogate 0)

-- The expander's answer: the second escape is malformed, at body byte 6.
#guard escapeDecodeGo pairBody 0 0 (bodyPositions pairBody) [] = .refused 6 2

/- **The refusal words differ.**  The verdict is the same (a refusal), the reason
class and the offset are not: the validator refuses the lone surrogate at body
byte 0, and the expander refuses the malformed second escape at body byte 6.  The
three `#guard`s above are the checked fixture; the entry's replay of the reference
is why the difference is not observable, so the walk refinement's refusal clause
is the verdict.

Those `#guard`s rather than theorems are the tree's own idiom for this
(`JsonTapeValidate`'s fixtures are the same): the definitions are well-founded
recursions, which the kernel does not reduce but the elaborator's evaluator does,
so a `decide` of the same proposition does not close.  A theorem form is available
by composing the step lemmas (`escapeDecodeGo_step_some` and the validator's
unfolding) and is owed with the C refinement. -/

/-! ### The document's reading restricts to a body's

The document→body transfer at the reading level: a body between two ASCII quote
bytes reads as its own code point list.  Both ends are ASCII, so the reading splits
there (`escapeCodePoints_split_ascii`), and dropping the opening quote drops exactly
one code point (`escapeCodePoints_drop_ascii_run`).  This is the reading the
`RawSegmentsClean` chain consumes; the pipeline's `Utf8Chars` form of the premise is
one step further out (see the closing note). -/

theorem bodyReads_of_document_between_quotes
    {doc : List UInt8} {cps : List Nat} (hread : escapeCodePoints doc = some cps)
    {lo hi : Nat} (hlo : doc[lo]? = some 0x22) (hhi : doc[hi]? = some 0x22)
    (hle : lo < hi) :
    ∃ bps, escapeCodePoints ((doc.drop (lo + 1)).take (hi - (lo + 1))) = some bps := by
  have h22 : (0x22 : UInt8) < 0x80 := by decide
  -- Split the document's reading at the opening quote.
  obtain ⟨a, c, _hcps, _htake, hdrop⟩ :=
    escapeCodePoints_split_ascii doc cps lo 0x22 hread hlo h22
  -- The quote is one ASCII byte, so dropping it drops one code point.
  obtain ⟨as, ci', _hc, _haslen, hdrop1⟩ :=
    escapeCodePoints_drop_ascii_run (doc.drop lo) c 1 hdrop (by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨0x22, by simpa using hlo, h22⟩)
  have hdrop_lo : (doc.drop lo).drop 1 = doc.drop (lo + 1) := by
    rw [List.drop_drop, show lo + 1 = lo + 1 from rfl]
  rw [hdrop_lo] at hdrop1
  -- Split the body's reading at the closing quote.
  have hb : (doc.drop (lo + 1))[hi - (lo + 1)]? = some 0x22 := by
    rw [List.getElem?_drop, show lo + 1 + (hi - (lo + 1)) = hi from by omega]
    exact hhi
  obtain ⟨bps, _c', _hci, htake', _hdrop'⟩ :=
    escapeCodePoints_split_ascii (doc.drop (lo + 1)) ci' (hi - (lo + 1)) 0x22
      hdrop1 hb h22
  exact ⟨bps, htake'⟩

/-! ### The walk refinement, stated

The whole-document statement has two record families and one verdict.  The verdict
is the body step's (`bodyStep_verdict_agrees`); the records are the source-span
words of the container, literal, separator and unescaped-body steps
(`validateOnly_body_record_eq`, `delivery_unescaped_body_record_eq`) and the
translations the delivery arm adds (the arena span and the number pair).  What is
left is a claim about the C text, not about this module: that the flat walk's
grammar rules are the committed walk's at every step, and that the record written
at each grammar point is the same word.  The flat walk's own header states the
first (its grammar is `tape_walk.c`'s rules, rewritten as a state machine); neither
is a theorem, and the sentinel end-of-stream is why a refusal's offset can differ.
The structure below names the specification half; the C-level obligations are
listed after it. -/

/-- The specification's half of the walk refinement: what a whole-document theorem
over the C would take from this module. -/
structure WalkRefinement where
  /-- The validate-only body check accepts exactly the bodies the certified
  expander decodes and the policy passes. -/
  bodyVerdict : ∀ bs : List UInt8, BodyRawClean bs →
    (validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out)
  /-- An accepted body's record is the committed source-span record. -/
  bodyRecord : ∀ quote close : Nat,
    validateOnlyBodyRecord quote close = certifiedBodyRecord quote close
  /-- The delivery arm's unescaped-body record is the committed one. -/
  deliveryUnescaped : ∀ quote close off len : Nat,
    deliveryBodyRecord true quote close off len = certifiedBodyRecord quote close

/-- The specification half is proved. -/
theorem walkRefinement_spec : WalkRefinement where
  bodyVerdict := bodyStep_verdict_agrees
  bodyRecord := validateOnly_body_record_eq
  deliveryUnescaped := delivery_unescaped_body_record_eq

/-! ### What a whole-document theorem still needs

Three links were owed; the scan's kernel is discharged at the named lane
semantics, the document's transfer is `utf8Chars_of_stringAt_span`, and one
remains.  The number record's fidelity is `JsonNumFastAssumed`'s pre-existing
assumption, not a new claim:

1. **`flatValidateBody_refines`.**  The pinned emitted body of
   `flat_validate_body` (`probes/install/ir/json-tape-validate.ll`) and the steps
   theorem that its run writes `*xj`, `*reason`, `*off` as `validatePositions` names
   them.  This is the only place the C's control flow enters the body verdict.

2. **The source-body scan's kernel — discharged.**  The scan's verdicts are the
   policy's: `JsonTapeBodyScan.twBodyScan_nonchar_iff` and
   `twBodyScan_surrogate_iff` prove the transcription against `escapeCodePoints`,
   with a surrogate ending the scan (so the noncharacter verdict is taken over the
   reading's prefix before it), and `kBodyScan_nonchar_iff` /
   `kBodyScan_surrogate_iff` state the same verdicts on the modelled loop's
   return.  `kBodyScan_reported` proves the modelled loop returns the
   transcription's answer at the named lane semantics (`candWord`,
   `BitLanes.cttz`), the 32-byte candidate finder (`findGeF_spec`, with the
   block and tail phases named) and the `TW_BODY_VECTOR_TAIL` partial block
   included.
   The one premise that stays a premise is the vector tail's 31 readable bytes
   past the body, which `tape_bodyscan.h` makes the caller's guarantee: the model
   masks those lanes out, so their values cannot affect the answer and only the
   load's definedness rests on that guarantee.  The premise `tw_body_scan body = 0 → every code point
   clean` therefore follows for a body the UTF-8 gate admitted
   (`bodySentence_of_gates`).

3. **The document's `Utf8Chars` at the body's span, and the number's value.**  The
   reading-level transfer is `bodyReads_of_document_between_quotes`; the pipeline's
   premise is `Utf8Chars (ByteString.literal bs)`, whose projection onto the span
   is `utf8Chars_of_stringAt_span` (`JsonTapeSegment`), so the body sentence holds
   at the tape's span (`bodySentence_at_span`).  The delivery number record's value
   fidelity is `JsonNumFastAssumed`'s assumption, not a new claim.
-/

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.validateOnly_body_record_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms validateOnly_body_record_eq

/-- info: 'LeanLLVM.Refinement.delivery_number_record_ne_certified' depends on axioms: [propext] -/
#guard_msgs in
#print axioms delivery_number_record_ne_certified

/-- info: 'LeanLLVM.Refinement.carriedPayload_fixtures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms carriedPayload_fixtures

/-- info: 'LeanLLVM.Refinement.bodyReads_of_document_between_quotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bodyReads_of_document_between_quotes

/-- info: 'LeanLLVM.Refinement.bodyStep_verdict_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bodyStep_verdict_agrees

/-- info: 'LeanLLVM.Refinement.walkRefinement_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkRefinement_spec

end LeanLLVM.Refinement
