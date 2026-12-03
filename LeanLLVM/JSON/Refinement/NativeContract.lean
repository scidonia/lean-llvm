/-
The native entry's contract, at the entry Lean calls.

`parseBytesNativeTape` (`LeanLLVM/JSON/ParseNative.lean`) calls the native
producer once and returns either its packed tape or the reference parser's
`ParseError` for the same bytes.  This module states what that result must
denote.  `observedTape` materialises the logical tape a packed `NativeTape`
observes; `NativeSuccessAgrees` is the relation a successful packed result bears
to the reference tape; `NativeParserCorrect` is the entry-level claim that every
outcome — success or refusal — is the reference's.

`nativeSuccess_valid` is the one entry-semantics theorem free of
`NativeParserCorrect`; it takes the reference success and the tape agreement as
premises, and once the packed result denotes the reference tape, what the tape
means follows from `parseRef_sound`.  Every other entry theorem is conditional on
`NativeParserCorrect`: a native success agrees with the reference tape and is
valid, a native refusal is the reference's error character for character, the two
entries cannot disagree about whether to refuse, and each limit constructor keeps
its own public result.  The status-mapping and distinctness lemmas are `rfl` or
arithmetical and need neither.
The producer's status word maps as `ParseNative.lean` defines it: 2 is
`inputTooLong`, 3 is `depthExceeded`, and every other non-zero status is
`outOfCapacity`; status 1's `Reject` word is decoded by `rejectOfWord` on the
fallback, where the replay accepted, so it is the producer's reason word rather
than the reference's judgment.  That fallback is reached only when the replay
accepts, which `NativeParserCorrect` rules out for a producer refusal.

What is not claimed unconditionally.  `NativeParserCorrect` is not inhabited
without premises: no theorem here mentions `nativeTapeRun`; `NativeEntry`'s
`nativeParserCorrect_of_sound` inhabits it from `NativeRunRefines Limits.default`
alone, with `ProducerSound` now the theorem `producerSound` in `NativeEntry`.  A limit outcome is a
policy verdict, not a validity verdict — `inputTooLong`, `depthExceeded` and
nothing about whether the bytes are valid JSON, exactly as in `parseRef_sound`,
whose two clauses cover a successful parse and `.invalid` only.  Only `invalid`
carries the negation of `ValidDocument`, and `nativeInvalid_no_valid` is that
transfer.
-/
import LeanLLVM.JSON.Correct
import LeanLLVM.JSON.ParseNative

namespace LeanLLVM.JSON

/-! ### The contract vocabulary -/

/-- The logical tape a packed result observes: the caller's bytes and the tokens
the records denote, in document order.  The packed buffer stays packed; a
consumer of the equality below reads `NativeTape.tokens`, not a copy. -/
def observedTape (nt : NativeTape) : Tape :=
  ⟨nt.input, nt.tokens⟩

/-- What a successful native result must be: over the caller's bytes, with the
object's size exactly the header plus one word per record, observing the
reference tape. -/
def NativeSuccessAgrees (bs : ByteArray) (nt : NativeTape) (t : Tape) : Prop :=
  nt.input = bs ∧
  nt.buffer.size = 16 + 8 * nt.count ∧
  observedTape nt = t

/-- The entry-level contract: on every byte array at `Limits.default`, the native
entry and the reference entry agree.  A success is a packed tape that agrees
with the reference tape; a refusal is the reference's error; and the two
outcome shapes cannot be mixed.  This is a hypothesis, not a theorem —
`nativeTapeRun` is `opaque` and nothing here is a fact about it. -/
def NativeParserCorrect : Prop :=
  ∀ bs : ByteArray,
    match parseBytesNativeTape Limits.default bs, parseBytes Limits.default bs with
    | .ok nt,   .ok t    => NativeSuccessAgrees bs nt t
    | .error e, .error r => e = r
    | _,        _        => False

/-! ### Success means what the reference theorem says it means -/

/-- A native success whose observed tape is the reference tape yields a valid
document and decodes to its value.  The proof is `parseRef_sound`'s success
clause applied to the observed tape; the buffer's extent and the input's
identity are what make the observation the reference's. -/
theorem nativeSuccess_valid (bs : ByteArray) (nt : NativeTape) (t : Tape)
    (href : parseBytes Limits.default bs = .ok t)
    (hagree : NativeSuccessAgrees bs nt t) :
    ∃ v : Value, ValidDocument bs v ∧ decodeTape (observedTape nt) = some v := by
  obtain ⟨_, _, htape⟩ := hagree
  rw [htape]
  exact ((parseRef_sound Limits.default bs).1 t href).2

/-- Conditional on the contract, a native success has a reference success with
the same tape, and the packed result observes that tape. -/
theorem nativeSuccess_agrees (h : NativeParserCorrect) (bs : ByteArray)
    (nt : NativeTape)
    (hok : parseBytesNativeTape Limits.default bs = .ok nt) :
    ∃ t : Tape, parseBytes Limits.default bs = .ok t ∧
      NativeSuccessAgrees bs nt t := by
  have hb := h bs
  cases hnat : parseBytesNativeTape Limits.default bs with
  | ok nt' =>
      rw [hnat] at hok
      cases hok
      rw [hnat] at hb
      cases href : parseBytes Limits.default bs with
      | ok t =>
          rw [href] at hb
          exact ⟨t, rfl, hb⟩
      | error e =>
          rw [href] at hb
          exfalso
          exact hb
  | error e =>
      rw [hnat] at hok
      cases hok

/-- The contract's success side composed with `nativeSuccess_valid`: a native
success on arbitrary bytes yields a valid document and the value the observed
tape decodes to. -/
theorem nativeSuccess_valid_of_correct (h : NativeParserCorrect) (bs : ByteArray)
    (nt : NativeTape)
    (hok : parseBytesNativeTape Limits.default bs = .ok nt) :
    ∃ v : Value, ValidDocument bs v ∧ decodeTape (observedTape nt) = some v := by
  obtain ⟨t, href, hagree⟩ := nativeSuccess_agrees h bs nt hok
  exact nativeSuccess_valid bs nt t href hagree

/-! ### Refusals are the reference's -/

/-- Conditional on the contract, a native refusal is the reference's error for
the same bytes: the replay names the reason, its payload, the offset and the
precedence between a syntax refusal and a limit outcome. -/
theorem nativeRefusal_agrees (h : NativeParserCorrect) (bs : ByteArray)
    (e : ParseError)
    (herr : parseBytesNativeTape Limits.default bs = .error e) :
    parseBytes Limits.default bs = .error e := by
  have hb := h bs
  cases hnat : parseBytesNativeTape Limits.default bs with
  | ok nt =>
      rw [hnat] at herr
      cases herr
  | error r =>
      rw [hnat] at herr
      cases herr
      rw [hnat] at hb
      cases href : parseBytes Limits.default bs with
      | ok t =>
          rw [href] at hb
          exfalso
          exact hb
      | error r' =>
          rw [href] at hb
          exact congrArg ParseResult.error hb.symm

/-- The two entries accept exactly the same bytes. -/
theorem native_ok_iff (h : NativeParserCorrect) (bs : ByteArray) :
    (∃ nt : NativeTape, parseBytesNativeTape Limits.default bs = .ok nt) ↔
    (∃ t : Tape, parseBytes Limits.default bs = .ok t) := by
  constructor
  · rintro ⟨nt, hok⟩
    obtain ⟨t, href, -⟩ := nativeSuccess_agrees h bs nt hok
    exact ⟨t, href⟩
  · rintro ⟨t, href⟩
    have hb := h bs
    cases hnat : parseBytesNativeTape Limits.default bs with
    | ok nt => exact ⟨nt, rfl⟩
    | error e =>
        rw [hnat] at hb
        rw [href] at hb
        exfalso
        exact hb

/-- The two entries refuse exactly the same bytes, with the same error. -/
theorem native_error_iff (h : NativeParserCorrect) (bs : ByteArray)
    (e : ParseError) :
    parseBytesNativeTape Limits.default bs = .error e ↔
    parseBytes Limits.default bs = .error e := by
  constructor
  · exact nativeRefusal_agrees h bs e
  · intro href
    have hb := h bs
    cases hnat : parseBytesNativeTape Limits.default bs with
    | ok nt =>
        rw [hnat] at hb
        rw [href] at hb
        exfalso
        exact hb
    | error r =>
        rw [hnat] at hb
        rw [href] at hb
        exact congrArg Except.error hb

/-- **Mixed outcomes are impossible.**  Under the contract the native entry
cannot succeed on bytes the reference refuses, nor refuse bytes the reference
accepts.  This is the contract's two cross arms, projected from its catch-all
arm as a theorem rather than left implicit in the definition. -/
theorem mixed_outcomes_impossible (h : NativeParserCorrect) (bs : ByteArray) :
    (¬ ∃ (nt : NativeTape) (e : ParseError),
        parseBytesNativeTape Limits.default bs = .ok nt ∧
        parseBytes Limits.default bs = .error e) ∧
    (¬ ∃ (e : ParseError) (t : Tape),
        parseBytesNativeTape Limits.default bs = .error e ∧
        parseBytes Limits.default bs = .ok t) := by
  constructor
  · rintro ⟨nt, e, hok, herr⟩
    have hb := h bs
    rw [hok, herr] at hb
    exact hb
  · rintro ⟨e, t, herr, hok⟩
    have hb := h bs
    rw [herr, hok] at hb
    exact hb

/-- An `invalid` refusal transfers the reference's invalidity claim: no value is a
`ValidDocument` of those bytes.  A limit refusal below carries no such claim. -/
theorem nativeInvalid_no_valid (h : NativeParserCorrect) (bs : ByteArray)
    (r : Reject)
    (herr : parseBytesNativeTape Limits.default bs = .error (.invalid r)) :
    ¬ ∃ v : Value, ValidDocument bs v := by
  have href := nativeRefusal_agrees h bs (.invalid r) herr
  exact (parseRef_sound Limits.default bs).2 r href

/-! ### Each outcome keeps its own public result -/

/-- A native `inputTooLong` is the reference's `inputTooLong`, and conversely. -/
theorem native_inputTooLong_iff (h : NativeParserCorrect) (bs : ByteArray) :
    parseBytesNativeTape Limits.default bs = .error .inputTooLong ↔
    parseBytes Limits.default bs = .error .inputTooLong :=
  native_error_iff h bs .inputTooLong

/-- A native `depthExceeded` is the reference's `depthExceeded`, and conversely. -/
theorem native_depthExceeded_iff (h : NativeParserCorrect) (bs : ByteArray) :
    parseBytesNativeTape Limits.default bs = .error .depthExceeded ↔
    parseBytes Limits.default bs = .error .depthExceeded :=
  native_error_iff h bs .depthExceeded

/-- A native `outOfCapacity` is the reference's `outOfCapacity`, and conversely. -/
theorem native_outOfCapacity_iff (h : NativeParserCorrect) (bs : ByteArray) :
    parseBytesNativeTape Limits.default bs = .error .outOfCapacity ↔
    parseBytes Limits.default bs = .error .outOfCapacity :=
  native_error_iff h bs .outOfCapacity

/-- A native `invalid r` is the reference's `invalid r`, same reason and payload,
and conversely. -/
theorem native_invalid_iff (h : NativeParserCorrect) (bs : ByteArray)
    (r : Reject) :
    parseBytesNativeTape Limits.default bs = .error (.invalid r) ↔
    parseBytes Limits.default bs = .error (.invalid r) :=
  native_error_iff h bs (.invalid r)

/-- The producer's own status word, as `producerRefusal` decodes it.  Status 1 is
the syntax refusal, whose reason, offset, found byte and literal are the
producer's; the three limit statuses are their own constructors. -/
theorem producerRefusal_invalid (reason : Nat) (offset : UInt64) (found : UInt8)
    (lit : Nat) :
    producerRefusal 1 reason offset found lit
      = .invalid (rejectOfWord reason offset found lit) := rfl

/-- Status 2 is `inputTooLong`. -/
theorem producerRefusal_inputTooLong (reason : Nat) (offset : UInt64)
    (found : UInt8) (lit : Nat) :
    producerRefusal 2 reason offset found lit = .inputTooLong := rfl

/-- Status 3 is `depthExceeded`. -/
theorem producerRefusal_depthExceeded (reason : Nat) (offset : UInt64)
    (found : UInt8) (lit : Nat) :
    producerRefusal 3 reason offset found lit = .depthExceeded := rfl

/-- Every other status is `outOfCapacity`.  The hypotheses admit status 0 and 5,
which the adapter never passes here: 0 is consumed before the call, and 5
(`TAPE_STATUS_NO_MEMORY`) panics rather than being mapped to an outcome, so this
is the whole remaining mapping. -/
theorem producerRefusal_outOfCapacity (status reason : Nat) (offset : UInt64)
    (found : UInt8) (lit : Nat)
    (h1 : status ≠ 1) (h2 : status ≠ 2) (h3 : status ≠ 3) :
    producerRefusal status reason offset found lit = .outOfCapacity := by
  unfold producerRefusal
  split
  · exfalso
    exact h1 rfl
  · exfalso
    exact h2 rfl
  · exfalso
    exact h3 rfl
  · rfl

/-- The three limits are pairwise distinct constructors, and none of them is the
syntax rejection (`limitOutcome_ne_invalid`). -/
theorem limitOutcomes_distinct :
    ParseError.inputTooLong ≠ .depthExceeded ∧
    ParseError.inputTooLong ≠ .outOfCapacity ∧
    ParseError.depthExceeded ≠ .outOfCapacity := by
  decide

/-- No limit outcome is a syntax rejection. -/
theorem limitOutcome_ne_invalid (e : ParseError) (hlim : e = .inputTooLong ∨
    e = .depthExceeded ∨ e = .outOfCapacity) (r : Reject) :
    e ≠ .invalid r := by
  rcases hlim with h | h | h <;> rw [h] <;> intro heq <;> cases heq

/-! ### Axiom pins

Each pin is the footprint the module has today, copied from `#print axioms`; a
proof that grows one fails its guard.  The module's ceiling is
`[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'LeanLLVM.JSON.nativeSuccess_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeSuccess_valid

/-- info: 'LeanLLVM.JSON.nativeSuccess_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeSuccess_agrees

/-- info: 'LeanLLVM.JSON.nativeSuccess_valid_of_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeSuccess_valid_of_correct

/-- info: 'LeanLLVM.JSON.nativeRefusal_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeRefusal_agrees

/-- info: 'LeanLLVM.JSON.native_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms native_ok_iff

/-- info: 'LeanLLVM.JSON.native_error_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms native_error_iff

/-- info: 'LeanLLVM.JSON.mixed_outcomes_impossible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixed_outcomes_impossible

/-- info: 'LeanLLVM.JSON.nativeInvalid_no_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeInvalid_no_valid

/-- info: 'LeanLLVM.JSON.native_inputTooLong_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms native_inputTooLong_iff

/-- info: 'LeanLLVM.JSON.native_depthExceeded_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms native_depthExceeded_iff

/-- info: 'LeanLLVM.JSON.native_outOfCapacity_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms native_outOfCapacity_iff

/-- info: 'LeanLLVM.JSON.native_invalid_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms native_invalid_iff

/-- info: 'LeanLLVM.JSON.producerRefusal_invalid' does not depend on any axioms -/
#guard_msgs in
#print axioms producerRefusal_invalid

/-- info: 'LeanLLVM.JSON.producerRefusal_inputTooLong' does not depend on any axioms -/
#guard_msgs in
#print axioms producerRefusal_inputTooLong

/-- info: 'LeanLLVM.JSON.producerRefusal_depthExceeded' does not depend on any axioms -/
#guard_msgs in
#print axioms producerRefusal_depthExceeded

/-- info: 'LeanLLVM.JSON.producerRefusal_outOfCapacity' does not depend on any axioms -/
#guard_msgs in
#print axioms producerRefusal_outOfCapacity

/-- info: 'LeanLLVM.JSON.limitOutcomes_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms limitOutcomes_distinct

/-- info: 'LeanLLVM.JSON.limitOutcome_ne_invalid' does not depend on any axioms -/
#guard_msgs in
#print axioms limitOutcome_ne_invalid

end LeanLLVM.JSON
