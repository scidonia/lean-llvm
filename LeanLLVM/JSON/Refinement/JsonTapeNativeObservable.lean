/-
The native entry's trust surface, reduced to the observations the packed object
exposes at the contract boundary.

`NativeRunTrust` (`JsonTapeNativeRun.lean`) bundles three assumptions about the
C source and its packing: `NativeABI`, `CompiledWalkImplementsModel`, and
`FlatValidateBodyArtifact`.  What the entry's contract actually reads from the
object `leanllvm_json_tape_native` returns is narrower: on an acceptance, the
status word is zero, the extent is the header plus one word per record, and the
record tail's token view is the producer's records; on a refusal, the status
word is non-zero, and `decodeNativeOut` replays the reference for the error.

`NativeRunObservable` names exactly those observations at the entry's run
function, and the bundle `NativeRunObservableFor` states them of any run function
of the entry's type, so the IR run is checked against the same contract.  It
mentions neither
`emit`, nor `NativeWords`, nor `PackedResult`, nor any header byte other than
status, nor the refusal's allocation shape.  The old bundle implies it
(`nativeRunObservable_of_trust`), and it implies the entry's contract
(`nativeParserCorrect_of_observable`) given the producer's agreement with the
reference, which is a theorem at `Limits.default` (`producerSound`).

The token view is how the contract observes the record tail, and this module
makes no words-from-tokens claim.  `NativeParserCorrect` reads the packed object
through `observedTape` (tokens), `buffer.size` and `count` only, so the record
words themselves are not recovered here.  `recordToken` is not injective: the
decoder maps the null kind 6 and every kind at least 11 to `.null` at the word's
own span (`recordToken_eq_null_of_eleven_le`), so `recordToken 6 =
recordToken 11`.  The accept clause constrains the object's tokens, not its
record kinds, so this is live there: an object word of kind 11 at a producer
kind-6 word's span has the producer's token and a different word.  The exact
record-word equality of `NativeCRefines` is therefore genuinely dropped, not
renamed, and no words-from-tokens recovery is claimed.  What the reduction drops
on an acceptance is that word equality together with `NativeABI`'s
header-zeroing equality (`reasonOf`, `foundOf`, `litOf`, `offsetOf`); on a
refusal it drops the reason, offset, found and literal agreement and the
header-only allocation shape.  A consumer that needs raw record words must
return to `NativeRunRefines`.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.Refinement.NativeContract
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.NativeEntry
import LeanLLVM.JSON.Refinement.JsonTapeNativeRun

set_option autoImplicit false

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement

/-! ### The reduced bundle -/

/-- The observation-reduced bundle of one run function: what the entry observes of
the packed object.  On a producer acceptance the object's status word is zero, its
extent is the header plus one word per record, and the record tail's token view
is the producer's records; on a producer refusal only the status word's
non-zero-ness is observed, because `decodeNativeOut` replays the reference and
returns the reference's error.  The run function is a parameter so the same
observations are stated of the native entry and of the packing composition. -/
structure NativeRunObservableFor
    (run : ByteArray → UInt64 → UInt64 → UInt64 → ByteArray) (l : Limits) : Prop where
  ok : ∀ (input : ByteArray) (ws : List UInt64),
    producer l input.data.toList = .ok ws →
    statusOf (run input l.maxInput.toUInt64 l.maxDepth.toUInt64 l.maxTokens.toUInt64) = 0 ∧
      (run input l.maxInput.toUInt64 l.maxDepth.toUInt64 l.maxTokens.toUInt64).size =
        tapeHeaderBytes + tapeRecordBytes * ws.length ∧
      NativeTape.tokens
        ⟨input,
          run input l.maxInput.toUInt64 l.maxDepth.toUInt64 l.maxTokens.toUInt64,
          ws.length⟩ = ws.map recordToken
  refused : ∀ (input : ByteArray) (r : PRefusal),
    producer l input.data.toList = .refused r →
    statusOf (run input l.maxInput.toUInt64 l.maxDepth.toUInt64 l.maxTokens.toUInt64) ≠ 0

/-- The entry's instance of the bundle: the observations at the native entry's own
run function. -/
abbrev NativeRunObservable (l : Limits) : Prop := NativeRunObservableFor nativeTapeRun l

/-! ### The packed outcome's status word -/

/-- An acceptance's status word is zero: the packed outcome's `.ok` branch is
taken only when the status byte reads zero. -/
theorem statusOf_eq_zero_of_packedOutcome_ok {out : ByteArray} {ws : List UInt64}
    (h : packedOutcome out = .ok ws) : statusOf out = 0 := by
  cases hs : statusOf out with
  | zero => rfl
  | succ n =>
      unfold packedOutcome at h
      rw [hs] at h
      cases h

/-- A refusal's status word is non-zero: the packed outcome's `.refused` branch
is taken only when the status byte reads non-zero. -/
theorem statusOf_ne_zero_of_packedOutcome_refused {out : ByteArray} {r : PRefusal}
    (h : packedOutcome out = .refused r) : statusOf out ≠ 0 := by
  intro hz
  unfold packedOutcome at h
  rw [hz] at h
  cases h

/-- A buffer shaped as a packed tape's words yields the observable acceptance
triple: the status word, the header-plus-records extent, and the record tail's
token view. -/
theorem observable_ok_of_words {input : ByteArray} {out : ByteArray} {ws : List UInt64}
    (hwords : NativeWords ⟨input, out, ws.length⟩ ws)
    (hstatus : statusOf out = 0) :
    statusOf out = 0 ∧
      out.size = tapeHeaderBytes + tapeRecordBytes * ws.length ∧
      NativeTape.tokens ⟨input, out, ws.length⟩ = ws.map recordToken := by
  refine ⟨hstatus, ?_, ?_⟩
  · simpa [tapeHeaderBytes, tapeRecordBytes] using hwords.extent
  · simpa using hwords.tokens_eq

/-! ### The old trust implies the reduced bundle -/

/-- The accepted trust bundle implies the observable one.  An acceptance reads
the packed outcome's status and the ABI's word shape; a refusal reads only the
status word, because the replay supplies the reference's error.  `NativeABI`'s
refusal allocation shape is not consumed. -/
theorem nativeRunObservable_of_trust {l : Limits} {emit : Function}
    (h : NativeRunTrust l emit) : NativeRunObservable l := by
  have hC : NativeCRefines l := nativeCRefines_of_trust h
  refine ⟨?_, ?_⟩
  · intro input ws hprod
    let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
      l.maxTokens.toUInt64
    have hp : packedOutcome out = .ok ws := by
      rw [show packedOutcome out = producer l input.data.toList from hC input]
      exact hprod
    obtain ⟨hwords, -, -, -, -⟩ := h.abi.ok input ws hp
    exact observable_ok_of_words hwords (statusOf_eq_zero_of_packedOutcome_ok hp)
  · intro input r hprod
    let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
      l.maxTokens.toUInt64
    have hp : packedOutcome out = .refused r := by
      rw [show packedOutcome out = producer l input.data.toList from hC input]
      exact hprod
    exact statusOf_ne_zero_of_packedOutcome_refused hp

/-! ### The entry contract from the reduced bundle -/

/-- The entry's contract at a limit tuple follows from the observable bundle and
the producer's agreement with the reference.  A producer acceptance supplies the
status, extent and token view; a producer refusal supplies a non-zero status,
and the reference replay supplies the error.  `ProducerSound.decides` is what
makes the replay total on producer refusals. -/
theorem nativeParserCorrectAt_of_observable (l : Limits) (h : NativeRunObservable l)
    (hs : ProducerSound l) : NativeParserCorrectAt l := by
  intro input
  let bs := input.data.toList
  have hlit : ByteString.literal bs = input := ByteString.literal_data_toList input
  cases hp : producer l input.data.toList with
  | ok ws =>
      let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64
      have hlitp : producer l bs = .ok ws := by simpa [bs] using hp
      obtain ⟨hstatus, hext, htok⟩ := h.ok input ws hp
      have hcnt : (out.size - 16) / 8 = ws.length := by
        rw [show out.size = 16 + 8 * ws.length by
          simpa [out, tapeHeaderBytes, tapeRecordBytes] using hext,
          Nat.add_sub_cancel_left]
        rw [Nat.mul_div_cancel_left]
        decide
      have hdec : parseBytesNativeTape l input =
          .ok { input := input, buffer := out, count := ws.length } := by
        rw [show parseBytesNativeTape l input = decodeNativeOut l input out from rfl,
          decodeNativeOut_unfold, hstatus, hcnt]
        rfl
      obtain ⟨t, href⟩ := (hs.decides bs).1 ⟨ws, hlitp⟩
      have href' : parseBytes l input = .ok t := by
        rw [← hlit]
        exact href
      rw [hdec, href']
      refine ⟨rfl, ?_, ?_⟩
      · show out.size = 16 + 8 * ws.length
        simpa [out, tapeHeaderBytes, tapeRecordBytes] using hext
      · cases t with
        | mk tin ttok =>
            have htin : tin = input := by
              have hsnd := (parseRef_sound l (ByteString.literal bs)).1 ⟨tin, ttok⟩ href
              rw [hlit] at hsnd
              exact hsnd.1
            have htoks : ttok = ws.map recordToken := by
              simpa using hs.tokens bs ws hlitp ⟨tin, ttok⟩ href
            simp only [out, observedTape, htok, htoks, htin]
  | refused r =>
      let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64
      have hno : ¬ ∃ t : Tape, parseBytes l (ByteString.literal bs) = .ok t := by
        rintro ⟨t, hok⟩
        obtain ⟨ws, hp'⟩ := (hs.decides bs).2 ⟨t, hok⟩
        rw [show producer l bs = .refused r from by simpa [bs] using hp] at hp'
        cases hp'
      obtain ⟨e, he⟩ : ∃ e : ParseError,
          parseBytes l (ByteString.literal bs) = .error e := by
        cases hh : parseBytes l (ByteString.literal bs) with
        | ok t => exact absurd ⟨t, hh⟩ hno
        | error e => exact ⟨e, rfl⟩
      have he' : parseBytes l input = .error e := by
        rw [← hlit]
        exact he
      have hstatus : statusOf out ≠ 0 := h.refused input r hp
      have hdec : parseBytesNativeTape l input = .error e := by
        rw [show parseBytesNativeTape l input = decodeNativeOut l input out from rfl,
          decodeNativeOut_replays_reference l input out e hstatus he']
      rw [hdec, he']

/-- The entry-level contract at the default limits, from the observable bundle
alone: the producer's agreement with the reference is the theorem
`producerSound` there. -/
theorem nativeParserCorrect_of_observable (h : NativeRunObservable Limits.default) :
    NativeParserCorrect := by
  rw [nativeParserCorrect_eq]
  exact nativeParserCorrectAt_of_observable Limits.default h producerSound

/-- The accepted trust bundle still yields the entry-level contract along the
reduced path: the reduction loses no conclusion. -/
theorem nativeParserCorrect_of_trust_observable {emit : Function}
    (h : NativeRunTrust Limits.default emit) : NativeParserCorrect :=
  nativeParserCorrect_of_observable (nativeRunObservable_of_trust h)

/-! ### The decoder's out-of-range fallback -/

/-- Every record word whose kind field is at least eleven decodes to `null` at
its own span: the grammar's eleven kinds are the only tags the decoder names,
and a larger tag falls to the shared default.  The null kind 6 decodes to
`.null` at the word's span too, so `recordToken 6 = recordToken 11`; the accept
clause constrains the object's tokens and not its record kinds, so an object
word may differ from the producer's word while exposing the same token.  The
exact record-word equality is therefore dropped, not renamed. -/
theorem recordToken_eq_null_of_eleven_le {w : UInt64} (h : 11 ≤ recKind w) :
    recordToken w = .null ⟨recStart w, recStop w⟩ := by
  unfold recordToken
  split <;> first | omega | rfl

/-! ### Witnesses -/

-- Two distinct words whose kind is outside the producer's range share one token:
-- eleven and twelve both decode to `null` at the span their own fields give.
#guard (decide (recordToken (11 : UInt64) = recordToken (12 : UInt64) ∧ (11 : UInt64) ≠ 12))

-- The producer's null word (kind 6) and an out-of-kind word (kind 11) share one
-- token at the word's own span: the accept clause constrains tokens, not kinds,
-- so this is the live pair.
#guard (decide (recordToken (6 : UInt64) = recordToken (11 : UInt64) ∧ (6 : UInt64) ≠ 11))

-- The acceptance clause's shape on a concrete object: status zero, the extent
-- `16 + 8 * 1`, and the single record (tag 9, a number) as the token view.
#guard
  (let out := ByteString.literal
      [0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 9,0,0,0,0,0,0,0]
   decide (statusOf out = 0 ∧
     out.size = tapeHeaderBytes + tapeRecordBytes * 1 ∧
     (NativeTape.tokens ⟨ByteString.literal [0x5B], out, 1⟩).map Token.tag = [9]))

-- The refusal clause observes only the status byte, and a status-one object is
-- a refusal whatever its other header bytes hold.
#guard
  (decide (statusOf (ByteString.literal
      [1,0,0,0,0,0,0,7,0, 0,0,0,0,0,0,0,0]) ≠ 0))

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.JSON.Refinement.statusOf_eq_zero_of_packedOutcome_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms statusOf_eq_zero_of_packedOutcome_ok

/-- info: 'LeanLLVM.JSON.Refinement.statusOf_ne_zero_of_packedOutcome_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms statusOf_ne_zero_of_packedOutcome_refused

/-- info: 'LeanLLVM.JSON.Refinement.observable_ok_of_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms observable_ok_of_words

/-- info: 'LeanLLVM.JSON.Refinement.nativeRunObservable_of_trust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeRunObservable_of_trust

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrectAt_of_observable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrectAt_of_observable

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_of_observable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrect_of_observable

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_of_trust_observable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeParserCorrect_of_trust_observable

/-- info: 'LeanLLVM.JSON.Refinement.recordToken_eq_null_of_eleven_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recordToken_eq_null_of_eleven_le

end LeanLLVM.JSON.Refinement
