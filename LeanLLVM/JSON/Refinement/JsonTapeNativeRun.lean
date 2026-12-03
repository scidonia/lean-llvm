/-
The extern call's relation, from its named premises.

`NativeRunRefines` (`NativeEntry.lean`) states three things of the object
`leanllvm_json_tape_native` returns: its packed header and extent, its record
tail, and the adapter's range.  The adapter is `nativeTapeRun`, an `@[extern]`
with no Lean body, so nothing about the object's bytes is a theorem inside Lean;
the relation is a statement about an object no Lean term produces.  This module
splits the relation into premises that are separately meaningful, proves what is
provable, and derives the relation from them:

* `NativeABI` is the adapter's packing, read at `packedOutcome`: on an
  acceptance the object is a `NativeWords`-shaped record stream with a zeroed
  reason/found/literal/offset header; on a refusal it is the header alone.  It
  never mentions `producer`.
* `NativeCRefines` is the C walk's equality with the producer model: the
  object's own decoded outcome is `producer`'s outcome for the same bytes.  It
  never mentions `PackedResult`, `NativeWords`, an extent equation, or
  `FastPath`.
* `FastPath` is the adapter's range, and at `Limits.default` it is the theorem
  `fastPath_default`, not a premise.

`NativeRunTrust` names the three facts accepted on trust, one field each: the
ABI, the compiled C walk's implementation of the model
(`CompiledWalkImplementsModel`), and the emitted body's artifact relation
(`FlatValidateBodyArtifact`).  The runtime and ownership facts of the
`@[extern]` and its source-to-object link are documented at `nativeTapeRun`
(`ParseNative.lean`) and `NativeRunRefines` (`NativeEntry.lean`); the bundle
names the three propositions this module consumes.  The algorithmic facts stay
theorems and enter only as proof terms: the body check is
`flatValidateBody_refines_proof`
(`JsonTapeValidateLoopRun.lean`), applied in `nativeCRefines_of_trust`; the
producer's agreement with the reference is `producerSound`, consumed inside
`nativeParserCorrect_of_sound`; the range is `fastPath_default`, consumed in
`nativeRunRefines_default`.  `nativeParserCorrect_of_trust` completes the
derivation: the entry's contract `NativeParserCorrect` follows from
`NativeRunTrust Limits.default emit` alone.

`flatValidateBody_refines_emitted` (`JsonTapeValidateLoopRun.lean`) is the
emitted body's run under the artifact relation; it is cited as the statement
that premise turns into an emitted run.  It is not applied here: applying it
needs a Lean model of the C walk's staging memory, which this module does not
have, and that application is exactly what the compiled-walk premise
`CompiledWalkImplementsModel` names.

The shipped read frame (`ShippedReadFrame`, `NativeEntry.lean`) is the walk's
input-memory relation: reads at `[0, input.size)` are the caller's bytes, and
the sentinel position `input.size` is compared with the document's length and
never loaded (`shippedSentinel_outside`).  `shippedFrame_bounded` states that
bound for a frame.  It is not a premise of the reduction, and no proof in this
module consumes it: the reduction reads the packed object and the producer
model, neither of which mentions memory, and `ShippedReadFrame` is satisfied by
the input's own bytes (`input.data.toList`), so a `NativeABI` field carrying it
would add no content.  The frame belongs to the compiled-walk trust
`CompiledWalkImplementsModel`; a walk model would be needed to make it a
hypothesis of `NativeCRefines`.

`nativeInputBound_lt_field` (`NativeEntry.lean`) is the same kind of context
fact: the adapter's input bound sits below the record codec's thirty-bit span
field.  It constrains the walk's offsets, and no equation here needs it: the
packed object's extent is `tapeHeaderBytes + tapeRecordBytes * count` for the
producer's count, and the ABI's shape premise is `NativeWords`, not an
offset-fit constraint.  No restatement of it is added.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.Refinement.NativeEntry
import LeanLLVM.JSON.Refinement.NativeContract
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonTapeValidateIR
import LeanLLVM.JSON.Refinement.JsonTapeValidateBodyIR
import LeanLLVM.JSON.Refinement.JsonTapeValidateLoopRun

set_option autoImplicit false

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonTapeValidateIR
open LeanLLVM.Refinement.JsonTapeValidateBodyIR
open LeanLLVM.Refinement.JsonTapeValidateLoopRun

/-! ### The object's own outcome -/

/-- The packed object's outcome, read from its header and records without the
reference replay: a success's words are the counted tail
`(size - 16) / 8` records at `16 + 8 * i`, and a refusal's fields are the
header's own bytes.  This is the observation `NativeABI` is stated at. -/
def packedOutcome (out : ByteArray) : POut :=
  match statusOf out with
  | 0 =>
      .ok ((List.range ((out.size - tapeHeaderBytes) / tapeRecordBytes)).map
        (fun i => readWord out (recordOffset i)))
  | status =>
      .refused
        { status := status
          reason := reasonOf out
          offset := (offsetOf out).toNat
          found := (foundOf out).toNat
          lit := litOf out
          count := (out.size - tapeHeaderBytes) / tapeRecordBytes }

/-- Record `i` of the object is the `i`-th word of the record list. -/
theorem word_eq_of_words {input out : ByteArray} {ws : List UInt64}
    (hwords : NativeWords ⟨input, out, ws.length⟩ ws) {i : Nat}
    (hi : i < ws.length) :
    readWord out (recordOffset i) = ws[i]'hi := by
  have h := hwords.words_eq i hi
  simpa only [NativeTape.word] using h

/-- **The extent from the codec.**  `NativeWords.decode` supplies
`out.size = recordOffset count`, and `recordOffset_eq` supplies
`16 + 8 * count`; the count is the record list's length.  The statement takes no
extent equation as a hypothesis: the extent is derived, and the five header
fields come from the object's own bytes. -/
theorem packedResult_of_words {input out : ByteArray} {ws : List UInt64}
    (hwords : NativeWords ⟨input, out, ws.length⟩ ws)
    (hstatus : statusOf out = 0) (hreason : reasonOf out = 0)
    (hfound : foundOf out = 0) (hlit : litOf out = 0) (hoffset : offsetOf out = 0) :
    PackedResult out (producerHead (.ok ws)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show out.size = tapeHeaderBytes + tapeRecordBytes * ws.length
    rw [(NativeWords.decode hwords).2.1, hwords.count_eq, recordOffset_eq]
  · show statusOf out = 0
    exact hstatus
  · show reasonOf out = 0
    exact hreason
  · show foundOf out = UInt8.ofNat (0 : Nat)
    rw [hfound]; rfl
  · show litOf out = 0
    exact hlit
  · show offsetOf out = (0 : Nat).toUInt64
    rw [hoffset]; rfl

/-- **The header-only refusal.**  The outcome's fields are the header's by
`packedOutcome`, and the ABI's size premise makes the record count zero, so the
extent is the header alone. -/
theorem packedResult_of_refused {out : ByteArray} {r : PRefusal}
    (hout : packedOutcome out = .refused r)
    (hsize : out.size = tapeHeaderBytes) :
    PackedResult out (producerHead (.refused r)) := by
  unfold packedOutcome at hout
  split at hout
  · cases hout
  · rename_i status
    injection hout with hr
    subst hr
    have hcount : (out.size - tapeHeaderBytes) / tapeRecordBytes = 0 := by
      rw [hsize, Nat.sub_self]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show out.size = tapeHeaderBytes + tapeRecordBytes *
        ((out.size - tapeHeaderBytes) / tapeRecordBytes)
      rw [hcount, Nat.mul_zero, Nat.add_zero, hsize]
    · show statusOf out = statusOf out
      rfl
    · show reasonOf out = reasonOf out
      rfl
    · show foundOf out = UInt8.ofNat (foundOf out).toNat
      exact UInt8.ofNat_toNat.symm
    · show litOf out = litOf out
      rfl
    · show offsetOf out = (offsetOf out).toNat.toUInt64
      exact UInt64.ofNat_toNat.symm

/-! ### The named premises -/

/-- The ABI contract: the adapter's packing, independent of the producer.  On an
acceptance the object is a `NativeWords` record stream with zero
reason/found/literal/offset header bytes; on a refusal it is the header alone.
Every clause is a property of the returned object and its input. -/
structure NativeABI (l : Limits) : Prop where
  /-- An acceptance's tail holds the reported words, with a zeroed
  reason/found/literal/offset header. -/
  ok : ∀ (input : ByteArray) (ws : List UInt64),
    packedOutcome (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64) = .ok ws →
    NativeWords
      ⟨input,
        nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
          l.maxTokens.toUInt64,
        ws.length⟩ ws ∧
    reasonOf (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64) = 0 ∧
    foundOf (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64) = 0 ∧
    litOf (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64) = 0 ∧
    offsetOf (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64) = 0
  /-- A refusal returns the header-only allocation, with no records. -/
  refused : ∀ (input : ByteArray) (r : PRefusal),
    packedOutcome (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64) = .refused r →
    (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64).size = tapeHeaderBytes

/-- The C refinement: the extern's own decoded outcome is the producer model's
outcome for the same bytes. -/
def NativeCRefines (l : Limits) : Prop :=
  ∀ input : ByteArray,
    packedOutcome (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
      l.maxTokens.toUInt64) = producer l input.data.toList

/-- The compiled C walk's implementation of the model.  The flat walk's control
flow, grammar and record emission are the C translation unit's, and this is the
same compiler/runtime trust as the `@[extern]` object: it is not an algorithmic
refinement, and no theorem here proves it.  The validate-only body's check is
the one part the tree proves (`flatValidateBody_refines_proof`); that
theorem is this premise's antecedent, not its conclusion. -/
def CompiledWalkImplementsModel (l : Limits) (emit : Function) : Prop :=
  FlatValidateBodyArtifact emit → flatValidateBody_refines → NativeCRefines l

/-- The trust boundary: three named trust assumptions — `abi` the adapter's
packing, `compiledWalk` the compiled C walk's implementation of the model,
`artifact` the compiler/capture relation.  Each field is a proposition over the
returned object or the emitted function; none is vacuous and none carries the
reduction's conclusion.  The algorithmic facts (`producerSound`,
`flatValidateBody_refines_proof`) are theorems, and neither is a field. -/
structure NativeRunTrust (l : Limits) (emit : Function) : Prop where
  /-- The adapter's packing. -/
  abi : NativeABI l
  /-- The compiled C walk's implementation of the model. -/
  compiledWalk : CompiledWalkImplementsModel l emit
  /-- The emitted body's relation to the pinned body. -/
  artifact : FlatValidateBodyArtifact emit

/-! ### The reduction and the entry's contract -/

/-- **The C refinement from the trust bundle.**  The body half is the proved
`flatValidateBody_refines_proof`, consumed here as a proof term.
`flatValidateBody_refines_proof` supplies the body-check half; the walk's
remaining control flow and record emission are the compiled C's, named in
`compiledWalk`. This theorem does not prove the C walk's algorithmic
equality. -/
theorem nativeCRefines_of_trust {l : Limits} {emit : Function}
    (h : NativeRunTrust l emit) : NativeCRefines l :=
  h.compiledWalk h.artifact flatValidateBody_refines_proof

/-- **The reduction.**  The header and record fields come from the C refinement
and the ABI; the range is the separate premise.  Neither premise mentions the
other's vocabulary; the reduced relation appears only as the conclusion. -/
theorem nativeRunRefines_of_abi_and_c (l : Limits)
    (hA : NativeABI l) (hC : NativeCRefines l)
    (hrange : ∀ input : ByteArray, FastPath l input) :
    NativeRunRefines l := by
  refine ⟨?_, ?_, hrange⟩
  · intro input
    let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
      l.maxTokens.toUInt64
    have hc := hC input
    cases hp : packedOutcome out with
    | ok ws =>
        have hprod : producer l input.data.toList = .ok ws := by
          rw [← hc]; exact hp
        obtain ⟨hwords, hreason, hfound, hlit, hoffset⟩ := hA.ok input ws hp
        have hstatus : statusOf out = 0 := by
          cases hs : statusOf out with
          | zero => rfl
          | succ n =>
              rw [packedOutcome, hs] at hp
              cases hp
        show PackedResult out (producerHead (producer l input.data.toList))
        rw [hprod]
        exact packedResult_of_words hwords hstatus hreason hfound hlit hoffset
    | refused r =>
        have hprod : producer l input.data.toList = .refused r := by
          rw [← hc]; exact hp
        have hsize := hA.refused input r hp
        show PackedResult out (producerHead (producer l input.data.toList))
        rw [hprod]
        exact packedResult_of_refused hp hsize
  · intro input ws hp
    let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
      l.maxTokens.toUInt64
    have hc := hC input
    have hpo : packedOutcome out = .ok ws := by
      rw [hc]; exact hp
    obtain ⟨hwords, -⟩ := hA.ok input ws hpo
    intro i hi
    exact word_eq_of_words hwords hi

/-- **The reduction at the named trust bundle.** -/
theorem nativeRunRefines_of_trust (l : Limits) {emit : Function}
    (h : NativeRunTrust l emit)
    (hrange : ∀ input : ByteArray, FastPath l input) :
    NativeRunRefines l :=
  nativeRunRefines_of_abi_and_c l h.abi (nativeCRefines_of_trust h) hrange

/-- At `Limits.default` the range is the proved `fastPath_default`, so the trust
bundle alone gives the relation. -/
theorem nativeRunRefines_default {emit : Function}
    (h : NativeRunTrust Limits.default emit) :
    NativeRunRefines Limits.default :=
  nativeRunRefines_of_trust Limits.default h fastPath_default

/-- **The entry's contract from the trust bundle.**
`nativeParserCorrect_of_sound` supplies the entry's contract from the relation
alone, with `producerSound` proved inside it; the relation comes from
`nativeRunRefines_default`, whose range premise is `fastPath_default`.  The
remaining premise is exactly the trust bundle. -/
theorem nativeParserCorrect_of_trust {emit : Function}
    (h : NativeRunTrust Limits.default emit) : NativeParserCorrect :=
  nativeParserCorrect_of_sound (nativeRunRefines_default h)

/-- The shipped frame's caller equality and the sentinel position's absence from
the read set, together.  The sentinel position `input.size` is the one the six
end-of-input states compare with the document's length; `shippedSentinel_outside`
says it is not among the indices read. -/
theorem shippedFrame_bounded (input : ByteArray) (mem : List UInt8)
    (h : ShippedReadFrame input mem) :
    (∀ i : Nat, i < input.size → mem.getD i 0 = input.get! i) ∧
      input.size ∉ List.range input.size :=
  ⟨h.caller, shippedSentinel_outside input⟩

/-- The compiler premise at the pinned body: parameters, entry block and step
are equal reflexively, so `FlatValidateBodyArtifact flatValidateBodyBody` is
inhabited. -/
theorem flatValidateBodyArtifact_self :
    FlatValidateBodyArtifact flatValidateBodyBody :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-! ### Witnesses -/

-- A status-0, 16-byte object has count zero and no records.
#guard (match packedOutcome (ByteString.literal
          [0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0]) with
        | .ok [] => true | _ => false)

-- A status-1, 16-byte object is a refusal whose status byte is one.
#guard (match packedOutcome (ByteString.literal
          [1,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0]) with
        | .refused r => decide (r.status = 1) | _ => false)

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.JSON.Refinement.word_eq_of_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms word_eq_of_words

/-- info: 'LeanLLVM.JSON.Refinement.packedResult_of_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packedResult_of_words

/-- info: 'LeanLLVM.JSON.Refinement.packedResult_of_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packedResult_of_refused

/-- info: 'LeanLLVM.JSON.Refinement.nativeCRefines_of_trust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeCRefines_of_trust

/-- info: 'LeanLLVM.JSON.Refinement.nativeRunRefines_of_abi_and_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeRunRefines_of_abi_and_c

/-- info: 'LeanLLVM.JSON.Refinement.nativeRunRefines_of_trust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeRunRefines_of_trust

/-- info: 'LeanLLVM.JSON.Refinement.nativeRunRefines_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeRunRefines_default

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_of_trust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrect_of_trust

/-- info: 'LeanLLVM.JSON.Refinement.shippedFrame_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shippedFrame_bounded

/-- info: 'LeanLLVM.JSON.Refinement.flatValidateBodyArtifact_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBodyArtifact_self

end LeanLLVM.JSON.Refinement
