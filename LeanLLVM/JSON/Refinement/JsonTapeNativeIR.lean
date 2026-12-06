/-
The proof-visible native entry: the producer's outcome packed into the object
the contract reads, and the one premise relating it to the extern.

`nativeTapeRun` (`ParseNative.lean`) is a definition whose body is the opaque
extern `nativeTapeRunNative`.  The composition below is the same entry computed
in Lean: `producer` stages and walks the document, `producerOfOutcome` gives its
outcome the adapter's producer record, and `packedObject` writes the two header
words and the records in the ABI's byte layout.  `nativeRunObservableIR` proves
the observation-reduced bundle at that composition, and `nativeParserCorrect_IR`
reaches the entry contract through `nativeParserCorrect_of_observable`.

`nativeTapeRunBridge` is the single premise tying the extern to this composition.
It is a definition, not an axiom: it has no Lean inhabitant, and the new route
consumes nothing else.
-/
import LeanLLVM.JSON.Refinement.JsonTapeNativeObservable
import LeanLLVM.JSON.Refinement.JsonTapeAbiIR
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonTapeOutcome
import LeanLLVM.JSON.Refinement.JsonTapeNativeRun

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement

/-! ### The composition -/

/-- The limit tuple a `UInt64` word triple denotes. -/
def limitsOfWord (maxInput maxDepth maxTokens : UInt64) : Limits :=
  { maxInput := maxInput.toNat, maxDepth := maxDepth.toNat, maxTokens := maxTokens.toNat }

/-- The producer's outcome as the adapter's producer record. -/
def producerOfOutcome : POut → AbiProducer
  | .ok ws => { status := statusOk, reason := 0, found := 0, lit := 0,
                offset := 0, count := ws.length, records := ws }
  | .refused r => { status := r.status, reason := r.reason, found := r.found,
                    lit := r.lit, offset := r.offset, count := r.count, records := [] }

/-- The packed object: the header word, the offset word and the flattened records. -/
def packedObject (P : AbiProducer) : ByteArray :=
  ByteString.literal
    (natToBytes (packHeader P.status P.reason P.found P.lit) 8 ++
      natToBytes P.offset 8 ++ (P.records.map (fun w => natToBytes w.toNat 8)).flatten)

/-- **The IR-level entry.**  The packed object of the producer's outcome at the
word tuple's limits. -/
def nativeTapeRunIR (input : ByteArray) (maxInput maxDepth maxTokens : UInt64) :
    ByteArray :=
  packedObject
    (producerOfOutcome (producer (limitsOfWord maxInput maxDepth maxTokens) input.data.toList))

/-- The gate's input-too-long refusal word at a length. -/
def gateRefusal (n : Nat) : PRefusal :=
  { status := statusInputTooLong, reason := 0, offset := n }

/-- The single premise relating the extern to the IR composition. -/
def nativeTapeRunBridge : Prop :=
  ∀ (input : ByteArray) (maxInput maxDepth maxTokens : UInt64),
    nativeTapeRun input maxInput maxDepth maxTokens =
      nativeTapeRunIR input maxInput maxDepth maxTokens

/-! ### The packed object's words -/

/-- The flattened record words are eight bytes each. -/
private theorem sum_map_natToBytes (ws : List UInt64) :
    ((ws.map (fun w => natToBytes w.toNat 8)).flatten).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, natToBytes_length, ih,
        List.length_cons]
      omega

/-- Every packed object is two header words plus one word per record. -/
theorem packedObject_size (P : AbiProducer) :
    (packedObject P).size = 16 + 8 * P.records.length := by
  unfold packedObject
  rw [ByteString.size_literal, List.length_append, List.length_append,
    natToBytes_length, natToBytes_length, sum_map_natToBytes]

/-- A packed object with a matching count is a `NativeWords` buffer of its records. -/
theorem packedObject_nativeWords (P : AbiProducer) (input : ByteArray)
    (hcount : P.count = P.records.length) :
    NativeWords ⟨input, packedObject P, P.count⟩ P.records := by
  refine ⟨hcount, ?_, ?_⟩
  · rw [packedObject_size, ← hcount]
  · intro i hi
    unfold NativeTape.word packedObject
    rw [show recordOffset i = 16 + 8 * i from rfl, readWord_literal]
    rw [show 16 + 8 * i = (natToBytes (packHeader P.status P.reason P.found P.lit) 8 ++
        natToBytes P.offset 8).length + 8 * i from by
      rw [List.length_append, natToBytes_length, natToBytes_length]]
    rw [show natToBytes (packHeader P.status P.reason P.found P.lit) 8 ++ natToBytes P.offset 8 ++
        (P.records.map (fun w => natToBytes w.toNat 8)).flatten =
        (natToBytes (packHeader P.status P.reason P.found P.lit) 8 ++ natToBytes P.offset 8) ++
          (P.records.map (fun w => natToBytes w.toNat 8)).flatten from by rw [List.append_assoc]]
    rw [bytesWord_append_at _ _ (8 * i)]
    rw [bytesWord_flatten (P.records.map (fun w => natToBytes w.toNat 8)) i
      (by rw [List.length_map]; exact hi)
      (fun c hc => by
        rw [List.mem_map] at hc
        obtain ⟨w, _, rfl⟩ := hc
        exact natToBytes_length _ _)]
    rw [List.get_eq_getElem, List.getElem_map]
    simpa only [List.get_eq_getElem, Nat.toUInt64, UInt64.ofNat_toNat]
      using bytesWord_natToBytes (P.records.get ⟨i, hi⟩).toNat (UInt64.toNat_lt _)

/-- At the four byte bounds, the packed status word is the producer's status. -/
theorem statusOf_packedObject (P : AbiProducer) (hs : P.status < 256)
    (hr : P.reason < 256) (hf : P.found < 256) (hl : P.lit < 256) :
    statusOf (packedObject P) = P.status := by
  have hP64 : packHeader P.status P.reason P.found P.lit < 2 ^ 64 := by
    unfold packHeader
    omega
  have hbw : bytesWord
      (natToBytes (packHeader P.status P.reason P.found P.lit) 8 ++ natToBytes P.offset 8 ++
        (P.records.map (fun w => natToBytes w.toNat 8)).flatten) 0 =
      UInt64.ofNat (packHeader P.status P.reason P.found P.lit) := by
    rw [show natToBytes (packHeader P.status P.reason P.found P.lit) 8 ++ natToBytes P.offset 8 ++
        (P.records.map (fun w => natToBytes w.toNat 8)).flatten =
        (natToBytes (packHeader P.status P.reason P.found P.lit) 8 ++ natToBytes P.offset 8) ++
          (P.records.map (fun w => natToBytes w.toNat 8)).flatten from by rw [List.append_assoc]]
    rw [bytesWord_append_below _ _ 0 (by
      rw [List.length_append, natToBytes_length, natToBytes_length]
      omega)]
    rw [bytesWord_append_below _ _ 0 (by simp [natToBytes_length])]
    exact bytesWord_natToBytes _ hP64
  unfold packedObject statusOf
  rw [readWord_literal, hbw]
  exact status_extract P.status P.reason P.found P.lit hs hr hf hl hP64

/-- The literal discriminator is a byte. -/
theorem literalOf_lt (bs : List UInt8) (off : Nat) : literalOf bs off < 256 := by
  unfold literalOf
  dsimp only
  split_ifs <;> decide

/-- A conditional whose branches are bytes is a byte. -/
private theorem if_lt_256 {c : Prop} [Decidable c] {a b : Nat}
    (ha : a < 256) (hb : b < 256) : (if c then a else b) < 256 := by
  split
  · exact ha
  · exact hb

/-- A body refusal's four fields are bytes. -/
theorem walkBody_error_bounds {bs : List UInt8} {xp : List Nat} {hi : Bool}
    {quote close : Nat} {r : PRefusal} (h : walkBody bs xp hi quote close = .error r) :
    r.status < 256 ∧ r.reason < 256 ∧ r.found < 256 ∧ r.lit < 256 := by
  simp only [walkBody] at h
  split at h
  · split at h
    · split at h <;> (cases h <;> dsimp only <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (first | exact if_lt_256 (by decide) (by decide) | decide))
    · cases h
  · repeat (first | split at h |
      (cases h <;> dsimp only <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (first | exact if_lt_256 (by decide) (by decide) | decide)))

/-- Every halting step refusal is byte-bounded. -/
theorem step_halt_refused_bounds (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (ph : Phase) (s : WSt) (r : PRefusal)
    (h : LeanLLVM.Refinement.step l bs ep xp hi n ph s = .halt (.refused r)) :
    r.status < 256 ∧ r.reason < 256 ∧ r.found < 256 ∧ r.lit < 256 := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  cases ph <;>
    simp only [LeanLLVM.Refinement.step, scalarStep] at h <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (cases h)) <;>
    first
    | exact walkBody_error_bounds (by assumption)
    | (dsimp only
       refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (first
         | exact if_lt_256 (UInt8.toNat_lt _) (by decide)
         | exact if_lt_256 (literalOf_lt _ _) (by decide)
         | decide))

/-- Every walk refusal is byte-bounded. -/
theorem walkGo_refused_bounds (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (f : Nat) (ph : Phase) (s : WSt) (r : PRefusal),
      walkGo l bs ep xp hi n f ph s = .refused r →
        r.status < 256 ∧ r.reason < 256 ∧ r.found < 256 ∧ r.lit < 256 := by
  intro f
  induction f with
  | zero =>
      intro ph s r h
      simp only [walkGo] at h
      cases h
      exact ⟨by decide, by decide, by decide, by decide⟩
  | succ f ih =>
      intro ph s r h
      cases ph
      case accept =>
        simp only [walkGo] at h
        cases h
      all_goals
        simp only [walkGo] at h
        split at h
        · rename_i ph' s' hstep
          exact ih ph' s' r h
        · rename_i o hstep
          cases h
          exact step_halt_refused_bounds l bs ep xp hi n _ s r hstep

/-- Every staging refusal is byte-bounded. -/
theorem stage_refused_bounds (l : Limits) (bs : List UInt8) (r : PRefusal)
    (h : stage l bs = .error r) :
    r.status < 256 ∧ r.reason < 256 ∧ r.found < 256 ∧ r.lit < 256 := by
  unfold stage at h
  cases hg : stageGate l bs with
  | error r' =>
      rw [hg] at h
      cases h
      unfold stageGate at hg
      split at hg
      · cases hg
        dsimp only
        refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      · split at hg
        · cases hg
          dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        · split at hg
          · cases hg
            dsimp only
            refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
          · cases hg
  | ok u =>
      rw [hg] at h
      cases h

/-- The gate's over-bound word is `gateRefusal`. -/
theorem stageGate_eq_gateRefusal (l : Limits) (bs : List UInt8)
    (h : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) :
    stageGate l bs = .error (gateRefusal bs.length) := by
  unfold stageGate gateRefusal
  rw [ite_eq_left h]

/-- Every producer refusal is byte-bounded. -/
theorem producer_refused_bounds (l : Limits) (bs : List UInt8) (r : PRefusal)
    (h : producer l bs = .refused r) :
    r.status < 256 ∧ r.reason < 256 ∧ r.found < 256 ∧ r.lit < 256 := by
  unfold producer at h
  split at h
  · cases h
    exact stage_refused_bounds l bs _ (by assumption)
  · exact walkGo_refused_bounds l bs _ _ _ _ _ _ _ r (by simpa [walkRun] using h)

/-- The default limit tuple read back from its word encoding. -/
theorem limitsOfWord_default :
    limitsOfWord Limits.default.maxInput.toUInt64 Limits.default.maxDepth.toUInt64
        Limits.default.maxTokens.toUInt64 = Limits.default := by
  decide

/-! ### The observable contract -/

/-- The IR run inhabits the bundle at the default limits. -/
theorem nativeRunObservableIR : NativeRunObservableFor nativeTapeRunIR Limits.default := by
  refine ⟨?_, ?_⟩
  · intro input ws hp
    let P : AbiProducer := producerOfOutcome (.ok ws)
    have hrw : nativeTapeRunIR input Limits.default.maxInput.toUInt64
        Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64 = packedObject P := by
      unfold nativeTapeRunIR P
      rw [limitsOfWord_default, hp]
    have hstatus : statusOf (packedObject P) = 0 := by
      rw [statusOf_packedObject P (by simp [P, producerOfOutcome, statusOk])
        (by simp [P, producerOfOutcome]) (by simp [P, producerOfOutcome])
        (by simp [P, producerOfOutcome])]
      rfl
    have hsize : (packedObject P).size = 16 + 8 * ws.length := by
      rw [packedObject_size]
      rfl
    have hwords : NativeWords ⟨input, packedObject P, ws.length⟩ ws :=
      packedObject_nativeWords P input rfl
    rw [hrw]
    refine ⟨hstatus, ?_, ?_⟩
    · simpa [tapeHeaderBytes, tapeRecordBytes] using hsize
    · simpa using NativeWords.tokens_eq hwords
  · intro input r hp
    let P : AbiProducer := producerOfOutcome (.refused r)
    have hrw : nativeTapeRunIR input Limits.default.maxInput.toUInt64
        Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64 = packedObject P := by
      unfold nativeTapeRunIR P
      rw [limitsOfWord_default, hp]
    have hb := producer_refused_bounds Limits.default input.data.toList r hp
    have hstatus : statusOf (packedObject P) = r.status :=
      statusOf_packedObject P hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    rw [hrw, hstatus]
    exact modelRefusalStatus Limits.default input.data.toList r hp

/-- The bridge yields the entry's bundle at the default limits. -/
theorem nativeRunObservable_default_of_bridge (h : nativeTapeRunBridge) :
    NativeRunObservable Limits.default := by
  refine ⟨?_, ?_⟩
  · intro input ws hp
    simpa only [h input Limits.default.maxInput.toUInt64 Limits.default.maxDepth.toUInt64
      Limits.default.maxTokens.toUInt64] using nativeRunObservableIR.ok input ws hp
  · intro input r hp
    simpa only [h input Limits.default.maxInput.toUInt64 Limits.default.maxDepth.toUInt64
      Limits.default.maxTokens.toUInt64] using nativeRunObservableIR.refused input r hp

/-- The entry contract from the existing observable theorem. -/
theorem nativeParserCorrect_IR (h : nativeTapeRunBridge) : NativeParserCorrect :=
  nativeParserCorrect_of_observable (nativeRunObservable_default_of_bridge h)

/-- The adapter's acceptance object and the IR packing agree at the boundary. -/
theorem abiAccept_observableIR (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 : Nat) (m' : Mem) (p : Nat) (l : Limits)
    (hIn : AbiInput m inPtr n) (hP : AbiProducerFits P n) (hok : P.status = 0)
    (h : AbiAcceptResult P m inPtr n maxInput maxDepth maxTokens a0 m' p) :
    (∃ out : ByteArray,
        objectBytes m' p = some out ∧ statusOf out = 0 ∧
          out.size = tapeHeaderBytes + tapeRecordBytes * P.count ∧
          NativeTape.tokens ⟨ByteString.literal hIn.inputBytes, out, P.count⟩ =
            P.records.map recordToken) ∧
      statusOf (packedObject P) = 0 ∧
        (packedObject P).size = tapeHeaderBytes + tapeRecordBytes * P.count ∧
        NativeTape.tokens
            ⟨ByteString.literal hIn.inputBytes, packedObject P, P.count⟩ =
          P.records.map recordToken := by
  obtain ⟨out, hob, hp⟩ :=
    abi_accept_packed P m inPtr n maxInput maxDepth maxTokens a0 m' p hP h
  obtain ⟨out2, t, hob2, hdec, htcount, hNW, htoks⟩ :=
    abi_accept_nativeWords P m inPtr n maxInput maxDepth maxTokens a0 m' p l hIn hP hok h
  have hout : out = out2 := by
    rw [hob] at hob2
    exact Option.some.inj hob2
  subst out2
  have hstat : statusOf out = 0 := by
    rw [hp.status_eq]
    show P.status = 0
    exact hok
  have hext : out.size = tapeHeaderBytes + tapeRecordBytes * P.count := by
    simpa [AbiProducer.refusal] using hp.extent
  have ht : t = NativeTape.mk (ByteString.literal hIn.inputBytes) out
      ((out.size - 16) / 8) := by
    have hokdec := decodeNativeOut_ok l (ByteString.literal hIn.inputBytes) out P.refusal hp
      (by show P.status = 0; exact hok)
    rw [hokdec] at hdec
    simp only [Except.ok.injEq] at hdec
    exact hdec.symm
  have hcnt : (out.size - 16) / 8 = P.count := by
    rw [show out.size = 16 + 8 * P.count from by
      simpa [AbiProducer.refusal, tapeHeaderBytes, tapeRecordBytes] using hp.extent]
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have htok : NativeTape.tokens ⟨ByteString.literal hIn.inputBytes, out, P.count⟩ =
      P.records.map recordToken := by
    rw [ht] at htoks
    simpa [hcnt] using htoks
  have hpstat : statusOf (packedObject P) = 0 := by
    rw [statusOf_packedObject P hP.status_byte hP.reason_byte hP.found_byte hP.lit_byte]
    exact hok
  have hpsize : (packedObject P).size = tapeHeaderBytes + tapeRecordBytes * P.count := by
    rw [packedObject_size, ← hP.count_eq]
    unfold tapeHeaderBytes tapeRecordBytes
    rfl
  have hptok : NativeTape.tokens ⟨ByteString.literal hIn.inputBytes, packedObject P, P.count⟩ =
      P.records.map recordToken :=
    NativeWords.tokens_eq
      (packedObject_nativeWords P (ByteString.literal hIn.inputBytes) hP.count_eq)
  exact ⟨⟨out, hob, hstat, hext, htok⟩, hpstat, hpsize, hptok⟩

/-- The adapter's refusal object and the gate's refusal word agree. -/
theorem abiRefusal_observableIR (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 : Nat) (m' : Mem) (p : Nat)
    (h : AbiRefusalResult P m inPtr n maxInput maxDepth maxTokens a0 m' p) :
    (∃ out : ByteArray, objectBytes m' p = some out ∧ statusOf out = 2 ∧ out.size = 16) ∧
      statusOf (packedObject (producerOfOutcome (.refused (gateRefusal n)))) = 2 ∧
        (packedObject (producerOfOutcome (.refused (gateRefusal n)))).size = 16 := by
  have hob : objectBytes m' p =
      some (ByteString.literal (natToBytes 2 8 ++ natToBytes n 8)) := by
    unfold objectBytes
    rw [show wordAt m' (p + 8) = some 16 from h.size]
    simp [h.header_bytes]
  have hstatus : statusOf (ByteString.literal (natToBytes 2 8 ++ natToBytes n 8)) = 2 := by
    unfold statusOf
    rw [readWord_literal]
    rw [bytesWord_append_below _ _ 0 (by simp [natToBytes_length])]
    rw [bytesWord_natToBytes 2 (by decide)]
    decide
  have hsize : (ByteString.literal (natToBytes 2 8 ++ natToBytes n 8)).size = 16 := by
    rw [ByteString.size_literal, List.length_append, natToBytes_length, natToBytes_length]
  have hpack : packedObject (producerOfOutcome (.refused (gateRefusal n))) =
      ByteString.literal (natToBytes 2 8 ++ natToBytes n 8) := by
    simp [packedObject, producerOfOutcome, gateRefusal, packHeader, statusInputTooLong]
  refine ⟨⟨_, hob, hstatus, hsize⟩, ?_, ?_⟩
  · rw [hpack]; exact hstatus
  · rw [hpack]; exact hsize

/-! ### The two routes' premises -/

example : nativeTapeRunBridge → NativeParserCorrect := nativeParserCorrect_IR

example {emit : Function} :
    NativeRunTrust Limits.default emit → NativeParserCorrect :=
  nativeParserCorrect_of_trust_observable

/-! ### Witnesses -/

-- One document byte: a number at [0,1).  The IR composition runs producer -> pack and
-- exposes status zero, the header-plus-one-record extent, and the number token.
#guard
  (let out := nativeTapeRunIR (ByteString.literal [0x31]) 1048576 128 1048576
   decide (statusOf out = 0 ∧ out.size = tapeHeaderBytes + tapeRecordBytes * 1 ∧
     (NativeTape.tokens ⟨ByteString.literal [0x31], out, 1⟩).map Token.tag = [9]))

-- The refusal clause on a concrete input: the packed status byte is non-zero.
#guard (decide (statusOf (nativeTapeRunIR (ByteString.literal [0x7B])
  1048576 128 1048576) ≠ 0))

-- Without `P.status < 256` the lemma is false: status 256 packs to a zero status byte.
#guard
  (decide (statusOf (packedObject
      { status := 256, reason := 0, found := 0, lit := 0, offset := 0,
        count := 0, records := [] }) = 0 ∧ (256 : Nat) ≠ 0))

-- `{` refuses at the unexpected end; the model's word carries status 1.
#guard (match producer Limits.default [0x7B] with
        | .refused r => decide (r.status = 1) | .ok _ => false)

-- The gate's over-bound word is `gateRefusal`; the discriminator's bound is concrete.
#guard
  (match stageGate { maxInput := 2, maxDepth := 128, maxTokens := 1048576 }
      [0x31, 0x32, 0x33] with
   | .error r => decide (r = gateRefusal 3) | .ok _ => false)

example : literalOf [0x74, 0x72, 0x75, 0x65] 2 < 256 := by decide

-- The producer's refusal bound has a real instance.
example : ∀ r : PRefusal, producer Limits.default [0x7B] = .refused r →
    r.status < 256 ∧ r.reason < 256 ∧ r.found < 256 ∧ r.lit < 256 :=
  producer_refused_bounds Limits.default [0x7B]

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.JSON.Refinement.packedObject_nativeWords' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packedObject_nativeWords

/-- info: 'LeanLLVM.JSON.Refinement.statusOf_packedObject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms statusOf_packedObject

/-- info: 'LeanLLVM.JSON.Refinement.producer_refused_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms producer_refused_bounds

/-- info: 'LeanLLVM.JSON.Refinement.nativeRunObservableIR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeRunObservableIR

/-- info: 'LeanLLVM.JSON.Refinement.nativeRunObservable_default_of_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeRunObservable_default_of_bridge

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_IR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrect_IR

/-- info: 'LeanLLVM.JSON.Refinement.abiAccept_observableIR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abiAccept_observableIR

/-- info: 'LeanLLVM.JSON.Refinement.abiRefusal_observableIR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms abiRefusal_observableIR

/-- info: 'LeanLLVM.JSON.Refinement.nativeTapeRunBridge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeTapeRunBridge

end LeanLLVM.JSON.Refinement
