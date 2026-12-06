import LeanLLVM.JSON.Refinement.JsonTapeEntryIR
import LeanLLVM.JSON.Refinement.JsonTapeAbiIR
import LeanLLVM.JSON.Refinement.JsonTapeNativeIR
import LeanLLVM.JSON.Refinement.NativeEntry
import LeanLLVM.JSON.Correct

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
The over-limit exit of the exported entry.

`nativeEntryFunction` is the parsed body of the release symbol
`@leanllvm_json_tape_native`: one block, whose only instruction calls
`run_tape_entry` with the four kernel words and the flat staging global, and
whose terminator returns the call's pointer.  This module resolves that call to
the adapter body `abiBody` (pinned to `tape-abi.ll`), so one step of the entry
body is the adapter's own 64-step refusal run.

The adapter refuses when `maxInput < n` or when `2^30 - 1 < n`.  On the refusal
branch it writes a fresh object at `a0 + 48`, past the caller's input frame,
whose two-word header carries `status = 2` and `offset = n` with no records, and
returns that object's pointer; the entry forwards the pointer unchanged.  The
returned object therefore satisfies `PackedResult out (gateRefusal n)`, and
reading its bytes back through the host decode replays the reference parser's
`.error .inputTooLong` whenever the reference input limit is below the input
length.

`tapeEntry_refusal_exit` is the composite: from an entry state over a caller
memory holding an `AbiInput`, the body completes at `a0 + 48`, the object lies
beyond the caller's input frame, every caller input byte is unchanged, the
dec-ref block `46` is on the adapter's trace and every block after it is in the
refusal-only census, the object's bytes are the gate's refusal word, and the
wrapper's decode is the reference refusal.  `tapeEntry_refusal_witness`
instantiates those hypotheses at `n = 5`.

The negative control `EntryRefusalShape` is the status/extent/offset shape the
returned object has.  It is first shown to accept the correct 16-byte header, so
its rejection of a status-1 header and of a 24-byte object is about the
delivered property and not about a detector that matches nothing.

Not claimed here: the acceptance path; the indirect producer call `%4`, which
the refusal path never reaches; the opaque extern `nativeTapeRun`; and the
bridge `nativeTapeRunBridge`.  The adapter's post-call allocator cursor is not
recoverable from the returned outcome, so `next'` is universally quantified and
no claim depends on it.
-/

namespace LeanLLVM.JSON.Refinement.TapeEntry

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.JSON.Refinement

/-! ### The entry's call environment -/

def entryCallsAt (P : AbiProducer) (next' : Nat) : Calls :=
  fun callee args mem next =>
    match callee, args with
    | "run_tape_entry",
        [.ptr inPtr, .int 64 maxInput, .int 64 maxDepth, .int 64 maxTokens, .ptr _] =>
        match runFuel (abiCalls P) 64 abiBody
            (abiState inPtr maxInput.toNat maxDepth.toNat maxTokens.toNat mem next) with
        | some (.ret (some (.ptr p)) m') =>
            some { ret := .ptr p, mem := m', next := next' }
        | _ => none
    | _, _ => abiCalls P callee args mem next

/-! ### The entry state -/

def tapeEntryState (inPtr maxInput maxDepth maxTokens a0 : Nat) (m : Mem) : State :=
  { initState nativeEntryFunction
      [.ptr inPtr, .int 64 (BitVec.ofNat 64 maxInput),
       .int 64 (BitVec.ofNat 64 maxDepth), .int 64 (BitVec.ofNat 64 maxTokens)]
      with mem := m, next := a0 }.withGlobals
    [("@leanllvm_json_tape_flat", 0)]

/-! ### Resolution of the entry's call -/

theorem entryCallsAt_run_tape_entry
    (P : AbiProducer) (m : Mem) (inPtr maxInput maxDepth maxTokens a0 next' : Nat)
    (m' : Mem) (p : Nat)
    (hmax : maxInput < 2 ^ 64) (hdepth : maxDepth < 2 ^ 64)
    (htokens : maxTokens < 2 ^ 64)
    (h : runFuel (abiCalls P) 64 abiBody
        (abiState inPtr maxInput maxDepth maxTokens m a0) =
      some (.ret (some (.ptr p)) m')) :
    entryCallsAt P next' "run_tape_entry"
      [.ptr inPtr, .int 64 (BitVec.ofNat 64 maxInput),
       .int 64 (BitVec.ofNat 64 maxDepth), .int 64 (BitVec.ofNat 64 maxTokens), .ptr 0]
      m a0 = some { ret := .ptr p, mem := m', next := next' } := by
  unfold entryCallsAt
  simp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt htokens]
  rw [h]

/-! ### The entry body's refusal exit -/

private def entryBlock : Block :=
  { name := "entry",
    instrs := [ .call "%5" .ptr "run_tape_entry"
      [(.ptr, .reg "%0"), (.int 64, .reg "%1"), (.int 64, .reg "%2"),
       (.int 64, .reg "%3"), (.ptr, .global "@leanllvm_json_tape_flat")] ],
    term := .ret .ptr (some (.reg "%5")) }

private theorem nativeEntry_findBlock :
    nativeEntryFunction.findBlock "entry" = some entryBlock := by decide

private theorem tapeEntry_step
    (P : AbiProducer) (m : Mem) (inPtr maxInput maxDepth maxTokens a0 next' : Nat)
    (m' : Mem) (p : Nat)
    (h : entryCallsAt P next' "run_tape_entry"
      [.ptr inPtr, .int 64 (BitVec.ofNat 64 maxInput),
       .int 64 (BitVec.ofNat 64 maxDepth), .int 64 (BitVec.ofNat 64 maxTokens), .ptr 0]
      m a0 = some { ret := .ptr p, mem := m', next := next' }) :
    runFuel (entryCallsAt P next') 1 nativeEntryFunction
      (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m) =
      some (.ret (some (.ptr p)) m') := by
  have hop : evalOperands (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m)
      [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"), (Ty.int 64, .reg "%2"),
       (Ty.int 64, .reg "%3"), (Ty.ptr, .global "@leanllvm_json_tape_flat")] =
      some [.ptr inPtr, .int 64 (BitVec.ofNat 64 maxInput),
        .int 64 (BitVec.ofNat 64 maxDepth), .int 64 (BitVec.ofNat 64 maxTokens), .ptr 0] := by
    simp [evalOperands, evalOperand, tapeEntryState, initState, nativeEntryFunction,
      State.withGlobals, Globals.env, lookupName]
  have hpc : (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m).pc = "entry" := by
    simp [tapeEntryState, initState, nativeEntryFunction, Function.entry?,
      State.withGlobals, Globals.env]
  have hblock : nativeEntryFunction.findBlock
      (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m).pc = some entryBlock := by
    rw [hpc]; exact nativeEntry_findBlock
  simp only [runFuel, step]
  rw [hblock]
  simp only [entryBlock, denoteCode, denoteRun, State.bindAll, Instr.isPhi,
    evalInstr, hop, execTerm, evalOperand, State.bind, lookupName]
  simp only [tapeEntryState, State.withGlobals]
  rw [h]
  simp [execTerm, evalOperand, State.bind, lookupName]

theorem tapeEntry_refusal_run
    (P : AbiProducer) (m : Mem) (inPtr n maxInput maxDepth maxTokens a0 next' : Nat)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hmax : maxInput < 2 ^ 64) (hptr : inPtr < 2 ^ 64)
    (hdepth : maxDepth < 2 ^ 64) (htokens : maxTokens < 2 ^ 64)
    (hrefuse : maxInput < n ∨ 2 ^ 30 - 1 < n) :
    ∃ (m' : Mem) (p : Nat),
      AbiRefusalResult P m inPtr n maxInput maxDepth maxTokens a0 m' p ∧
        runFuel (entryCallsAt P next') 1 nativeEntryFunction
          (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m) =
          some (.ret (some (.ptr p)) m') := by
  obtain ⟨m', p, hres⟩ :=
    abi_refusal_run P m inPtr n maxInput maxDepth maxTokens a0 hIn hframe hn hmax hptr hrefuse
  refine ⟨m', p, hres, ?_⟩
  exact tapeEntry_step P m inPtr maxInput maxDepth maxTokens a0 next' m' p
    (entryCallsAt_run_tape_entry P m inPtr maxInput maxDepth maxTokens a0 next' m' p
      hmax hdepth htokens hres.run)

/-! ### The returned object is the gate refusal -/

private theorem headerWord_refusalLiteral (n : Nat) :
    readWord (ByteString.literal (natToBytes 2 8 ++ natToBytes n 8)) 0 = (2 : UInt64) := by
  rw [readWord_literal, bytesWord_append_below _ _ 0 (by simp [natToBytes_length]),
    bytesWord_natToBytes 2 (by decide)]
  decide

private theorem statusOf_refusalLiteral (n : Nat) :
    statusOf (ByteString.literal (natToBytes 2 8 ++ natToBytes n 8)) = 2 := by
  unfold statusOf
  rw [headerWord_refusalLiteral]
  decide

theorem abiRefusal_packedResult
    (P : AbiProducer) (m : Mem) (inPtr n maxInput maxDepth maxTokens a0 : Nat)
    (m' : Mem) (p : Nat)
    (hn : n < 2 ^ 64)
    (h : AbiRefusalResult P m inPtr n maxInput maxDepth maxTokens a0 m' p) :
    ∃ out : ByteArray, objectBytes m' p = some out ∧ PackedResult out (gateRefusal n) := by
  refine ⟨ByteString.literal (natToBytes 2 8 ++ natToBytes n 8), ?_, ?_⟩
  · unfold objectBytes
    rw [show wordAt m' (p + 8) = some 16 from h.size]
    simp [h.header_bytes]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ByteString.size_literal, List.length_append, natToBytes_length, natToBytes_length]
      simp [gateRefusal, tapeHeaderBytes, tapeRecordBytes]
    · unfold statusOf
      rw [headerWord_refusalLiteral]
      simp [gateRefusal, LeanLLVM.Refinement.statusInputTooLong]
    · unfold reasonOf
      rw [headerWord_refusalLiteral]
      simp [gateRefusal]
    · unfold foundOf
      rw [headerWord_refusalLiteral]
      simp [gateRefusal]
      decide
    · unfold litOf
      rw [headerWord_refusalLiteral]
      simp [gateRefusal]
    · rw [offsetOf_pair 2 n hn]
      simp [gateRefusal]

/-! ### The wrapper replays the reference refusal -/

private theorem readBytes_lengthT (m : Mem) (addr : Nat) :
    ∀ (n : Nat) {bs : List UInt8}, readBytes m addr n = some bs → bs.length = n
  | 0, bs, h => by simp only [readBytes, Option.some.injEq] at h; subst h; rfl
  | n + 1, bs, h => by
      simp only [readBytes] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i b rest hrest
          cases h
          simp only [List.length_cons, readBytes_lengthT m (addr + 1) n hrest]

theorem tapeEntry_refusal_replays
    (P : AbiProducer) (m : Mem) (inPtr n maxInput maxDepth maxTokens a0 : Nat)
    (m' : Mem) (p : Nat) (l : Limits)
    (hIn : AbiInput m inPtr n)
    (h : AbiRefusalResult P m inPtr n maxInput maxDepth maxTokens a0 m' p)
    (hlen : l.maxInput < n) :
    ∃ out : ByteArray,
      objectBytes m' p = some out ∧
        decodeNativeOut l (ByteString.literal hIn.inputBytes) out = .error .inputTooLong := by
  refine ⟨ByteString.literal (natToBytes 2 8 ++ natToBytes n 8), ?_, ?_⟩
  · unfold objectBytes
    rw [show wordAt m' (p + 8) = some 16 from h.size]
    simp [h.header_bytes]
  · have hstat := statusOf_refusalLiteral n
    have hlen' : hIn.inputBytes.length = n :=
      readBytes_lengthT m (inPtr + 24) n hIn.data
    have hsize : (ByteString.literal hIn.inputBytes).size = n := by
      rw [ByteString.size_literal, hlen']
    have href : parseBytes l (ByteString.literal hIn.inputBytes) = .error .inputTooLong :=
      parseRef_inputTooLong l _ (by
        show l.maxInput < (ByteString.literal hIn.inputBytes).size
        rw [hsize]; exact hlen)
    have hnz : statusOf (ByteString.literal (natToBytes 2 8 ++ natToBytes n 8)) ≠ 0 := by
      rw [hstat]; decide
    exact decodeNativeOut_replays_reference l _ _ .inputTooLong hnz href

/-! ### Ownership and the caller frame -/

theorem tapeEntry_refusal_owned
    (P : AbiProducer) (m : Mem) (inPtr n maxInput maxDepth maxTokens a0 : Nat)
    (m' : Mem) (p : Nat)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (h : AbiRefusalResult P m inPtr n maxInput maxDepth maxTokens a0 m' p) :
    p = a0 + 48 ∧
      a0 + 48 ≥ inPtr + 24 + hIn.capacity ∧
      (∀ a : Nat, inPtr + 24 ≤ a → a < inPtr + 24 + n → readByte m' a = readByte m a) ∧
      "46" ∈ pcs (abiCalls P) 64 abiBody (abiState inPtr maxInput maxDepth maxTokens m a0) ∧
      (∀ b ∈ afterBlock "46"
          (pcs (abiCalls P) 64 abiBody (abiState inPtr maxInput maxDepth maxTokens m a0)),
        b ∈ abiPostReleaseRefuse) := by
  obtain ⟨haddr, hge⟩ :=
    abi_refusal_fresh P m inPtr n maxInput maxDepth maxTokens a0 m' p hIn hframe h
  refine ⟨haddr, hge,
    abi_refusal_input_frame P m inPtr n maxInput maxDepth maxTokens a0 m' p h, ?_,
    abi_refusal_no_input_after_release P m inPtr n maxInput maxDepth maxTokens a0 m' p h⟩
  rw [abi_refusal_pcs P m inPtr n maxInput maxDepth maxTokens a0 m' p h]
  decide

/-! ### The refusal shape and its controls -/

def EntryRefusalShape (out : ByteArray) (n : Nat) : Prop :=
  statusOf out = 2 ∧ out.size = 16 ∧ offsetOf out = n.toUInt64

theorem entryRefusalShape_positive (n : Nat) (hn : n < 2 ^ 64) :
    EntryRefusalShape (ByteString.literal (natToBytes 2 8 ++ natToBytes n 8)) n := by
  refine ⟨statusOf_refusalLiteral n, ?_, offsetOf_pair 2 n hn⟩
  rw [ByteString.size_literal, List.length_append, natToBytes_length, natToBytes_length]

theorem entryRefusalShape_wrong_status (out : ByteArray) (n : Nat)
    (h : statusOf out = 1) : ¬ EntryRefusalShape out n := by
  intro hs
  unfold EntryRefusalShape at hs
  rw [h] at hs
  exact absurd hs.1 (by decide)

theorem entryRefusalShape_wrong_extent (out : ByteArray) (n : Nat)
    (h : out.size = 24) : ¬ EntryRefusalShape out n := by
  intro hs
  unfold EntryRefusalShape at hs
  rw [h] at hs
  exact absurd hs.2.1 (by decide)

example : ¬ EntryRefusalShape (ByteString.literal (natToBytes 1 8 ++ natToBytes 5 8)) 5 := by
  apply entryRefusalShape_wrong_status
  unfold statusOf
  rw [readWord_literal, bytesWord_append_below _ _ 0 (by simp [natToBytes_length]),
    bytesWord_natToBytes 1 (by decide)]
  decide

example : ¬ EntryRefusalShape
    (ByteString.literal (natToBytes 2 8 ++ natToBytes 5 8 ++ natToBytes 0 8)) 5 := by
  apply entryRefusalShape_wrong_extent
  rw [ByteString.size_literal, List.length_append, List.length_append,
    natToBytes_length, natToBytes_length, natToBytes_length]

/-! ### The composite exit -/

theorem tapeEntry_refusal_exit
    (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 next' : Nat) (l : Limits)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hptr : inPtr < 2 ^ 64)
    (hdepth : maxDepth < 2 ^ 64) (htokens : maxTokens < 2 ^ 64)
    (hmax : maxInput < 2 ^ 64)
    (hguard : maxInput < n ∨ 2 ^ 30 - 1 < n) (hlen : l.maxInput < n) :
    ∃ (m' : Mem) (p : Nat) (out : ByteArray),
      p = a0 + 48 ∧
      a0 + 48 ≥ inPtr + 24 + hIn.capacity ∧
      (∀ a : Nat, inPtr + 24 ≤ a → a < inPtr + 24 + n →
        readByte m' a = readByte m a) ∧
      runFuel (entryCallsAt P next') 1 nativeEntryFunction
        (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m) =
        some (.ret (some (.ptr p)) m') ∧
      objectBytes m' p = some out ∧
      PackedResult out (gateRefusal n) ∧
      decodeNativeOut l (ByteString.literal hIn.inputBytes) out = .error .inputTooLong ∧
      "46" ∈ pcs (abiCalls P) 64 abiBody
        (abiState inPtr maxInput maxDepth maxTokens m a0) ∧
      (∀ b ∈ afterBlock "46"
          (pcs (abiCalls P) 64 abiBody
            (abiState inPtr maxInput maxDepth maxTokens m a0)),
        b ∈ abiPostReleaseRefuse) := by
  obtain ⟨m', p, hres, hrun⟩ :=
    tapeEntry_refusal_run P m inPtr n maxInput maxDepth maxTokens a0 next' hIn hframe hn hmax
      hptr hdepth htokens hguard
  obtain ⟨out, hobj, hpack⟩ :=
    abiRefusal_packedResult P m inPtr n maxInput maxDepth maxTokens a0 m' p hn hres
  obtain ⟨out₂, hobj₂, hdec⟩ :=
    tapeEntry_refusal_replays P m inPtr n maxInput maxDepth maxTokens a0 m' p l hIn hres hlen
  obtain ⟨haddr, hge⟩ :=
    abi_refusal_fresh P m inPtr n maxInput maxDepth maxTokens a0 m' p hIn hframe hres
  have hfr :=
    abi_refusal_input_frame P m inPtr n maxInput maxDepth maxTokens a0 m' p hres
  have hcen :=
    abi_refusal_no_input_after_release P m inPtr n maxInput maxDepth maxTokens a0 m' p hres
  have hmem46 : "46" ∈ pcs (abiCalls P) 64 abiBody
      (abiState inPtr maxInput maxDepth maxTokens m a0) := by
    rw [abi_refusal_pcs P m inPtr n maxInput maxDepth maxTokens a0 m' p hres]
    decide
  have hsome : some out = some out₂ := hobj.symm.trans hobj₂
  have hout : out = out₂ := by injection hsome
  refine ⟨m', p, out, haddr, hge, hfr, hrun, hobj, hpack, ?_, hmem46, hcen⟩
  rw [hout]
  exact hdec

/-! ### The concrete witness -/

theorem tapeEntry_refusal_witness :
    ∃ (m' : Mem) (p : Nat) (out : ByteArray),
      p = 0x2000 + 48 ∧
        runFuel (entryCallsAt abiWitnessProducer 0x2000) 1 nativeEntryFunction
          (tapeEntryState 0x1000 4 4 8 0x2000
            (abiWitnessInput 0x1000 5 6 [0x31, 0x32, 0x33, 0x34, 0x35])) =
          some (.ret (some (.ptr p)) m') ∧
        objectBytes m' p = some out ∧
        PackedResult out (gateRefusal 5) ∧
        decodeNativeOut { maxInput := 4, maxDepth := 4, maxTokens := 8 }
          (ByteString.literal [0x31, 0x32, 0x33, 0x34, 0x35]) out = .error .inputTooLong := by
  obtain ⟨m', p, out, haddr, -, -, hrun, hobj, hpack, hdec, -, -⟩ :=
    tapeEntry_refusal_exit abiWitnessProducer
      (abiWitnessInput 0x1000 5 6 [0x31, 0x32, 0x33, 0x34, 0x35])
      0x1000 5 4 4 8 0x2000 0x2000
      { maxInput := 4, maxDepth := 4, maxTokens := 8 }
      abiWitnessInput5Ok
      (by show 0x1000 + 24 + 6 ≤ 0x2000; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (by decide)
  exact ⟨m', p, out, haddr, hrun, hobj, hpack, hdec⟩

end TapeEntry
end LeanLLVM.JSON.Refinement

-- The entry pin names the parsed body this module resolves against.
#guard decide (LeanLLVM.JSON.Refinement.TapeEntry.functionNamedOf
    LeanLLVM.JSON.Refinement.TapeEntry.entrySrc "leanllvm_json_tape_native" =
  some LeanLLVM.JSON.Refinement.TapeEntry.nativeEntryFunction)

-- The entry's `run_tape_entry` is the adapter body `JsonTapeAbiIR` pins.
#guard decide (LeanLLVM.JSON.Refinement.TapeEntry.functionNamedOf
    LeanLLVM.JSON.Refinement.TapeEntry.entrySrc "run_tape_entry" =
  some LeanLLVM.JSON.Refinement.abiBody)

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.entryCallsAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.entryCallsAt

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.tapeEntryState' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.tapeEntryState

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.entryCallsAt_run_tape_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.entryCallsAt_run_tape_entry

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_run

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.abiRefusal_packedResult' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.abiRefusal_packedResult

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_replays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_replays

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_owned

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.entryRefusalShape_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.entryRefusalShape_positive

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.entryRefusalShape_wrong_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.entryRefusalShape_wrong_status

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.entryRefusalShape_wrong_extent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.entryRefusalShape_wrong_extent

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_exit

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.tapeEntry_refusal_witness
