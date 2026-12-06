/-
The composed native-entry outcome against the reference.

**The bridge.** The universal conclusions below are the exported entry's arms; the
walk chain is concrete in one executed document. There is no universal walk
refinement in this tree from the executable producer to the model's `producer` /
`walkRun` (`WalkSim` is conditional on its interface, and `producer`/`walkRun` are
the model), so this module does not claim one. `ProducerLink` is the narrowing that
replaces it: it is assumed, not proved from the IR, the C adapter or the walk, and
it says only that the executable producer's status decides acceptance as the
model's `producer` does, and that its records are the model's on acceptance. The
executable producer is the model's outcome by that narrowing; everything after it —
the reference's token agreement, the refusal replay, the gate's `.inputTooLong` —
is proved here.

This module does not prove the executable producer's relation to
`producer`/`walkRun`, does not identify the compiled object with the pinned IR, and
does not claim the walk's universal refinement.  It inherits the trust ledger of
`JsonTapeEntryTheorem`: the backend, the loader, the allocation/dec discipline, the
`AbiProducer` behind the indirect call, and `flat_validate_body`'s contract at the
validator call.

**The `ub` class.** The walk's guard-false input is undefined behaviour:
`entry_guard_false_ub` (imported) returns `some .ub` in two control steps when the
escape-list guard fails. That statement is conditional on that guard's call
environment, register file and entry state; it is not an outcome of the adapter
entry (`entry_accept_exit` and `entry_overLimit_refusal` return), and no claim is
made here that every remaining input is `ub`.

**Divergent inputs.** The walk model is a total function: `walkGo` returns its own
refusal word at fuel zero, so a divergent input produces the refusal rather than a
divergent run.  The fuel's last separation — that the halting step is never that
word — is `FuelSufficient`'s open boundary in `JsonTapeProducer`, and is not
claimed here.

# The three entry outcomes

* **Accept.**  With the gate open and `P.status = 0`, the exported entry returns
  the packed object past the caller's frame; `decodeNativeOut` reads it as a
  `NativeTape` whose tokens, input and count are the reference parser's tape value
  for the same bytes.  The record words are at the pointer
  (`NativeWords t P.records`), and the memory at the pointer is `objectBytes`.
* **Gate refusal.**  An over-limit input returns the reference's `.inputTooLong`
  (the gate arm of `entry_overLimit_refusal`, whose reference-limit side is the
  input's own length).
* **Producer refusal.**  A non-zero executable producer is the reference's own
  refusal: `decodeNativeOut` replays `parseBytes` and no producer diagnostic is
  returned where the reference refuses.

# The executed document

The executed walk chain reads the five-byte string `"a\n"` at window `2000`; its
completed twelve-step return carries the one record word over `[0, 5)`.  That
document's reference value is the compiled `#guard` below, not a kernel equation:
`parseBytes` does not reduce in the kernel.

# Trust ledger

(a) What these theorems rest on.  `entry_contract` is assembled from
`entry_accept_exit`, `entry_overLimit_refusal`, `producerSound`,
`stagedTokensAgree_default` and `recordToken_eq_tokenOf`; its run statement is
`entryCallsAt`/`nativeEntryFunction`, its objects are `objectBytes` and
`PackedResult`, and its reference relations are `decodeNativeOut`, `parseBytes`
and `NativeWords`.  The executed rows use `entryDoc_run_accept`,
`entryDoc_accept_reads` and `entryDoc_record_token` at the literal document
`"a\n"`; `entryDoc_object`'s reference side carries the `#guard` observation.

(b) What the release still assumes, and this module does not establish.
* the accepted narrowing `ProducerLink`: the executable producer is the model's
  producer outcome and decides as it does (walk/FFI);
* the compiled object computes the pinned IR (backend), wherever the entry's run
  statement is read as a claim about the compiled artefact;
* the loader binds `run_tape_entry`, `llvm.memset.p0.i64`,
  `llvm.lifetime.start.p0` and `llvm.lifetime.end.p0` (linker/loader);
* the host's allocation discipline (`lean_alloc_sarray`, `lean_dec`) is
  `PackedResult`'s (runtime/allocation).
-/
import LeanLLVM.JSON.Refinement.JsonTapeEntryTheorem
import LeanLLVM.JSON.Refinement.NativeEntry
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonTapeAbiIR
import LeanLLVM.JSON.Refinement.JsonTapeValueResumeUniversal
import LeanLLVM.JSON.Correct

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement.JsonTapeEntryOutcome

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonTapeWalkIR
open LeanLLVM.Refinement.JsonTapeWalkEntrySim
open LeanLLVM.Refinement.JsonTapeEntryClose
open LeanLLVM.Refinement.JsonTapeEntryTheorem
open LeanLLVM.JSON.Refinement
open LeanLLVM.JSON.Refinement.TapeEntry

/-! ### The accepted narrowing -/

/-- **The producer link.**  The executable producer is the model's producer
outcome: its status word decides acceptance exactly when the model's `producer`
does, and on acceptance its records are the model's records.  This is the
narrowing the module header states, not a theorem about the IR. -/
structure ProducerLink (P : AbiProducer) (l : Limits) (bs : List UInt8) : Prop where
  /-- The executable status decides acceptance as the model's producer does. -/
  decides : P.status = 0 ↔ ∃ ws, producer l bs = .ok ws
  /-- On acceptance the executable records are the model's records. -/
  records : ∀ ws, producer l bs = .ok ws → P.records = ws

/-! ### The executed document's reference rows -/

/-- The executed document: the five-byte string `"a\n"`. -/
def entryDocInput : List UInt8 := [0x22, 0x61, 0x5C, 0x6E, 0x22]

/-- The document is the window at `2000` in the executed chain's memory. -/
theorem entryDocInput_mem :
    readBytes entryDocMem 2000 entryDocInput.length = some entryDocInput := by
  decide

/-- The walk's state at the executed return: the one string record over `[0, 5)`. -/
def entryDocW : WSt := ⟨2, 0, 0, [], 0, [recWord 10 0 5]⟩

/-- The frame at the executed return: the entry array, the escape cursor, the
record buffer holding the one record, and the empty container stack. -/
theorem entryDocSRet_frame :
    WalkFrame entryDocSRet.mem 5 [0, 4] 40 24 0 3000 32 entryDocW := by
  obtain ⟨h40, h44, h48, h24, hbuf⟩ := entryDoc_accept_reads
  refine ⟨?_, h24, ?_, ?_⟩
  · intro j hj
    have hj2 : j ≤ 2 := by simpa using hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl
    · simpa [epAt] using h40
    · simpa [epAt] using h44
    · simpa [epAt] using h48
  · intro j hj
    have hout : entryDocW.out.reverse.length = 1 := by decide
    have h : j = 0 := by omega
    subst h
    simpa [entryDocW] using hbuf
  · intro j hj
    have hsp : entryDocW.sp = 0 := rfl
    rw [hsp] at hj
    exact absurd hj (by omega)

/-- The completed returning summary at the executed document. -/
def entryDocSummary :
    WalkSummary (walkCalls entryDocAcceptSub) walkRealFunction entryDocDispatch
      5 [0, 4] 40 24 0 3000 32 statusOk entryDocW 12 1 where
  s' := entryDocSRet
  hrun := entryDoc_run_accept
  hstatus := Or.inl rfl
  hframe := entryDocSRet_frame
  hbound := by decide

-- The reference observation, evaluated by the compiler: the executed document
-- parses to the one string token over `[0, 5)`.  `parseBytes` does not reduce in
-- the kernel, so this is a compiled `#guard` and not a theorem.
#guard (match referenceTape Limits.default (ByteString.literal entryDocInput) with
        | some t => decide (t.tokens = [Token.string ⟨0, 5⟩])
        | none => false)

/-- **The reference object row.**  The records the executed chain emitted, read
back through the tape's record decoder, are the reference's token list for the
same bytes; the reference tape's input is the same byte array; and the memory at
the record pointer holds the emitted record word. -/
theorem entryDoc_object (t : Tape)
    (h : referenceTape Limits.default (ByteString.literal entryDocInput) = some t)
    (htok : t.tokens = [Token.string ⟨0, 5⟩]) :
    entryDocW.out.reverse.map LeanLLVM.JSON.recordToken = t.tokens ∧
    t.input = ByteString.literal entryDocInput ∧
    readBytes entryDocSRet.mem 3000 8 =
      some (natToBytes (recWord 10 0 5).toNat 8) := by
  have hparse : parseBytes Limits.default (ByteString.literal entryDocInput) = .ok t := by
    unfold referenceTape at h
    cases hp : parseBytes Limits.default (ByteString.literal entryDocInput) with
    | ok u => rw [hp] at h; cases h; rfl
    | error e => rw [hp] at h; cases h
  have hfun : LeanLLVM.JSON.recordToken = (LeanLLVM.JSON.tokenOf : UInt64 → Token) :=
    funext LeanLLVM.Refinement.recordToken_eq_tokenOf
  have hrev : entryDocW.out.reverse = [recWord 10 0 5] := by decide
  have hw : entryDocW.out.reverse.map LeanLLVM.JSON.recordToken =
      [Token.string ⟨0, 5⟩] := by
    rw [hfun, hrev]
    show [LeanLLVM.JSON.tokenOf (recWord 10 0 5)] = [Token.string ⟨0, 5⟩]
    rw [emitted_string_token 0 5 (by decide) (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hw, htok]
  · exact ((parseRef_sound Limits.default
      (ByteString.literal entryDocInput)).1 t hparse).1
  · exact entryDoc_record_token.2

/-- **The reference object row's control.**  The records' tokens are the string
over `[0, 5)`, not the token of a wrong stop nor a doubled list. -/
theorem entryDoc_object_control :
    entryDocW.out.reverse.map LeanLLVM.JSON.recordToken = [Token.string ⟨0, 5⟩] ∧
    entryDocW.out.reverse.map LeanLLVM.JSON.recordToken ≠ [Token.string ⟨0, 4⟩] ∧
    entryDocW.out.reverse.map LeanLLVM.JSON.recordToken ≠
      [Token.string ⟨0, 5⟩, Token.string ⟨0, 5⟩] := by
  have hfun : LeanLLVM.JSON.recordToken = (LeanLLVM.JSON.tokenOf : UInt64 → Token) :=
    funext LeanLLVM.Refinement.recordToken_eq_tokenOf
  have hrev : entryDocW.out.reverse = [recWord 10 0 5] := by decide
  have h : entryDocW.out.reverse.map LeanLLVM.JSON.recordToken =
      [Token.string ⟨0, 5⟩] := by
    rw [hfun, hrev]
    show [LeanLLVM.JSON.tokenOf (recWord 10 0 5)] = [Token.string ⟨0, 5⟩]
    rw [emitted_string_token 0 5 (by decide) (by decide)]
  exact ⟨h, by rw [h]; decide, by rw [h]; decide⟩

/-! ### The composed public outcome

The theorem is at `Limits.default`, the public route's limit tuple, where
`producerSound`, `walkDecidesLikeReference_default` and
`stagedTokensAgree_default` are unconditional.  `ProducerLink` is the accepted
narrowing; every other premise is the caller's own (a readable ABI input, its
frame below the allocator, 64-bit bounds, and the producer's fits record). -/

/-- **The composed native-entry outcome.**  For every input within the model's
limits and every executable producer linked to the model, the exported entry
returns an object at `a0 + 48` whose decoded outcome is the reference outcome:
the gate refusal is the reference's `.inputTooLong`; a status-zero producer
returns the reference's tape value at the pointer; and a non-zero producer
returns the reference's own error, not the producer's diagnostic. -/
theorem entry_contract
    (P : AbiProducer) (m : Mem) (inPtr n a0 next' : Nat)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hptr : inPtr < 2 ^ 64)
    (hfit : AbiProducerFits P n)
    (hlink : ProducerLink P Limits.default hIn.inputBytes) :
    ∃ (m' : Mem) (p : Nat) (out : ByteArray),
      p = a0 + 48 ∧
      runFuel (entryCallsAt P next') 1 nativeEntryFunction
        (tapeEntryState inPtr Limits.default.maxInput Limits.default.maxDepth
          Limits.default.maxTokens a0 m) =
        some (.ret (some (.ptr p)) m') ∧
      objectBytes m' p = some out ∧
      (Limits.default.maxInput < n ∨ 2 ^ 30 - 1 < n →
        decodeNativeOut Limits.default (ByteString.literal hIn.inputBytes) out =
          .error .inputTooLong) ∧
      (¬ (Limits.default.maxInput < n ∨ 2 ^ 30 - 1 < n) → P.status = 0 →
        ∃ (t : NativeTape) (rt : Tape),
          decodeNativeOut Limits.default (ByteString.literal hIn.inputBytes) out = .ok t ∧
          parseBytes Limits.default (ByteString.literal hIn.inputBytes) = .ok rt ∧
          t.tokens = rt.tokens ∧ t.input = rt.input ∧ t.count = rt.tokens.length ∧
          NativeWords t P.records) ∧
      (¬ (Limits.default.maxInput < n ∨ 2 ^ 30 - 1 < n) → P.status ≠ 0 →
        ∃ e : ParseError,
          parseBytes Limits.default (ByteString.literal hIn.inputBytes) = .error e ∧
          decodeNativeOut Limits.default (ByteString.literal hIn.inputBytes) out =
            .error e) := by
  by_cases hgate : Limits.default.maxInput < n ∨ 2 ^ 30 - 1 < n
  · -- the gate refuses: the landed theorem's own `.inputTooLong`
    have hlen : Limits.default.maxInput < n := by
      have hdefault : Limits.default.maxInput = 1048576 := rfl
      omega
    obtain ⟨m', p, out, haddr, -, -, hrun, hobj, -, hdec⟩ :=
      entry_overLimit_refusal P m inPtr n Limits.default.maxInput
        Limits.default.maxDepth Limits.default.maxTokens a0 next' Limits.default
        hIn hframe hn hptr (by decide) (by decide) (by decide) hgate hlen
    refine ⟨m', p, out, haddr, hrun, hobj, ?_, ?_, ?_⟩
    · intro _; exact hdec
    · intro h; exact absurd hgate h
    · intro h; exact absurd hgate h
  · -- the gate is open: the accepting and refusing arms at the executable producer
    have hmaxlt : Limits.default.maxInput < 2 ^ 64 := by decide
    have hdepth : Limits.default.maxDepth < 2 ^ 64 := by decide
    have htokens : Limits.default.maxTokens < 2 ^ 64 := by decide
    obtain ⟨m', p, out, haddr, -, hrun, hobj, hpack, -, -, hacc⟩ :=
      entry_accept_exit P m inPtr n Limits.default.maxInput Limits.default.maxDepth
        Limits.default.maxTokens a0 next' Limits.default
        hIn hframe hn hptr hmaxlt hdepth htokens hgate hfit
    refine ⟨m', p, out, haddr, hrun, hobj, ?_, ?_, ?_⟩
    · intro h; exact absurd h hgate
    · intro _ hok
      obtain ⟨t, hdec, hcount, hnw, htok⟩ := hacc hok
      -- the model's acceptance, from the link's deciding direction
      obtain ⟨ws, hprod⟩ := hlink.decides.1 hok
      obtain ⟨rt, hrt⟩ :=
        (producerSound.decides hIn.inputBytes).1 ⟨ws, hprod⟩
      have hrec : P.records = ws := hlink.records ws hprod
      have hfun : LeanLLVM.JSON.recordToken =
          (LeanLLVM.JSON.tokenOf : UInt64 → Token) :=
        funext recordToken_eq_tokenOf
      have hmap : ws.map LeanLLVM.JSON.tokenOf = ws.map LeanLLVM.JSON.recordToken := by
        rw [← hfun]
      have htest : t.tokens = rt.tokens := by
        rw [htok, hrec, hmap]
        exact (stagedTokensAgree_default hIn.inputBytes ws hprod rt hrt).symm
      have hstatus0 : statusOf out = 0 := by
        rw [hpack.status_eq]
        simpa [AbiProducer.refusal] using hok
      have htin : t.input = rt.input := by
        have htinput : t.input = ByteString.literal hIn.inputBytes := by
          rw [decodeNativeOut_unfold, hstatus0] at hdec
          cases hdec
          rfl
        rw [htinput]
        exact ((parseRef_sound Limits.default
          (ByteString.literal hIn.inputBytes)).1 rt hrt).1.symm
      have hcountlen : t.count = rt.tokens.length := by
        have hrtok : rt.tokens = ws.map LeanLLVM.JSON.recordToken :=
          stagedTokensAgree_default hIn.inputBytes ws hprod rt hrt
        rw [hrtok, List.length_map, ← hrec, ← hfit.count_eq, ← hcount]
      exact ⟨t, rt, hdec, hrt, htest, htin, hcountlen, hnw⟩
    · intro _ hne
      -- the reference refuses: the model cannot accept, so `parseBytes` errors
      have hnoModel : ¬ ∃ ws, producer Limits.default hIn.inputBytes = .ok ws := by
        rintro ⟨ws, hw⟩
        exact hne (hlink.decides.2 ⟨ws, hw⟩)
      have hnoRef : ¬ ∃ t, parseBytes Limits.default
          (ByteString.literal hIn.inputBytes) = .ok t := by
        rintro ⟨t, ht⟩
        exact hnoModel ((producerSound.decides hIn.inputBytes).2 ⟨t, ht⟩)
      obtain ⟨e, he⟩ : ∃ e : ParseError,
          parseBytes Limits.default (ByteString.literal hIn.inputBytes) = .error e := by
        cases h : parseBytes Limits.default (ByteString.literal hIn.inputBytes) with
        | ok t => exact absurd ⟨t, h⟩ hnoRef
        | error e => exact ⟨e, rfl⟩
      have hstatus : P.refusal.status ≠ 0 := by
        simpa [AbiProducer.refusal] using hne
      refine ⟨e, he, ?_⟩
      rw [decodeNativeOut_refused (l := Limits.default)
        (input := ByteString.literal hIn.inputBytes) (out := out)
        (r := P.refusal) hpack hstatus, he]

/-! ### Non-triviality

The executed document `"12345"` with the model's own record word instantiates the
theorem's hypotheses and its conclusion: the ABI input witness is
`abiWitnessInput5Ok`, the producer fits record is discharged by `decide`, the link's
model side is the compiler's evaluation of `producer` on those bytes, and the
conclusion is `entry_contract`'s at that instance. -/

/-- The model's outcome on `"12345"`: one number record over `[0, 5)`. -/
theorem entryContractWitnessModel :
    producer Limits.default [0x31, 0x32, 0x33, 0x34, 0x35] = .ok [85899345929] := by
  decide

/-- The witness producer: the model's status-zero outcome on `"12345"`. -/
def entryContractWitnessP : AbiProducer :=
  { status := 0, reason := 0, found := 0, lit := 0, offset := 0,
    count := 1, records := [85899345929] }

/-- The witness producer fits the five-byte input. -/
theorem entryContractWitnessFits : AbiProducerFits entryContractWitnessP 5 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- The witness producer is linked to the model. -/
theorem entryContractWitnessLink :
    ProducerLink entryContractWitnessP Limits.default abiWitnessInput5Ok.inputBytes := by
  have hmodel : producer Limits.default abiWitnessInput5Ok.inputBytes =
      .ok [85899345929] := entryContractWitnessModel
  refine ⟨?_, ?_⟩
  · constructor
    · intro _; exact ⟨[85899345929], hmodel⟩
    · intro _; rfl
  · intro ws h
    rw [hmodel] at h
    cases h
    rfl

/-- **The theorem's conclusion is inhabited.**  At the five-byte document `"12345"`
with the witness producer, the exported entry returns the reference's tape value
in the object at the pointer. -/
theorem entry_contract_witness :
    ∃ (m' : Mem) (p : Nat) (out : ByteArray) (t : NativeTape) (rt : Tape),
      p = 0x2000 + 48 ∧
      runFuel (entryCallsAt entryContractWitnessP 0) 1 nativeEntryFunction
        (tapeEntryState 0x1000 Limits.default.maxInput Limits.default.maxDepth
          Limits.default.maxTokens 0x2000
          (abiWitnessInput 0x1000 5 6 [0x31, 0x32, 0x33, 0x34, 0x35])) =
        some (.ret (some (.ptr p)) m') ∧
      objectBytes m' p = some out ∧
      decodeNativeOut Limits.default
        (ByteString.literal [0x31, 0x32, 0x33, 0x34, 0x35]) out = .ok t ∧
      parseBytes Limits.default
        (ByteString.literal [0x31, 0x32, 0x33, 0x34, 0x35]) = .ok rt ∧
      t.tokens = rt.tokens ∧ t.count = rt.tokens.length ∧
      NativeWords t [85899345929] := by
  obtain ⟨m', p, out, haddr, hrun, hobj, -, hacc, -⟩ :=
    entry_contract entryContractWitnessP
      (abiWitnessInput 0x1000 5 6 [0x31, 0x32, 0x33, 0x34, 0x35])
      0x1000 5 0x2000 0 abiWitnessInput5Ok (by decide) (by decide) (by decide)
      entryContractWitnessFits entryContractWitnessLink
  obtain ⟨t, rt, hdec, hrt, htok, -, hcnt, hnw⟩ :=
    hacc (by decide : ¬ (Limits.default.maxInput < 5 ∨ 2 ^ 30 - 1 < 5)) rfl
  exact ⟨m', p, out, t, rt, haddr, hrun, hobj, hdec, hrt, htok, hcnt, hnw⟩

/-! ### Axiom report

Each declaration is pinned at or below the refinement ceiling
`[propext, Classical.choice, Quot.sound]`, and the walk's guard-false arm is
pinned with the module so its citation carries its footprint. -/

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.ProducerLink' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProducerLink

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryDocInput' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocInput

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryDocInput_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocInput_mem

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryDocW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocW

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryDocSRet_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocSRet_frame

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryDocSummary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocSummary

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryDoc_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_object

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryDoc_object_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_object_control

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entry_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_contract

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryContractWitnessP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryContractWitnessP

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryContractWitnessModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryContractWitnessModel

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryContractWitnessFits' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryContractWitnessFits

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entryContractWitnessLink' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryContractWitnessLink

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryOutcome.entry_contract_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_contract_witness

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entry_guard_false_ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_guard_false_ub

end LeanLLVM.Refinement.JsonTapeEntryOutcome
