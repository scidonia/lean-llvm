/-
The entry theorem: the exported entry's observable contract.

The accept and gate statements are universal over the caller state, the input
memory and length, the limit tuple and the `AbiProducer`, at the exported
symbol's two arms; the guard-false statement is universal in the walk's call
environment, register file and entry state.

* The accept arm (`entry_accept_exit`) returns the packed object for an
  `AbiProducer` that fits the input, at `a0 + 48` past the caller's frame.  On a
  status-zero producer its decoded tape has the producer's count, records and
  tokens.  The object's extent and header are `abi_accept_packed`'s and its
  records are `abi_accept_run`'s result; the entry's one control step runs
  `run_tape_entry` through `entryCallsAt`, and `entryCallsAt_run_tape_entry` with
  `entryStaging_wrapper_step` resolves it to the producer body's own run.

* The gate refusal (`entry_overLimit_refusal`) is the adapter's own refusal: the
  entry returns the object at `a0 + 48`, the object is `PackedResult` of the gate
  refusal for the input length (status 2, extent 16, offset `n`), and the
  caller's input frame is untouched.  The wrapper replays the reference's
  `.inputTooLong` whenever the reference's own limit is below the input length
  (`l.maxInput < n`).

* The guard-false input (`entry_guard_false_ub`) is undefined behaviour: the walk
  steps into the undefined block `43`, so the run is `ub` after two control
  steps, not a divergent run.

The parsed walk chain — prologue, guard block, dispatch to return — is concrete in
one executed document: a five-byte string at the exported entry's own literal
state.  There is no universal walk refinement in this tree (`producer` and
`walkRun` are the model, and `WalkSim` is conditional on its interface), so the
universal part is the exported symbol's arms, and the executed part is this one
document's parsed walk chain, not every document.

The executed accept chain returns status zero with the record buffer holding the
string token's word over its span; the executed refusing chain returns status one
through the validator's refusing exit and the shared return block.  The refusing
chain establishes that return and the phase-bound progress; it is not by itself a
claim about the reference error, which the gate refusal's replay supplies above.

The entry-to-dispatch bridge is discharged by execution, not by a state
identity: the dispatch state is the literal state the entry's own prologue and
guard produce, and the chain is re-run there.  The entry phase's postcondition in
`JsonTapeEntrySim` is a `Classical.choose` result and exposes only its frame, so
no theorem identifies that state with a literal; instead the literal is built by
the same `step` chain the entry executes, and the phase and summary algebra
composes the two runs without transporting a summary between states.

Trust ledger.

(a) What these theorems rest on.  Every run statement is about `LeanLLVM.step`
and `runFuel` over the parsed `walkRealFunction` and `nativeEntryFunction` (the
guard-false statement over an arbitrary `Calls` and `walkRealFunction`), under
the `Calls` environments `entryDocAcceptSub`, `entryDocRefuseSub` and
`entryCallsAt`, over the model's sparse `Mem`; `emitted_string_token` and
`token_control` are token-algebra identities, `entryDoc_accept_reads` reads
`Mem`, and `entryDoc_dispatch_frame` is a `WalkFrame`.  The exported
symbol's accept arm is built from `abi_accept_run`, `abi_accept_packed`,
`entryCallsAt_run_tape_entry` and `entryStaging_wrapper_step`; its refusal arm is
`tapeEntry_refusal_exit`; the token claim is `abi_accept_nativeWords` with
`recordToken_eq_tokenOf`.  The executed document's memory reads are the model's
`Mem`: the caller's window, the staged entry array, the escape array, the record
buffer and the walk's own allocations.

(b) What the release still assumes, and these theorems do not establish.
* the compiled object computes the pinned IR (backend): used wherever a statement
  is read as a claim about the compiled artefact, including the accept and gate
  object rows;
* the loader binds `run_tape_entry`, `llvm.memset.p0.i64`,
  `llvm.lifetime.start.p0` and `llvm.lifetime.end.p0` (linker/loader): used by
  the entry's one step and by the walk's prologue and call blocks;
* the host's `lean_alloc_sarray` and `lean_dec` are the adapter's allocation
  discipline (runtime/allocation): used by the accept and gate objects' extent
  and ownership rows;
* the producer behind `%4` is the `AbiProducer` the accept arm is parameterised
  by (FFI): used by every accept conclusion drawn from `P`;
* `flat_validate_body` is the call environment's contract at the validator call
  (FFI/intrinsic): used by the executed accept and refuse chains, whose
  environments `entryDocAcceptSub` and `entryDocRefuseSub` stand in for it.
-/
import LeanLLVM.JSON.Refinement.JsonTapeEntryOverLimit
import LeanLLVM.JSON.Refinement.JsonTapeEntryClose
import LeanLLVM.JSON.Refinement.JsonTapeEntryStaging
import LeanLLVM.JSON.Refinement.JsonTapeEntrySuccess
import LeanLLVM.JSON.Refinement.JsonTapeAbiIR
import LeanLLVM.JSON.Refinement.NativeEntry
import LeanLLVM.JSON.TapePacked

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement.JsonTapeEntryTheorem

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonTapeWalkIR
open LeanLLVM.Refinement.JsonTapeWalkEntrySim
open LeanLLVM.Refinement.JsonTapeEntryClose
open LeanLLVM.JSON.Refinement
open LeanLLVM.JSON.Refinement.TapeEntry

/-! ### The executed document

The five-byte string `"a\n"` at window `2000`, its entry array `[0, 4]` at `40`
with the past-the-end sentinel `5` at `48`, its escape position `2` at `64`, the
guard word at `108`, and the caller's record buffer at `3000`.  The prologue
allocates the walk's own frame at `next0 .. next0 + 1767`; the staged entry
array, escape position and guard word sit inside it at
`next0 + 32 .. next0 + 551`, which is what the guard's premises keep clear of
the container frame at `next0 + 552` and the error record.  The window at
`2000` and the buffer at `3000` are outside the frame. -/

/-- The caller's memory at the exported walk entry. -/
def entryDocMem : Mem :=
  [(40, 0), (41, 0), (42, 0), (43, 0), (44, 4), (45, 0), (46, 0), (47, 0),
   (48, 5), (49, 0), (50, 0), (51, 0), (64, 2), (65, 0), (66, 0), (67, 0),
   (108, 0), (109, 0), (110, 0), (111, 0), (112, 0), (113, 0), (114, 0),
   (115, 0), (2000, 0x22), (2001, 0x61), (2002, 0x5C), (2003, 0x6E),
   (2004, 0x22)]

/-- The caller's register file at the exported walk entry. -/
def entryDocEnv : Env :=
  [("%1", .ptr 2000), ("%2", .int 64 5#64), ("%3", .ptr 40),
   ("%4", .ptr 64), ("%5", .int 64 1#64), ("%8", .ptr 100),
   ("%9", .ptr 3000), ("%10", .ptr 3008), ("%11", .ptr 3016),
   ("%12", .ptr 3024), ("%13", .ptr 200), ("@.str", .ptr 0)]

/-- The state at the walk's exported entry, with the allocator base `0`. -/
def entryDocState : State :=
  { env := entryDocEnv, mem := entryDocMem, next := 0, pc := walkEntryLabel,
    pre := some walkEntryLabel }

/-- The state the entry's prologue and guard land in: block `39`, entered from
the exported entry. -/
def entryDocS39 : State :=
  jumpTarget (stateAt entryDocEnv entryDocState)
    (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
      (stateAt entryDocEnv entryDocState))

/-- The dispatch cutpoint `45`, entered from the guard block `39`. -/
def entryDocDispatch : State :=
  jumpTarget entryDocS39
    (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction entryDocS39)

/-- The accepting validator environment: every callee resolves to the accepting
status one with memory and allocator state unchanged. -/
def entryDocAcceptSub : Calls := closeAcceptSub

/-- The refusing validator environment: `flat_validate_body` returns status zero
and writes the two out-parameter words at the call's own pointers; no other
callee resolves. -/
def entryDocRefuseSub : Calls := fun callee args mem next =>
  match callee, args with
  | "flat_validate_body", [_, _, _, _, _, _, .ptr a15, .ptr a16] =>
      some { ret := .int 32 0,
             mem := writeBytes (writeBytes mem a15 (natToBytes 0 4))
               a16 (natToBytes 0 8),
             next := next }
  | _, _ => none

/-! ### The accept chain, one control step per declaration -/

def entryDocS160 : State := jumpTarget entryDocDispatch
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocDispatch)
def entryDocS167 : State := jumpTarget entryDocS160
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS160)
def entryDocS173 : State := jumpTarget entryDocS167
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS167)
def entryDocS185 : State := jumpTarget entryDocS173
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS173)
def entryDocS189 : State := jumpTarget entryDocS185
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS185)
def entryDocS196 : State := jumpTarget entryDocS189
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS189)
def entryDocS198 : State := jumpTarget entryDocS196
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS196)
def entryDocS280 : State := jumpTarget entryDocS198
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS198)
def entryDocS286 : State := jumpTarget entryDocS280
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS280)
def entryDocS578 : State := jumpTarget entryDocS286
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS286)
def entryDocS579 : State := jumpTarget entryDocS578
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS578)
def entryDocSRet : State := jumpTarget entryDocS579
  (LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS579)

theorem entryDoc_step_581 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      (stateAt entryDocEnv entryDocState) = .jump entryDocS39 := rfl
theorem entryDoc_step_39 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS39 =
      .jump entryDocDispatch := rfl
theorem entryDoc_step_45 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocDispatch = .jump entryDocS160 := rfl
theorem entryDoc_step_160 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS160 = .jump entryDocS167 := rfl
theorem entryDoc_step_167 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS167 = .jump entryDocS173 := rfl
theorem entryDoc_step_173 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS173 = .jump entryDocS185 := rfl
theorem entryDoc_step_185 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS185 = .jump entryDocS189 := rfl
theorem entryDoc_step_189_accept :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS189 = .jump entryDocS196 := rfl
theorem entryDoc_step_196 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS196 = .jump entryDocS198 := rfl
theorem entryDoc_step_198 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS198 = .jump entryDocS280 := rfl
theorem entryDoc_step_280 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS280 = .jump entryDocS286 := rfl
theorem entryDoc_step_286 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS286 = .jump entryDocS578 := rfl
theorem entryDoc_step_578 :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS578 = .jump entryDocS579 := rfl
theorem entryDoc_step_579_ret :
    LeanLLVM.step (walkCalls entryDocAcceptSub) walkRealFunction entryDocS579 =
      .ret (some (.int 32 (BitVec.ofNat 32 statusOk))) entryDocSRet := rfl

/-- From the dispatch, twelve control steps return status zero. -/
theorem entryDoc_run_accept :
    runFuel (walkCalls entryDocAcceptSub) 12 walkRealFunction entryDocDispatch =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk))) entryDocSRet.mem) := by
  rw [show (12 : Nat) = 11 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocDispatch entryDocS160 entryDoc_step_45 11]
  rw [show (11 : Nat) = 10 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS160 entryDocS167 entryDoc_step_160 10]
  rw [show (10 : Nat) = 9 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS167 entryDocS173 entryDoc_step_167 9]
  rw [show (9 : Nat) = 8 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS173 entryDocS185 entryDoc_step_173 8]
  rw [show (8 : Nat) = 7 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS185 entryDocS189 entryDoc_step_185 7]
  rw [show (7 : Nat) = 6 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS189 entryDocS196 entryDoc_step_189_accept 6]
  rw [show (6 : Nat) = 5 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS196 entryDocS198 entryDoc_step_196 5]
  rw [show (5 : Nat) = 4 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS198 entryDocS280 entryDoc_step_198 4]
  rw [show (4 : Nat) = 3 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS280 entryDocS286 entryDoc_step_280 3]
  rw [show (3 : Nat) = 2 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS286 entryDocS578 entryDoc_step_286 2]
  rw [show (2 : Nat) = 1 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS578 entryDocS579 entryDoc_step_578 1]
  simp only [runFuel, entryDoc_step_579_ret]

/-! ### The refusal chain -/

def entryDocR193 : State := jumpTarget entryDocS189
  (LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction entryDocS189)
def entryDocR579 : State := jumpTarget entryDocR193
  (LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction entryDocR193)
def entryDocRRet : State := jumpTarget entryDocR579
  (LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction entryDocR579)

theorem entryDocR_step_581 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      (stateAt entryDocEnv entryDocState) = .jump entryDocS39 := rfl
theorem entryDocR_step_39 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction entryDocS39 =
      .jump entryDocDispatch := rfl
theorem entryDocR_step_45 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocDispatch = .jump entryDocS160 := rfl
theorem entryDocR_step_160 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS160 = .jump entryDocS167 := rfl
theorem entryDocR_step_167 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS167 = .jump entryDocS173 := rfl
theorem entryDocR_step_173 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS173 = .jump entryDocS185 := rfl
theorem entryDocR_step_185 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS185 = .jump entryDocS189 := rfl
theorem entryDocR_step_189_refuse :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS189 = .jump entryDocR193 := rfl
theorem entryDocR_step_193 :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocR193 = .jump entryDocR579 := rfl
theorem entryDocR_step_579_refuse :
    LeanLLVM.step (walkCalls entryDocRefuseSub) walkRealFunction entryDocR579 =
      .ret (some (.int 32 (BitVec.ofNat 32 statusInvalid))) entryDocRRet := rfl

/-- From the dispatch, eight control steps through the validator's refusing
exit return status one. -/
theorem entryDoc_dispatch_run_refuse :
    runFuel (walkCalls entryDocRefuseSub) 8 walkRealFunction entryDocDispatch =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid)))
        entryDocRRet.mem) := by
  rw [show (8 : Nat) = 7 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocDispatch entryDocS160 entryDocR_step_45 7]
  rw [show (7 : Nat) = 6 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS160 entryDocS167 entryDocR_step_160 6]
  rw [show (6 : Nat) = 5 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS167 entryDocS173 entryDocR_step_167 5]
  rw [show (5 : Nat) = 4 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS173 entryDocS185 entryDocR_step_173 4]
  rw [show (4 : Nat) = 3 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS185 entryDocS189 entryDocR_step_185 3]
  rw [show (3 : Nat) = 2 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS189 entryDocR193 entryDocR_step_189_refuse 2]
  rw [show (2 : Nat) = 1 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocR193 entryDocR579 entryDocR_step_193 1]
  simp only [runFuel, entryDocR_step_579_refuse]

/-! ### The frames -/

theorem entryDoc_accept_reads :
    readBytes entryDocSRet.mem 40 4 = some (natToBytes 0 4) ∧
    readBytes entryDocSRet.mem 44 4 = some (natToBytes 4 4) ∧
    readBytes entryDocSRet.mem 48 4 = some (natToBytes 5 4) ∧
    readBytes entryDocSRet.mem 24 8 = some (natToBytes 0 8) ∧
    readBytes entryDocSRet.mem 3000 8 =
      some (natToBytes (recWord 10 0 5).toNat 8) := by
  decide

theorem entryDoc_dispatch_frame :
    WalkFrame entryDocDispatch.mem 5 [0, 4] 40 24 0 3000 32
      ⟨0, 0, 0, [], 0, []⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by
      have : j ≤ 2 := by simpa using hj
      omega
    rcases this with rfl | rfl | rfl <;> decide
  · decide
  · intro j hj
    simp at hj
  · intro j hj
    have hsp : (⟨0, 0, 0, [], 0, []⟩ : WSt).sp = 0 := rfl
    rw [hsp] at hj
    exact absurd hj (by omega)

/-! ### The phase and the summaries -/

/-- The exported entry's two-block phase: the prologue and the guard block,
landing at the dispatch cutpoint. -/
def entryDocPhase :
    WalkPhase (walkCalls entryDocAcceptSub) walkRealFunction
      (stateAt entryDocEnv entryDocState) 5 [0, 4] 40 24 0 3000 32 2 2 where
  s' := entryDocDispatch
  w' := ⟨0, 0, 0, [], 0, []⟩
  hrun := by
    intro k
    rw [show 2 + k = (k + 1) + 1 from by omega]
    rw [JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      (stateAt entryDocEnv entryDocState) entryDocS39 entryDoc_step_581 (k + 1)]
    rw [JsonTapeEntrySim.runFuel_jump (walkCalls entryDocAcceptSub) walkRealFunction
      entryDocS39 entryDocDispatch entryDoc_step_39 k]
  hframe := entryDoc_dispatch_frame
  hbound := by decide

/-- The refusing phase at the exported entry. -/
def entryDocRefusePhase :
    WalkPhase (walkCalls entryDocRefuseSub) walkRealFunction
      (stateAt entryDocEnv entryDocState) 5 [0, 4] 40 24 0 3000 32 2 2 where
  s' := entryDocDispatch
  w' := ⟨0, 0, 0, [], 0, []⟩
  hrun := by
    intro k
    rw [show 2 + k = (k + 1) + 1 from by omega]
    rw [JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      (stateAt entryDocEnv entryDocState) entryDocS39 entryDocR_step_581 (k + 1)]
    rw [JsonTapeEntrySim.runFuel_jump (walkCalls entryDocRefuseSub) walkRealFunction
      entryDocS39 entryDocDispatch entryDocR_step_39 k]
  hframe := entryDoc_dispatch_frame
  hbound := by decide

/-- The exported entry's accepting run at the phase-count bound. -/
theorem entryDoc_accept_fuel :
    runFuel (walkCalls entryDocAcceptSub) (16 * (2 + 1) + 8) walkRealFunction
      (stateAt entryDocEnv entryDocState) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk))) entryDocSRet.mem) := by
  have h : runFuel (walkCalls entryDocAcceptSub) (2 + 12) walkRealFunction
      (stateAt entryDocEnv entryDocState) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk))) entryDocSRet.mem) := by
    rw [entryDocPhase.hrun 12]
    exact entryDoc_run_accept
  exact runFuel_mono_le (by omega) h

/-- The exported entry's refusing run at the phase-count bound. -/
theorem entryDoc_refuse_fuel :
    runFuel (walkCalls entryDocRefuseSub) (16 * (2 + 1) + 8) walkRealFunction
      (stateAt entryDocEnv entryDocState) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid)))
        entryDocRRet.mem) := by
  have h : runFuel (walkCalls entryDocRefuseSub) (2 + 8) walkRealFunction
      (stateAt entryDocEnv entryDocState) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid)))
        entryDocRRet.mem) := by
    rw [entryDocRefusePhase.hrun 8]
    exact entryDoc_dispatch_run_refuse
  exact runFuel_mono_le (by omega) h

/-! ### The reference token of the emitted record -/

/-- The walk's tag-10 record is the string token over its own span. -/
theorem emitted_string_token (p c : Nat) (hp : p < 2 ^ 30) (hc : c < 2 ^ 30) :
    LeanLLVM.JSON.tokenOf (recWord 10 p c) = .string ⟨p, c⟩ := by
  rw [show LeanLLVM.Refinement.recWord 10 p c =
      LeanLLVM.JSON.enc 10 p c from rfl]
  unfold LeanLLVM.JSON.tokenOf
  rw [LeanLLVM.JSON.kindOf_enc (tag := 10) (start := p) (stop := c)
      (by decide) hp hc,
    LeanLLVM.JSON.startOf_enc (tag := 10) (start := p) (stop := c)
      (by decide) hp hc,
    LeanLLVM.JSON.stopOf_enc (tag := 10) (start := p) (stop := c)
      (by decide) hp hc]
  rfl

/-- The executed document's record buffer holds the string token's word. -/
theorem entryDoc_record_token :
    LeanLLVM.JSON.tokenOf (recWord 10 0 5) = .string ⟨0, 5⟩ ∧
    readBytes entryDocSRet.mem 3000 8 =
      some (natToBytes (recWord 10 0 5).toNat 8) :=
  ⟨emitted_string_token 0 5 (by decide) (by decide),
    entryDoc_accept_reads.2.2.2.2⟩

/-! ### The universal clauses at the exported symbol -/

/-- An over-limit input returns the gate's refusal object from the exported
symbol, past the caller's frame, and the wrapper replays the reference's
`.inputTooLong` whenever the limit is below the input length. -/
theorem entry_overLimit_refusal
    (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 next' : Nat) (l : Limits)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hptr : inPtr < 2 ^ 64)
    (hdepth : maxDepth < 2 ^ 64) (htokens : maxTokens < 2 ^ 64)
    (hmax : maxInput < 2 ^ 64)
    (hgate : maxInput < n ∨ 2 ^ 30 - 1 < n) (hlen : l.maxInput < n) :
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
      decodeNativeOut l (ByteString.literal hIn.inputBytes) out =
        .error .inputTooLong := by
  obtain ⟨m', p, out, haddr, hge, hfr, hrun, hobj, hpack, hdec, -, -⟩ :=
    tapeEntry_refusal_exit P m inPtr n maxInput maxDepth maxTokens a0 next' l
      hIn hframe hn hptr hdepth htokens hmax hgate hlen
  exact ⟨m', p, out, haddr, hge, hfr, hrun, hobj, hpack, hdec⟩

/-- The guard-false input steps into block `43` and is undefined: the run is
`ub` after two steps, not a divergent one. -/
theorem entry_guard_false_ub
    (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n epA errA a8 o winA strA next0 : Nat) (w8 : BitVec 64)
    (hpc : s0.pc = walkEntryLabel) (hpre : s0.pre = some walkEntryLabel)
    (hnext : s0.next = next0)
    (h1 : lookupName env "%1" = some (.ptr winA))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h8 : lookupName env "%8" = some (.ptr a8))
    (h9 : lookupName env "%9" = some (.ptr o))
    (h13 : lookupName env "%13" = some (.ptr errA))
    (hstr : lookupName env "@.str" = some (.ptr strA))
    (hwin : 1 ≤ winA) (hn : n < 2 ^ 64)
    (hep0_32 : epAt ep n 0 < 2 ^ 32)
    (hread26 : readBytes s0.mem (a8 + 8) 8 = some (natToBytes w8.toNat 8))
    (hepMem : ∀ j, j ≤ ep.length →
      readBytes s0.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4))
    (hepA_end : epA + (ep.length + 1) * 4 ≤ s0.next + 552)
    (hcurEp : s0.next + 32 ≤ epA)
    (herrataEp : errA + 16 ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ errA)
    (ha8cur : s0.next + 32 ≤ a8 + 8)
    (ha8err : errA + 16 ≤ a8 + 8 ∨ a8 + 16 ≤ errA)
    (hcurErr : errA + 16 ≤ s0.next + 24 ∨ s0.next + 32 ≤ errA)
    (hge : ¬ epAt ep n 0 < n) :
    runFuel (walkCalls sub) 2 walkRealFunction (stateAt env s0) = some .ub := by
  obtain ⟨s43, hstep, hpc43, hpre43, -⟩ :=
    JsonTapeEntrySim.blockEntry_step_unguarded sub env s0 ep n epA errA a8 o
      winA strA next0 w8
      hpc hpre hnext h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hread26 hepMem
      hepA_end hcurEp herrataEp ha8cur ha8err hcurErr hge
  rw [show (2 : Nat) = 1 + 1 from rfl,
    JsonTapeEntrySim.runFuel_jump (walkCalls sub) walkRealFunction
      (stateAt env s0) s43 hstep 1]
  have hub : LeanLLVM.step (walkCalls sub) walkRealFunction s43 = .ub := by
    rw [← stateAt_self s43]
    exact walk_entry_unguarded_from_43 sub s43.env s43 hpc43 hpre43
  simp only [runFuel, hub]

/-! ### Controls -/

/-- The string token over `[0, 5]` is not the token of a wrong stop or of a
wrong tag: the token detector has teeth. -/
theorem token_control :
    LeanLLVM.JSON.tokenOf (recWord 10 0 5) = .string ⟨0, 5⟩ ∧
    LeanLLVM.JSON.tokenOf (recWord 10 0 4) ≠ .string ⟨0, 5⟩ ∧
    LeanLLVM.JSON.tokenOf (recWord 2 0 5) ≠ .string ⟨0, 5⟩ := by
  refine ⟨emitted_string_token 0 5 (by decide) (by decide), ?_, ?_⟩
  · rw [emitted_string_token 0 4 (by decide) (by decide)]
    decide
  · rw [show LeanLLVM.Refinement.recWord 2 0 5 = LeanLLVM.JSON.enc 2 0 5 from rfl]
    unfold LeanLLVM.JSON.tokenOf
    rw [LeanLLVM.JSON.kindOf_enc (tag := 2) (start := 0) (stop := 5)
        (by decide) (by decide) (by decide),
      LeanLLVM.JSON.startOf_enc (tag := 2) (start := 0) (stop := 5)
        (by decide) (by decide) (by decide),
      LeanLLVM.JSON.stopOf_enc (tag := 2) (start := 0) (stop := 5)
        (by decide) (by decide) (by decide)]
    decide

/-- The accepting run's status-zero return is not the refusing run's
status-one return. -/
theorem status_control :
    (runFuel (walkCalls entryDocAcceptSub) (16 * (2 + 1) + 8) walkRealFunction
        (stateAt entryDocEnv entryDocState) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk))) entryDocSRet.mem)) ∧
    (runFuel (walkCalls entryDocRefuseSub) (16 * (2 + 1) + 8) walkRealFunction
        (stateAt entryDocEnv entryDocState) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid)))
        entryDocRRet.mem)) ∧
    statusOk = 0 ∧ statusInvalid = 1 ∧
    (BitVec.ofNat 32 statusOk ≠ BitVec.ofNat 32 statusInvalid) := by
  exact ⟨entryDoc_accept_fuel, entryDoc_refuse_fuel, rfl, rfl, by decide⟩

/-! ### The exported symbol's accept arm -/

/-- An accepting input returns the packed object for an `AbiProducer` that fits
it, at the exported symbol.  The entry's one control step resolves the adapter's
call to the producer body, returns the object at `a0 + 48` past the caller's
frame, and the object is the header and the producer's records; on a status-zero
producer the decoded tape has the producer's count, records and tokens. -/
theorem entry_accept_exit
    (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 next' : Nat) (l : Limits)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hptr : inPtr < 2 ^ 64) (hmaxlt : maxInput < 2 ^ 64)
    (hdepth : maxDepth < 2 ^ 64) (htokens : maxTokens < 2 ^ 64)
    (hgate : ¬ (maxInput < n ∨ 2 ^ 30 - 1 < n))
    (hP : AbiProducerFits P n) :
    ∃ (m' : Mem) (p : Nat) (out : ByteArray),
      p = a0 + 48 ∧
      a0 + 48 ≥ inPtr + 24 + hIn.capacity ∧
      runFuel (entryCallsAt P next') 1 nativeEntryFunction
        (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m) =
        some (.ret (some (.ptr p)) m') ∧
      objectBytes m' p = some out ∧
      PackedResult out P.refusal ∧
      out.size = 16 + 8 * P.records.length ∧
      (∀ (i : Nat) (hi : i < P.records.length),
        readBytes m' (p + 40 + 8 * i) 8 =
          some (natToBytes (recordAt P.records i hi).toNat 8)) ∧
      (P.status = 0 →
        ∃ t : NativeTape,
          decodeNativeOut l (ByteString.literal hIn.inputBytes) out = .ok t ∧
          t.count = P.count ∧ NativeWords t P.records ∧
          t.tokens = P.records.map LeanLLVM.JSON.tokenOf) := by
  obtain ⟨h1, h2⟩ := not_or.mp hgate
  have hmax : n ≤ maxInput := by omega
  have hbound : n ≤ 2 ^ 30 - 1 := by omega
  obtain ⟨m', p, hres⟩ :=
    abi_accept_run P m inPtr n maxInput maxDepth maxTokens a0
      hIn hframe hn hmaxlt hptr hmax hbound hP
  obtain ⟨out, hobj, hpacked⟩ :=
    abi_accept_packed P m inPtr n maxInput maxDepth maxTokens a0 m' p hP hres
  have hcall :=
    entryCallsAt_run_tape_entry P m inPtr maxInput maxDepth maxTokens a0 next' m' p
      hmaxlt hdepth htokens hres.run
  obtain ⟨-, s', hstep, hmem, -⟩ :=
    entryStaging_wrapper_step (entryCallsAt P next') (.ptr inPtr)
      (.int 64 (BitVec.ofNat 64 maxInput)) (.int 64 (BitVec.ofNat 64 maxDepth))
      (.int 64 (BitVec.ofNat 64 maxTokens)) 0 m a0 p m' next'
      (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hcall
  have hstep' : LeanLLVM.step (entryCallsAt P next') nativeEntryFunction
      (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m) =
      .ret (some (.ptr p)) s' := hstep
  have hrun : runFuel (entryCallsAt P next') 1 nativeEntryFunction
      (tapeEntryState inPtr maxInput maxDepth maxTokens a0 m) =
      some (.ret (some (.ptr p)) m') := by
    simp [runFuel, hstep', hmem]
  refine ⟨m', p, out, hres.addr, by omega, hrun, hobj, hpacked, ?_,
    hres.record_bytes, ?_⟩
  · rw [hpacked.extent]
    show 16 + 8 * P.count = 16 + 8 * P.records.length
    rw [hP.count_eq]
  · intro hok
    obtain ⟨out', t, hobj', hdec, hcnt, hNW, htok⟩ :=
      abi_accept_nativeWords P m inPtr n maxInput maxDepth maxTokens a0 m' p l
        hIn hP hok hres
    have hout : out' = out := by
      rw [hobj] at hobj'
      exact (Option.some.inj hobj').symm
    subst hout
    have hfun : LeanLLVM.JSON.recordToken =
        (LeanLLVM.JSON.tokenOf : UInt64 → Token) :=
      funext LeanLLVM.Refinement.recordToken_eq_tokenOf
    exact ⟨t, hdec, hcnt, hNW, by simpa only [hfun] using htok⟩

/-! ### Axiom report

Each declaration is pinned at or below the refinement ceiling
`[propext, Classical.choice, Quot.sound]`; its docstring records the observed
`#print axioms` message, so a proof that grows an axiom fails its guard. -/

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDocMem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocMem

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDocEnv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocEnv

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDocState' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocState

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDocRefuseSub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocRefuseSub

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_step_581' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_step_581

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_step_39' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_step_39

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_step_579_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_step_579_ret

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_run_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_run_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDocR_step_579_refuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDocR_step_579_refuse

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_dispatch_run_refuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_dispatch_run_refuse

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_accept_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_accept_fuel

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_refuse_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_refuse_fuel

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.emitted_string_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emitted_string_token

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entryDoc_record_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryDoc_record_token

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entry_overLimit_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_overLimit_refusal

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entry_guard_false_ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_guard_false_ub

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.token_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms token_control

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.status_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms status_control

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryTheorem.entry_accept_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_accept_exit

end LeanLLVM.Refinement.JsonTapeEntryTheorem
