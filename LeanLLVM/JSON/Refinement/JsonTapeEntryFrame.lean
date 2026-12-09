/-
The adapter's frame at the producer call.

`fastArgs` names the eight values the adapter passes to the producer symbol:
the input data past its four-word header, the document length, the three
limits, the record buffer, the length again as the capacity, and the output
header.  `fastStageFrame` names the staging frame those values describe.

`entryStaging_wrapper_step` runs the exported entry's one control step at that
call; `entryStaging_dispatch` pins the entry body, the adapter's call site and
the release manifest's substitution; `entryStaging_frame` relates the frame's
argument vector to `fastArgs` and states the capacity and token bounds.

The staging rows are stated at these values and live in
`JsonTapeEntryStaging`.  This module holds only the adapter's interface, so a
consumer that needs the frame does not import the staging consumer's whole
cone.
-/
import LeanLLVM.JSON.Refinement.JsonTapeEntryIR
import LeanLLVM.JSON.Refinement.JsonTapeAbiIR
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base

namespace LeanLLVM.Refinement

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.JSON.Refinement
open LeanLLVM.JSON.Refinement.TapeEntry
open LeanLLVM.Refinement.JsonTapeStaging

/-- The eight values the adapter passes to the producer symbol: the input data
past its header, the document length, the three limits, the record buffer, the
document length again as the capacity, and the output header. -/
def fastArgs (inPtr n maxInput maxDepth maxTokens recv out : Nat) : List Value :=
  [.ptr (inPtr + 24), .int 64 (BitVec.ofNat 64 n), .int 64 (BitVec.ofNat 64 maxInput),
   .int 64 (BitVec.ofNat 64 maxDepth), .int 64 (BitVec.ofNat 64 maxTokens), .ptr recv,
   .int 64 (BitVec.ofNat 64 n), .ptr out]

/-- The staging frame at the adapter's call: data is the input past its
four-word header, and the capacity argument is the document length. -/
def fastStageFrame (l : Limits) (bs : List UInt8) (inPtr recv out base alloc : Nat)
    (arena : StageArena bs base) : StageFrame l bs :=
  { data := inPtr + 24, recv := recv, cap := bs.length, out := out,
    base := base, alloc := alloc, arena := arena }


theorem entryStaging_wrapper_step (calls : Calls)
    (v0 v1 v2 v3 : Value) (g : Nat) (mem : Mem) (a0 p : Nat) (mem' : Mem) (nxt : Nat)
    (hv0 : v0 ≠ .poison) (hv1 : v1 ≠ .poison) (hv2 : v2 ≠ .poison) (hv3 : v3 ≠ .poison)
    (hcall : calls "run_tape_entry" [v0, v1, v2, v3, .ptr g] mem a0 =
      some { ret := .ptr p, mem := mem', next := nxt }) :
    let s : State :=
      { EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0 with
        env := ("@leanllvm_json_tape_flat", .ptr g) ::
          (EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0).env }
    evalOperands s [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"),
        (Ty.int 64, .reg "%2"), (Ty.int 64, .reg "%3"),
        (Ty.ptr, .global "@leanllvm_json_tape_flat")] =
      some [v0, v1, v2, v3, .ptr g] ∧
    ∃ s' : State,
      LeanLLVM.step calls nativeEntryFunction s = .ret (some (.ptr p)) s' ∧
      s'.mem = mem' ∧ s'.next = nxt
  := by
  dsimp only
  let s : State :=
    { EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0 with
      env := ("@leanllvm_json_tape_flat", .ptr g) ::
        (EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0).env }
  change (evalOperands s [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"),
        (Ty.int 64, .reg "%2"), (Ty.int 64, .reg "%3"),
        (Ty.ptr, .global "@leanllvm_json_tape_flat")] =
      some [v0, v1, v2, v3, .ptr g] ∧
    ∃ s' : State,
      LeanLLVM.step calls nativeEntryFunction s = .ret (some (.ptr p)) s' ∧
      s'.mem = mem' ∧ s'.next = nxt)
  have hl0 : lookupName s.env "%0" = some v0 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%0")]
    simp [lookupName, List.map, List.zipWith]
  have hl1 : lookupName s.env "%1" = some v1 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%1")]
    simp [lookupName, List.map, List.zipWith]
  have hl2 : lookupName s.env "%2" = some v2 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%2")]
    simp [lookupName, List.map, List.zipWith]
  have hl3 : lookupName s.env "%3" = some v3 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%3")]
    simp [lookupName, List.map, List.zipWith]
  have e0 : evalOperand s (.reg "%0") = some v0 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%0") (v := v0) hl0 (hv := hv0)
  have e1 : evalOperand s (.reg "%1") = some v1 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%1") (v := v1) hl1 (hv := hv1)
  have e2 : evalOperand s (.reg "%2") = some v2 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%2") (v := v2) hl2 (hv := hv2)
  have e3 : evalOperand s (.reg "%3") = some v3 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%3") (v := v3) hl3 (hv := hv3)
  have eg : evalOperand s (.global "@leanllvm_json_tape_flat") = some (.ptr g) := by
    simp [evalOperand, s, EntryState, nativeEntryFunction, List.map, List.zip, List.zipWith,
      lookupName]
  have hargs : evalOperands s [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"),
      (Ty.int 64, .reg "%2"), (Ty.int 64, .reg "%3"),
      (Ty.ptr, .global "@leanllvm_json_tape_flat")] = some [v0, v1, v2, v3, .ptr g] := by
    simp [evalOperands, e0, e1, e2, e3, eg]
  constructor
  · exact hargs
  · let s' : State := { s with env := ("%5", .ptr p) :: s.env, mem := mem', next := nxt }
    refine ⟨s', ?_, rfl, rfl⟩
    have hpc : s.pc = "entry" := by
      simp [s, EntryState, nativeEntryFunction, Function.entry?, List.head?, Option.map,
        Option.getD]
    have hsm : s.mem = mem := rfl
    have hsn : s.next = a0 := rfl
    have hc' : calls "run_tape_entry" [v0, v1, v2, v3, .ptr g] s.mem s.next =
        some { ret := .ptr p, mem := mem', next := nxt } := by
      rw [hsm, hsn]
      exact hcall
    let b : Block :=
      { name := "entry",
        instrs :=
          [Instr.call "%5" (Ty.ptr) "run_tape_entry"
             [(Ty.ptr, Operand.reg "%0"), (Ty.int 64, Operand.reg "%1"),
              (Ty.int 64, Operand.reg "%2"), (Ty.int 64, Operand.reg "%3"),
              (Ty.ptr, Operand.global "@leanllvm_json_tape_flat")]],
        term := Term.ret (Ty.ptr) (some (Operand.reg "%5")) }
    have hfind : nativeEntryFunction.findBlock "entry" = some b := by
      simp [nativeEntryFunction, b, Function.findBlock, findBlockList]
    have hcode : denoteCode calls b.instrs s = some s' := by
      have hb : b.instrs =
          [Instr.call "%5" (Ty.ptr) "run_tape_entry"
             [(Ty.ptr, Operand.reg "%0"), (Ty.int 64, Operand.reg "%1"),
              (Ty.int 64, Operand.reg "%2"), (Ty.int 64, Operand.reg "%3"),
              (Ty.ptr, Operand.global "@leanllvm_json_tape_flat")]] := rfl
      rw [hb, denoteCode_cons_of _ _ _ _ _
        (LeanLLVM.Refinement.BlockSemantics.evalInstr_call hargs hc')]
      rfl
    have hterm : execTerm s' b.term = .ret (some (.ptr p)) s' := by
      have h5 : evalOperand s' (.reg "%5") = some (.ptr p) :=
        LeanLLVM.evalOperand_reg_of (lookupName_cons_self "%5" (.ptr p) s.env)
      simp only [b, execTerm, h5]
    simp only [LeanLLVM.step, hpc, hfind, hcode, hterm]
set_option maxHeartbeats 8000000 in
theorem entryStaging_dispatch :
    nativeEntryFunction.blocks =
      [{ name := "entry",
         instrs :=
           [Instr.call "%5" (Ty.ptr) "run_tape_entry"
              [(Ty.ptr, Operand.reg "%0"), (Ty.int 64, Operand.reg "%1"),
               (Ty.int 64, Operand.reg "%2"), (Ty.int 64, Operand.reg "%3"),
               (Ty.ptr, Operand.global "@leanllvm_json_tape_flat")]],
         term := Term.ret (Ty.ptr) (some (Operand.reg "%5")) }] ∧
    (abiBody.findBlock "47").map (fun b => b.instrs) = some abi47Instrs ∧
    Instr.call "%61" (Ty.int 64) "%4"
      [(Ty.ptr, Operand.reg "%48"), (Ty.int 64, Operand.reg "%22"),
       (Ty.int 64, Operand.reg "%1"), (Ty.int 64, Operand.reg "%2"),
       (Ty.int 64, Operand.reg "%3"), (Ty.ptr, Operand.reg "%60"),
       (Ty.int 64, Operand.reg "%22"), (Ty.ptr, Operand.reg "%6")] ∈ abi47Instrs ∧
    ("%4", .contract "leanllvm_json_tape_flat") ∈ releaseManifest.substitutions ∧
    releaseManifest.entryEdge = .parsed "entry" "run_tape_entry"
  := by
  decide

theorem entryStaging_frame (l : Limits) (bs : List UInt8) (inPtr recv out base alloc : Nat)
    (arena : StageArena bs base) (hmaxTokens : bs.length ≤ l.maxTokens) :
    StageFrame.args (fastStageFrame l bs inPtr recv out base alloc arena) =
      fastArgs inPtr bs.length l.maxInput l.maxDepth l.maxTokens recv out ∧
    (fastStageFrame l bs inPtr recv out base alloc arena).cap = bs.length ∧
    bs.length ≤ (fastStageFrame l bs inPtr recv out base alloc arena).cap ∧
    bs.length ≤ l.maxTokens
  := by
  exact ⟨rfl, rfl, Nat.le_refl _, hmaxTokens⟩

