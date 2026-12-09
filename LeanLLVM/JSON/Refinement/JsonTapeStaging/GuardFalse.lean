import LeanLLVM.JSON.Refinement.JsonTapeWalkEntrySim
import LeanLLVM.JSON.Refinement.JsonTapeEntrySim

/-!
# The flat walk's guard-false edge

`probes/install/ir/tape-flat-walk.ll:125-128` guards the walk's entry on the
staged entry word: `%38 = icmp ugt i64 %2, %37` (`n > ep[0]`), branching to
block `39` when true and block `43` when false.  The normalized fixture leaves
the entry block unlabelled, so the parser names it `581`, while block `43`'s
`phi` names its predecessor `14`: the entry occupies slot 14, the next slot
after the fourteen parameters `%0`-`%13`.  `JsonTapeEntrySim.blockEntry_step_unguarded`
states the same edge under the parser's synthetic `581`, and
`JsonTapeWalkEntrySim.walk_entry_unguarded_from_43` derives `.ub` from
`pre = some "581"`; this module states the same edge as a defined refusal under
the emitted `14`.

This module states that edge under the emitted label: block `43` entered from
`14` selects `%37` in `%44`, writes the three-word refusal record at the
caller's `err`, and block `579` selects status `1` and returns it.  The witness
`[0x20]` (one space) stages an empty entry stream, whose sentinel is the
document's length `1`, so the guard is false at a real input.
-/

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonTapeWalkIR
open LeanLLVM.Refinement.JsonTapeWalkEntrySim
open LeanLLVM.Refinement.JsonTapeEntrySim
open LeanLLVM.Refinement.BlockSemantics

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-! ### The emitted entry label -/

/-- The walk's entry block under the label its own `phi` names: the fourteen
parameters occupy slots `0`-`13`, so the unnamed entry block is `14` and its
first value is `%15`. -/
def blockEntryEmitted : Block := { blockEntry with name := "14" }

/-- The walk's blocks as the emitted text names them. -/
def walkEmittedFunction : Function :=
  { walkRealFunction with blocks := blockEntryEmitted :: block39 :: walkCutBlocks }

/-- The entry block terminates in the guard's branch. -/
theorem blockEntry_terminator :
    blockEntry.term = .condbr (.reg "%38") "39" "43" := rfl

/-- The entry block's last instruction is the guard `n > ep[0]` (`ugt`, so the
false arm is `n ≤ ep[0]`). -/
theorem blockEntry_guard :
    blockEntry.instrs.getLast? =
      some (.icmp "%38" .ugt 64 (.reg "%2") (.reg "%37")) := by decide

/-- Block `43`'s first instruction is its `phi`, with the incoming list the
entry lemma names. -/
theorem block43_head :
    block43.instrs.head? =
      some (.phi "%44" (.int 64)
        [("14", .reg "%37"), ("233", .reg "%241")]) := by decide

/-- The emitted function finds the entry under `14`. -/
theorem walkEmittedFunction_findBlock_14 :
    walkEmittedFunction.findBlock "14" = some blockEntryEmitted := by decide

/-- The emitted function finds block `43`. -/
theorem findBlock_43 : walkEmittedFunction.findBlock "43" = some block43 := by decide

/-- The emitted function finds block `579`. -/
theorem findBlock_579 : walkEmittedFunction.findBlock "579" = some block579 := by decide

/-! ### The false arm's two control steps -/

/-- Block `43`'s straight-line body entered from `14`: `%44` takes `%37` and
the three stores write the refusal record at the caller's `err`. -/
theorem block43_denote_from_14 (calls : Calls) (env : Env) (s : State)
    (ep : List Nat) (n errA : Nat)
    (hpre : (stateAt env s).pre = some "14")
    (h13 : lookupName env "%13" = some (.ptr errA))
    (h23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h37 : lookupName env "%37" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n 0)))) :
    denoteCode calls block43.instrs (stateAt env s) =
      some (stateAt
        (cells [("%44", .int 64 (BitVec.ofNat 64 (epAt ep n 0)))] env)
        { s with mem := (writeBytes
              (writeBytes
                (writeBytes s.mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
                (errA + 4) (natToBytes ((2 : BitVec 32)).toNat 4))
              (errA + 8)
              (natToBytes ((BitVec.ofNat 64 (epAt ep n 0)).toNat) 8)) }) := by
  unfold block43
  w1_lane7_block_eval

/-- Block `43` entered from the emitted predecessor `14`, with the resulting
state's shape exposed: `%44` takes `%37`, the three stores write the refusal
record at the caller's `err`, and the block branches to `579`.  The step
statement and the guard-false statement are both projections of this one run. -/
theorem block43_step_from_14_core (sub : Calls) (s : State)
    (ep : List Nat) (n errA : Nat)
    (hpc : s.pc = "43") (hpre : s.pre = some "14")
    (h13 : lookupName s.env "%13" = some (.ptr errA))
    (h23 : lookupName s.env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName s.env "%24" = some (.ptr (errA + 8)))
    (h37 : lookupName s.env "%37" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n 0))))
    (hep64 : epAt ep n 0 < 2 ^ 64) :
    ∃ s' : State,
      LeanLLVM.step (walkCalls sub) walkEmittedFunction s = .jump s' ∧
      s'.pc = "579" ∧ s'.pre = some "43" ∧
      s'.env = cells [("%44", .int 64 (BitVec.ofNat 64 (epAt ep n 0)))] s.env ∧
      readBytes s'.mem errA 4 = some (natToBytes statusInvalid 4) ∧
      readBytes s'.mem (errA + 4) 4 = some (natToBytes rUnexpectedByte 4) ∧
      readBytes s'.mem (errA + 8) 8 = some (natToBytes (epAt ep n 0) 8) := by
  let env43 : Env :=
    cells [("%44", .int 64 (BitVec.ofNat 64 (epAt ep n 0)))] s.env
  have hpre0 : (stateAt s.env s).pre = some "14" := by simpa [stateAt] using hpre
  have hbody := block43_denote_from_14 (walkCalls sub) s.env s ep n errA
    hpre0 h13 h23 h24 h37
  let m43 : Mem :=
    writeBytes
      (writeBytes
        (writeBytes s.mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
        (errA + 4) (natToBytes ((2 : BitVec 32)).toNat 4))
      (errA + 8) (natToBytes ((BitVec.ofNat 64 (epAt ep n 0)).toNat) 8)
  have hstate : stateAt s.env s = s := rfl
  rw [hstate] at hbody
  have hbody' : denoteCode (walkCalls sub) block43.instrs s =
      some (stateAt env43 { s with mem := m43 }) := by
    simpa [env43, m43] using hbody
  have hterm43 : execTerm (stateAt env43 { s with mem := m43 }) block43.term =
      .jump (w1_lane7_jumpTo (stateAt env43 { s with mem := m43 }) "579") := by
    simpa [block43] using
      w1_lane7_execTerm_br (stateAt env43 { s with mem := m43 }) "579"
  let s1 : State := w1_lane7_jumpTo (stateAt env43 { s with mem := m43 }) "579"
  have hstep43 : LeanLLVM.step (walkCalls sub) walkEmittedFunction s = .jump s1 := by
    have h := step_at (calls := walkCalls sub) (f := walkEmittedFunction)
      (s := s) (s' := stateAt env43 { s with mem := m43 }) (b := block43)
      (by simpa [block43] using hpc) (by decide) hbody'
    rw [h, hterm43]
  have h1toNat : ((1 : BitVec 32)).toNat = 1 := w1_lane7_toNat32_ofNat (m := 1) (by decide)
  have h2toNat : ((2 : BitVec 32)).toNat = 2 := w1_lane7_toNat32_ofNat (m := 2) (by decide)
  have hpToNat : ((BitVec.ofNat 64 (epAt ep n 0)).toNat = epAt ep n 0) :=
    w1_lane7_toNat_ofNat64 hep64
  have hmem : s1.mem = writeBytes
      (writeBytes
        (writeBytes s.mem errA (natToBytes 1 4))
        (errA + 4) (natToBytes 2 4))
      (errA + 8) (natToBytes (epAt ep n 0) 8) := by
    have h : s1.mem = m43 := rfl
    rw [h]
    simp only [m43]
    rw [h1toNat, h2toNat, hpToNat]
  refine ⟨s1, hstep43, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show some (stateAt env43 { s with mem := m43 }).pc = some "43"
    rw [show (stateAt env43 { s with mem := m43 }).pc = s.pc from rfl, hpc]
  · show s1.env =
      cells [("%44", .int 64 (BitVec.ofNat 64 (epAt ep n 0)))] s.env
    rfl
  · rw [hmem]
    rw [readBytes_writeBytes_below _ _ 4 errA (errA + 8) (by omega)]
    rw [readBytes_writeBytes_below _ _ 4 errA (errA + 4) (by omega)]
    exact readBytes_writeBytes_same _ (natToBytes 1 4)
  · rw [hmem]
    rw [readBytes_writeBytes_below _ _ 4 (errA + 4) (errA + 8) (by omega)]
    exact readBytes_writeBytes_same _ (natToBytes 2 4)
  · rw [hmem]
    exact readBytes_writeBytes_same _ (natToBytes (epAt ep n 0) 8)

/-- Block `43` entered from the emitted predecessor `14`: `%44` selects `%37`
(the entry word), the three stores write the refusal record at the caller's
`err`, and the block branches to `579`. -/
theorem block43_step_from_14 (sub : Calls) (s : State)
    (ep : List Nat) (n errA : Nat)
    (hpc : s.pc = "43") (hpre : s.pre = some "14")
    (h13 : lookupName s.env "%13" = some (.ptr errA))
    (h23 : lookupName s.env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName s.env "%24" = some (.ptr (errA + 8)))
    (h37 : lookupName s.env "%37" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n 0))))
    (hep64 : epAt ep n 0 < 2 ^ 64) :
    ∃ s' : State,
      LeanLLVM.step (walkCalls sub) walkEmittedFunction s = .jump s' ∧
      s'.pc = "579" ∧ s'.pre = some "43" ∧
      lookupName s'.env "%44" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n 0))) ∧
      readBytes s'.mem errA 4 = some (natToBytes statusInvalid 4) ∧
      readBytes s'.mem (errA + 4) 4 = some (natToBytes rUnexpectedByte 4) ∧
      readBytes s'.mem (errA + 8) 8 = some (natToBytes (epAt ep n 0) 8) := by
  obtain ⟨s', hstep, hpc', hpre', henv', hr1, hr2, hr3⟩ :=
    block43_step_from_14_core sub s ep n errA hpc hpre h13 h23 h24 h37 hep64
  refine ⟨s', hstep, hpc', hpre', ?_, hr1, hr2, hr3⟩
  rw [henv']
  simp only [cells]
  exact lookupName_cons_self _ _ _

/-- Block `579` entered from `43`: the `phi` selects status `1`, the four
lifetime markers write nothing, and the function returns it. -/
theorem block579_step_from_43 (sub : Calls) (s : State) (next0 : Nat)
    (hpc : s.pc = "579") (hpre : s.pre = some "43")
    (h19 : lookupName s.env "%19" = some (.ptr (next0 + 24)))
    (h20 : lookupName s.env "%20" = some (.ptr (next0 + 32)))
    (h21 : lookupName s.env "%21" = some (.ptr (next0 + 552)))
    (h22 : lookupName s.env "%22" = some (.ptr (next0 + 1744))) :
    ∃ s' : State,
      LeanLLVM.step (walkCalls sub) walkEmittedFunction s =
        .ret (some (.int 32 (BitVec.ofNat 32 statusInvalid))) s' ∧
      s'.mem = s.mem := by
  let env579 : Env := cells [("%580", .int 32 (BitVec.ofNat 32 1))] s.env
  have hpre0 : (stateAt s.env s).pre = some "43" := by simpa [stateAt] using hpre
  have hbody := w1_lane7_run579_43 sub s.env s hpre0 h19 h20 h21 h22
  let t : State := stateAt env579 s
  have hstate : stateAt s.env s = s := rfl
  rw [hstate] at hbody
  have hbody' : denoteCode (walkCalls sub) block579.instrs s = some t := by
    simpa [t, env579] using hbody
  have hop : evalOperand t (.reg "%580") =
      some (.int 32 (BitVec.ofNat 32 1)) := by
    simp [t, stateAt, evalOperand, env579, cells]
  have hterm : execTerm t block579.term =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) t := by
    simpa [block579] using
      w1_lane7_execTerm_ret32 (s := t) (v := .reg "%580") hop
  have hstep : LeanLLVM.step (walkCalls sub) walkEmittedFunction s =
      .ret (some (.int 32 (BitVec.ofNat 32 statusInvalid))) t := by
    have h := step_at (calls := walkCalls sub) (f := walkEmittedFunction)
      (s := s) (s' := t) (b := block579)
      (by simpa [block579] using hpc) (by decide) hbody'
    rw [h, hterm]
    rfl
  exact ⟨t, hstep, by simp [t, stateAt]⟩

/-- The guard-false statement: two control steps from block `43` entered from `14`
return status `1`, with the refusal record at the caller's `err`. -/
theorem guard_false_refusal (sub : Calls) (s : State)
    (ep : List Nat) (n errA next0 : Nat)
    (hpc : s.pc = "43") (hpre : s.pre = some "14")
    (h13 : lookupName s.env "%13" = some (.ptr errA))
    (h23 : lookupName s.env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName s.env "%24" = some (.ptr (errA + 8)))
    (h37 : lookupName s.env "%37" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n 0))))
    (hep64 : epAt ep n 0 < 2 ^ 64)
    (h19 : lookupName s.env "%19" = some (.ptr (next0 + 24)))
    (h20 : lookupName s.env "%20" = some (.ptr (next0 + 32)))
    (h21 : lookupName s.env "%21" = some (.ptr (next0 + 552)))
    (h22 : lookupName s.env "%22" = some (.ptr (next0 + 1744))) :
    ∃ m' : Mem,
      runFuel (walkCalls sub) 2 walkEmittedFunction s =
        some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid))) m') ∧
      readBytes m' errA 4 = some (natToBytes statusInvalid 4) ∧
      readBytes m' (errA + 4) 4 = some (natToBytes rUnexpectedByte 4) ∧
      readBytes m' (errA + 8) 8 = some (natToBytes (epAt ep n 0) 8) := by
  obtain ⟨s1, hstep43, hpc1, hpre1, _h44, hr1, hr2, hr3⟩ :=
    block43_step_from_14 sub s ep n errA hpc hpre h13 h23 h24 h37 hep64
  -- The step's result is determined, so the core run fixes `s1`'s environment.
  obtain ⟨s1c, hstep43c, _hpc1c, _hpre1c, henv1c, _hr1c, _hr2c, _hr3c⟩ :=
    block43_step_from_14_core sub s ep n errA hpc hpre h13 h23 h24 h37 hep64
  have hs1 : s1 = s1c := by
    have hj : (Ctrl.jump s1) = (Ctrl.jump s1c) := hstep43.symm.trans hstep43c
    exact Ctrl.jump.inj hj
  have henv1 : s1.env =
      cells [("%44", .int 64 (BitVec.ofNat 64 (epAt ep n 0)))] s.env := by
    rw [hs1]
    exact henv1c
  have h19_1 : lookupName s1.env "%19" = some (.ptr (next0 + 24)) := by
    rw [henv1]
    simp only [cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h19
  have h20_1 : lookupName s1.env "%20" = some (.ptr (next0 + 32)) := by
    rw [henv1]
    simp only [cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h20
  have h21_1 : lookupName s1.env "%21" = some (.ptr (next0 + 552)) := by
    rw [henv1]
    simp only [cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h21
  have h22_1 : lookupName s1.env "%22" = some (.ptr (next0 + 1744)) := by
    rw [henv1]
    simp only [cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h22
  obtain ⟨s2, hstep579, hmem2⟩ :=
    block579_step_from_43 sub s1 next0 hpc1 hpre1 h19_1 h20_1 h21_1 h22_1
  have hrun : runFuel (walkCalls sub) 2 walkEmittedFunction s =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid))) s2.mem) := by
    simp only [runFuel, hstep43, hstep579]
  refine ⟨s2.mem, hrun, ?_, ?_, ?_⟩
  · rw [hmem2]
    exact hr1
  · rw [hmem2]
    exact hr2
  · rw [hmem2]
    exact hr3

/-! ### The concrete staging witness -/

#guard decide (kEntryPositions [0x20] = ([] : List Nat))

#guard decide (anyHi [0x20] = false)

#guard
  (match stage Limits.default [0x20] with
  | .error _ => false
  | .ok s => s.ep = [] && s.xp = [] && s.hi = false)

/-- One space stages an empty entry stream. -/
theorem witnessEp : kEntryPositions [0x20] = ([] : List Nat) := by decide

/-- The sentinel the staged entry stream leaves at slot `0` is the document's
length: with `ep = []` the guard `n > ep[0]` is false for `n = 1`. -/
theorem witness_sentinel :
    epAt (kEntryPositions [0x20]) [0x20].length 0 = 1 := by
  rw [witnessEp]
  rfl

/-- The witness's environment: the error record at `200`, its two derived
pointers, the entry word `%37`, and the four lifetime slots. -/
private def wEnv : Env :=
  [("%13", .ptr 200), ("%23", .ptr 204), ("%24", .ptr 208),
   ("%37", .int 64 (BitVec.ofNat 64 1)), ("%19", .ptr 24), ("%20", .ptr 32),
   ("%21", .ptr 552), ("%22", .ptr 1744)]

/-- The guard-false state at the emitted entry label. -/
private def wState : State :=
  { env := wEnv, mem := [], next := 0, pc := "43", pre := some "14" }

/-- The statement, instantiated at `[0x20]`'s staged empty entry stream: the walk
returns status `1` and the unexpected-byte record at `err`. -/
theorem witness_guard_false :
    ∃ m' : Mem,
      runFuel (walkCalls noCalls) 2 walkEmittedFunction wState =
        some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid))) m') ∧
      readBytes m' 200 4 = some (natToBytes statusInvalid 4) ∧
      readBytes m' 204 4 = some (natToBytes rUnexpectedByte 4) ∧
      readBytes m' 208 8 = some (natToBytes 1 8) :=
  guard_false_refusal noCalls wState [] 1 200 0 rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! ### The entry's false arm at the emitted label -/

/-- Reading an operand does not consult the block or its predecessor. -/
theorem evalOperand_setPc_setPre (s : State) (pc' : String) (pre' : Option String)
    (op : Operand) :
    evalOperand { s with pc := pc', pre := pre' } op = evalOperand s op := by
  cases op <;> rfl

/-- A binding carries the block and predecessor through unchanged. -/
theorem State.bind_setPc_setPre (s : State) (pc' : String) (pre' : Option String)
    (d : String) (v : Value) :
    ({ s with pc := pc', pre := pre' } : State).bind d v =
      { s.bind d v with pc := pc', pre := pre' } := rfl

/-- A store carries the block and predecessor through unchanged. -/
theorem storeValue_setPc_setPre (s : State) (pc' : String) (pre' : Option String)
    (ty : Ty) (v : Value) (addr : Nat) :
    storeValue { s with pc := pc', pre := pre' } ty v addr =
      (storeValue s ty v addr).map (fun s' => { s' with pc := pc', pre := pre' }) := by
  cases ty with
  | vec n elem => cases elem <;> cases v <;> simp [storeValue, Option.map_ite]
  | _ => cases v <;> simp [storeValue, Option.map_ite]

/-- Argument evaluation carries the block and predecessor through. -/
theorem evalOperands_setPc_setPre (s : State) (pc' : String) (pre' : Option String)
    (args : List (Ty × Operand)) :
    evalOperands { s with pc := pc', pre := pre' } args = evalOperands s args := by
  induction args with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨ty, op⟩ := p
    simp only [evalOperands, evalOperand_setPc_setPre]
    rw [ih]

/-- A `phi`-free instruction reaches the same result up to the block and
predecessor fields: the only constructor that reads the predecessor is `phi`,
excluded by the hypothesis, and no constructor reads the block. -/
theorem evalInstr_setPc_setPre (calls : Calls) (i : Instr) (hi : i.isPhi = false)
    (s : State) (pc' : String) (pre' : Option String) :
    evalInstr calls { s with pc := pc', pre := pre' } i =
      (evalInstr calls s i).map (fun s' => { s' with pc := pc', pre := pre' }) := by
  cases i <;> simp_all only [Instr.isPhi, evalInstr, evalOperand_setPc_setPre,
      State.bind_setPc_setPre, storeValue_setPc_setPre,
      evalOperands_setPc_setPre] <;>
    (try (repeat' split)) <;>
    (first | cases hi | rfl | (rw [Option.map_map]; rfl))

/-- A straight-line sequence of `phi`-free instructions reaches the same state up
to the block and predecessor fields. -/
theorem denoteCode_setPc_setPre (calls : Calls) (is : List Instr)
    (h : ∀ i ∈ is, i.isPhi = false) (s : State) (pc' : String) (pre' : Option String) :
    denoteCode calls is { s with pc := pc', pre := pre' } =
      (denoteCode calls is s).map (fun s' => { s' with pc := pc', pre := pre' }) := by
  induction is generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have hi : i.isPhi = false := h i (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, j.isPhi = false :=
      fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases he : evalInstr calls s i with
    | none =>
      have he' : evalInstr calls { s with pc := pc', pre := pre' } i = none := by
        rw [evalInstr_setPc_setPre calls i hi]; simp [he]
      rw [denoteCode_cons_none calls i rest { s with pc := pc', pre := pre' } he' hi,
        denoteCode_cons_none calls i rest s he hi]
      rfl
    | some s1 =>
      have he' : evalInstr calls { s with pc := pc', pre := pre' } i =
          some { s1 with pc := pc', pre := pre' } := by
        rw [evalInstr_setPc_setPre calls i hi]; simp [he]
      rw [denoteCode_cons_of calls i rest { s with pc := pc', pre := pre' }
          { s1 with pc := pc', pre := pre' } he' hi,
        denoteCode_cons_of calls i rest s s1 he hi]
      exact ih hrest s1

/-- The entry's guard-false step at the emitted label `14`: the prologue runs
(its code is `phi`-free, so the parse label and the emitted label agree on the
state up to `pc`/`pre`), the guard reads the staged entry word, and the false arm
branches to block `43` with predecessor `14`. -/
theorem blockEntry_step_unguarded_emitted (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n epA errA a8 o winA strA next0 : Nat) (w8 : BitVec 64)
    (hpc : s0.pc = "14")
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
    ∃ s43 : State,
      LeanLLVM.step (walkCalls sub) walkEmittedFunction (stateAt env s0) = .jump s43 ∧
      s43.pc = "43" ∧ s43.pre = some "14" ∧
      lookupName s43.env "%37" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n 0))) ∧
      lookupName s43.env "%13" = some (.ptr errA) ∧
      lookupName s43.env "%23" = some (.ptr (errA + 4)) ∧
      lookupName s43.env "%24" = some (.ptr (errA + 8)) ∧
      lookupName s43.env "%19" = some (.ptr (next0 + 24)) ∧
      lookupName s43.env "%20" = some (.ptr (next0 + 32)) ∧
      lookupName s43.env "%21" = some (.ptr (next0 + 552)) ∧
      lookupName s43.env "%22" = some (.ptr (next0 + 1744)) := by
  let s0' : State := { s0 with pc := walkEntryLabel, pre := some walkEntryLabel }
  have hpc' : s0'.pc = walkEntryLabel := rfl
  have hpre' : s0'.pre = some walkEntryLabel := rfl
  have hnext' : s0'.next = next0 := hnext
  obtain ⟨s1, hbody581, hentry, _hpc1, _hpre1, _hnext1⟩ :=
    blockEntry_run sub env s0' ep n epA errA a8 o winA strA next0 w8
      hpc' hpre' hnext' h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hread26
      hepMem hepA_end hcurEp herrataEp ha8cur ha8err hcurErr
  have hphiFree : ∀ i ∈ blockEntry.instrs, i.isPhi = false := by decide
  have hbody14 : denoteCode (walkCalls sub) blockEntry.instrs (stateAt env s0) =
      some { s1 with pc := "14", pre := s0.pre } := by
    rw [show stateAt env s0 =
      { stateAt env s0' with pc := s0.pc, pre := s0.pre } from rfl]
    rw [denoteCode_setPc_setPre (walkCalls sub) blockEntry.instrs hphiFree
      (stateAt env s0') s0.pc s0.pre, hbody581]
    rw [hpc]
    rfl
  have hb38 : lookupName s1.env "%38" = some (.int 1 0) := by
    rw [hentry.h38, ite_eq_right hge]
  let s43 : State := { s1 with pc := "43", pre := some "14" }
  have hstep : LeanLLVM.step (walkCalls sub) walkEmittedFunction (stateAt env s0) =
      .jump s43 := by
    have hpcst : (stateAt env s0).pc = "14" := by simpa [stateAt] using hpc
    have hfind' : walkEmittedFunction.findBlock "14" = some blockEntryEmitted :=
      walkEmittedFunction_findBlock_14
    have hstep0 := step_at (calls := walkCalls sub) (f := walkEmittedFunction)
      (s := stateAt env s0) (s' := { s1 with pc := "14", pre := s0.pre })
      (b := blockEntryEmitted) hpcst hfind' (by exact hbody14)
    rw [hstep0]
    have hterm : blockEntryEmitted.term = .condbr (.reg "%38") "39" "43" := rfl
    rw [hterm]
    simp [execTerm, evalOperand, hb38, s43]
  have h13' : lookupName s1.env "%13" = some (.ptr errA) := by
    rw [denoteCode_lookupName (walkCalls sub) blockEntry.instrs "%13"
      (by decide) (stateAt env s0') s1 hbody581]
    simpa [stateAt] using h13
  exact ⟨s43, hstep, rfl, rfl, hentry.h37, h13', hentry.h23, hentry.h24,
    hentry.h19, hentry.h20, hentry.h21, hentry.h22⟩

/-! ### The concrete entry witness -/

/-- The entry environment for the `[0x20]` witness. -/
private def wEntryEnv : Env :=
  [("%1", .ptr 1), ("%2", .int 64 (BitVec.ofNat 64 1)), ("%3", .ptr 32),
   ("%8", .ptr 100), ("%9", .ptr 40), ("%13", .ptr 200), ("@.str", .ptr 0)]

/-- The entry memory: the entry stream's sentinel `1` at the entry slot `32`
and the eight zero bytes `%26` loads at `108`. -/
private def wEntryMem : Mem :=
  [(32, 1), (33, 0), (34, 0), (35, 0),
   (108, 0), (109, 0), (110, 0), (111, 0),
   (112, 0), (113, 0), (114, 0), (115, 0)]

/-- The guard-false entry state for the `[0x20]` witness, at the emitted
label. -/
private def wEntryState : State :=
  { env := wEntryEnv, mem := wEntryMem, next := 0, pc := "14", pre := some "14" }

/-- The trace: from the emitted entry, the prologue and the guard's false arm
enter block `43`, which refuses, and block `579` returns status `1`.  The three
control steps are the entry step, the refusal arm, and the return. -/
theorem witness_guard_false_entry :
    ∃ m' : Mem,
      runFuel (walkCalls noCalls) 3 walkEmittedFunction wEntryState =
        some (.ret (some (.int 32 (BitVec.ofNat 32 1))) m') ∧
      readBytes m' 200 4 = some (natToBytes 1 4) ∧
      readBytes m' 204 4 = some (natToBytes 2 4) ∧
      readBytes m' 208 8 = some (natToBytes 1 8) := by
  obtain ⟨s43, hstep, hpc43, hpre43, h37, h13, h23, h24, h19, h20, h21, h22⟩ :=
    blockEntry_step_unguarded_emitted noCalls wEntryEnv wEntryState
      (kEntryPositions [0x20]) [0x20].length 32 200 100 40 1 0 0
      (BitVec.ofNat 64 0) rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by rw [witnessEp]; decide)
      (by decide)
      (by
        intro j hj
        rw [witnessEp] at hj ⊢
        simp only [List.length_nil] at hj
        have hj0 : j = 0 := by omega
        rw [hj0]
        decide)
      (by rw [witnessEp]; decide)
      (by decide) (by rw [witnessEp]; decide) (by decide) (by decide) (by decide)
      (by rw [witnessEp]; decide)
  obtain ⟨m', hrun2, hr1, hr2, hr3⟩ :=
    guard_false_refusal noCalls s43 (kEntryPositions [0x20]) [0x20].length 200 0
      hpc43 hpre43 h13 h23 h24 h37 (by rw [witnessEp]; decide) h19 h20 h21 h22
  have hr3' : readBytes m' 208 8 = some (natToBytes 1 8) := by
    rw [hr3, witness_sentinel]
  refine ⟨m', ?_, hr1, hr2, hr3'⟩
  have hstep0 : LeanLLVM.step (walkCalls noCalls) walkEmittedFunction wEntryState =
      .jump s43 := by simpa [stateAt, wEntryState] using hstep
  rw [show (3 : Nat) = 2 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls noCalls)
      walkEmittedFunction wEntryState s43 hstep0 2]
  exact hrun2

/-! ### Axiom pins -/

-- expected: []
/-- info: 'LeanLLVM.Refinement.blockEntry_terminator' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms blockEntry_terminator

-- expected: []
/-- info: 'LeanLLVM.Refinement.blockEntry_guard' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms blockEntry_guard

-- expected: []
/-- info: 'LeanLLVM.Refinement.block43_head' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms block43_head

-- expected: []
/-- info: 'LeanLLVM.Refinement.walkEmittedFunction_findBlock_14' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms walkEmittedFunction_findBlock_14

-- expected: []
/-- info: 'LeanLLVM.Refinement.findBlock_43' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms findBlock_43

-- expected: []
/-- info: 'LeanLLVM.Refinement.findBlock_579' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms findBlock_579

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.block43_denote_from_14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block43_denote_from_14

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.block43_step_from_14_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block43_step_from_14_core

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.block43_step_from_14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block43_step_from_14

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.block579_step_from_43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block579_step_from_43

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.guard_false_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guard_false_refusal

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.witnessEp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witnessEp

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.witness_sentinel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness_sentinel

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.witness_guard_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness_guard_false

-- expected: [propext]
/-- info: 'LeanLLVM.Refinement.evalOperand_setPc_setPre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms evalOperand_setPc_setPre

-- expected: []
/-- info: 'LeanLLVM.Refinement.State.bind_setPc_setPre' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms State.bind_setPc_setPre

-- expected: [propext]
/-- info: 'LeanLLVM.Refinement.storeValue_setPc_setPre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms storeValue_setPc_setPre

-- expected: [propext]
/-- info: 'LeanLLVM.Refinement.evalOperands_setPc_setPre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms evalOperands_setPc_setPre

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.evalInstr_setPc_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalInstr_setPc_setPre

-- expected: [propext, Quot.sound]
/-- info: 'LeanLLVM.Refinement.denoteCode_setPc_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms denoteCode_setPc_setPre

-- expected: [propext, Classical.choice, Quot.sound]
/-- info: 'LeanLLVM.Refinement.blockEntry_step_unguarded_emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blockEntry_step_unguarded_emitted

-- expected: [propext, Classical.choice, Quot.sound]
/-- info: 'LeanLLVM.Refinement.witness_guard_false_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness_guard_false_entry

end LeanLLVM.Refinement
