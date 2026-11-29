/-
The block unit's refinement: the composition.

The body is the phase-split v2 shape: an ASCII-first loop that runs the
classifier's entry composition on each all-ASCII block, a hand-off that runs the
fused DFA on the first non-ASCII block, the fused UTF-8-gated loop, the peeled
tail, and the return word.

This module holds the trace skeleton: the chain steps the body's blocks use,
stated at the unit's own call environment, and the block runs in the order the
body composes them.  Each block run is one `denoteCode` equation at the block's
own instruction list; the tactic closes it, so the register values are the
block's own computation rather than a re-derivation.

The unit's environment binds the mask unit's two table intrinsics, the probe's
zero test, the DFA's saturating subtract, and — for a call that reaches the
escape list — the caller's own selection; a block that makes no call is
independent of the selection (`evalInstr_calls_irrelevance`).
-/
import LeanLLVM.JSON.Refinement.JsonS1BlocksBlocks
import LeanLLVM.JSON.Refinement.JsonS1BlocksContract
import LeanLLVM.JSON.Refinement.JsonS1BlocksReuse
import LeanLLVM.JSON.Refinement.BlockEvalVector
import LeanLLVM.JSON.Refinement.JsonUtf8IR
import LeanLLVM.JSON.Refinement.JsonUtf8Steps
import LeanLLVM.JSON.Refinement.JsonEntrySteps
import LeanLLVM.JSON.Refinement.JsonEscapeListContract
import LeanLLVM.JSON.Refinement.JsonEscapeIR
import LeanLLVM.Refinement.LoopFuel
import LeanLLVM.Refinement.BlockSemantics

namespace LeanLLVM.Refinement.JsonS1BlocksRefine

open LeanLLVM
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockEvalVector
open LeanLLVM.Refinement.JsonS1BlocksIR
open LeanLLVM.Refinement.JsonS1BlocksSteps
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.JsonUtf8IR (reg)
open LeanLLVM.Refinement.BitLanes (ptestz)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ### Chain steps at an arbitrary integer width

`BlockEval`'s integer steps are stated at `i64`.  The body's prologue — the
arm truncation and the gate bit — is `i32`, so the same steps are needed at
`w`.  Each is the `i64` lemma's proof with the width generalized; the value is
the operation read at its own width. -/

theorem denoteCode_and_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.binop d .and w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x &&& c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .and w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int w (x &&& c)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .and) (r := (x &&& c).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

theorem denoteCode_or_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.binop d .or w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x ||| c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .or w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int w (x ||| c)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .or) (r := (x ||| c).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

theorem denoteCode_xor_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.binop d .xor w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x ^^^ c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .xor w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int w (x ^^^ c)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .xor) (r := (x ^^^ c).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

theorem denoteCode_add_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.binop d .add w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x + c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .add w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int w (x + c)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .add) (r := (x + c).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

theorem denoteCode_lshr_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.binop d .lshr w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x >>> c.toNat)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .lshr w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int w (x >>> c.toNat)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .lshr) (r := (x >>> c.toNat).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

theorem denoteCode_icmp_ult_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.icmp d .ult w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ult x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.icmp d .ult w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int 1 (evalICmp .ult x c)) :: env) s) from by
      simpa only [stateAt, State.bind]
        using evalInstr_icmp (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c))]

theorem denoteCode_icmp_eq_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.icmp d .eq w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.icmp d .eq w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) from by
      simpa only [stateAt, State.bind]
        using evalInstr_icmp (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c))]

theorem denoteCode_or_reg_w (calls : Calls) (env : Env) (s : State) (d a b : String)
    (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .or w (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x ||| y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .or w (.reg a) (.reg b)) =
        some (stateAt ((d, .int w (x ||| y)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .or) (r := (x ||| y).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_reg_of env s b (.int w y) hb)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

/-- A bitwise `and` of two registers at any width: the escape bit's conjunction
is the same step at `i1` that the masks use at `i64`. -/
theorem denoteCode_and_reg_w (calls : Calls) (env : Env) (s : State) (d a b : String)
    (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .and w (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x &&& y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .and w (.reg a) (.reg b)) =
        some (stateAt ((d, .int w (x &&& y)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .and) (r := (x &&& y).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_reg_of env s b (.int w y) hb)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

/-- A `select` at the result's own width, whose condition is a register: the
escape decision is the same step at `i1` that the word selections use at
`i64`. -/
theorem denoteCode_select_bit_reg_imm_w (calls : Calls) (env : Env) (s : State)
    (d c a : String) (w : Nat) {bb : BitVec 1} {x y : BitVec w}
    (hc : lookupName env c = some (.int 1 bb))
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls
        (.select d (.int w) (.reg c) (.reg a) (.imm (.int w y)) :: is)
        (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .int w (if bb = 1 then x else y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s)
        (.select d (.int w) (.reg c) (.reg a) (.imm (.int w y))) =
      some (stateAt ((d, .int w (if bb = 1 then x else y)) :: env) s) from by
      rcases bitVec1_eq_zero_or_one bb with h | h
      · subst h
        rw [if_neg (by decide)]
        rw [evalInstr_select_false
          (hc := BlockEval.evalOperand_reg_of env s c (.int 1 (0 : BitVec 1)) hc)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w y)]
        simp [stateAt, State.bind]
      · subst h
        rw [if_pos rfl]
        rw [evalInstr_select_true
          (hc := BlockEval.evalOperand_reg_of env s c (.int 1 (1 : BitVec 1)) hc)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w y)]
        simp [stateAt, State.bind])]

theorem denoteCode_icmp_ne_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.icmp d .ne w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ne x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.icmp d .ne w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int 1 (evalICmp .ne x c)) :: env) s) from by
      simpa only [stateAt, State.bind]
        using evalInstr_icmp (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c))]

theorem denoteCode_icmp_ugt_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.icmp d .ugt w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.icmp d .ugt w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int 1 (evalICmp .ugt x c)) :: env) s) from by
      simpa only [stateAt, State.bind]
        using evalInstr_icmp (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c))]

/-- A one-byte load: `load i8`, whose value is the byte read. -/
theorem denoteCode_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8} (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 1 = some [b]) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  have hstep : evalInstr calls (stateAt env s) (.load d (.int 8) (.reg p)) =
      some (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
    rw [evalInstr_load (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
      (hv := by
        show loadValue s.mem (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat))
        simp only [loadValue]
        rw [show (8 + 7) / 8 = 1 from rfl, hr]
        simp [bytesToNat])]
    simp only [stateAt, State.bind]
  rw [denoteCode_cons_of _ _ _ _ _ hstep]

/-- A `select` whose two values are constants and whose condition is a register:
the `i64` the return composes from the error bit. -/
theorem denoteCode_select_bit_imm_imm (calls : Calls) (env : Env) (s : State)
    (d c : String) {bb : BitVec 1} {x y : BitVec 64}
    (hc : lookupName env c = some (.int 1 bb)) (is : List Instr) :
    denoteCode calls
        (.select d (.int 64) (.reg c) (.imm (.int 64 x)) (.imm (.int 64 y)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 64 (if bb = 1 then x else y)) :: env) s) := by
  have hstep : evalInstr calls (stateAt env s)
      (.select d (.int 64) (.reg c) (.imm (.int 64 x)) (.imm (.int 64 y))) =
      some (stateAt ((d, .int 64 (if bb = 1 then x else y)) :: env) s) := by
    rcases bitVec1_eq_zero_or_one bb with h | h
    · subst h
      rw [evalInstr_select_false
        (hc := BlockEval.evalOperand_reg_of env s c (.int 1 (0 : BitVec 1)) hc)
        (ha := BlockEval.evalOperand_lit_of _ 64 x)
        (hb := BlockEval.evalOperand_lit_of _ 64 y)]
      simp [stateAt, State.bind]
    · subst h
      rw [evalInstr_select_true
        (hc := BlockEval.evalOperand_reg_of env s c (.int 1 (1 : BitVec 1)) hc)
        (ha := BlockEval.evalOperand_lit_of _ 64 x)
        (hb := BlockEval.evalOperand_lit_of _ 64 y)]
      simp [stateAt, State.bind]
  rw [denoteCode_cons_of _ _ _ _ _ hstep]

/-! ### The two-argument intrinsic call, at the unit's environment

The probe is `i32 (<4 x i64>, <4 x i64>)`, the table lookup is `<32 x i8>` at
both argument types, and the saturating subtract is `<32 x i8>`: one step covers
all three, with the result and argument types named. -/

theorem denoteCode_call2t (calls : Calls) (env : Env) (s : State) (d callee : String)
    (dTy aTy1 aTy2 : Ty) (o1 o2 : Operand) {v1 v2 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (hc : calls callee [v1, v2] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.call d dTy callee [(aTy1, o1), (aTy2, o2)] :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, r.ret) :: env)
        { s with mem := r.mem, next := r.next }) := by
  have hstep : evalInstr calls (stateAt env s)
      (.call d dTy callee [(aTy1, o1), (aTy2, o2)]) =
      some (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
    have ha : evalOperands (stateAt env s) [(aTy1, o1), (aTy2, o2)]
        = some [v1, v2] := by
      simp [evalOperands, h1, h2]
    rw [evalInstr_call (s := stateAt env s) ha hc]
    simp only [stateAt]
  rw [denoteCode_cons_of _ _ _ _ _ hstep]

/-- The probe, at the unit's environment: the zero test of two `<4 x i64>`
operands, as `ptestz` reads their packed words. -/
theorem denoteCode_ptestz_b (env : Env) (s : State) (dst : String)
    (o1 o2 : Operand) {a b : List (BitVec 64)}
    (h1 : evalOperand (stateAt env s) o1 = some (.vec 4 64 a))
    (h2 : evalOperand (stateAt env s) o2 = some (.vec 4 64 b)) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.call dst (.int 32) "llvm.x86.avx.ptestz.256"
          [(.vec 4 (.int 64), o1), (.vec 4 (.int 64), o2)] :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt ((dst, .int 32 (ptestz (BitVec.ofNat 256 (packLanes a))
          (BitVec.ofNat 256 (packLanes b)))) :: env) s) := by
  have hstep : evalInstr s1BlocksCalls (stateAt env s)
      (.call dst (.int 32) "llvm.x86.avx.ptestz.256"
        [(.vec 4 (.int 64), o1), (.vec 4 (.int 64), o2)]) =
      some (stateAt ((dst, .int 32 (ptestz (BitVec.ofNat 256 (packLanes a))
        (BitVec.ofNat 256 (packLanes b)))) :: env) s) := by
    have ha : evalOperands (stateAt env s)
        [(.vec 4 (.int 64), o1), (.vec 4 (.int 64), o2)] =
        some [.vec 4 64 a, .vec 4 64 b] := by
      simp [evalOperands, h1, h2]
    rw [evalInstr_call (s := stateAt env s) ha
      (s1BlocksCalls_ptestz a b s.mem s.next)]
    simp only [stateAt]
  rw [denoteCode_cons_of _ _ _ _ _ hstep]

/-! ### The vector intrinsics, at the unit's call environment

`BlockEvalVector` states the table lookup and the carry-less product at the mask
unit's `s1Calls`, because that is where the mask unit's body runs.  The block
unit's environment binds the same two arms, so a block run needs the same two
steps at `s1BlocksCalls`; the arms are `s1BlocksCalls_pshufb` and
`s1BlocksCalls_pclmulqdq` in `JsonS1BlocksReuse`. -/

/-- `pshuf.b` at the block unit's environment: the thirty-two-lane lookup at the
table the parsed emission spells.  The emission carries the table as the literal
lane list (`Const.vector`), not as the integer list the authored fixtures use, so
the step takes the vector's lanes and the fact that there are thirty-two of
them. -/
theorem step_pshufb_b (env : Env) (s : State) (r dst : String)
    (tab ctl : List (BitVec 8)) (htab : tab.length = 32)
    (h : evalOperand (stateAt env s) (.reg r) = some (.vec 32 8 ctl)) :
    evalInstr s1BlocksCalls (stateAt env s)
        (.call dst v32i8 "llvm.x86.avx2.pshuf.b"
          [(v32i8, .imm (.vector 8 tab)), (v32i8, .reg r)]) =
      some (stateAt ((dst, .vec 32 8 (pshufbLanes tab ctl)) :: env) s) := by
  have hreg : lookupName env r = some (.vec 32 8 ctl) := by
    simp only [evalOperand, stateAt] at h
    split at h
    · cases h
    · exact h
  have ha : evalOperands (stateAt env s)
      [(v32i8, .imm (.vector 8 tab)), (v32i8, .reg r)]
      = some [.vec 32 8 tab, .vec 32 8 ctl] := by
    rw [evalOperands_cons (v := .vec 32 8 tab) (vs := [.vec 32 8 ctl])
      (by simp [evalOperand, stateAt, Const.toValue, htab])
      (evalOperands_cons (by simp only [evalOperand, stateAt, hreg]) rfl)]
  rw [evalInstr_call (s := stateAt env s) ha
    (s1BlocksCalls_pshufb tab ctl s.mem s.next)]
  rfl

/-- `pclmulqdq` at immediate zero, at the block unit's environment: lane zero is
the carry-less product, lane one zero.  The emission spells both the multiplier
and the selector as literals. -/
theorem step_pclmul_b (env : Env) (s : State) (r dst : String) {a0 a1 : BitVec 64}
    (h : evalOperand (stateAt env s) (.reg r) = some (.vec 2 64 [a0, a1])) :
    evalInstr s1BlocksCalls (stateAt env s)
        (.call dst (.vec 2 (.int 64)) "llvm.x86.pclmulqdq"
          [(.vec 2 (.int 64), .reg r),
           (.vec 2 (.int 64), .imm (.vector 64 [BitVec.allOnes 64, 0])),
           (.int 8, .imm (.int 8 0))]) =
      some (stateAt ((dst, .vec 2 64 [Pclmul.clmul a0 (BitVec.allOnes 64), 0]) :: env) s) := by
  have hreg : lookupName env r = some (.vec 2 64 [a0, a1]) := by
    simp only [evalOperand, stateAt] at h
    split at h
    · cases h
    · exact h
  have ha : evalOperands (stateAt env s)
      [(.vec 2 (.int 64), .reg r),
       (.vec 2 (.int 64), .imm (.vector 64 [BitVec.allOnes 64, 0])),
       (.int 8, .imm (.int 8 0))] =
      some [.vec 2 64 [a0, a1], .vec 2 64 [BitVec.allOnes 64, 0], .int 8 0] := by
    rw [evalOperands_cons (v := .vec 2 64 [a0, a1])
      (vs := [.vec 2 64 [BitVec.allOnes 64, 0], .int 8 0])
      (by simp only [evalOperand, stateAt, hreg])
      (evalOperands_cons (v := .vec 2 64 [BitVec.allOnes 64, 0])
        (vs := [.int 8 0])
        (by simp [evalOperand, stateAt, Const.toValue]) rfl)]
  rw [evalInstr_call (s := stateAt env s) ha
    (s1BlocksCalls_pclmulqdq a0 a1 (BitVec.allOnes 64) 0 s.mem s.next)]
  rfl

/-- The table lookup, as a chain step at the block unit's environment. -/
theorem denoteCode_pshufb_b (env : Env) (s : State) (r dst : String)
    (tab ctl : List (BitVec 8)) (htab : tab.length = 32)
    (h : evalOperand (stateAt env s) (.reg r) = some (.vec 32 8 ctl))
    (is : List Instr) :
    denoteCode s1BlocksCalls
        (.call dst v32i8 "llvm.x86.avx2.pshuf.b"
          [(v32i8, .imm (.vector 8 tab)), (v32i8, .reg r)] :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt ((dst, .vec 32 8 (pshufbLanes tab ctl)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_pshufb_b env s r dst tab ctl htab h)]

/-- The carry-less product, as a chain step at the block unit's environment. -/
theorem denoteCode_pclmul_b (env : Env) (s : State) (r dst : String) {a0 a1 : BitVec 64}
    (h : evalOperand (stateAt env s) (.reg r) = some (.vec 2 64 [a0, a1]))
    (is : List Instr) :
    denoteCode s1BlocksCalls
        (.call dst (.vec 2 (.int 64)) "llvm.x86.pclmulqdq"
          [(.vec 2 (.int 64), .reg r),
           (.vec 2 (.int 64), .imm (.vector 64 [BitVec.allOnes 64, 0])),
           (.int 8, .imm (.int 8 0))] :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt ((dst, .vec 2 64 [Pclmul.clmul a0 (BitVec.allOnes 64), 0]) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_pclmul_b env s r dst h)]

/-! ### The remaining shapes the ASCII phase and the hand-off use

The prologue's arithmetic shift, a `<32 x i8>` load (the lane width the generic
vector load excludes), the saturating subtract, the `i64`-element register
`getelementptr` the entry store indexes through, and the three backward `i8`
offsets the hand-off's shifted windows read. -/

/-- An arithmetic shift by an immediate. -/
theorem denoteCode_ashr_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x))
    (is : List Instr) :
    denoteCode calls (.binop d .ashr w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (BitVec.sshiftRight x c.toNat)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.binop d .ashr w (.reg a) (.imm (.int w c))) =
        some (stateAt ((d, .int w (BitVec.sshiftRight x c.toNat)) :: env) s) from by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (op := .ashr) (r := (BitVec.sshiftRight x c.toNat).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]

/-- `%d = load <32 x i8>, ptr %p`: `loadValue`'s byte-lane arm maps the thirty-two
bytes one for one. -/
theorem step_load32_8 (calls : Calls) (env : Env) (s : State) (d p : String) (a : Nat)
    (bs : List UInt8) (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 32 = some bs) :
    evalInstr calls (stateAt env s) (.load d v32i8 (.reg p)) =
      some (stateAt ((d, .vec 32 8 (bs.map fun b => BitVec.ofNat 8 b.toNat)) :: env) s) := by
  have hv : loadValue (stateAt env s).mem v32i8 a =
      some (.vec 32 8 (bs.map fun b => BitVec.ofNat 8 b.toNat)) := by
    simp only [stateAt, loadValue]
    rw [hr]
  rw [evalInstr_load (v := .vec 32 8 (bs.map fun b => BitVec.ofNat 8 b.toNat))
    (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp) hv]
  rfl

/-- The byte-lane load, as a chain step. -/
theorem denoteCode_load32_8 (calls : Calls) (env : Env) (s : State) (d p : String) (a : Nat)
    (bs : List UInt8) (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 32 = some bs) (is : List Instr) :
    denoteCode calls (.load d v32i8 (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .vec 32 8 (bs.map fun b => BitVec.ofNat 8 b.toNat)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_load32_8 calls env s d p a bs hp hr)]

/-- The saturating subtract, as a chain step at the unit's environment. -/
theorem denoteCode_usubSat_b (env : Env) (s : State) (dst : String)
    (o1 o2 : Operand) {a b : List (BitVec 8)}
    (h1 : evalOperand (stateAt env s) o1 = some (.vec 32 8 a))
    (h2 : evalOperand (stateAt env s) o2 = some (.vec 32 8 b)) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.call dst v32i8 "llvm.usub.sat.v32i8"
          [(v32i8, o1), (v32i8, o2)] :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt ((dst, .vec 32 8 (List.zipWith BitLanes.subsSat a b)) :: env) s) := by
  have hstep : evalInstr s1BlocksCalls (stateAt env s)
      (.call dst v32i8 "llvm.usub.sat.v32i8" [(v32i8, o1), (v32i8, o2)]) =
      some (stateAt ((dst, .vec 32 8 (List.zipWith BitLanes.subsSat a b)) :: env) s) := by
    have ha : evalOperands (stateAt env s) [(v32i8, o1), (v32i8, o2)] =
        some [.vec 32 8 a, .vec 32 8 b] := by
      simp [evalOperands, h1, h2]
    rw [evalInstr_call (s := stateAt env s) ha
      (s1BlocksCalls_usubSat a b s.mem s.next)]
    simp only [stateAt]
  rw [denoteCode_cons_of _ _ _ _ _ hstep]

/-- `%d = getelementptr <elem>, ptr %base, i64 %off`, at an index below `2 ^ 63`. -/
theorem step_gep_reg_elem (calls : Calls) (env : Env) (s : State) (d base off : String)
    (elem : Ty) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) :
    evalInstr calls (stateAt env s) (.gep d elem (.reg base) (.reg off)) =
      some (stateAt ((d, .ptr (a + (idx.signExtend 64).toNat * elem.sizeBytes)) :: env) s) := by
  rw [evalInstr_gep (hb := BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
    (ho := BlockEval.evalOperand_reg_of env s off (.int 64 idx) ho) (hpos := hpos)]
  simp only [stateAt, State.bind]

/-- The `i64`-element register `getelementptr`, as a chain step. -/
theorem denoteCode_gep_reg_elem (calls : Calls) (env : Env) (s : State) (d base off : String)
    (elem : Ty) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d elem (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .ptr (a + (idx.signExtend 64).toNat * elem.sizeBytes)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_gep_reg_elem calls env s d base off elem hb ho hpos)]

/-- A backward `i8` offset: the sign-extended index is at or above `2 ^ 63` and
its magnitude does not exceed the base. -/
theorem step_gep8_imm_back (calls : Calls) (env : Env) (s : State) (d base : String)
    (c : BitVec 64) {a : Nat}
    (hb : lookupName env base = some (.ptr a))
    (hneg : ¬ (c.signExtend 64).toNat < 2 ^ 63)
    (hk : (2 ^ 64 - (c.signExtend 64).toNat) ≤ a) :
    evalInstr calls (stateAt env s) (.gep d (.int 8) (.reg base) (.imm (.int 64 c))) =
      some (stateAt ((d, .ptr (a - (2 ^ 64 - (c.signExtend 64).toNat))) :: env) s) := by
  have h1 : (8 + 7) / 8 = 1 := by decide
  rw [evalInstr_gep_back (elemTy := .int 8)
    (hb := BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
    (ho := BlockEval.evalOperand_lit_of _ 64 c) hneg (by simpa [Ty.sizeBytes] using hk)]
  simp only [stateAt, State.bind, Ty.sizeBytes, h1, Nat.mul_one]

/-- The backward `getelementptr i8` chain step, at the `-1` the hand-off reads. -/
theorem denoteCode_gep8_imm_m1 (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} (hb : lookupName env base = some (.ptr a)) (hk : 1 ≤ a) (is : List Instr) :
    denoteCode calls
        (.gep d (.int 8) (.reg base) (.imm (.int 64 0xffffffffffffffff#64)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a - 1)) :: env) s) := by
  have hneg : ¬ ((0xffffffffffffffff#64).signExtend 64).toNat < 2 ^ 63 := by decide
  have hk' : (2 ^ 64 - ((0xffffffffffffffff#64).signExtend 64).toNat) ≤ a := by simpa using hk
  rw [denoteCode_cons_of _ _ _ _ _
    (by simpa using step_gep8_imm_back calls env s d base 0xffffffffffffffff#64 hb hneg hk')]

/-- The backward `getelementptr i8` chain step, at the `-2` the hand-off reads. -/
theorem denoteCode_gep8_imm_m2 (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} (hb : lookupName env base = some (.ptr a)) (hk : 2 ≤ a) (is : List Instr) :
    denoteCode calls
        (.gep d (.int 8) (.reg base) (.imm (.int 64 0xfffffffffffffffe#64)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a - 2)) :: env) s) := by
  have hneg : ¬ ((0xfffffffffffffffe#64).signExtend 64).toNat < 2 ^ 63 := by decide
  have hk' : (2 ^ 64 - ((0xfffffffffffffffe#64).signExtend 64).toNat) ≤ a := by simpa using hk
  rw [denoteCode_cons_of _ _ _ _ _
    (by simpa using step_gep8_imm_back calls env s d base 0xfffffffffffffffe#64 hb hneg hk')]

/-- The backward `getelementptr i8` chain step, at the `-3` the hand-off reads. -/
theorem denoteCode_gep8_imm_m3 (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} (hb : lookupName env base = some (.ptr a)) (hk : 3 ≤ a) (is : List Instr) :
    denoteCode calls
        (.gep d (.int 8) (.reg base) (.imm (.int 64 0xfffffffffffffffd#64)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a - 3)) :: env) s) := by
  have hneg : ¬ ((0xfffffffffffffffd#64).signExtend 64).toNat < 2 ^ 63 := by decide
  have hk' : (2 ^ 64 - ((0xfffffffffffffffd#64).signExtend 64).toNat) ≤ a := by simpa using hk
  rw [denoteCode_cons_of _ _ _ _ _
    (by simpa using step_gep8_imm_back calls env s d base 0xfffffffffffffffd#64 hb hneg hk')]

/-! ### The lane-wise sum, in the two shapes a splat operand produces

`binopLanes` is a `mapM` over a `zip`, so a splat operand's value is stuck on a
symbolic lane list.  These two lemmas are the lane-wise operations' values: the
`zipWith` of two lists, or the map of the first against a constant. -/

/-- Two lists' lane-wise operation, when the operation always answers. -/
theorem binopLanes_zipWith {w : Nat} (op : BinOp) (f : BitVec w → BitVec w → BitVec w)
    (hg : ∀ x y, evalBinop op x y = some (f x y)) (l1 l2 : List (BitVec w))
    (h : l1.length = l2.length) :
    binopLanes op l1 l2 = some (List.zipWith f l1 l2) :=
  JsonUtf8Steps.zip_mapM_binop op f hg l1 l2 h

/-- A lane-wise operation against a splatted constant. -/
theorem binopLanes_replicate {w : Nat} (op : BinOp) (f : BitVec w → BitVec w → BitVec w)
    (hg : ∀ x y, evalBinop op x y = some (f x y)) (l : List (BitVec w)) (n : Nat)
    (hn : l.length = n) (c : BitVec w) :
    binopLanes op l (List.replicate n c) = some (l.map fun x => f x c) := by
  subst hn
  exact zipReplicate_mapM l c (fun x y => evalBinop op x y) (fun x => f x c)
    (fun x => hg x c)


/-- `mapM` depends only on the values its function takes on the list. -/
theorem mapM_congr_mem {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {l : List α}
    {f g : α → m β} (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.mapM_cons, List.mapM_cons, h a (by simp),
        ih (fun b hb => h b (by simp [hb]))]

/-- A mask that copies `n` lanes from each of two `n`-lane operands: the join is
the concatenation.  The index arithmetic of the copy is what the `0 … 2n - 1`
masks state, and the range is the emission's spelling of that list. -/
theorem mapM_range_split {w : Nat} {l1 l2 : List (BitVec w)} (n : Nat)
    (h1 : l1.length = n) (h2 : l2.length = n) :
    (List.range (2 * n)).mapM (fun k => if k < n then l1[k]? else l2[k - n]?) =
      some (l1 ++ l2) := by
  classical
  let f : Nat → BitVec w := fun k => if k < n then l1.getD k 0 else l2.getD (k - n) 0
  have hf : ∀ k ∈ List.range (2 * n), (if k < n then l1[k]? else l2[k - n]?) = some (f k) := by
    intro k hk
    have hk2 : k < 2 * n := List.mem_range.mp hk
    by_cases h : k < n
    · rw [ite_eq_left h]
      rw [show f k = l1.getD k 0 from by simp only [f, ite_eq_left h]]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [ite_eq_right h]
      rw [show f k = l2.getD (k - n) 0 from by simp only [f, ite_eq_right h]]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [mapM_congr_mem hf,
    show (fun a => some (f a)) = (fun a => pure (f a)) from rfl, List.mapM_pure]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_append, h1, h2]
    omega
  · intro k hk1 hk2
    have hk2' : k < 2 * n := by simpa using hk1
    simp only [List.getElem_map, List.getElem_range]
    by_cases h : k < n
    · rw [show f k = l1.getD k 0 from by simp only [f, ite_eq_left h]]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact (List.getElem_append_left (by omega)).symm
    · rw [show f k = l2.getD (k - n) 0 from by simp only [f, ite_eq_right h]]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [List.getElem_append_right (as := l1) (bs := l2) (i := k) (by omega)]
      congr 1
      omega

/-- The mask `[0 … 63]` at two thirty-two-lane operands: the byte join of the two
vectors, which is what the fused loop's `u8k` word is read off. -/
theorem mapM_pick32 {w : Nat} {l1 l2 : List (BitVec w)} (h1 : l1.length = 32)
    (h2 : l2.length = 32) :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
      24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
      46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List Nat).mapM
      (fun k => if k < 32 then l1[k]? else l2[k - 32]?) = some (l1 ++ l2) := by
  have hmask : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
      22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
      44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List Nat)
      = List.range (2 * 32) := by decide
  rw [hmask]
  exact mapM_range_split 32 h1 h2


/-! ### The block tactic

`block_step_v` covers the vector and `i64` shapes; the width-generic steps are
appended for the prologue's `i32` arithmetic. -/

/-- The lane-list length goals the shuffle and lane-wise steps leave.  The
model's lane constructors have structural lengths (`unpackLanes` has `n` lanes,
a table lookup has its control's, a `zipWith` has the shorter of the two), so a
`simp` battery plus `omega` decides them without the statement restating each. -/
macro "block_len" : tactic => `(tactic|
  (first
   | assumption
   | (simp (config := { zetaDelta := true }) only [JsonS1MasksSteps.pshufbLanes_length, bitcastVecLanes,
        unpackLanes_length, List.length_zipWith, List.length_map, List.length_append,
        List.length_replicate, List.length_cons, List.length_nil] <;> omega)))

macro "block_step_b" : tactic => `(tactic|
  (first
   | rw [denoteCode_callVoid7 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _]
   | rw [denoteCode_load32_8 _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_gep8_imm_m1 _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_gep8_imm_m2 _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_gep8_imm_m3 _ _ _ _ _ ?_ ?_ _]
   | block_step_v
   | rw [denoteCode_pshufb_b _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_pclmul_b _ _ _ _ ?_ _]
   | rw [denoteCode_usubSat_b _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_ashr_imm _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_gep_reg_elem _ _ _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [denoteCode_and_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_or_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_xor_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_add_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_lshr_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_ult_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_eq_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_or_reg_w _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_icmp_ne_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_ugt_imm_w _ _ _ _ _ _ ?_ _]
   | rw [denoteCode_load8 _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_select_bit_imm_imm _ _ _ _ _ ?_ _]
   | rw [denoteCode_ptestz_b _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_call2t _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ _]))

/-- Resolve a register read against an environment the chain built one cell at a
time.  The cells are a cons chain, not the `cells` builder, so peeling is
`lookupName_cons_ne` per cell and nothing else: no `simp` walks the whole
environment, which is what a ninety-cell block makes expensive. -/
macro "block_lk_cons" : tactic => `(tactic|
  (first
   | assumption
   | (repeat rw [lookupName_cons_ne _ _ (by decide)]
      first
       | exact lookupName_cons_self _ _ _
       | assumption
       | rfl)))

/-- One close step for a semantic side goal.  Every alternative either closes
its goal or fails, so `repeat` over it terminates. -/
macro "block_close_step" : tactic => `(tactic|
  (first
   | assumption
   | (simp only [evalOperand, stateAt]; block_lk_cons)
   | exact BlockEval.evalOperand_reg_of _ _ _ _ (by block_lk_cons)
   | (simp only [evalOperand, stateAt]; block_lk)
   | exact BlockEval.evalOperand_reg_of _ _ _ _ (by assumption)
   | (simp only [evalOperand, Const.toValue, lanesOf, splatOf]; rfl)
   | exact BlockEval.evalOperand_lit_of _ _ _
   | (refine vecLanes_self ?_; block_len)
   | (simp only [Value.vecLanes]; repeat split; all_goals (first | rfl | contradiction | simp_all))
   | (simp only [phiIncoming]; rfl)
   | (rw [binopLanes_replicate]; all_goals (first | assumption | (intro x; rfl) | block_len | rfl))
   | (rw [binopLanes_zipWith]; all_goals (first | assumption | (intro x y; rfl) | block_len | rfl))
   | (rw [mapM_pick8 (by block_len) (by block_len)]; rfl)
   | (rw [mapM_pick32 (by block_len) (by block_len)]; rfl)
   | assumption
   | rfl
   | decide
   | omega))

open Lean Meta Elab Tactic in
/-- The close that leaves the block's own equation for last: the semantic side
goals fix the lane lists and lane-wise values from the operands, and only then is
the statement's environment read.  A main equation closed first would assign a
lane list from the statement instead of from the operand. -/
elab "block_finish_b" : tactic => do
  let gs ← getGoals
  let mut main : Option MVarId := none
  let mut sides : List (Nat × MVarId) := []
  for g in gs do
    let t ← instantiateMVars (← g.getType)
    let isMain := match t.eq? with
      | some (_, lhs, _) =>
          lhs.getAppFn.isConstOf ``denoteCode || lhs.getAppFn.isConstOf ``denoteRun
      | none => false
    if isMain then main := some g
    else
      let cs := t.getUsedConstants
      let isp ← Lean.Meta.isProp t
      let rank : Nat :=
        if !isp then 3
        else if cs.contains ``binopLanes then 2
        else if cs.contains ``Value.vecLanes || cs.contains ``evalOperand then 0
        else 1
      sides := sides ++ [(rank, g)]
  let ordered :=
    ((sides.filter (·.1 == 0)).map (·.2) ++
      (sides.filter (·.1 == 1)).map (·.2) ++
      (sides.filter (·.1 == 2)).map (·.2) ++
      (sides.filter (·.1 == 3)).map (·.2))
  replaceMainGoal ordered
  evalTactic (← `(tactic| (all_goals (repeat block_close_step))))
  match main with
  | some m =>
      replaceMainGoal [m]
      evalTactic (← `(tactic| (first | rfl | (simp only [cells, denoteCode, State.bindAll]; rfl))))
  | none => pure ()

macro "block_eval_b" : tactic => `(tactic|
  (repeat block_step_b
   block_close_v))

/-- The block run whose statement environment is inferred: the same steps, with
the side-goal-first close. -/
macro "block_eval_infer" : tactic => `(tactic|
  (repeat block_step_b
   block_finish_b))

/-- The close for a statement whose environment is concrete: the phrase adds the
shuffle mask `[0 … 7]`'s value, which the generic close leaves as the `mapM` it
is. -/
macro "block_close_c" : tactic => `(tactic|
  (block_close_v
   all_goals (try (rw [mapM_pick8 (by assumption) (by assumption)]; rfl))
   all_goals (try (rw [mapM_pick32 (by assumption) (by assumption)]; rfl))
   all_goals (try rfl)
   all_goals (try decide)
   all_goals (try omega)))

macro "block_eval_c" : tactic => `(tactic|
  (repeat block_step_b
   block_close_c))

/-! ### `entry` -/

/-- The arm's low word, as `trunc i64` binds it. -/
def entryTrunc (arm : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 (arm.toNat % 2 ^ 32)

/-- The gate bit: `(%arm >> 2) & 1`, the arm's bit 2. -/
def entryGate (arm : BitVec 64) : BitVec 32 :=
  (entryTrunc arm >>> 2) &&& 1

/-- `entry`'s environment: the block's six cells applied to the incoming one. -/
def entryEnv (env : Env) (n arm : BitVec 64) : Env :=
  cells [("%cmp2506.not", .int 1 (evalICmp .ult n 64)),
         ("%conv", .int 32 (entryGate arm)),
         ("%1", .int 32 (entryTrunc arm >>> 2)),
         ("%0", .int 32 (entryTrunc arm)),
         ("%and", .int 64 (n &&& 63)),
         ("%shr", .int 64 (n >>> 6))] env

theorem entry_denote (env : Env) (s : State) (n arm : BitVec 64)
    (hn : lookupName env "%n" = some (.int 64 n))
    (harm : lookupName env "%arm" = some (.int 64 arm)) :
    denoteCode s1BlocksCalls entryInstrs (stateAt env s) =
      some (stateAt (entryEnv env n arm) s) := by
  unfold entryInstrs entryEnv
  block_eval_b

/-! ### One control step, and the branches

A block's `denoteCode` run and its terminator compose into one `step`; the
branch lemmas read the condition at the state the run leaves. -/

theorem step_at {calls : Calls} {f : Function} {s s' : State} {b : Block}
    (hfind : f.findBlock s.pc = some b)
    (hbody : denoteCode calls b.instrs s = some s') :
    step calls f s = execTerm s' b.term := by
  simp only [step, hfind, hbody]

theorem execTerm_br (s : State) (t : String) :
    execTerm s (.br t) = .jump { s with pc := t, pre := some s.pc } := rfl

theorem execTerm_condbr_true {s : State} {c : Operand} {bit : BitVec 1}
    {t f : String} (h : evalOperand s c = some (.int 1 bit)) (hb : bit = 1) :
    execTerm s (.condbr c t f) = .jump { s with pc := t, pre := some s.pc } := by
  simp [execTerm, h, hb]

theorem execTerm_condbr_false {s : State} {c : Operand} {bit : BitVec 1}
    {t f : String} (h : evalOperand s c = some (.int 1 bit)) (hb : bit = 0) :
    execTerm s (.condbr c t f) = .jump { s with pc := f, pre := some s.pc } := by
  simp [execTerm, h, hb]

/-- The entry's terminator branches to `if.end50` on a short document and to the
ASCII loop otherwise. -/
theorem entry_step_short (env : Env) (s : State) (n arm : BitVec 64)
    (hpc : s.pc = "entry")
    (hn : lookupName env "%n" = some (.int 64 n))
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hbit : evalICmp .ult n 64 = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (entryEnv env n arm)
        { s with pc := "if.end50", pre := some "entry" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some entryBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_entry
  rw [step_at hfind (entry_denote env s n arm hn harm)]
  rw [show entryBlock.term = entryTerm from rfl]
  simp only [entryTerm]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      simp [entryEnv, cells])) hbit]
  simp only [stateAt, hpc]

theorem entry_step_blocks (env : Env) (s : State) (n arm : BitVec 64)
    (hpc : s.pc = "entry")
    (hn : lookupName env "%n" = some (.int 64 n))
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hbit : evalICmp .ult n 64 = 0) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (entryEnv env n arm)
        { s with pc := "for.body.lr.ph", pre := some "entry" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some entryBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_entry
  rw [step_at hfind (entry_denote env s n arm hn harm)]
  rw [show entryBlock.term = entryTerm from rfl]
  simp only [entryTerm]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      simp [entryEnv, cells])) hbit]
  simp only [stateAt, hpc]

/-! ### `for.body.lr.ph` -/

/-- The escape gate: `%tobool.not` is `(arm & 2) = 0`. -/
def lrPhEnv (env : Env) (arm : BitVec 64) : Env :=
  cells [("%tobool.not", .int 1 (evalICmp .eq (arm &&& 2) 0)),
         ("%and18", .int 64 (arm &&& 2))] env

theorem for_body_lr_ph_denote (env : Env) (s : State) (arm : BitVec 64)
    (harm : lookupName env "%arm" = some (.int 64 arm)) :
    denoteCode s1BlocksCalls for_body_lr_phInstrs (stateAt env s) =
      some (stateAt (lrPhEnv env arm) s) := by
  unfold for_body_lr_phInstrs lrPhEnv
  block_eval_b

theorem for_body_lr_ph_step (env : Env) (s : State) (arm : BitVec 64)
    (hpc : s.pc = "for.body.lr.ph")
    (harm : lookupName env "%arm" = some (.int 64 arm)) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (lrPhEnv env arm)
        { s with pc := "for.body", pre := some "for.body.lr.ph" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_body_lr_phBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_body_lr_ph
  rw [step_at hfind (for_body_lr_ph_denote env s arm harm)]
  rw [show for_body_lr_phBlock.term = for_body_lr_phTerm from rfl]
  simp only [for_body_lr_phTerm, execTerm]
  simp only [stateAt, hpc]

/-! ### `for.inc` -/

/-- The latch's successor: the incremented index and the loop's exit test. -/
def forIncEnv (env : Env) (i shr : BitVec 64) : Env :=
  cells [("%exitcond.not", .int 1 (evalICmp .eq (i + 1) shr)),
         ("%inc", .int 64 (i + 1))] env

theorem for_inc_denote (env : Env) (s : State) (i shr : BitVec 64)
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr)) :
    denoteCode s1BlocksCalls for_incInstrs (stateAt env s) =
      some (stateAt (forIncEnv env i shr) s) := by
  unfold for_incInstrs forIncEnv
  block_eval_b

theorem for_inc_step_exit (env : Env) (s : State) (i shr : BitVec 64)
    (hpc : s.pc = "for.inc")
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hbit : evalICmp .eq (i + 1) shr = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (forIncEnv env i shr)
        { s with pc := "for.end101", pre := some "for.inc" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_incBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_inc
  rw [step_at hfind (for_inc_denote env s i shr hi hshr)]
  rw [show for_incBlock.term = for_incTerm from rfl]
  simp only [for_incTerm]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by simp [forIncEnv, cells])) hbit]
  simp only [stateAt, hpc]

theorem for_inc_step_loop (env : Env) (s : State) (i shr : BitVec 64)
    (hpc : s.pc = "for.inc")
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hbit : evalICmp .eq (i + 1) shr = 0) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (forIncEnv env i shr)
        { s with pc := "for.body", pre := some "for.inc" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_incBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_inc
  rw [step_at hfind (for_inc_denote env s i shr hi hshr)]
  rw [show for_incBlock.term = for_incTerm from rfl]
  simp only [for_incTerm]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by simp [forIncEnv, cells])) hbit]
  simp only [stateAt, hpc]

/-! ### `if.end93` — the fused loop's accumulator merge

`%u8k.2` is the accumulator after the DFA arm (or the incoming one when the arm
is skipped), and the terminator is the escape gate. -/

def ifEnd93Env (env : Env) (u8k : List (BitVec 64)) : Env :=
  cells [("%u8k.2", .vec 4 64 u8k)] env

theorem if_end93_denote (env : Env) (s : State) (p : String) (op : Operand)
    (u8k : List (BitVec 64))
    (hpre : s.pre = some p)
    (hinc : phiIncoming p [("for.body54", .reg "%u8k.1521"),
      ("if.then90", .reg "%or.i281")] = some op)
    (hop : evalOperand (stateAt env s) op = some (.vec 4 64 u8k)) :
    denoteCode s1BlocksCalls if_end93Instrs (stateAt env s) =
      some (stateAt (ifEnd93Env env u8k) s) := by
  unfold if_end93Instrs ifEnd93Env
  block_eval_b

theorem if_end93_step_skip (env : Env) (s : State) (p : String) (op : Operand)
    (u8k : List (BitVec 64)) (b : BitVec 1)
    (hpc : s.pc = "if.end93")
    (hpre : s.pre = some p)
    (hinc : phiIncoming p [("for.body54", .reg "%u8k.1521"),
      ("if.then90", .reg "%or.i281")] = some op)
    (hop : evalOperand (stateAt env s) op = some (.vec 4 64 u8k))
    (hg : lookupName env "%tobool95.not" = some (.int 1 b))
    (hbit : b = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd93Env env u8k)
        { s with pc := "if.end98", pre := some "if.end93" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end93Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end93
  rw [step_at hfind (if_end93_denote env s p op u8k hpre hinc hop)]
  rw [show if_end93Block.term = if_end93Term from rfl]
  simp only [if_end93Term]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      rw [ifEnd93Env]
      show lookupName (("%u8k.2", .vec 4 64 u8k) :: env) "%tobool95.not"
        = some (.int 1 b)
      exact (lookupName_cons_ne _ _ (by decide)).trans hg)) hbit]
  simp only [stateAt, hpc]

theorem if_end93_step_escape (env : Env) (s : State) (p : String) (op : Operand)
    (u8k : List (BitVec 64)) (b : BitVec 1)
    (hpc : s.pc = "if.end93")
    (hpre : s.pre = some p)
    (hinc : phiIncoming p [("for.body54", .reg "%u8k.1521"),
      ("if.then90", .reg "%or.i281")] = some op)
    (hop : evalOperand (stateAt env s) op = some (.vec 4 64 u8k))
    (hg : lookupName env "%tobool95.not" = some (.int 1 b))
    (hbit : b = 0) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd93Env env u8k)
        { s with pc := "if.then96", pre := some "if.end93" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end93Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end93
  rw [step_at hfind (if_end93_denote env s p op u8k hpre hinc hop)]
  rw [show if_end93Block.term = if_end93Term from rfl]
  simp only [if_end93Term]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      rw [ifEnd93Env]
      show lookupName (("%u8k.2", .vec 4 64 u8k) :: env) "%tobool95.not"
        = some (.int 1 b)
      exact (lookupName_cons_ne _ _ (by decide)).trans hg)) hbit]
  simp only [stateAt, hpc]

/-! ### `if.end98` — the fused loop's latch -/

def ifEnd98Env (env : Env) (i shr : BitVec 64) : Env :=
  cells [("%exitcond537.not", .int 1 (evalICmp .eq (i + 1) shr)),
         ("%inc100", .int 64 (i + 1))] env

theorem if_end98_denote (env : Env) (s : State) (i shr : BitVec 64)
    (hi : lookupName env "%i.2523" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr)) :
    denoteCode s1BlocksCalls if_end98Instrs (stateAt env s) =
      some (stateAt (ifEnd98Env env i shr) s) := by
  unfold if_end98Instrs ifEnd98Env
  block_eval_b

theorem if_end98_step_exit (env : Env) (s : State) (i shr : BitVec 64)
    (hpc : s.pc = "if.end98")
    (hi : lookupName env "%i.2523" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hbit : evalICmp .eq (i + 1) shr = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd98Env env i shr)
        { s with pc := "for.end101", pre := some "if.end98" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end98Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end98
  rw [step_at hfind (if_end98_denote env s i shr hi hshr)]
  rw [show if_end98Block.term = if_end98Term from rfl]
  simp only [if_end98Term]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by simp [ifEnd98Env, cells])) hbit]
  simp only [stateAt, hpc]

theorem if_end98_step_loop (env : Env) (s : State) (i shr : BitVec 64)
    (hpc : s.pc = "if.end98")
    (hi : lookupName env "%i.2523" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hbit : evalICmp .eq (i + 1) shr = 0) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd98Env env i shr)
        { s with pc := "for.body54", pre := some "if.end98" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end98Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end98
  rw [step_at hfind (if_end98_denote env s i shr hi hshr)]
  rw [show if_end98Block.term = if_end98Term from rfl]
  simp only [if_end98Term]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by simp [ifEnd98Env, cells])) hbit]
  simp only [stateAt, hpc]

/-! ### `if.end147` — the peeled tail's accumulator merge -/

def ifEnd147Env (env : Env) (arm : BitVec 64) (u8k : List (BitVec 64)) : Env :=
  cells [("%tobool149.not", .int 1 (evalICmp .eq (arm &&& 2) 0)),
         ("%and148", .int 64 (arm &&& 2)),
         ("%u8k.3", .vec 4 64 u8k)] env

theorem if_end147_denote (env : Env) (s : State) (p : String) (op : Operand)
    (arm : BitVec 64) (u8k : List (BitVec 64))
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hpre : s.pre = some p)
    (hinc : phiIncoming p [("if.then103", .reg "%u8k.1.lcssa"),
      ("if.then144", .reg "%or.i")] = some op)
    (hop : evalOperand (stateAt env s) op = some (.vec 4 64 u8k)) :
    denoteCode s1BlocksCalls if_end147Instrs (stateAt env s) =
      some (stateAt (ifEnd147Env env arm u8k) s) := by
  unfold if_end147Instrs ifEnd147Env
  block_eval_b

theorem if_end147_step_thread (env : Env) (s : State) (p : String) (op : Operand)
    (arm : BitVec 64) (u8k : List (BitVec 64))
    (hpc : s.pc = "if.end147")
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hpre : s.pre = some p)
    (hinc : phiIncoming p [("if.then103", .reg "%u8k.1.lcssa"),
      ("if.then144", .reg "%or.i")] = some op)
    (hop : evalOperand (stateAt env s) op = some (.vec 4 64 u8k))
    (hbit : evalICmp .eq (arm &&& 2) 0 = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd147Env env arm u8k)
        { s with pc := "if.end153.thread", pre := some "if.end147" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end147Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end147
  rw [step_at hfind (if_end147_denote env s p op arm u8k harm hpre hinc hop)]
  rw [show if_end147Block.term = if_end147Term from rfl]
  simp only [if_end147Term]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      rw [ifEnd147Env]; simp [cells])) hbit]
  simp only [stateAt, hpc]

theorem if_end147_step_escape (env : Env) (s : State) (p : String) (op : Operand)
    (arm : BitVec 64) (u8k : List (BitVec 64))
    (hpc : s.pc = "if.end147")
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hpre : s.pre = some p)
    (hinc : phiIncoming p [("if.then103", .reg "%u8k.1.lcssa"),
      ("if.then144", .reg "%or.i")] = some op)
    (hop : evalOperand (stateAt env s) op = some (.vec 4 64 u8k))
    (hbit : evalICmp .eq (arm &&& 2) 0 = 0) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd147Env env arm u8k)
        { s with pc := "if.then150", pre := some "if.end147" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end147Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end147
  rw [step_at hfind (if_end147_denote env s p op arm u8k harm hpre hinc hop)]
  rw [show if_end147Block.term = if_end147Term from rfl]
  simp only [if_end147Term]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      rw [ifEnd147Env]; simp [cells])) hbit]
  simp only [stateAt, hpc]

/-! ### The verdict blocks

Both read the accumulator's zero test and the document's last-byte check; the
probe is `ptestz` of the accumulator against itself. -/

/-- The accumulator's zero test: `ptestz u8k u8k`. -/
def ptestzU8k (u8k : List (BitVec 64)) : BitVec 32 :=
  ptestz (BitVec.ofNat 256 (packLanes u8k)) (BitVec.ofNat 256 (packLanes u8k))

def ifEnd153ThreadEnv (env : Env) (u8k : List (BitVec 64)) : Env :=
  cells [("%cmp155495", .int 1 (evalICmp .eq (ptestzU8k u8k) 0)),
         ("%199", .int 32 (ptestzU8k u8k))] env

theorem if_end153_thread_denote (env : Env) (s : State) (u8k : List (BitVec 64))
    (hu : lookupName env "%u8k.3" = some (.vec 4 64 u8k)) :
    denoteCode s1BlocksCalls if_end153_threadInstrs (stateAt env s) =
      some (stateAt (ifEnd153ThreadEnv env u8k) s) := by
  unfold if_end153_threadInstrs ifEnd153ThreadEnv
  block_eval_b

theorem if_end153_thread_step (env : Env) (s : State) (u8k : List (BitVec 64))
    (hpc : s.pc = "if.end153.thread")
    (hu : lookupName env "%u8k.3" = some (.vec 4 64 u8k)) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd153ThreadEnv env u8k)
        { s with pc := "if.end170", pre := some "if.end153.thread" }) := by
  have hfind :
      s1BlocksFunction.findBlock (stateAt env s).pc = some if_end153_threadBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end153_thread
  rw [step_at hfind (if_end153_thread_denote env s u8k hu)]
  rw [show if_end153_threadBlock.term = if_end153_threadTerm from rfl]
  simp only [if_end153_threadTerm, execTerm]
  simp only [stateAt, hpc]

def ifEnd153Env (env : Env) (n : BitVec 64) (u8k : List (BitVec 64)) : Env :=
  cells [("%cmp158.not.not", .int 1 (evalICmp .eq n 0)),
         ("%cmp155", .int 1 (evalICmp .eq (ptestzU8k u8k) 0)),
         ("%200", .int 32 (ptestzU8k u8k))] env

theorem if_end153_denote (env : Env) (s : State) (n : BitVec 64)
    (u8k : List (BitVec 64))
    (hn : lookupName env "%n" = some (.int 64 n))
    (hu : lookupName env "%u8k.1.lcssa" = some (.vec 4 64 u8k)) :
    denoteCode s1BlocksCalls if_end153Instrs (stateAt env s) =
      some (stateAt (ifEnd153Env env n u8k) s) := by
  unfold if_end153Instrs ifEnd153Env
  block_eval_b

theorem if_end153_step_nothing (env : Env) (s : State) (n : BitVec 64)
    (u8k : List (BitVec 64))
    (hpc : s.pc = "if.end153")
    (hn : lookupName env "%n" = some (.int 64 n))
    (hu : lookupName env "%u8k.1.lcssa" = some (.vec 4 64 u8k))
    (hbit : evalICmp .eq n 0 = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd153Env env n u8k)
        { s with pc := "if.end170", pre := some "if.end153" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end153Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end153
  rw [step_at hfind (if_end153_denote env s n u8k hn hu)]
  rw [show if_end153Block.term = if_end153Term from rfl]
  simp only [if_end153Term]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      rw [ifEnd153Env]; simp [cells])) hbit]
  simp only [stateAt, hpc]

theorem if_end153_step_tail (env : Env) (s : State) (n : BitVec 64)
    (u8k : List (BitVec 64))
    (hpc : s.pc = "if.end153")
    (hn : lookupName env "%n" = some (.int 64 n))
    (hu : lookupName env "%u8k.1.lcssa" = some (.vec 4 64 u8k))
    (hbit : evalICmp .eq n 0 = 0) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd153Env env n u8k)
        { s with pc := "if.then164", pre := some "if.end153" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end153Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end153
  rw [step_at hfind (if_end153_denote env s n u8k hn hu)]
  rw [show if_end153Block.term = if_end153Term from rfl]
  simp only [if_end153Term]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      rw [ifEnd153Env]; simp [cells])) hbit]
  simp only [stateAt, hpc]

/-! ### `if.end170` — the return word

The two phis select the ASCII word and the error bit; the probe tests the ASCII
word against the high-bit mask, the error bit becomes `2`, and the return is
their join. -/

/-- The probe's mask lanes: the high bit of every byte. -/
def highMaskLanes : List (BitVec 64) :=
  List.replicate 4 (0x8080808080808080#64)

/-- The verdict: `ptestz` of the ASCII word against the high-bit mask. -/
def asciiProbe (ascii : List (BitVec 64)) : BitVec 32 :=
  ptestz (BitVec.ofNat 256 (packLanes ascii))
    (BitVec.ofNat 256 (packLanes highMaskLanes))

/-- The two-bit return word: the ASCII bit and the UTF-8 error bit. -/
def verdictWord (ascii : List (BitVec 64)) (err : BitVec 1) : BitVec 64 :=
  (if err = 1 then (2 : BitVec 64) else 0) |||
    BitVec.ofNat 64 (evalICmp .ne (asciiProbe ascii) (0 : BitVec 32)).toNat

def ifEnd170Env (env : Env) (ascii : List (BitVec 64)) (err : BitVec 1) : Env :=
  cells [("%or176", .int 64 (verdictWord ascii err)),
         ("%shl175", .int 64 (if err = 1 then (2 : BitVec 64) else 0)),
         ("%conv174", .int 64
           (BitVec.ofNat 64 (evalICmp .ne (asciiProbe ascii) (0 : BitVec 32)).toNat)),
         ("%cmp172", .int 1 (evalICmp .ne (asciiProbe ascii) (0 : BitVec 32))),
         ("%205", .int 32 (asciiProbe ascii)),
         ("%err.0.in", .int 1 err),
         ("%ascii.2499", .vec 4 64 ascii)] env

theorem if_end170_denote (env : Env) (s : State) (p : String)
    (op1 op2 : Operand) (ascii : List (BitVec 64)) (err : BitVec 1)
    (hpre : s.pre = some p)
    (hinc1 : phiIncoming p [("if.then164", .reg "%ascii.1.lcssa"),
      ("if.end153", .reg "%ascii.1.lcssa"),
      ("if.end153.thread", .reg "%or.i279")] = some op1)
    (hop1 : evalOperand (stateAt env s) op1 = some (.vec 4 64 ascii))
    (hinc2 : phiIncoming p [("if.then164", .reg "%or169500"),
      ("if.end153", .reg "%cmp155"),
      ("if.end153.thread", .reg "%cmp155495")] = some op2)
    (hop2 : evalOperand (stateAt env s) op2 = some (.int 1 err)) :
    denoteCode s1BlocksCalls if_end170Instrs (stateAt env s) =
      some (stateAt (ifEnd170Env env ascii err) s) := by
  unfold if_end170Instrs ifEnd170Env
  block_eval_b

theorem execTerm_ret_int64 {s : State} {v : Operand} {x : Value}
    (h : evalOperand s v = some x) :
    execTerm s (.ret (.int 64) (some v)) = .ret (some x) s := by
  simp [execTerm, h]

theorem if_end170_step (env : Env) (s : State) (p : String)
    (op1 op2 : Operand) (ascii : List (BitVec 64)) (err : BitVec 1)
    (hpc : s.pc = "if.end170")
    (hpre : s.pre = some p)
    (hinc1 : phiIncoming p [("if.then164", .reg "%ascii.1.lcssa"),
      ("if.end153", .reg "%ascii.1.lcssa"),
      ("if.end153.thread", .reg "%or.i279")] = some op1)
    (hop1 : evalOperand (stateAt env s) op1 = some (.vec 4 64 ascii))
    (hinc2 : phiIncoming p [("if.then164", .reg "%or169500"),
      ("if.end153", .reg "%cmp155"),
      ("if.end153.thread", .reg "%cmp155495")] = some op2)
    (hop2 : evalOperand (stateAt env s) op2 = some (.int 1 err)) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .ret (some (.int 64 (verdictWord ascii err)))
        (stateAt (ifEnd170Env env ascii err) s) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end170Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end170
  rw [step_at hfind (if_end170_denote env s p op1 op2 ascii err hpre hinc1 hop1 hinc2 hop2)]
  rw [show if_end170Block.term = if_end170Term from rfl]
  simp only [if_end170Term]
  rw [execTerm_ret_int64 (v := .reg "%or176") (x := .int 64 (verdictWord ascii err))
    (BlockEval.evalOperand_reg_of _ _ _ _ (by simp [ifEnd170Env, cells]))]


/-! ### `if.then` — the escape arm

The arm reads the block's two `<4 x i64>` words, joins them, packs the 64 lanes,
and calls the escape list.  The block's run is stated at an arbitrary call
selection: the escape call's outcome is the caller's, so the run is the block's
own computation plus one `hc`. -/

/-- The shuffle mask `[0 … 7]` at two four-lane operands: the bytes are the
join of the two words, which is what `mapM_pick8` states. -/
def ifThenJoin (a2 a3 : List (BitVec 64)) : List (BitVec 64) := a2 ++ a3

/-- The escape call's four 64-bit mask arguments, as the block passes them. -/
def ifThenQuoteWord (a2 a3 : List (BitVec 64)) : BitVec 64 :=
  BitVec.ofNat 64 (lanesToNat
    (icmpLanes .ult (bitcastVecLanes 8 64 (ifThenJoin a2 a3))
      (List.replicate 64 (BitVec.ofInt 8 32))))

/-- The four cells `if.then` binds before the call. -/
def ifThenOut (env : Env) (a2 a3 : List (BitVec 64)) : Env :=
  cells [("%or.i290", .int 64 (ifThenQuoteWord a2 a3)),
         ("%37", .vec 64 1
           (icmpLanes .ult (bitcastVecLanes 8 64 (ifThenJoin a2 a3))
             (List.replicate 64 (BitVec.ofInt 8 32)))),
         ("%36", .vec 64 8 (bitcastVecLanes 8 64 (ifThenJoin a2 a3))),
         ("%35", .vec 8 64 (ifThenJoin a2 a3))] env

/-- **`if.then`'s run.**  The join, the packed lanes, the zero-test lane mask and
the escape call, which leaves the caller's memory and cursor at `r`. -/
theorem if_then_denote (calls : Calls) (env : Env) (s : State)
    (a2 a3 : List (BitVec 64)) (h2len : a2.length = 4) (h3len : a3.length = 4)
    (or14 xs i : BitVec 64) (xp nxp xcarry : Nat) (r : CallOutcome)
    (h2 : lookupName env "%2" = some (.vec 4 64 a2))
    (h3 : lookupName env "%3" = some (.vec 4 64 a3))
    (hor : lookupName env "%or14.i" = some (.int 64 or14))
    (hxs : lookupName env "%xor.i" = some (.int 64 xs))
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hxp : lookupName env "%xp" = some (.ptr xp))
    (hnxp : lookupName env "%nxp" = some (.ptr nxp))
    (hxcarry : lookupName env "%xcarry" = some (.ptr xcarry))
    (hc : calls "leanllvm_json_escape_list"
      [.int 64 or14, .int 64 (ifThenQuoteWord a2 a3), .int 64 xs, .int 64 i,
       .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next = some r) :
    denoteCode calls if_thenInstrs (stateAt env s) =
      some (stateAt (ifThenOut env a2 a3) { s with mem := r.mem, next := r.next }) := by
  simp only [if_thenInstrs]
  -- the join: the shuffle's eight lanes are the two words
  rw [denoteCode_shuffleVec (calls := calls) (env := env) (s := s) (d := "%35")
      (n := 4) (w := 64) (a := .reg "%2") (b := .reg "%3")
      (mask := [0, 1, 2, 3, 4, 5, 6, 7]) (l1 := a2) (l2 := a3) (ls := a2 ++ a3)
      (ha := evalOperand_reg_of env s "%2" (.vec 4 64 a2) h2)
      (hb := evalOperand_reg_of env s "%3" (.vec 4 64 a3) h3)
      (h1 := vecLanes_self h2len) (h2 := vecLanes_self h3len)
      (hm := mapM_pick8 h2len h3len)]
  try simp only [List.length_cons, List.length_nil]
  -- bitcast <8 x i64> to <64 x i8>
  rw [denoteCode_vecBitcast (calls := calls)
      (env := ("%35", .vec 8 64 (a2 ++ a3)) :: env) (s := s) (d := "%36")
      (n := 8) (w := 64) (m := 64) (jw := 8) (v := .reg "%35")
      (vv := .vec 8 64 (a2 ++ a3)) (lanes := a2 ++ a3)
      (hv := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hl := vecLanes_self (by simp [List.length_append, h2len, h3len]))
      (hwidth := by decide)]
  try simp only [List.length_cons, List.length_nil]
  -- the byte comparison against 0x20
  rw [denoteCode_icmpVec (calls := calls)
      (env := ("%36", .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
        :: ("%35", .vec 8 64 (a2 ++ a3)) :: env) (s := s) (d := "%37")
      (pred := .ult) (n := 64) (w := 8) (a := .reg "%36")
      (b := .imm (.splat 64 8 0x20#8))
      (va := .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
      (vb := .vec 64 8 (List.replicate 64 0x20#8))
      (l1 := bitcastVecLanes 8 64 (a2 ++ a3))
      (l2 := List.replicate 64 0x20#8)
      (ha := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hb := by simp [evalOperand, Const.toValue])
      (h1 := vecLanes_self (by simp [bitcastVecLanes, unpackLanes_length]))
      (h2 := vecLanes_self (by simp))]
  try simp only [List.length_cons, List.length_nil]
  -- pack the lane mask
  rw [denoteCode_bitcastMask (calls := calls)
      (env := ("%37", .vec 64 1 (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
          (List.replicate 64 0x20#8)))
        :: ("%36", .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
        :: ("%35", .vec 8 64 (a2 ++ a3)) :: env) (s := s) (d := "%or.i290")
      (n := 64) (v := .reg "%37")
      (l := icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3)) (List.replicate 64 0x20#8))
      (hv := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hlen := by simp [icmpLanes, bitcastVecLanes, List.length_zip, List.length_map,
        unpackLanes_length])]
  try simp only [List.length_cons, List.length_nil]
  -- the escape call
  rw [denoteCode_callVoid7 (calls := calls)
      (env := ("%or.i290", .int 64 (BitVec.ofNat 64
          (lanesToNat (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
            (List.replicate 64 0x20#8)))))
        :: ("%37", .vec 64 1 (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
          (List.replicate 64 0x20#8)))
        :: ("%36", .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
        :: ("%35", .vec 8 64 (a2 ++ a3)) :: env)
      (s := s) (callee := "leanllvm_json_escape_list")
      (o1 := .reg "%or14.i") (o2 := .reg "%or.i290") (o3 := .reg "%xor.i")
      (o4 := .reg "%i.0510") (o5 := .reg "%xp") (o6 := .reg "%nxp") (o7 := .reg "%xcarry")
      (v1 := .int 64 or14) (v2 := .int 64 (BitVec.ofNat 64
          (lanesToNat (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
            (List.replicate 64 0x20#8)))))
      (v3 := .int 64 xs) (v4 := .int 64 i)
      (v5 := .ptr xp) (v6 := .ptr nxp) (v7 := .ptr xcarry) (r := r)
      (h1 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h2 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h3 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h4 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h5 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h6 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h7 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hc := hc)]
  try simp only [List.length_cons, List.length_nil]
  simp only [ifThenOut, ifThenQuoteWord, ifThenJoin, cells]
  rfl

/-! ### The caller's escape entry, and the arm's one step

The arm's call is not the block's to decide.  The unit's environment leaves
`leanllvm_json_escape_list` unresolved, so the trace runs it at the caller's own
selection, and what that selection returns is the caller's: the escape unit's own
record is what says the call is defined and what it leaves behind.

The hypothesis below is that record read as a per-call fact.  `CallSatisfies`
quantifies over the argument vectors the record's `pre` admits, so the record's
pre is the hypothesis's *premise* rather than a clause of `s1BlocksPre`: the
block's staging is unchanged, and the refinement statement carries the pre at the
call's argument vector as its own premise.  The record's post is
`escapePositionsPost`, whose `EscapeReach` conjunct is the frame —
`escapeReach_frame` reads it out — so a refinement's memory clause about the
bytes outside the escape regions is a consequence of the hypothesis, not a
promise the block makes. -/

/-- The escape-list selection the block's trace runs with, at the document base
`base`: the caller's entry for `leanllvm_json_escape_list`, required to satisfy
the escape unit's own record at the call site. -/
def escapeEntryAt (esc : Calls) (base : Nat) : Prop :=
  CallSatisfies esc (Γ_escape_positions base escapePositionsBudget) escapeListCallee

/-- **The hypothesis at one call site.**  The premise is the record's own `pre`,
stated at the block's argument vector; the conclusion is the selection's outcome,
the post it satisfies and the cursor's monotonicity. -/
theorem escapeEntry_call {esc : Calls} {base : Nat} (h : escapeEntryAt esc base)
    {args : List Value} {mem : Mem} {next : Nat}
    (hpre : (Γ_escape_positions base escapePositionsBudget).pre args mem next) :
    ∃ r, esc escapeListCallee args mem next = some r ∧
      (Γ_escape_positions base escapePositionsBudget).post args mem next
        (.ret (some r.ret) r.mem) ∧ next ≤ r.next :=
  h args mem next hpre

/-- **The escape unit's frame**, read out of `EscapeReach`: the returned memory
differs from the caller's only inside the regions the run touched, from the
stream's cursor to the counted span plus the batch's reserve.  A caller that
orders its own region against the stream's base or the capacity widens this frame
with `touchedRegions_widen_touched` or `escapeFrame_capacity`. -/
theorem escapeReach_frame {blk0 : BitVec 64} {xp xn carry xn0 : Nat}
    {position : List Nat} {carryBytes : List UInt8} {mem0 M : Mem}
    (h : EscapeReach blk0 xp xn carry xn0 position carryBytes mem0 M) :
    UnchangedOutside mem0 M (touchedRegions xp xn carry xn0 position.length) :=
  h.2.2.2.2

/-- **`if.then`'s step, at the caller's escape entry.**  The arm's own computation
(the join, the packed zero-test mask and the four arguments) and the one call; the
block hands `if.end` the escape unit's memory and cursor.  The call's outcome is
the hypothesis's, which is why it is a parameter here. -/
theorem if_then_step_at (esc : Calls) (env : Env) (s : State)
    (a2 a3 : List (BitVec 64)) (h2len : a2.length = 4) (h3len : a3.length = 4)
    (or14 xs i : BitVec 64) (xp nxp xcarry : Nat) (r : CallOutcome)
    (hpc : s.pc = "if.then")
    (h2 : lookupName env "%2" = some (.vec 4 64 a2))
    (h3 : lookupName env "%3" = some (.vec 4 64 a3))
    (hor : lookupName env "%or14.i" = some (.int 64 or14))
    (hxs : lookupName env "%xor.i" = some (.int 64 xs))
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hxp : lookupName env "%xp" = some (.ptr xp))
    (hnxp : lookupName env "%nxp" = some (.ptr nxp))
    (hxcarry : lookupName env "%xcarry" = some (.ptr xcarry))
    (hc : esc escapeListCallee
      [.int 64 or14, .int 64 (ifThenQuoteWord a2 a3), .int 64 xs, .int 64 i,
       .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next = some r) :
    step (s1BlocksCallsEsc esc) s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifThenOut env a2 a3)
        { s with pc := "if.end", pre := some "if.then", mem := r.mem, next := r.next }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_thenBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_then
  have hc' : s1BlocksCallsEsc esc "leanllvm_json_escape_list"
      [.int 64 or14, .int 64 (ifThenQuoteWord a2 a3), .int 64 xs, .int 64 i,
       .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next = some r := by
    rw [show "leanllvm_json_escape_list" = escapeListCallee from rfl,
      s1BlocksCallsEsc_escape]
    exact hc
  rw [step_at hfind (if_then_denote (s1BlocksCallsEsc esc) env s a2 a3 h2len h3len
    or14 xs i xp nxp xcarry r h2 h3 hor hxs hi hxp hnxp hxcarry hc')]
  rw [show if_thenBlock.term = if_thenTerm from rfl]
  simp only [if_thenTerm, execTerm]
  simp only [stateAt, hpc]

/-- **`if.then`'s step under the hypothesis's premise.**  The escape record's
`pre` at the block's argument vector resolves the call through
`escapeEntry_call`; the step is then the one above at the outcome the selection
returned.  This is the form a refinement statement consumes: it carries the
escape pre as a premise and gets the arm's step, the unit's post and the cursor's
monotonicity out of the one hypothesis. -/
theorem if_then_step_of_pre (esc : Calls) (base : Nat) (hEsc : escapeEntryAt esc base)
    (env : Env) (s : State)
    (a2 a3 : List (BitVec 64)) (h2len : a2.length = 4) (h3len : a3.length = 4)
    (or14 xs i : BitVec 64) (xp nxp xcarry : Nat)
    (hpc : s.pc = "if.then")
    (h2 : lookupName env "%2" = some (.vec 4 64 a2))
    (h3 : lookupName env "%3" = some (.vec 4 64 a3))
    (hor : lookupName env "%or14.i" = some (.int 64 or14))
    (hxs : lookupName env "%xor.i" = some (.int 64 xs))
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hxp : lookupName env "%xp" = some (.ptr xp))
    (hnxp : lookupName env "%nxp" = some (.ptr nxp))
    (hxcarry : lookupName env "%xcarry" = some (.ptr xcarry))
    (hescPre : (Γ_escape_positions base escapePositionsBudget).pre
      [.int 64 or14, .int 64 (ifThenQuoteWord a2 a3), .int 64 xs, .int 64 i,
       .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next) :
    ∃ r, esc escapeListCallee
        [.int 64 or14, .int 64 (ifThenQuoteWord a2 a3), .int 64 xs, .int 64 i,
         .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next = some r ∧
      (Γ_escape_positions base escapePositionsBudget).post
        [.int 64 or14, .int 64 (ifThenQuoteWord a2 a3), .int 64 xs, .int 64 i,
         .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next (.ret (some r.ret) r.mem) ∧
      s.next ≤ r.next ∧
      step (s1BlocksCallsEsc esc) s1BlocksFunction (stateAt env s) =
        .jump (stateAt (ifThenOut env a2 a3)
          { s with pc := "if.end", pre := some "if.then", mem := r.mem, next := r.next }) := by
  obtain ⟨r, hcall, hpost, hnext⟩ := escapeEntry_call hEsc hescPre
  exact ⟨r, hcall, hpost, hnext,
    if_then_step_at esc env s a2 a3 h2len h3len or14 xs i xp nxp xcarry r hpc
      h2 h3 hor hxs hi hxp hnxp hxcarry hcall⟩

/-! ### `if.end50` — the hand-off's join

Eight phis select the carried DFA state and the two words, and the terminator's
test is the next block's index bound. -/

def ifEnd50Out (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) : Env :=
  cells [("%cmp52516", .int 1 (evalICmp .ult inc49 shr)),
         ("%i.1", .int 64 inc49),
         ("%ascii.0", .vec 4 64 or284),
         ("%u8k.0", .vec 4 64 oii),
         ("%prev_ascii.0", .int 32 0),
         ("%st.sroa.15.1485", .int 64 st15),
         ("%st.sroa.9.1487", .int 64 st9),
         ("%st.sroa.0.1489", .int 64 st0),
         ("%prevS.1491", .int 64 shr17)] env

theorem if_end50_denote (env : Env) (s : State)
    (shr17 st0 st9 st15 : BitVec 64) (oii or284 : List (BitVec 64))
    (inc49 shr : BitVec 64)
    (hpre : s.pre = some "if.then38")
    (hshr17 : lookupName env "%shr17" = some (.int 64 shr17))
    (hst0 : lookupName env "%shr.i.i" = some (.int 64 st0))
    (hst9 : lookupName env "%conv13.i.i" = some (.int 64 st9))
    (hst15 : lookupName env "%shr.i" = some (.int 64 st15))
    (hoii : lookupName env "%or.i.i291" = some (.vec 4 64 oii))
    (hor284 : lookupName env "%or.i284" = some (.vec 4 64 or284))
    (hinc : lookupName env "%inc49" = some (.int 64 inc49))
    (hshr : lookupName env "%shr" = some (.int 64 shr)) :
    denoteCode s1BlocksCalls if_end50Instrs (stateAt env s) =
      some (stateAt (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr) s) := by
  simp only [if_end50Instrs, ifEnd50Out]
  block_eval_c

/-! ### `for.body` — the ASCII phase's per-block run

The block is ninety-six instructions: five leading phis, the two word loads, the
classifier's entry composition on the loaded words, the two byte-class table
lookups, the DFA's state update and the store of the emitted word.  One close
over the whole list leaves more side goals than a single invocation closes, so
the run is split at seven points into one `denoteCode` equation each, at
explicit intermediate environments; the segments compose by
`denoteCode_append_apply`.

Every value the block binds is a field of `ForBodyValues`, computed once by
`forBodyValues` from the phis the edge selects, the two loaded words and the two
pointers the block addresses.  A cell is stated as its own instruction's
meaning applied to the cells it reads, so a segment's equation is the block's
run and nothing re-derived. -/

/-- The values `for.body` binds, one field per destination, in binding order.
The first nine are the inputs: the five phis, the two loaded words' bytes, and
the two pointers. -/
structure ForBodyValues where
  prevS : BitVec 64
  i : BitVec 64
  st0 : BitVec 64
  st9 : BitVec 64
  st15 : BitVec 64
  bs2 : List UInt8
  bs3 : List UInt8
  b : Nat
  ent : Nat
  shl : BitVec 64
  addPtr : Nat
  addPtr5 : Nat
  w2 : List (BitVec 64)
  w3 : List (BitVec 64)
  byte2 : List (BitVec 8)
  byte3 : List (BitVec 8)
  join : List (BitVec 64)
  joinBytes : List (BitVec 8)
  cmp8 : List (BitVec 1)
  or286 : BitVec 64
  cmp39 : List (BitVec 1)
  mask9 : BitVec 32
  conv9 : BitVec 64
  cmpii : List (BitVec 1)
  mask10 : BitVec 32
  conv12 : BitVec 64
  shl13 : BitVec 64
  or14 : BitVec 64
  andII : BitVec 64
  shlII : BitVec 64
  notII : BitVec 64
  and1II : BitVec 64
  xorII : BitVec 64
  and2II : BitVec 64
  xor3II : BitVec 64
  not4II : BitVec 64
  addII : BitVec 64
  add5II : BitVec 64
  and6II : BitVec 64
  and7II : BitVec 64
  and8II : BitVec 64
  and9II : BitVec 64
  and11II : BitVec 64
  orII : BitVec 64
  or12II : BitVec 64
  cmp45 : BitVec 1
  conv13II : BitVec 64
  shrII : BitVec 64
  notI : BitVec 64
  andI : BitVec 64
  half11 : List (BitVec 16)
  shr12 : List (BitVec 16)
  low13 : List (BitVec 8)
  shuf14 : List (BitVec 8)
  shuf15 : List (BitVec 8)
  low16 : List (BitVec 8)
  shuf17 : List (BitVec 8)
  andClass1 : List (BitVec 8)
  and18 : List (BitVec 8)
  cmp21 : List (BitVec 1)
  mask19 : BitVec 32
  not46 : BitVec 32
  half20 : List (BitVec 16)
  shr21 : List (BitVec 16)
  low22 : List (BitVec 8)
  shuf23 : List (BitVec 8)
  shuf24 : List (BitVec 8)
  low25 : List (BitVec 8)
  shuf26 : List (BitVec 8)
  andClass2 : List (BitVec 8)
  and27 : List (BitVec 8)
  cmp48 : List (BitVec 1)
  mask28 : BitVec 32
  not49 : BitVec 32
  conv16 : BitVec 64
  conv17 : BitVec 64
  shl18 : BitVec 64
  or19 : BitVec 64
  join64 : List (BitVec 8)
  cmp30 : List (BitVec 1)
  or23 : BitVec 64
  vecinit : List (BitVec 64)
  pclmul : List (BitVec 64)
  vecext : BitVec 64
  xorI : BitVec 64
  shrI : BitVec 64
  not8 : BitVec 64
  v32 : BitVec 64
  v33 : BitVec 64
  and9 : BitVec 64
  and11 : BitVec 64
  shl12 : BitVec 64
  or13 : BitVec 64
  not14 : BitVec 64
  and15 : BitVec 64
  v34 : BitVec 64
  or16 : BitVec 64
  shr17 : BitVec 64
  arrayidx : Nat

/-- The first table the byte-class lookups read: per sixteen-byte lane, the
sentinel bytes as `vpshufb`'s second operand expects them. -/
def forBodyTableA : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
   0x00#8, 0x80#8, 0x82#8, 0x14#8, 0x01#8, 0xa8#8, 0x00#8, 0x00#8,
   0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
   0x00#8, 0x80#8, 0x82#8, 0x14#8, 0x01#8, 0xa8#8, 0x00#8, 0x00#8]

/-- The second table the byte-class lookups read. -/
def forBodyTableB : List (BitVec 8) :=
  [0x80#8, 0x00#8, 0x41#8, 0x02#8, 0x00#8, 0x30#8, 0x00#8, 0x0c#8,
   0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
   0x80#8, 0x00#8, 0x41#8, 0x02#8, 0x00#8, 0x30#8, 0x00#8, 0x0c#8,
   0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]

/-- The block's computation, from the nine inputs. -/
def forBodyValues (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8)
    (b ent : Nat) : ForBodyValues :=
  let shl := i <<< (0x0000000000000006#64).toNat
  let addPtr := b + (shl.signExtend 64).toNat
  let addPtr5 := addPtr + ((0x0000000000000020#64).signExtend 64).toNat
  let w2 := unpackLanes 64 4 (bytesToNat bs2)
  let w3 := unpackLanes 64 4 (bytesToNat bs3)
  let byte2 := bitcastVecLanes 8 32 w2
  let byte3 := bitcastVecLanes 8 32 w3
  let join := w2 ++ w3
  let joinBytes := bitcastVecLanes 8 64 join
  let cmp8 := icmpLanes .eq joinBytes (List.replicate 64 0x22#8)
  let or286 := BitVec.ofNat 64 (lanesToNat cmp8)
  let cmp39 := icmpLanes .eq byte2 (List.replicate 32 0x5c#8)
  let mask9 := BitVec.ofNat 32 (lanesToNat cmp39)
  let conv9 := BitVec.ofNat 64 mask9.toNat
  let cmpii := icmpLanes .eq byte3 (List.replicate 32 0x5c#8)
  let mask10 := BitVec.ofNat 32 (lanesToNat cmpii)
  let conv12 := BitVec.ofNat 64 mask10.toNat
  let shl13 := conv12 <<< (0x0000000000000020#64).toNat
  let or14 := shl13 ||| conv9
  let andII := st0 &&& st9
  let shlII := or14 <<< (0x0000000000000001#64).toNat
  let notII := shlII ^^^ 0xffffffffffffffff#64
  let and1II := or14 &&& notII
  let xorII := andII ^^^ 0x5555555555555555#64
  let and2II := and1II &&& xorII
  let xor3II := and2II ^^^ and1II
  let not4II := or14 ^^^ 0xffffffffffffffff#64
  let addII := and2II + or14
  let add5II := xor3II + or14
  let and6II := not4II &&& 0xaaaaaaaaaaaaaaaa#64
  let and7II := and6II &&& addII
  let and8II := not4II &&& 0x5555555555555555#64
  let and9II := and8II &&& add5II
  let and11II := andII &&& not4II
  let orII := and7II ||| and11II
  let or12II := orII ||| and9II
  let cmp45 := evalICmp .ult add5II or14
  let conv13II := BitVec.ofNat 64 cmp45.toNat
  let shrII := conv12 >>> (0x000000000000001f#64).toNat
  let notI := or12II ^^^ 0xffffffffffffffff#64
  let andI := or286 &&& notI
  let half11 := bitcastVecLanes 16 16 w2
  let shr12 := half11.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let low13 := byte2.map fun x => x &&& 0x0f#8
  let shuf14 := pshufbLanes forBodyTableA low13
  let shuf15 := bitcastVecLanes 8 32 shr12
  let low16 := shuf15.map fun x => x &&& 0x0f#8
  let shuf17 := pshufbLanes forBodyTableB low16
  let andClass1 := List.zipWith (fun x y => x &&& y) shuf17 shuf14
  let and18 := andClass1.map fun x => x &&& 0x3f#8
  let cmp21 := icmpLanes .eq and18 (List.replicate 32 0x00#8)
  let mask19 := BitVec.ofNat 32 (lanesToNat cmp21)
  let not46 := mask19 ^^^ 0xffffffff#32
  let half20 := bitcastVecLanes 16 16 w3
  let shr21 := half20.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let low22 := byte3.map fun x => x &&& 0x0f#8
  let shuf23 := pshufbLanes forBodyTableA low22
  let shuf24 := bitcastVecLanes 8 32 shr21
  let low25 := shuf24.map fun x => x &&& 0x0f#8
  let shuf26 := pshufbLanes forBodyTableB low25
  let andClass2 := List.zipWith (fun x y => x &&& y) shuf26 shuf23
  let and27 := andClass2.map fun x => x &&& 0x3f#8
  let cmp48 := icmpLanes .eq and27 (List.replicate 32 0x00#8)
  let mask28 := BitVec.ofNat 32 (lanesToNat cmp48)
  let not49 := mask28 ^^^ 0xffffffff#32
  let conv16 := BitVec.ofNat 64 not46.toNat
  let conv17 := BitVec.ofNat 64 not49.toNat
  let shl18 := conv17 <<< (0x0000000000000020#64).toNat
  let or19 := shl18 ||| conv16
  let join64 := andClass1 ++ andClass2
  let cmp30 := icmpLanes .eq join64 (List.replicate 64 0x00#8)
  let or23 := BitVec.ofNat 64 (lanesToNat cmp30)
  let vecinit := [BitVec.ofNat 64 andI.toNat, 0x0000000000000000#64]
  let pclmul := [Pclmul.clmul (BitVec.ofNat 64 andI.toNat) (BitVec.allOnes 64),
    0x0000000000000000#64]
  let vecext := Pclmul.clmul (BitVec.ofNat 64 andI.toNat) (BitVec.allOnes 64)
  let xorI := vecext ^^^ st15
  let shrI := BitVec.sshiftRight xorI (0x000000000000003f#64).toNat
  let not8 := xorI ^^^ 0xffffffffffffffff#64
  let v32 := andI ||| xorI
  let v33 := v32 ^^^ 0xffffffffffffffff#64
  let and9 := or23 &&& v33
  let and11 := or19 &&& not8
  let shl12 := and9 <<< (0x0000000000000001#64).toNat
  let or13 := shl12 ||| prevS
  let not14 := or13 ^^^ 0xffffffffffffffff#64
  let and15 := and9 &&& not14
  let v34 := and11 ||| and15
  let or16 := v34 ||| andI
  let shr17 := and9 >>> (0x000000000000003f#64).toNat
  let arrayidx := ent + (i.signExtend 64).toNat * (Ty.int 64).sizeBytes
  { prevS, i, st0, st9, st15, bs2, bs3, b, ent, shl, addPtr, addPtr5, w2, w3,
    byte2, byte3, join, joinBytes, cmp8, or286, cmp39, mask9, conv9, cmpii,
    mask10, conv12, shl13, or14, andII, shlII, notII, and1II, xorII, and2II,
    xor3II, not4II, addII, add5II, and6II, and7II, and8II, and9II, and11II,
    orII, or12II, cmp45, conv13II, shrII, notI, andI, half11, shr12, low13,
    shuf14, shuf15, low16, shuf17, andClass1, and18, cmp21, mask19, not46,
    half20, shr21, low22, shuf23, shuf24, low25, shuf26, andClass2, and27,
    cmp48, mask28, not49, conv16, conv17, shl18, or19, join64, cmp30, or23,
    vecinit, pclmul, vecext, xorI, shrI, not8, v32, v33, and9, and11, shl12,
    or13, not14, and15, v34, or16, shr17, arrayidx }

/-- `for.body`'s leading `phi` run, as the specs the block writes. -/
def forBodyPhis : List PhiSpec :=
  [{ dst := "%prevS.0511", ty := .int 64,
     incoming := [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
       ("for.inc", .reg "%shr17")] },
   { dst := "%i.0510", ty := .int 64,
     incoming := [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
       ("for.inc", .reg "%inc")] },
   { dst := "%st.sroa.0.0509", ty := .int 64,
     incoming := [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
       ("for.inc", .reg "%shr.i.i")] },
   { dst := "%st.sroa.9.0508", ty := .int 64,
     incoming := [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
       ("for.inc", .reg "%conv13.i.i")] },
   { dst := "%st.sroa.15.0507", ty := .int 64,
     incoming := [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
       ("for.inc", .reg "%shr.i")] }]

/-- The bindings the run above installs, in the order the block writes them. -/
def forBodyPhiCells (v : ForBodyValues) : List (String × Value) :=
  [("%prevS.0511", .int 64 v.prevS),
   ("%i.0510", .int 64 v.i),
   ("%st.sroa.0.0509", .int 64 v.st0),
   ("%st.sroa.9.0508", .int 64 v.st9),
   ("%st.sroa.15.0507", .int 64 v.st15)]

/-- The instructions after `for.body`'s leading `phi` run: the shifted index, the
two pointer offsets and the two word loads. -/
def forBodySeg1Tail : List Instr :=
[
                          LeanLLVM.Instr.binop
                            "%shl"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%i.0510")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000006#64)),
                          LeanLLVM.Instr.gep
                            "%add.ptr"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%b")
                            (LeanLLVM.Operand.reg "%shl"),
                          LeanLLVM.Instr.load
                            "%2"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr"),
                          LeanLLVM.Instr.gep
                            "%add.ptr5"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.load
                            "%3"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr5"),]

/-- The environment after the phi run and the two loads. -/
def fbEnv1 (env : Env) (v : ForBodyValues) : Env :=
  cells [("%3", .vec 4 64 v.w3),
         ("%add.ptr5", .ptr v.addPtr5),
         ("%2", .vec 4 64 v.w2),
         ("%add.ptr", .ptr v.addPtr),
         ("%shl", .int 64 v.shl)]
    (cells [("%st.sroa.15.0507", .int 64 v.st15),
            ("%st.sroa.9.0508", .int 64 v.st9),
            ("%st.sroa.0.0509", .int 64 v.st0),
            ("%i.0510", .int 64 v.i),
            ("%prevS.0511", .int 64 v.prevS)] env)

/-- The environment after the word join and the byte-mask compare. -/
def fbEnv2 (env : Env) (v : ForBodyValues) : Env :=
  cells [("%or14.i", .int 64 v.or14),
         ("%shl13.i", .int 64 v.shl13),
         ("%conv12.i", .int 64 v.conv12),
         ("%10", .int 32 v.mask10),
         ("%cmp.i.i", .vec 32 1 v.cmpii),
         ("%conv9.i", .int 64 v.conv9),
         ("%9", .int 32 v.mask9),
         ("%cmp.i39.i", .vec 32 1 v.cmp39),
         ("%or.i286", .int 64 v.or286),
         ("%8", .vec 64 1 v.cmp8),
         ("%7", .vec 64 8 v.joinBytes),
         ("%6", .vec 8 64 v.join),
         ("%5", .vec 32 8 v.byte3),
         ("%4", .vec 32 8 v.byte2)] (fbEnv1 env v)

/-- The environment after the byte-class arithmetic. -/
def fbEnv3 (env : Env) (v : ForBodyValues) : Env :=
  cells [("%and.i", .int 64 v.andI),
         ("%not.i", .int 64 v.notI),
         ("%shr.i.i", .int 64 v.shrII),
         ("%conv13.i.i", .int 64 v.conv13II),
         ("%cmp.i45.i", .int 1 v.cmp45),
         ("%or12.i.i", .int 64 v.or12II),
         ("%or.i.i", .int 64 v.orII),
         ("%and11.i.i", .int 64 v.and11II),
         ("%and9.i.i", .int 64 v.and9II),
         ("%and8.i.i", .int 64 v.and8II),
         ("%and7.i.i", .int 64 v.and7II),
         ("%and6.i.i", .int 64 v.and6II),
         ("%add5.i.i", .int 64 v.add5II),
         ("%add.i.i", .int 64 v.addII),
         ("%not4.i.i", .int 64 v.not4II),
         ("%xor3.i.i", .int 64 v.xor3II),
         ("%and2.i.i", .int 64 v.and2II),
         ("%xor.i.i", .int 64 v.xorII),
         ("%and1.i.i", .int 64 v.and1II),
         ("%not.i.i", .int 64 v.notII),
         ("%shl.i.i", .int 64 v.shlII),
         ("%and.i.i", .int 64 v.andII)] (fbEnv2 env v)

/-- The environment after the first table lookup and its zero test. -/
def fbEnv4 (env : Env) (v : ForBodyValues) : Env :=
  cells [("%not.i46.i", .int 32 v.not46),
         ("%19", .int 32 v.mask19),
         ("%cmp.i21.i.i", .vec 32 1 v.cmp21),
         ("%18", .vec 32 8 v.and18),
         ("%and.i2326.i.i", .vec 32 8 v.andClass1),
         ("%17", .vec 32 8 v.shuf17),
         ("%16", .vec 32 8 v.low16),
         ("%15", .vec 32 8 v.shuf15),
         ("%14", .vec 32 8 v.shuf14),
         ("%13", .vec 32 8 v.low13),
         ("%12", .vec 16 16 v.shr12),
         ("%11", .vec 16 16 v.half11)] (fbEnv3 env v)

/-- The environment after the second table lookup and the packed class word. -/
def fbEnv5 (env : Env) (v : ForBodyValues) : Env :=
  cells [("%or19.i", .int 64 v.or19),
         ("%shl18.i", .int 64 v.shl18),
         ("%conv17.i", .int 64 v.conv17),
         ("%conv16.i", .int 64 v.conv16),
         ("%not.i49.i", .int 32 v.not49),
         ("%28", .int 32 v.mask28),
         ("%cmp.i21.i48.i", .vec 32 1 v.cmp48),
         ("%27", .vec 32 8 v.and27),
         ("%and.i2326.i47.i", .vec 32 8 v.andClass2),
         ("%26", .vec 32 8 v.shuf26),
         ("%25", .vec 32 8 v.low25),
         ("%24", .vec 32 8 v.shuf24),
         ("%23", .vec 32 8 v.shuf23),
         ("%22", .vec 32 8 v.low22),
         ("%21", .vec 16 16 v.shr21),
         ("%20", .vec 16 16 v.half20)] (fbEnv4 env v)

/-- The environment after the sixty-four-lane join and the state update. -/
def fbEnv6 (env : Env) (v : ForBodyValues) : Env :=
  cells [("%and11", .int 64 v.and11),
         ("%and9", .int 64 v.and9),
         ("%33", .int 64 v.v33),
         ("%32", .int 64 v.v32),
         ("%not8", .int 64 v.not8),
         ("%shr.i", .int 64 v.shrI),
         ("%xor.i", .int 64 v.xorI),
         ("%vecext.i.i.i", .int 64 v.vecext),
         ("%31", .vec 2 64 v.pclmul),
         ("%vecinit1.i.i.i", .vec 2 64 v.vecinit),
         ("%or23.i", .int 64 v.or23),
         ("%30", .vec 64 1 v.cmp30),
         ("%29", .vec 64 8 v.join64)] (fbEnv5 env v)

/-- The environment after the emit word, the array index and the store (the
store leaves the environment alone, so the last cell is the index). -/
def fbEnv7 (env : Env) (v : ForBodyValues) : Env :=
  cells [("%arrayidx", .ptr v.arrayidx),
         ("%shr17", .int 64 v.shr17),
         ("%or16", .int 64 v.or16),
         ("%34", .int 64 v.v34),
         ("%and15", .int 64 v.and15),
         ("%not14", .int 64 v.not14),
         ("%or13", .int 64 v.or13),
         ("%shl12", .int 64 v.shl12)] (fbEnv6 env v)

/-- `for.body`'s environment: everything the block binds. -/
abbrev forBodyOut (env : Env) (v : ForBodyValues) : Env := fbEnv7 env v
/-- `for.body`'s run: the phi run and the two block loads (instructions 0-9). -/
def forBodySeg1 : List Instr :=
[LeanLLVM.Instr.phi
                            "%prevS.0511"
                            (LeanLLVM.Ty.int 64)
                            [("for.body.lr.ph", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                             ("for.inc", LeanLLVM.Operand.reg "%shr17")],
                          LeanLLVM.Instr.phi
                            "%i.0510"
                            (LeanLLVM.Ty.int 64)
                            [("for.body.lr.ph", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                             ("for.inc", LeanLLVM.Operand.reg "%inc")],
                          LeanLLVM.Instr.phi
                            "%st.sroa.0.0509"
                            (LeanLLVM.Ty.int 64)
                            [("for.body.lr.ph", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                             ("for.inc", LeanLLVM.Operand.reg "%shr.i.i")],
                          LeanLLVM.Instr.phi
                            "%st.sroa.9.0508"
                            (LeanLLVM.Ty.int 64)
                            [("for.body.lr.ph", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                             ("for.inc", LeanLLVM.Operand.reg "%conv13.i.i")],
                          LeanLLVM.Instr.phi
                            "%st.sroa.15.0507"
                            (LeanLLVM.Ty.int 64)
                            [("for.body.lr.ph", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                             ("for.inc", LeanLLVM.Operand.reg "%shr.i")],
                          LeanLLVM.Instr.binop
                            "%shl"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%i.0510")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000006#64)),
                          LeanLLVM.Instr.gep
                            "%add.ptr"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%b")
                            (LeanLLVM.Operand.reg "%shl"),
                          LeanLLVM.Instr.load
                            "%2"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr"),
                          LeanLLVM.Instr.gep
                            "%add.ptr5"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.load
                            "%3"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr5"),]

/-- `for.body`'s run: the word join and the byte-mask compare (instructions 10-23). -/
def forBodySeg2 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%4" 4 64 32 8 (LeanLLVM.Operand.reg "%2"),
                          LeanLLVM.Instr.vecBitcast "%5" 4 64 32 8 (LeanLLVM.Operand.reg "%3"),
                          LeanLLVM.Instr.shuffleVec
                            "%6"
                            4
                            64
                            (LeanLLVM.Operand.reg "%2")
                            (LeanLLVM.Operand.reg "%3")
                            [0, 1, 2, 3, 4, 5, 6, 7],
                          LeanLLVM.Instr.vecBitcast "%7" 8 64 64 8 (LeanLLVM.Operand.reg "%6"),
                          LeanLLVM.Instr.icmpVec
                            "%8"
                            (LeanLLVM.IPred.eq)
                            64
                            8
                            (LeanLLVM.Operand.reg "%7")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 64 8 0x22#8)),
                          LeanLLVM.Instr.bitcastMask "%or.i286" 64 (LeanLLVM.Operand.reg "%8"),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i39.i"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%4")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x5c#8)),
                          LeanLLVM.Instr.bitcastMask "%9" 32 (LeanLLVM.Operand.reg "%cmp.i39.i"),
                          LeanLLVM.Instr.zext "%conv9.i" 32 64 (LeanLLVM.Operand.reg "%9"),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i.i"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%5")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x5c#8)),
                          LeanLLVM.Instr.bitcastMask "%10" 32 (LeanLLVM.Operand.reg "%cmp.i.i"),
                          LeanLLVM.Instr.zext "%conv12.i" 32 64 (LeanLLVM.Operand.reg "%10"),
                          LeanLLVM.Instr.binop
                            "%shl13.i"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%conv12.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.binop
                            "%or14.i"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%shl13.i")
                            (LeanLLVM.Operand.reg "%conv9.i"),]

/-- `for.body`'s run: the byte-class arithmetic and the DFA carry (instructions 24-45). -/
def forBodySeg3 : List Instr :=
[                          LeanLLVM.Instr.binop
                            "%and.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%st.sroa.0.0509")
                            (LeanLLVM.Operand.reg "%st.sroa.9.0508"),
                          LeanLLVM.Instr.binop
                            "%shl.i.i"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%or14.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
                          LeanLLVM.Instr.binop
                            "%not.i.i"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%shl.i.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and1.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or14.i")
                            (LeanLLVM.Operand.reg "%not.i.i"),
                          LeanLLVM.Instr.binop
                            "%xor.i.i"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%and.i.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x5555555555555555#64)),
                          LeanLLVM.Instr.binop
                            "%and2.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and1.i.i")
                            (LeanLLVM.Operand.reg "%xor.i.i"),
                          LeanLLVM.Instr.binop
                            "%xor3.i.i"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%and2.i.i")
                            (LeanLLVM.Operand.reg "%and1.i.i"),
                          LeanLLVM.Instr.binop
                            "%not4.i.i"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%or14.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%add.i.i"
                            (LeanLLVM.BinOp.add)
                            64
                            (LeanLLVM.Operand.reg "%and2.i.i")
                            (LeanLLVM.Operand.reg "%or14.i"),
                          LeanLLVM.Instr.binop
                            "%add5.i.i"
                            (LeanLLVM.BinOp.add)
                            64
                            (LeanLLVM.Operand.reg "%xor3.i.i")
                            (LeanLLVM.Operand.reg "%or14.i"),
                          LeanLLVM.Instr.binop
                            "%and6.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%not4.i.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xaaaaaaaaaaaaaaaa#64)),
                          LeanLLVM.Instr.binop
                            "%and7.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and6.i.i")
                            (LeanLLVM.Operand.reg "%add.i.i"),
                          LeanLLVM.Instr.binop
                            "%and8.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%not4.i.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x5555555555555555#64)),
                          LeanLLVM.Instr.binop
                            "%and9.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and8.i.i")
                            (LeanLLVM.Operand.reg "%add5.i.i"),
                          LeanLLVM.Instr.binop
                            "%and11.i.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and.i.i")
                            (LeanLLVM.Operand.reg "%not4.i.i"),
                          LeanLLVM.Instr.binop
                            "%or.i.i"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%and7.i.i")
                            (LeanLLVM.Operand.reg "%and11.i.i"),
                          LeanLLVM.Instr.binop
                            "%or12.i.i"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%or.i.i")
                            (LeanLLVM.Operand.reg "%and9.i.i"),
                          LeanLLVM.Instr.icmp
                            "%cmp.i45.i"
                            (LeanLLVM.IPred.ult)
                            64
                            (LeanLLVM.Operand.reg "%add5.i.i")
                            (LeanLLVM.Operand.reg "%or14.i"),
                          LeanLLVM.Instr.zext "%conv13.i.i" 1 64 (LeanLLVM.Operand.reg "%cmp.i45.i"),
                          LeanLLVM.Instr.binop
                            "%shr.i.i"
                            (LeanLLVM.BinOp.lshr)
                            64
                            (LeanLLVM.Operand.reg "%conv12.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000001f#64)),
                          LeanLLVM.Instr.binop
                            "%not.i"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%or12.i.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and.i"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or.i286")
                            (LeanLLVM.Operand.reg "%not.i"),]

/-- `for.body`'s run: the first shift-and-mask half, through the negated zero test (instructions 46-57). -/
def forBodySeg4 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%11" 4 64 16 16 (LeanLLVM.Operand.reg "%2"),
                          LeanLLVM.Instr.binopVec
                            "%12"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%11")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.binopVec
                            "%13"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%4")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%14"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x40#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x80#8,
                                   0x82#8,
                                   0x14#8,
                                   0x01#8,
                                   0xa8#8,
                                   0x00#8,
                                   0x00#8,
                                   0x40#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x80#8,
                                   0x82#8,
                                   0x14#8,
                                   0x01#8,
                                   0xa8#8,
                                   0x00#8,
                                   0x00#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%13")],
                          LeanLLVM.Instr.vecBitcast "%15" 16 16 32 8 (LeanLLVM.Operand.reg "%12"),
                          LeanLLVM.Instr.binopVec
                            "%16"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%15")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%17"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x80#8,
                                   0x00#8,
                                   0x41#8,
                                   0x02#8,
                                   0x00#8,
                                   0x30#8,
                                   0x00#8,
                                   0x0c#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x80#8,
                                   0x00#8,
                                   0x41#8,
                                   0x02#8,
                                   0x00#8,
                                   0x30#8,
                                   0x00#8,
                                   0x0c#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%16")],
                          LeanLLVM.Instr.binopVec
                            "%and.i2326.i.i"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%17")
                            (LeanLLVM.Operand.reg "%14"),
                          LeanLLVM.Instr.binopVec
                            "%18"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i2326.i.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x3f#8)),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i21.i.i"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%18")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x00#8)),
                          LeanLLVM.Instr.bitcastMask "%19" 32 (LeanLLVM.Operand.reg "%cmp.i21.i.i"),
                          LeanLLVM.Instr.binop
                            "%not.i46.i"
                            (LeanLLVM.BinOp.xor)
                            32
                            (LeanLLVM.Operand.reg "%19")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32)),]

/-- `for.body`'s run: the second half through the packed class word (instructions 58-73). -/
def forBodySeg5 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%20" 4 64 16 16 (LeanLLVM.Operand.reg "%3"),
                          LeanLLVM.Instr.binopVec
                            "%21"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%20")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.binopVec
                            "%22"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%5")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%23"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x40#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x80#8,
                                   0x82#8,
                                   0x14#8,
                                   0x01#8,
                                   0xa8#8,
                                   0x00#8,
                                   0x00#8,
                                   0x40#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x80#8,
                                   0x82#8,
                                   0x14#8,
                                   0x01#8,
                                   0xa8#8,
                                   0x00#8,
                                   0x00#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%22")],
                          LeanLLVM.Instr.vecBitcast "%24" 16 16 32 8 (LeanLLVM.Operand.reg "%21"),
                          LeanLLVM.Instr.binopVec
                            "%25"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%24")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%26"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x80#8,
                                   0x00#8,
                                   0x41#8,
                                   0x02#8,
                                   0x00#8,
                                   0x30#8,
                                   0x00#8,
                                   0x0c#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x80#8,
                                   0x00#8,
                                   0x41#8,
                                   0x02#8,
                                   0x00#8,
                                   0x30#8,
                                   0x00#8,
                                   0x0c#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8,
                                   0x00#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%25")],
                          LeanLLVM.Instr.binopVec
                            "%and.i2326.i47.i"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%26")
                            (LeanLLVM.Operand.reg "%23"),
                          LeanLLVM.Instr.binopVec
                            "%27"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i2326.i47.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x3f#8)),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i21.i48.i"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%27")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x00#8)),
                          LeanLLVM.Instr.bitcastMask "%28" 32 (LeanLLVM.Operand.reg "%cmp.i21.i48.i"),
                          LeanLLVM.Instr.binop
                            "%not.i49.i"
                            (LeanLLVM.BinOp.xor)
                            32
                            (LeanLLVM.Operand.reg "%28")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32)),
                          LeanLLVM.Instr.zext "%conv16.i" 32 64 (LeanLLVM.Operand.reg "%not.i46.i"),
                          LeanLLVM.Instr.zext "%conv17.i" 32 64 (LeanLLVM.Operand.reg "%not.i49.i"),
                          LeanLLVM.Instr.binop
                            "%shl18.i"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%conv17.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.binop
                            "%or19.i"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%shl18.i")
                            (LeanLLVM.Operand.reg "%conv16.i"),]

/-- `for.body`'s run: the sixty-four-lane join, the carry-less product and the state update (instructions 74-86). -/
def forBodySeg6 : List Instr :=
[                          LeanLLVM.Instr.shuffleVec
                            "%29"
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i2326.i.i")
                            (LeanLLVM.Operand.reg "%and.i2326.i47.i")
                            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
                             25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
                             48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
                          LeanLLVM.Instr.icmpVec
                            "%30"
                            (LeanLLVM.IPred.eq)
                            64
                            8
                            (LeanLLVM.Operand.reg "%29")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 64 8 0x00#8)),
                          LeanLLVM.Instr.bitcastMask "%or23.i" 64 (LeanLLVM.Operand.reg "%30"),
                          LeanLLVM.Instr.insertelement
                            "%vecinit1.i.i.i"
                            2
                            64
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 2 64 0x0000000000000000#64))
                            (LeanLLVM.Operand.reg "%and.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                          LeanLLVM.Instr.call
                            "%31"
                            (LeanLLVM.Ty.vec 2 (LeanLLVM.Ty.int 64))
                            "llvm.x86.pclmulqdq"
                            [(LeanLLVM.Ty.vec 2 (LeanLLVM.Ty.int 64), LeanLLVM.Operand.reg "%vecinit1.i.i.i"),
                             (LeanLLVM.Ty.vec 2 (LeanLLVM.Ty.int 64),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector 64 [0xffffffffffffffff#64, 0x0000000000000000#64])),
                             (LeanLLVM.Ty.int 8, LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x00#8))],
                          LeanLLVM.Instr.extractelement
                            "%vecext.i.i.i"
                            2
                            64
                            (LeanLLVM.Operand.reg "%31")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                          LeanLLVM.Instr.binop
                            "%xor.i"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%vecext.i.i.i")
                            (LeanLLVM.Operand.reg "%st.sroa.15.0507"),
                          LeanLLVM.Instr.binop
                            "%shr.i"
                            (LeanLLVM.BinOp.ashr)
                            64
                            (LeanLLVM.Operand.reg "%xor.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000003f#64)),
                          LeanLLVM.Instr.binop
                            "%not8"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%xor.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%32"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%and.i")
                            (LeanLLVM.Operand.reg "%xor.i"),
                          LeanLLVM.Instr.binop
                            "%33"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%32")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and9"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or23.i")
                            (LeanLLVM.Operand.reg "%33"),
                          LeanLLVM.Instr.binop
                            "%and11"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or19.i")
                            (LeanLLVM.Operand.reg "%not8"),]

/-- `for.body`'s run: the emit word, the array index and the store (instructions 87-95). -/
def forBodySeg7 : List Instr :=
[                          LeanLLVM.Instr.binop
                            "%shl12"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%and9")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
                          LeanLLVM.Instr.binop
                            "%or13"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%shl12")
                            (LeanLLVM.Operand.reg "%prevS.0511"),
                          LeanLLVM.Instr.binop
                            "%not14"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%or13")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and15"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and9")
                            (LeanLLVM.Operand.reg "%not14"),
                          LeanLLVM.Instr.binop
                            "%34"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%and11")
                            (LeanLLVM.Operand.reg "%and15"),
                          LeanLLVM.Instr.binop
                            "%or16"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%34")
                            (LeanLLVM.Operand.reg "%and.i"),
                          LeanLLVM.Instr.binop
                            "%shr17"
                            (LeanLLVM.BinOp.lshr)
                            64
                            (LeanLLVM.Operand.reg "%and9")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000003f#64)),
                          LeanLLVM.Instr.gep
                            "%arrayidx"
                            (LeanLLVM.Ty.int 64)
                            (LeanLLVM.Operand.reg "%ent")
                            (LeanLLVM.Operand.reg "%i.0510"),
                          LeanLLVM.Instr.store
                            (LeanLLVM.Ty.int 64)
                            (LeanLLVM.Operand.reg "%or16")
                            (LeanLLVM.Operand.reg "%arrayidx")]


/-! ### The lane write, the carry-less product and its lane read

The block's `vpshufb`-based class masks end in a lane write, a `pclmulqdq` and a
lane read.  The generic steps leave the written lane set and the read lane as
side goals; these three state them at the spellings the block's own statement
uses, so the segment's close never meets a lane list it cannot name. -/

/-- `%vecinit1.i.i.i`: lane zero of a two-lane zero vector takes `%and.i`. -/
theorem forBody_vecinit (env : Env) (s : State) (x : BitVec 64)
    (h : lookupName env "%and.i" = some (.int 64 x)) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.insertelement "%vecinit1.i.i.i" 2 64
          (.imm (.splat 2 64 0x0000000000000000#64)) (.reg "%and.i")
          (.imm (.int 64 0x0000000000000000#64)) :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%vecinit1.i.i.i",
          .vec 2 64 [BitVec.ofNat 64 x.toNat, 0x0000000000000000#64]) :: env) s) := by
  rw [denoteCode_insertelement (calls := s1BlocksCalls) (env := env) (s := s)
    (d := "%vecinit1.i.i.i") (n := 2) (w := 64)
    (v := .imm (.splat 2 64 0x0000000000000000#64)) (elt := .reg "%and.i")
    (idx := .imm (.int 64 0x0000000000000000#64))
    (vv := .vec 2 64 (List.replicate 2 0x0000000000000000#64))
    (lanes := List.replicate 2 0x0000000000000000#64)
    (ev := .int 64 x) (x := x.toNat) (wi := 64) (k := 0x0000000000000000#64)
    (hv := by simp [evalOperand, Const.toValue])
    (hl := vecLanes_self (by simp))
    (helt := evalOperand_reg_of env s "%and.i" (.int 64 x) h)
    (hx := rfl) (hi := rfl) (hk := by decide)]
  rfl

/-- `%31`: the carry-less product of the written lane against all ones. -/
theorem forBody_pclmul (env : Env) (s : State) (a : BitVec 64)
    (h : lookupName env "%vecinit1.i.i.i" = some (.vec 2 64 [a, 0x0000000000000000#64]))
    (is : List Instr) :
    denoteCode s1BlocksCalls
        (.call "%31" (.vec 2 (.int 64)) "llvm.x86.pclmulqdq"
          [(.vec 2 (.int 64), .reg "%vecinit1.i.i.i"),
           (.vec 2 (.int 64),
             .imm (.vector 64 [0xffffffffffffffff#64, 0x0000000000000000#64])),
           (.int 8, .imm (.int 8 0x00#8))] :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%31",
          .vec 2 64 [Pclmul.clmul a (BitVec.allOnes 64), 0x0000000000000000#64]) :: env) s) := by
  exact denoteCode_pclmul_b env s "%vecinit1.i.i.i" "%31"
    (a0 := a) (a1 := 0x0000000000000000#64)
    (evalOperand_reg_of env s "%vecinit1.i.i.i" (.vec 2 64 [a, 0x0000000000000000#64]) h) is

/-- `%vecext.i.i.i`: lane zero of the product, which is the product itself. -/
theorem forBody_vecext (env : Env) (s : State) (a : BitVec 64)
    (h : lookupName env "%31" = some (.vec 2 64 [a, 0x0000000000000000#64]))
    (is : List Instr) :
    denoteCode s1BlocksCalls
        (.extractelement "%vecext.i.i.i" 2 64 (.reg "%31")
          (.imm (.int 64 0x0000000000000000#64)) :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is (stateAt (("%vecext.i.i.i", .int 64 a) :: env) s) := by
  exact denoteCode_extractelement (calls := s1BlocksCalls) (env := env) (s := s)
    (d := "%vecext.i.i.i") (n := 2) (w := 64) (v := .reg "%31")
    (idx := .imm (.int 64 0x0000000000000000#64))
    (vv := .vec 2 64 [a, 0x0000000000000000#64])
    (lanes := [a, 0x0000000000000000#64]) (wi := 64)
    (k := 0x0000000000000000#64) (x := a)
    (hv := evalOperand_reg_of env s "%31" (.vec 2 64 [a, 0x0000000000000000#64]) h)
    (hl := vecLanes_self (by simp)) (hi := rfl) (hx := by simp) is

/-- The block steps, with the three lane-shape steps of this block ahead of the
generic battery so their lane lists come out named. -/
macro "fb_step" : tactic => `(tactic|
  (first
   | rw [forBody_vecinit _ _ _ ?_ _]
   | rw [forBody_pclmul _ _ _ ?_ _]
   | rw [forBody_vecext _ _ _ ?_ _]
   | block_step_b))

/-- A segment's chain, closed by the block's close. -/
macro "fb_eval" : tactic => `(tactic|
  (repeat fb_step
   block_close_v))


/-- Splitting a straight-line sequence at a point whose state is already known:
the second half runs from it, so the composition never puts a state under a
`bind`. -/
theorem denoteCode_append_apply {calls : Calls} {a b : List Instr} {s s' : State}
    (h : denoteCode calls a s = some s') (hb : startsWithPhi b = false) :
    denoteCode calls (a ++ b) s = denoteCode calls b s' := by
  rw [LeanLLVM.Refinement.JsonEntrySteps.denoteCode_append (hb := hb), h]
  rfl


/-! ### The seven segments

Each is one `denoteCode` equation at an explicit intermediate environment.  The
first states the phi run and the two loads; the rest are straight-line and start
from the environment the previous segment left. -/

/-- **`for.body`'s first segment.**  The five leading phis select the carried
values off the incoming edge, and the two `<4 x i64>` loads read the block's
thirty-two-byte words. -/
theorem for_body_seg1 (env : Env) (s : State) (p : String)
    (op1 op2 op3 op4 op5 : Operand)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpre : s.pre = some p)
    (hinc1 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr17")] = some op1)
    (hop1 : evalOperand (stateAt env s) op1 = some (.int 64 prevS))
    (hinc2 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%inc")] = some op2)
    (hop2 : evalOperand (stateAt env s) op2 = some (.int 64 i))
    (hinc3 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr.i.i")] = some op3)
    (hop3 : evalOperand (stateAt env s) op3 = some (.int 64 st0))
    (hinc4 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%conv13.i.i")] = some op4)
    (hop4 : evalOperand (stateAt env s) op4 = some (.int 64 st9))
    (hinc5 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr.i")] = some op5)
    (hop5 : evalOperand (stateAt env s) op5 = some (.int 64 st15))
    (hb : lookupName env "%b" = some (.ptr b))
    (hshl63 : ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat < 2 ^ 63)
    (hread2 : readBytes s.mem
      (b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat) 32 = some bs2)
    (hread3 : readBytes s.mem
      ((b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat)
        + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs3) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls forBodySeg1 (stateAt env s) =
      some (stateAt (fbEnv1 env v) s) := by
  intro v
  unfold fbEnv1
  rw [show forBodySeg1 = forBodyPhis.map PhiSpec.instr ++ forBodySeg1Tail from rfl]
  rw [denoteCode_phiRun (calls := s1BlocksCalls) (s := stateAt env s) (p := p)
    (specs := forBodyPhis) (vs := forBodyPhiCells v) (rest := forBodySeg1Tail)
    hpre
    (PhiSelects.cons hinc1 hop1
      (PhiSelects.cons hinc2 hop2
        (PhiSelects.cons hinc3 hop3
          (PhiSelects.cons hinc4 hop4
            (PhiSelects.cons hinc5 hop5 PhiSelects.nil)))))
    (by rfl)]
  rw [stateAt_bindAll_runCells]
  unfold forBodySeg1Tail
  block_eval_b

/-- **`for.body`'s second segment.**  The word join, the byte masks and the two
byte-class compares. -/
theorem for_body_seg2 (env : Env) (s : State)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls forBodySeg2 (stateAt (fbEnv1 env v) s) =
      some (stateAt (fbEnv2 env v) s) := by
  intro v
  unfold forBodySeg2 fbEnv1 fbEnv2
  block_eval_b

/-- **`for.body`'s third segment.**  The byte-class arithmetic and the DFA's
carried state. -/
theorem for_body_seg3 (env : Env) (s : State)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls forBodySeg3 (stateAt (fbEnv2 env v) s) =
      some (stateAt (fbEnv3 env v) s) := by
  intro v
  unfold forBodySeg3 fbEnv2 fbEnv3
  block_eval_b

/-- **`for.body`'s fourth segment.**  The first shift-and-mask half, through the
table lookup and its negated zero test. -/
theorem for_body_seg4 (env : Env) (s : State)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls forBodySeg4 (stateAt (fbEnv3 env v) s) =
      some (stateAt (fbEnv4 env v) s) := by
  intro v
  unfold forBodySeg4 fbEnv3 fbEnv4
  block_eval_b

/-- **`for.body`'s fifth segment.**  The second shift-and-mask half, through the
packed class word and the two widened masks. -/
theorem for_body_seg5 (env : Env) (s : State)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls forBodySeg5 (stateAt (fbEnv4 env v) s) =
      some (stateAt (fbEnv5 env v) s) := by
  intro v
  unfold forBodySeg5 fbEnv4 fbEnv5
  block_eval_b

/-- **`for.body`'s sixth segment.**  The sixty-four-lane join, the carry-less
product and the state update, through the two class words. -/
theorem for_body_seg6 (env : Env) (s : State)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls forBodySeg6 (stateAt (fbEnv5 env v) s) =
      some (stateAt (fbEnv6 env v) s) := by
  intro v
  unfold forBodySeg6 fbEnv5 fbEnv6
  fb_eval

/-- **`for.body`'s seventh segment.**  The emitted word, the array index and the
store, which writes the word at the caller's selection. -/
theorem for_body_seg7 (env : Env) (s : State)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat)
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hi63 : (i.signExtend 64).toNat < 2 ^ 63) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls forBodySeg7 (stateAt (fbEnv6 env v) s) =
      some (stateAt (fbEnv7 env v)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }) := by
  intro v
  unfold forBodySeg7 fbEnv6 fbEnv7
  block_eval_b

/-- The block's instruction list, split at the seven segment boundaries. -/
theorem for_bodyInstrs_split :
    for_bodyInstrs =
      forBodySeg1 ++ (forBodySeg2 ++ (forBodySeg3 ++ (forBodySeg4 ++
        (forBodySeg5 ++ (forBodySeg6 ++ forBodySeg7))))) := rfl

/-- **`for.body`'s run.**  The seven segments compose: the phi run and the two
loads hand their environment to the classifier's entry composition, which hands
its own to the two table lookups, whose class words are the DFA's input, and the
last segment stores the emitted word. -/
theorem for_body_denote (env : Env) (s : State) (p : String)
    (op1 op2 op3 op4 op5 : Operand)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpre : s.pre = some p)
    (hinc1 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr17")] = some op1)
    (hop1 : evalOperand (stateAt env s) op1 = some (.int 64 prevS))
    (hinc2 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%inc")] = some op2)
    (hop2 : evalOperand (stateAt env s) op2 = some (.int 64 i))
    (hinc3 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr.i.i")] = some op3)
    (hop3 : evalOperand (stateAt env s) op3 = some (.int 64 st0))
    (hinc4 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%conv13.i.i")] = some op4)
    (hop4 : evalOperand (stateAt env s) op4 = some (.int 64 st9))
    (hinc5 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr.i")] = some op5)
    (hop5 : evalOperand (stateAt env s) op5 = some (.int 64 st15))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hi63 : (i.signExtend 64).toNat < 2 ^ 63)
    (hshl63 : ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat < 2 ^ 63)
    (hread2 : readBytes s.mem
      (b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat) 32 = some bs2)
    (hread3 : readBytes s.mem
      ((b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat)
        + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs3) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    denoteCode s1BlocksCalls for_bodyInstrs (stateAt env s) =
      some (stateAt (forBodyOut env v)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }) := by
  intro v
  have h1 := for_body_seg1 env s p op1 op2 op3 op4 op5 prevS i st0 st9 st15 bs2 bs3
    b ent hpre hinc1 hop1 hinc2 hop2 hinc3 hop3 hinc4 hop4 hinc5 hop5 hb hshl63
    hread2 hread3
  have h2 := for_body_seg2 env s prevS i st0 st9 st15 bs2 bs3 b ent
  have h3 := for_body_seg3 env s prevS i st0 st9 st15 bs2 bs3 b ent
  have h4 := for_body_seg4 env s prevS i st0 st9 st15 bs2 bs3 b ent
  have h5 := for_body_seg5 env s prevS i st0 st9 st15 bs2 bs3 b ent
  have h6 := for_body_seg6 env s prevS i st0 st9 st15 bs2 bs3 b ent
  have h7 := for_body_seg7 env s prevS i st0 st9 st15 bs2 bs3 b ent hent hi63
  calc denoteCode s1BlocksCalls for_bodyInstrs (stateAt env s)
      = denoteCode s1BlocksCalls
          (forBodySeg1 ++ (forBodySeg2 ++ (forBodySeg3 ++ (forBodySeg4 ++
            (forBodySeg5 ++ (forBodySeg6 ++ forBodySeg7)))))) (stateAt env s) := by
        rw [for_bodyInstrs_split]
    _ = denoteCode s1BlocksCalls
          (forBodySeg2 ++ (forBodySeg3 ++ (forBodySeg4 ++
            (forBodySeg5 ++ (forBodySeg6 ++ forBodySeg7)))))
          (stateAt (fbEnv1 env v) s) := denoteCode_append_apply h1 (by rfl)
    _ = denoteCode s1BlocksCalls
          (forBodySeg3 ++ (forBodySeg4 ++ (forBodySeg5 ++
            (forBodySeg6 ++ forBodySeg7))))
          (stateAt (fbEnv2 env v) s) := denoteCode_append_apply h2 (by rfl)
    _ = denoteCode s1BlocksCalls
          (forBodySeg4 ++ (forBodySeg5 ++ (forBodySeg6 ++ forBodySeg7)))
          (stateAt (fbEnv3 env v) s) := denoteCode_append_apply h3 (by rfl)
    _ = denoteCode s1BlocksCalls (forBodySeg5 ++ (forBodySeg6 ++ forBodySeg7))
          (stateAt (fbEnv4 env v) s) := denoteCode_append_apply h4 (by rfl)
    _ = denoteCode s1BlocksCalls (forBodySeg6 ++ forBodySeg7)
          (stateAt (fbEnv5 env v) s) := denoteCode_append_apply h5 (by rfl)
    _ = denoteCode s1BlocksCalls forBodySeg7
          (stateAt (fbEnv6 env v) s) := denoteCode_append_apply h6 (by rfl)
    _ = some (stateAt (forBodyOut env v)
          { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }) := h7


/-! ### `for.body`'s two exits

The block's terminator is the escape gate's test: `%tobool.not` is `(arm & 2) = 0`,
so the run leaves for `if.end` when the gate is set and for `if.then` when it is
clear.  Both successors are the run's own environment, and the memory is the
store the last segment wrote. -/

/-- **`for.body`'s step to the class test.**  The gate is set: `if.end` tests the
block's two words for a high bit. -/
theorem for_body_step_end (env : Env) (s : State) (v : ForBodyValues)
    (hpc : s.pc = "for.body")
    (htobool : lookupName (forBodyOut env v) "%tobool.not" = some (.int 1 1))
    (hout : denoteCode s1BlocksCalls for_bodyInstrs (stateAt env s) =
      some (stateAt (forBodyOut env v)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) })) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (forBodyOut env v)
        { s with
          pc := "if.end",
          pre := some "for.body",
          mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_bodyBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_body
  rw [step_at hfind hout]
  rw [show for_bodyBlock.term = for_bodyTerm from rfl]
  simp only [for_bodyTerm]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ htobool) rfl]
  simp only [stateAt, hpc]

/-- **`for.body`'s step to the escape arm.**  The gate is clear: the block is the
first with a high bit, and `if.then` runs the escape list. -/
theorem for_body_step_then (env : Env) (s : State) (v : ForBodyValues)
    (hpc : s.pc = "for.body")
    (htobool : lookupName (forBodyOut env v) "%tobool.not" = some (.int 1 0))
    (hout : denoteCode s1BlocksCalls for_bodyInstrs (stateAt env s) =
      some (stateAt (forBodyOut env v)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) })) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (forBodyOut env v)
        { s with
          pc := "if.then",
          pre := some "for.body",
          mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_bodyBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_body
  rw [step_at hfind hout]
  rw [show for_bodyBlock.term = for_bodyTerm from rfl]
  simp only [for_bodyTerm]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ htobool) rfl]
  simp only [stateAt, hpc]

/-! ### `if.end` — the phase's block test

The block joins the two words it is handed, zero-tests the join's high bits and
compares the probe's word with zero.  `%tobool22.not` is that comparison: set
when the block has a high bit somewhere (the hand-off), clear when it is ASCII
(the latch). -/

/-- The join of the two `<4 x i64>` words, in the operand order the block spells
(`%3` first). -/
def ifEndOr (a2 a3 : List (BitVec 64)) : List (BitVec 64) :=
  List.zipWith (fun x y => x ||| y) a3 a2

/-- The probe's zero test: `ptestz` of the join against the high-bit mask. -/
def ifEndTest (a2 a3 : List (BitVec 64)) : BitVec 32 :=
  ptestz (BitVec.ofNat 256 (packLanes (ifEndOr a2 a3)))
    (BitVec.ofNat 256 (packLanes (List.replicate 4 0x8080808080808080#64)))

/-- `if.end`'s environment: the join, the probe and the test. -/
def ifEndEnv (env : Env) (a2 a3 : List (BitVec 64)) : Env :=
  cells [("%tobool22.not", .int 1 (evalICmp .eq (ifEndTest a2 a3) 0)),
         ("%38", .int 32 (ifEndTest a2 a3)),
         ("%or.i285", .vec 4 64 (ifEndOr a2 a3))] env

theorem if_end_denote (env : Env) (s : State) (a2 a3 : List (BitVec 64))
    (h2len : a2.length = 4) (h3len : a3.length = 4)
    (h2 : lookupName env "%2" = some (.vec 4 64 a2))
    (h3 : lookupName env "%3" = some (.vec 4 64 a3)) :
    denoteCode s1BlocksCalls if_endInstrs (stateAt env s) =
      some (stateAt (ifEndEnv env a2 a3) s) := by
  unfold if_endInstrs ifEndEnv ifEndOr ifEndTest
  rw [denoteCode_binopVec s1BlocksCalls env s "%or.i285" .or 4 64
      (.reg "%3") (.reg "%2")
      (va := .vec 4 64 a3) (vb := .vec 4 64 a2)
      (l1 := a3) (l2 := a2)
      (ls := List.zipWith (fun x y => x ||| y) a3 a2)
      (BlockEval.evalOperand_reg_of env s "%3" (.vec 4 64 a3) h3)
      (BlockEval.evalOperand_reg_of env s "%2" (.vec 4 64 a2) h2)
      (vecLanes_self h3len) (vecLanes_self h2len)
      (binopLanes_zipWith .or (fun x y => x ||| y) (fun x y => rfl) a3 a2
        (by rw [h3len, h2len]))]
  rw [denoteCode_ptestz_b _ s "%38" (.reg "%or.i285")
      (.imm (.splat 4 64 0x8080808080808080#64))
      (a := List.zipWith (fun x y => x ||| y) a3 a2)
      (b := List.replicate 4 0x8080808080808080#64)
      (by exact BlockEval.evalOperand_reg_of _ _ _ _ (lookupName_cons_self _ _ _))
      (by simp only [evalOperand, Const.toValue]) _]
  rw [denoteCode_icmp_eq_imm_w s1BlocksCalls _ s "%tobool22.not" "%38" 32
      (x := ptestz
        (BitVec.ofNat 256 (packLanes (List.zipWith (fun x y => x ||| y) a3 a2)))
        (BitVec.ofNat 256 (packLanes (List.replicate 4 0x8080808080808080#64))))
      (c := 0x00000000#32)
      (lookupName_cons_self _ _ _) _]
  rfl

/-- **`if.end`'s step to the hand-off.**  The probe found a high bit. -/
theorem if_end_step_handoff (env : Env) (s : State) (a2 a3 : List (BitVec 64))
    (h2len : a2.length = 4) (h3len : a3.length = 4)
    (hpc : s.pc = "if.end")
    (h2 : lookupName env "%2" = some (.vec 4 64 a2))
    (h3 : lookupName env "%3" = some (.vec 4 64 a3))
    (hbit : evalICmp .eq (ifEndTest a2 a3) 0 = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEndEnv env a2 a3)
        { s with pc := "if.then38", pre := some "if.end" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_endBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end
  rw [step_at hfind (if_end_denote env s a2 a3 h2len h3len h2 h3)]
  rw [show if_endBlock.term = if_endTerm from rfl]
  simp only [if_endTerm]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by simp [ifEndEnv, cells])) hbit]
  simp only [stateAt, hpc]

/-- **`if.end`'s step to the latch.**  The block is all ASCII. -/
theorem if_end_step_ascii (env : Env) (s : State) (a2 a3 : List (BitVec 64))
    (h2len : a2.length = 4) (h3len : a3.length = 4)
    (hpc : s.pc = "if.end")
    (h2 : lookupName env "%2" = some (.vec 4 64 a2))
    (h3 : lookupName env "%3" = some (.vec 4 64 a3))
    (hbit : evalICmp .eq (ifEndTest a2 a3) 0 = 0) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEndEnv env a2 a3)
        { s with pc := "for.inc", pre := some "if.end" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_endBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end
  rw [step_at hfind (if_end_denote env s a2 a3 h2len h3len h2 h3)]
  rw [show if_endBlock.term = if_endTerm from rfl]
  simp only [if_endTerm]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by simp [ifEndEnv, cells])) hbit]
  simp only [stateAt, hpc]


/-! ### `if.then38` — the non-ASCII block's two-word class masks

The block reads eight thirty-two-byte windows around the block pointer — the
words at `+0` and `+32`, the three single bytes below the pointer, and the
words at `+31`, `+30` and `+29` — runs the classifier's class masks on them,
and combines the result with the two saturating subtracts' high-bit masks.  Its
own terminator is the join at `if.end50`, so the run stops at the increment word.

The values are stated once, in `IfThen38Values`; the run is split at nine
points, each segment one `denoteCode` equation at an explicit environment. -/

/-- The second table the class masks read. -/
def ifThen38TableHi : List (BitVec 8) :=
  [0xe7#8, 0xa3#8, 0x83#8, 0x83#8, 0x8b#8, 0xcb#8, 0xcb#8, 0xcb#8,
   0xcb#8, 0xcb#8, 0xcb#8, 0xcb#8, 0xcb#8, 0xdb#8, 0xcb#8, 0xcb#8,
   0xe7#8, 0xa3#8, 0x83#8, 0x83#8, 0x8b#8, 0xcb#8, 0xcb#8, 0xcb#8,
   0xcb#8, 0xcb#8, 0xcb#8, 0xcb#8, 0xcb#8, 0xdb#8, 0xcb#8, 0xcb#8]

/-- The third table the class masks read. -/
def ifThen38TableMid : List (BitVec 8) :=
  [0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8,
   0x80#8, 0x80#8, 0x80#8, 0x80#8, 0x21#8, 0x01#8, 0x15#8, 0x49#8,
   0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8, 0x02#8,
   0x80#8, 0x80#8, 0x80#8, 0x80#8, 0x21#8, 0x01#8, 0x15#8, 0x49#8]

/-- The fourth table the class masks read. -/
def ifThen38TableLo : List (BitVec 8) :=
  [0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
   0xe6#8, 0xae#8, 0xba#8, 0xba#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
   0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
   0xe6#8, 0xae#8, 0xba#8, 0xba#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8]

/-- The values `if.then38` binds, one field per destination. -/
structure IfThen38Values where
  a : Nat
  i : BitVec 64
  bs39 : List UInt8
  bs40 : List UInt8
  bs41 : List UInt8
  bs42 : List UInt8
  bs43 : List UInt8
  bs57 : List UInt8
  bs58 : List UInt8
  bs59 : List UInt8
  addPtr5Le : Nat
  w39 : List (BitVec 64)
  w40 : List (BitVec 64)
  or284 : List (BitVec 64)
  addPtrII : Nat
  w41 : List (BitVec 64)
  addPtr3II : Nat
  byte42 : List (BitVec 8)
  addPtr5II : Nat
  byte43 : List (BitVec 8)
  byte44 : List (BitVec 8)
  low45 : List (BitVec 8)
  shuf46 : List (BitVec 8)
  half47 : List (BitVec 16)
  shr48 : List (BitVec 16)
  byte49 : List (BitVec 8)
  low50 : List (BitVec 8)
  shuf51 : List (BitVec 8)
  and1 : List (BitVec 8)
  half52 : List (BitVec 16)
  shr53 : List (BitVec 16)
  byte54 : List (BitVec 8)
  low55 : List (BitVec 8)
  shuf56 : List (BitVec 8)
  and2 : List (BitVec 8)
  andHi : List (BitVec 64)
  sat60 : List (BitVec 8)
  sat70 : List (BitVec 8)
  orSat : List (BitVec 8)
  orVec : List (BitVec 64)
  andMask : List (BitVec 64)
  xor1 : List (BitVec 64)
  addPtr4 : Nat
  w57 : List (BitVec 64)
  addPtr3_5 : Nat
  byte58 : List (BitVec 8)
  addPtr5_6 : Nat
  byte59 : List (BitVec 8)
  byte60 : List (BitVec 8)
  low61 : List (BitVec 8)
  shuf62 : List (BitVec 8)
  half63 : List (BitVec 16)
  shr64 : List (BitVec 16)
  byte65 : List (BitVec 8)
  low66 : List (BitVec 8)
  shuf67 : List (BitVec 8)
  and3 : List (BitVec 8)
  half68 : List (BitVec 16)
  shr69 : List (BitVec 16)
  byte70 : List (BitVec 8)
  low71 : List (BitVec 8)
  shuf72 : List (BitVec 8)
  and4 : List (BitVec 8)
  andHi2 : List (BitVec 64)
  sat60b : List (BitVec 8)
  sat70b : List (BitVec 8)
  orSat2 : List (BitVec 8)
  orVec2 : List (BitVec 64)
  andMask2 : List (BitVec 64)
  xor2 : List (BitVec 64)
  or291 : List (BitVec 64)
  inc49 : BitVec 64

/-- The block's computation, from the pointer, the loop index and the eight
loaded windows. -/
def ifThen38Values (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) : IfThen38Values :=
  let addPtr5Le := a + ((0x0000000000000020#64).signExtend 64).toNat
  let w39 := unpackLanes 64 4 (bytesToNat bs39)
  let w40 := unpackLanes 64 4 (bytesToNat bs40)
  let or284 := List.zipWith (fun x y => x ||| y) w40 w39
  let addPtrII := a - 1
  let w41 := unpackLanes 64 4 (bytesToNat bs41)
  let addPtr3II := a - 2
  let byte42 := bs42.map fun b => BitVec.ofNat 8 b.toNat
  let addPtr5II := a - 3
  let byte43 := bs43.map fun b => BitVec.ofNat 8 b.toNat
  let byte44 := bitcastVecLanes 8 32 w41
  let low45 := byte44.map fun x => x &&& 0x0f#8
  let shuf46 := pshufbLanes ifThen38TableHi low45
  let half47 := bitcastVecLanes 16 16 w41
  let shr48 := half47.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let byte49 := bitcastVecLanes 8 32 shr48
  let low50 := byte49.map fun x => x &&& 0x0f#8
  let shuf51 := pshufbLanes ifThen38TableMid low50
  let and1 := List.zipWith (fun x y => x &&& y) shuf51 shuf46
  let half52 := bitcastVecLanes 16 16 w39
  let shr53 := half52.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let byte54 := bitcastVecLanes 8 32 shr53
  let low55 := byte54.map fun x => x &&& 0x0f#8
  let shuf56 := pshufbLanes ifThen38TableLo low55
  let and2 := List.zipWith (fun x y => x &&& y) and1 shuf56
  let andHi := bitcastVecLanes 64 4 and2
  let sat60 := List.zipWith BitLanes.subsSat byte42 (List.replicate 32 0x60#8)
  let sat70 := List.zipWith BitLanes.subsSat byte43 (List.replicate 32 0x70#8)
  let orSat := List.zipWith (fun x y => x ||| y) sat70 sat60
  let orVec := bitcastVecLanes 64 4 orSat
  let andMask := orVec.map fun x => x &&& 0x8080808080808080#64
  let xor1 := List.zipWith (fun x y => x ^^^ y) andMask andHi
  let addPtr4 := a + ((0x000000000000001f#64).signExtend 64).toNat
  let w57 := unpackLanes 64 4 (bytesToNat bs57)
  let addPtr3_5 := a + ((0x000000000000001e#64).signExtend 64).toNat
  let byte58 := bs58.map fun b => BitVec.ofNat 8 b.toNat
  let addPtr5_6 := a + ((0x000000000000001d#64).signExtend 64).toNat
  let byte59 := bs59.map fun b => BitVec.ofNat 8 b.toNat
  let byte60 := bitcastVecLanes 8 32 w57
  let low61 := byte60.map fun x => x &&& 0x0f#8
  let shuf62 := pshufbLanes ifThen38TableHi low61
  let half63 := bitcastVecLanes 16 16 w57
  let shr64 := half63.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let byte65 := bitcastVecLanes 8 32 shr64
  let low66 := byte65.map fun x => x &&& 0x0f#8
  let shuf67 := pshufbLanes ifThen38TableMid low66
  let and3 := List.zipWith (fun x y => x &&& y) shuf67 shuf62
  let half68 := bitcastVecLanes 16 16 w40
  let shr69 := half68.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let byte70 := bitcastVecLanes 8 32 shr69
  let low71 := byte70.map fun x => x &&& 0x0f#8
  let shuf72 := pshufbLanes ifThen38TableLo low71
  let and4 := List.zipWith (fun x y => x &&& y) and3 shuf72
  let andHi2 := bitcastVecLanes 64 4 and4
  let sat60b := List.zipWith BitLanes.subsSat byte58 (List.replicate 32 0x60#8)
  let sat70b := List.zipWith BitLanes.subsSat byte59 (List.replicate 32 0x70#8)
  let orSat2 := List.zipWith (fun x y => x ||| y) sat70b sat60b
  let orVec2 := bitcastVecLanes 64 4 orSat2
  let andMask2 := orVec2.map fun x => x &&& 0x8080808080808080#64
  let xor2 := List.zipWith (fun x y => x ^^^ y) andMask2 andHi2
  let or291 := List.zipWith (fun x y => x ||| y) xor2 xor1
  let inc49 := i + (0x0000000000000001#64)
  { a, i, bs39, bs40, bs41, bs42, bs43, bs57, bs58, bs59, addPtr5Le, w39, w40,
    or284, addPtrII, w41, addPtr3II, byte42, addPtr5II, byte43, byte44, low45,
    shuf46, half47, shr48, byte49, low50, shuf51, and1, half52, shr53, byte54,
    low55, shuf56, and2, andHi, sat60, sat70, orSat, orVec, andMask, xor1,
    addPtr4, w57, addPtr3_5, byte58, addPtr5_6, byte59, byte60, low61, shuf62,
    half63, shr64, byte65, low66, shuf67, and3, half68, shr69, byte70, low71,
    shuf72, and4, andHi2, sat60b, sat70b, orSat2, orVec2, andMask2, xor2, or291,
    inc49 }

/-- The environment after the two word loads and the load below the pointer. -/
def iftEnv1 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%41", .vec 4 64 v.w41),
         ("%add.ptr.i.i", .ptr v.addPtrII),
         ("%or.i284", .vec 4 64 v.or284),
         ("%40", .vec 4 64 v.w40),
         ("%39", .vec 4 64 v.w39),
         ("%add.ptr5.le", .ptr v.addPtr5Le)] env

/-- The environment after the two byte windows below the pointer. -/
def iftEnv2 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%43", .vec 32 8 v.byte43),
         ("%add.ptr5.i.i", .ptr v.addPtr5II),
         ("%42", .vec 32 8 v.byte42),
         ("%add.ptr3.i.i", .ptr v.addPtr3II)] (iftEnv1 env v)

/-- The environment after the first word's two class masks and their join. -/
def iftEnv3 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%and.i3741.i.i", .vec 32 8 v.and1),
         ("%51", .vec 32 8 v.shuf51),
         ("%50", .vec 32 8 v.low50),
         ("%49", .vec 32 8 v.byte49),
         ("%48", .vec 16 16 v.shr48),
         ("%47", .vec 16 16 v.half47),
         ("%46", .vec 32 8 v.shuf46),
         ("%45", .vec 32 8 v.low45),
         ("%44", .vec 32 8 v.byte44)] (iftEnv2 env v)

/-- The environment after the second word's class mask join. -/
def iftEnv4 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%and.i3542.i.i", .vec 32 8 v.and2),
         ("%56", .vec 32 8 v.shuf56),
         ("%55", .vec 32 8 v.low55),
         ("%54", .vec 32 8 v.byte54),
         ("%53", .vec 16 16 v.shr53),
         ("%52", .vec 16 16 v.half52)] (iftEnv3 env v)

/-- The environment after the high-bit mask of the first window's subtracts. -/
def iftEnv5 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%xor.i.i.i", .vec 4 64 v.xor1),
         ("%and.i.i.i", .vec 4 64 v.andMask),
         ("%or.i.i.i", .vec 4 64 v.orVec),
         ("%or.i43.i.i", .vec 32 8 v.orSat),
         ("%elt.sat.i.i.i", .vec 32 8 v.sat70),
         ("%elt.sat.i40.i.i", .vec 32 8 v.sat60),
         ("%and.i35.i.i", .vec 4 64 v.andHi)] (iftEnv4 env v)

/-- The environment after the three windows above the pointer are loaded. -/
def iftEnv6 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%59", .vec 32 8 v.byte59),
         ("%add.ptr5.i6.i", .ptr v.addPtr5_6),
         ("%58", .vec 32 8 v.byte58),
         ("%add.ptr3.i5.i", .ptr v.addPtr3_5),
         ("%57", .vec 4 64 v.w57),
         ("%add.ptr.i4.i", .ptr v.addPtr4)] (iftEnv5 env v)

/-- The environment after the second word's two class masks and their join. -/
def iftEnv7 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%and.i3741.i7.i", .vec 32 8 v.and3),
         ("%67", .vec 32 8 v.shuf67),
         ("%66", .vec 32 8 v.low66),
         ("%65", .vec 32 8 v.byte65),
         ("%64", .vec 16 16 v.shr64),
         ("%63", .vec 16 16 v.half63),
         ("%62", .vec 32 8 v.shuf62),
         ("%61", .vec 32 8 v.low61),
         ("%60", .vec 32 8 v.byte60)] (iftEnv6 env v)

/-- The environment after the second word's class mask join. -/
def iftEnv8 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%and.i3542.i8.i", .vec 32 8 v.and4),
         ("%72", .vec 32 8 v.shuf72),
         ("%71", .vec 32 8 v.low71),
         ("%70", .vec 32 8 v.byte70),
         ("%69", .vec 16 16 v.shr69),
         ("%68", .vec 16 16 v.half68)] (iftEnv7 env v)

/-- The environment after the high-bit mask of the second window's subtracts,
the combined state masks and the increment word. -/
def iftEnv9 (env : Env) (v : IfThen38Values) : Env :=
  cells [("%inc49", .int 64 v.inc49),
         ("%or.i.i291", .vec 4 64 v.or291),
         ("%xor.i.i15.i", .vec 4 64 v.xor2),
         ("%and.i.i14.i", .vec 4 64 v.andMask2),
         ("%or.i.i13.i", .vec 4 64 v.orVec2),
         ("%or.i43.i12.i", .vec 32 8 v.orSat2),
         ("%elt.sat.i.i11.i", .vec 32 8 v.sat70b),
         ("%elt.sat.i40.i10.i", .vec 32 8 v.sat60b),
         ("%and.i35.i9.i", .vec 4 64 v.andHi2)] (iftEnv8 env v)

/-- `if.then38`'s environment: everything the block binds. -/
abbrev ifThen38Out (env : Env) (v : IfThen38Values) : Env := iftEnv9 env v
/-- `if.then38`'s run: the two word loads and the load below the pointer (instructions 0-5). -/
def ifThen38Seg1 : List Instr :=
[LeanLLVM.Instr.gep
                            "%add.ptr5.le"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.load
                            "%39"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr"),
                          LeanLLVM.Instr.load
                            "%40"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr5.le"),
                          LeanLLVM.Instr.binopVec
                            "%or.i284"
                            (LeanLLVM.BinOp.or)
                            4
                            64
                            (LeanLLVM.Operand.reg "%40")
                            (LeanLLVM.Operand.reg "%39"),
                          LeanLLVM.Instr.gep
                            "%add.ptr.i.i"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.load
                            "%41"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr.i.i"),]

/-- `if.then38`'s run: the two byte windows below the pointer (instructions 6-9). -/
def ifThen38Seg2 : List Instr :=
[                          LeanLLVM.Instr.gep
                            "%add.ptr3.i.i"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xfffffffffffffffe#64)),
                          LeanLLVM.Instr.load
                            "%42"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            (LeanLLVM.Operand.reg "%add.ptr3.i.i"),
                          LeanLLVM.Instr.gep
                            "%add.ptr5.i.i"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xfffffffffffffffd#64)),
                          LeanLLVM.Instr.load
                            "%43"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            (LeanLLVM.Operand.reg "%add.ptr5.i.i"),]

/-- `if.then38`'s run: the first word's two class masks and their join (instructions 10-18). -/
def ifThen38Seg3 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%44" 4 64 32 8 (LeanLLVM.Operand.reg "%41"),
                          LeanLLVM.Instr.binopVec
                            "%45"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%44")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%46"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0xe7#8,
                                   0xa3#8,
                                   0x83#8,
                                   0x83#8,
                                   0x8b#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xdb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xe7#8,
                                   0xa3#8,
                                   0x83#8,
                                   0x83#8,
                                   0x8b#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xdb#8,
                                   0xcb#8,
                                   0xcb#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%45")],
                          LeanLLVM.Instr.vecBitcast "%47" 4 64 16 16 (LeanLLVM.Operand.reg "%41"),
                          LeanLLVM.Instr.binopVec
                            "%48"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%47")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.vecBitcast "%49" 16 16 32 8 (LeanLLVM.Operand.reg "%48"),
                          LeanLLVM.Instr.binopVec
                            "%50"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%49")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%51"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x21#8,
                                   0x01#8,
                                   0x15#8,
                                   0x49#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x21#8,
                                   0x01#8,
                                   0x15#8,
                                   0x49#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%50")],
                          LeanLLVM.Instr.binopVec
                            "%and.i3741.i.i"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%51")
                            (LeanLLVM.Operand.reg "%46"),]

/-- `if.then38`'s run: the second word's class mask join (instructions 19-24). -/
def ifThen38Seg4 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%52" 4 64 16 16 (LeanLLVM.Operand.reg "%39"),
                          LeanLLVM.Instr.binopVec
                            "%53"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%52")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.vecBitcast "%54" 16 16 32 8 (LeanLLVM.Operand.reg "%53"),
                          LeanLLVM.Instr.binopVec
                            "%55"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%54")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%56"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0xe6#8,
                                   0xae#8,
                                   0xba#8,
                                   0xba#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0xe6#8,
                                   0xae#8,
                                   0xba#8,
                                   0xba#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%55")],
                          LeanLLVM.Instr.binopVec
                            "%and.i3542.i.i"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i3741.i.i")
                            (LeanLLVM.Operand.reg "%56"),]

/-- `if.then38`'s run: the first window's saturating subtracts and high-bit mask (instructions 25-31). -/
def ifThen38Seg5 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%and.i35.i.i" 32 8 4 64 (LeanLLVM.Operand.reg "%and.i3542.i.i"),
                          LeanLLVM.Instr.call
                            "%elt.sat.i40.i.i"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.usub.sat.v32i8"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%42"),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x60#8))],
                          LeanLLVM.Instr.call
                            "%elt.sat.i.i.i"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.usub.sat.v32i8"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%43"),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x70#8))],
                          LeanLLVM.Instr.binopVec
                            "%or.i43.i.i"
                            (LeanLLVM.BinOp.or)
                            32
                            8
                            (LeanLLVM.Operand.reg "%elt.sat.i.i.i")
                            (LeanLLVM.Operand.reg "%elt.sat.i40.i.i"),
                          LeanLLVM.Instr.vecBitcast "%or.i.i.i" 32 8 4 64 (LeanLLVM.Operand.reg "%or.i43.i.i"),
                          LeanLLVM.Instr.binopVec
                            "%and.i.i.i"
                            (LeanLLVM.BinOp.and)
                            4
                            64
                            (LeanLLVM.Operand.reg "%or.i.i.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 4 64 0x8080808080808080#64)),
                          LeanLLVM.Instr.binopVec
                            "%xor.i.i.i"
                            (LeanLLVM.BinOp.xor)
                            4
                            64
                            (LeanLLVM.Operand.reg "%and.i.i.i")
                            (LeanLLVM.Operand.reg "%and.i35.i.i"),]

/-- `if.then38`'s run: the three windows above the pointer (instructions 32-37). -/
def ifThen38Seg6 : List Instr :=
[                          LeanLLVM.Instr.gep
                            "%add.ptr.i4.i"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000001f#64)),
                          LeanLLVM.Instr.load
                            "%57"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr.i4.i"),
                          LeanLLVM.Instr.gep
                            "%add.ptr3.i5.i"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000001e#64)),
                          LeanLLVM.Instr.load
                            "%58"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            (LeanLLVM.Operand.reg "%add.ptr3.i5.i"),
                          LeanLLVM.Instr.gep
                            "%add.ptr5.i6.i"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000001d#64)),
                          LeanLLVM.Instr.load
                            "%59"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            (LeanLLVM.Operand.reg "%add.ptr5.i6.i"),]

/-- `if.then38`'s run: the third word's two class masks and their join (instructions 38-46). -/
def ifThen38Seg7 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%60" 4 64 32 8 (LeanLLVM.Operand.reg "%57"),
                          LeanLLVM.Instr.binopVec
                            "%61"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%60")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%62"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0xe7#8,
                                   0xa3#8,
                                   0x83#8,
                                   0x83#8,
                                   0x8b#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xdb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xe7#8,
                                   0xa3#8,
                                   0x83#8,
                                   0x83#8,
                                   0x8b#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xcb#8,
                                   0xdb#8,
                                   0xcb#8,
                                   0xcb#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%61")],
                          LeanLLVM.Instr.vecBitcast "%63" 4 64 16 16 (LeanLLVM.Operand.reg "%57"),
                          LeanLLVM.Instr.binopVec
                            "%64"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%63")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.vecBitcast "%65" 16 16 32 8 (LeanLLVM.Operand.reg "%64"),
                          LeanLLVM.Instr.binopVec
                            "%66"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%65")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%67"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x21#8,
                                   0x01#8,
                                   0x15#8,
                                   0x49#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x02#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x80#8,
                                   0x21#8,
                                   0x01#8,
                                   0x15#8,
                                   0x49#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%66")],
                          LeanLLVM.Instr.binopVec
                            "%and.i3741.i7.i"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%67")
                            (LeanLLVM.Operand.reg "%62"),]

/-- `if.then38`'s run: the word at `+31`'s class mask join (instructions 47-52). -/
def ifThen38Seg8 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%68" 4 64 16 16 (LeanLLVM.Operand.reg "%40"),
                          LeanLLVM.Instr.binopVec
                            "%69"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%68")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.vecBitcast "%70" 16 16 32 8 (LeanLLVM.Operand.reg "%69"),
                          LeanLLVM.Instr.binopVec
                            "%71"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%70")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%72"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector
                                  8
                                  [0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0xe6#8,
                                   0xae#8,
                                   0xba#8,
                                   0xba#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0xe6#8,
                                   0xae#8,
                                   0xba#8,
                                   0xba#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8,
                                   0x01#8])),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%71")],
                          LeanLLVM.Instr.binopVec
                            "%and.i3542.i8.i"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i3741.i7.i")
                            (LeanLLVM.Operand.reg "%72"),]

/-- `if.then38`'s run: the second window's high-bit mask, the state mask and the increment (instructions 53-61). -/
def ifThen38Seg9 : List Instr :=
[                          LeanLLVM.Instr.vecBitcast "%and.i35.i9.i" 32 8 4 64 (LeanLLVM.Operand.reg "%and.i3542.i8.i"),
                          LeanLLVM.Instr.call
                            "%elt.sat.i40.i10.i"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.usub.sat.v32i8"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%58"),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x60#8))],
                          LeanLLVM.Instr.call
                            "%elt.sat.i.i11.i"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.usub.sat.v32i8"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8), LeanLLVM.Operand.reg "%59"),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x70#8))],
                          LeanLLVM.Instr.binopVec
                            "%or.i43.i12.i"
                            (LeanLLVM.BinOp.or)
                            32
                            8
                            (LeanLLVM.Operand.reg "%elt.sat.i.i11.i")
                            (LeanLLVM.Operand.reg "%elt.sat.i40.i10.i"),
                          LeanLLVM.Instr.vecBitcast "%or.i.i13.i" 32 8 4 64 (LeanLLVM.Operand.reg "%or.i43.i12.i"),
                          LeanLLVM.Instr.binopVec
                            "%and.i.i14.i"
                            (LeanLLVM.BinOp.and)
                            4
                            64
                            (LeanLLVM.Operand.reg "%or.i.i13.i")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 4 64 0x8080808080808080#64)),
                          LeanLLVM.Instr.binopVec
                            "%xor.i.i15.i"
                            (LeanLLVM.BinOp.xor)
                            4
                            64
                            (LeanLLVM.Operand.reg "%and.i.i14.i")
                            (LeanLLVM.Operand.reg "%and.i35.i9.i"),
                          LeanLLVM.Instr.binopVec
                            "%or.i.i291"
                            (LeanLLVM.BinOp.or)
                            4
                            64
                            (LeanLLVM.Operand.reg "%xor.i.i15.i")
                            (LeanLLVM.Operand.reg "%xor.i.i.i"),
                          LeanLLVM.Instr.binop
                            "%inc49"
                            (LeanLLVM.BinOp.add)
                            64
                            (LeanLLVM.Operand.reg "%i.0510")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64))]


/-! ### The nine segments

Each is one `denoteCode` equation at an explicit intermediate environment.  The
pointer the block addresses through and the loop index are the two cells it
reads from outside itself; everything else it binds. -/

/-- **`if.then38`'s first segment.**  The two word loads at the pointer and the
one byte below it. -/
theorem if_then38_seg1 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hadd : lookupName env "%add.ptr" = some (.ptr a))
    (h39 : readBytes s.mem a 32 = some bs39)
    (h40 : readBytes s.mem (a + ((0x0000000000000020#64).signExtend 64).toNat) 32
      = some bs40)
    (h1 : 1 ≤ a)
    (h41 : readBytes s.mem (a - 1) 32 = some bs41) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg1 (stateAt env s) =
      some (stateAt (iftEnv1 env v) s) := by
  intro v
  unfold ifThen38Seg1 iftEnv1
  block_eval_b

/-- **`if.then38`'s second segment.**  The two byte windows at `-2` and `-3`. -/
theorem if_then38_seg2 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hadd : lookupName env "%add.ptr" = some (.ptr a))
    (h2 : 2 ≤ a) (h3 : 3 ≤ a)
    (h42 : readBytes s.mem (a - 2) 32 = some bs42)
    (h43 : readBytes s.mem (a - 3) 32 = some bs43) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg2 (stateAt (iftEnv1 env v) s) =
      some (stateAt (iftEnv2 env v) s) := by
  intro v
  unfold ifThen38Seg2 iftEnv1 iftEnv2
  block_eval_b

/-- **`if.then38`'s third segment.**  The first word's two table lookups and
their join. -/
theorem if_then38_seg3 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg3 (stateAt (iftEnv2 env v) s) =
      some (stateAt (iftEnv3 env v) s) := by
  intro v
  unfold ifThen38Seg3 iftEnv2 iftEnv3
  block_eval_b

/-- **`if.then38`'s fourth segment.**  The second word's table lookup and the
join of the two class words. -/
theorem if_then38_seg4 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg4 (stateAt (iftEnv3 env v) s) =
      some (stateAt (iftEnv4 env v) s) := by
  intro v
  unfold ifThen38Seg4 iftEnv3 iftEnv4
  block_eval_b

/-- **`if.then38`'s fifth segment.**  The two saturating subtracts, their join's
high-bit mask and the state word. -/
theorem if_then38_seg5 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h42len : bs42.length = 32) (h43len : bs43.length = 32) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg5 (stateAt (iftEnv4 env v) s) =
      some (stateAt (iftEnv5 env v) s) := by
  intro v
  unfold ifThen38Seg5 iftEnv4 iftEnv5
  block_eval_b
  all_goals
    first
    | (simp only [v, ifThen38Values]
       repeat split
       all_goals (first | rfl | (intro h; cases h) | contradiction))
    | (simp only [v, ifThen38Values]
       rw [binopLanes_zipWith]
       all_goals
         (first
          | (intro x y; rfl)
          | block_len
          | rfl))
    | (simp only [v, ifThen38Values]
       simp [List.length_zipWith, List.length_map, h42len, h43len])

/-- **`if.then38`'s sixth segment.**  The word and the two byte windows above the
pointer. -/
theorem if_then38_seg6 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hadd : lookupName env "%add.ptr" = some (.ptr a))
    (h57 : readBytes s.mem (a + ((0x000000000000001f#64).signExtend 64).toNat) 32
      = some bs57)
    (h58 : readBytes s.mem (a + ((0x000000000000001e#64).signExtend 64).toNat) 32
      = some bs58)
    (h59 : readBytes s.mem (a + ((0x000000000000001d#64).signExtend 64).toNat) 32
      = some bs59) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg6 (stateAt (iftEnv5 env v) s) =
      some (stateAt (iftEnv6 env v) s) := by
  intro v
  unfold ifThen38Seg6 iftEnv5 iftEnv6
  block_eval_b

/-- **`if.then38`'s seventh segment.**  The third word's two table lookups and
their join. -/
theorem if_then38_seg7 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg7 (stateAt (iftEnv6 env v) s) =
      some (stateAt (iftEnv7 env v) s) := by
  intro v
  unfold ifThen38Seg7 iftEnv6 iftEnv7
  block_eval_b

/-- **`if.then38`'s eighth segment.**  The fourth word's table lookup and the
join of its two class words. -/
theorem if_then38_seg8 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg8 (stateAt (iftEnv7 env v) s) =
      some (stateAt (iftEnv8 env v) s) := by
  intro v
  unfold ifThen38Seg8 iftEnv7 iftEnv8
  block_eval_b

/-- **`if.then38`'s ninth segment.**  The second window's saturating subtracts
and high-bit mask, the state mask's join and the increment. -/
theorem if_then38_seg9 (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h58len : bs58.length = 32) (h59len : bs59.length = 32)
    (hi : lookupName env "%i.0510" = some (.int 64 i)) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen38Seg9 (stateAt (iftEnv8 env v) s) =
      some (stateAt (iftEnv9 env v) s) := by
  intro v
  unfold ifThen38Seg9 iftEnv8 iftEnv9
  block_eval_b
  all_goals
    first
    | (simp only [v, ifThen38Values]
       repeat split
       all_goals (first | rfl | (intro h; cases h) | contradiction))
    | (simp only [v, ifThen38Values]
       rw [binopLanes_zipWith]
       all_goals
         (first
          | (intro x y; rfl)
          | block_len
          | rfl))
    | (simp only [v, ifThen38Values]
       simp [List.length_zipWith, List.length_map, h58len, h59len])

/-- The block's instruction list, split at the nine segment boundaries. -/
theorem if_then38Instrs_split :
    if_then38Instrs =
      ifThen38Seg1 ++ (ifThen38Seg2 ++ (ifThen38Seg3 ++ (ifThen38Seg4 ++
        (ifThen38Seg5 ++ (ifThen38Seg6 ++ (ifThen38Seg7 ++
          (ifThen38Seg8 ++ ifThen38Seg9))))))) := rfl

/-- **`if.then38`'s run.**  The nine segments compose: the four loaded words and
the three loaded windows run the classifier's class masks, the two windows'
saturating subtracts give the state word, and the last segment forms the join
with the increment the loop carries. -/
theorem if_then38_denote (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hadd : lookupName env "%add.ptr" = some (.ptr a))
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (h39 : readBytes s.mem a 32 = some bs39)
    (h40 : readBytes s.mem (a + ((0x0000000000000020#64).signExtend 64).toNat) 32
      = some bs40)
    (h1 : 1 ≤ a)
    (h41 : readBytes s.mem (a - 1) 32 = some bs41)
    (h2 : 2 ≤ a) (h3 : 3 ≤ a)
    (h42 : readBytes s.mem (a - 2) 32 = some bs42)
    (h43 : readBytes s.mem (a - 3) 32 = some bs43)
    (h57 : readBytes s.mem (a + ((0x000000000000001f#64).signExtend 64).toNat) 32
      = some bs57)
    (h58 : readBytes s.mem (a + ((0x000000000000001e#64).signExtend 64).toNat) 32
      = some bs58)
    (h59 : readBytes s.mem (a + ((0x000000000000001d#64).signExtend 64).toNat) 32
      = some bs59) :
    let v := ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls if_then38Instrs (stateAt env s) =
      some (stateAt (ifThen38Out env v) s) := by
  intro v
  have g1 := if_then38_seg1 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    hadd h39 h40 h1 h41
  have g2 := if_then38_seg2 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    hadd h2 h3 h42 h43
  have g3 := if_then38_seg3 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
  have g4 := if_then38_seg4 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
  have h42len : bs42.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem (a - 2) 32 h42
  have h43len : bs43.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem (a - 3) 32 h43
  have h58len : bs58.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem
      (a + ((0x000000000000001e#64).signExtend 64).toNat) 32 h58
  have h59len : bs59.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem
      (a + ((0x000000000000001d#64).signExtend 64).toNat) 32 h59
  have g5 := if_then38_seg5 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    h42len h43len
  have g6 := if_then38_seg6 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    hadd h57 h58 h59
  have g7 := if_then38_seg7 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
  have g8 := if_then38_seg8 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
  have g9 := if_then38_seg9 env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    h58len h59len hi
  calc denoteCode s1BlocksCalls if_then38Instrs (stateAt env s)
      = denoteCode s1BlocksCalls
          (ifThen38Seg1 ++ (ifThen38Seg2 ++ (ifThen38Seg3 ++ (ifThen38Seg4 ++
            (ifThen38Seg5 ++ (ifThen38Seg6 ++ (ifThen38Seg7 ++
              (ifThen38Seg8 ++ ifThen38Seg9)))))))) (stateAt env s) := by
        rw [if_then38Instrs_split]
    _ = denoteCode s1BlocksCalls
          (ifThen38Seg2 ++ (ifThen38Seg3 ++ (ifThen38Seg4 ++
            (ifThen38Seg5 ++ (ifThen38Seg6 ++ (ifThen38Seg7 ++
              (ifThen38Seg8 ++ ifThen38Seg9)))))))
          (stateAt (iftEnv1 env v) s) := denoteCode_append_apply g1 (by rfl)
    _ = denoteCode s1BlocksCalls
          (ifThen38Seg3 ++ (ifThen38Seg4 ++ (ifThen38Seg5 ++
            (ifThen38Seg6 ++ (ifThen38Seg7 ++
              (ifThen38Seg8 ++ ifThen38Seg9))))))
          (stateAt (iftEnv2 env v) s) := denoteCode_append_apply g2 (by rfl)
    _ = denoteCode s1BlocksCalls
          (ifThen38Seg4 ++ (ifThen38Seg5 ++ (ifThen38Seg6 ++
            (ifThen38Seg7 ++ (ifThen38Seg8 ++ ifThen38Seg9)))))
          (stateAt (iftEnv3 env v) s) := denoteCode_append_apply g3 (by rfl)
    _ = denoteCode s1BlocksCalls
          (ifThen38Seg5 ++ (ifThen38Seg6 ++ (ifThen38Seg7 ++
            (ifThen38Seg8 ++ ifThen38Seg9))))
          (stateAt (iftEnv4 env v) s) := denoteCode_append_apply g4 (by rfl)
    _ = denoteCode s1BlocksCalls
          (ifThen38Seg6 ++ (ifThen38Seg7 ++ (ifThen38Seg8 ++ ifThen38Seg9)))
          (stateAt (iftEnv5 env v) s) := denoteCode_append_apply g5 (by rfl)
    _ = denoteCode s1BlocksCalls
          (ifThen38Seg7 ++ (ifThen38Seg8 ++ ifThen38Seg9))
          (stateAt (iftEnv6 env v) s) := denoteCode_append_apply g6 (by rfl)
    _ = denoteCode s1BlocksCalls (ifThen38Seg8 ++ ifThen38Seg9)
          (stateAt (iftEnv7 env v) s) := denoteCode_append_apply g7 (by rfl)
    _ = denoteCode s1BlocksCalls ifThen38Seg9
          (stateAt (iftEnv8 env v) s) := denoteCode_append_apply g8 (by rfl)
    _ = some (stateAt (ifThen38Out env v) s) := g9

/-- **`if.then38`'s step.**  The block's run, then its unconditional branch to
the hand-off's join. -/
theorem if_then38_step (env : Env) (s : State) (a : Nat) (i : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hpc : s.pc = "if.then38")
    (hadd : lookupName env "%add.ptr" = some (.ptr a))
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (h39 : readBytes s.mem a 32 = some bs39)
    (h40 : readBytes s.mem (a + ((0x0000000000000020#64).signExtend 64).toNat) 32
      = some bs40)
    (h1 : 1 ≤ a)
    (h41 : readBytes s.mem (a - 1) 32 = some bs41)
    (h2 : 2 ≤ a) (h3 : 3 ≤ a)
    (h42 : readBytes s.mem (a - 2) 32 = some bs42)
    (h43 : readBytes s.mem (a - 3) 32 = some bs43)
    (h57 : readBytes s.mem (a + ((0x000000000000001f#64).signExtend 64).toNat) 32
      = some bs57)
    (h58 : readBytes s.mem (a + ((0x000000000000001e#64).signExtend 64).toNat) 32
      = some bs58)
    (h59 : readBytes s.mem (a + ((0x000000000000001d#64).signExtend 64).toNat) 32
      = some bs59) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt
        (ifThen38Out env
          (ifThen38Values a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59))
        { s with pc := "if.end50", pre := some "if.then38" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_then38Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_then38
  rw [step_at hfind (if_then38_denote env s a i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    hadd hi h39 h40 h1 h41 h2 h3 h42 h43 h57 h58 h59)]
  rw [show if_then38Block.term = if_then38Term from rfl]
  simp only [if_then38Term, execTerm]
  simp only [stateAt, hpc]

/-! ### The hand-off's environment

The hand-off is four blocks: the body's escape branch calls the escape list, the
class test joins the block's two words, the hand-off runs the DFA's step on the
four windows it reads, and `if.end50` selects the fused loop's carried state.
The environments below are the four runs' outputs in the order the trace visits
them; each is the previous one's cells over its own. -/

/-- The escape arm's output environment, over the body's. -/
def handoffIfThenEnv (env : Env) (v : ForBodyValues) : Env :=
  ifThenOut (forBodyOut env v) v.w2 v.w3

/-- The class test's output environment. -/
def handoffIfEndEnv (env : Env) (v : ForBodyValues) : Env :=
  ifEndEnv (handoffIfThenEnv env v) v.w2 v.w3

/-- The hand-off's output environment. -/
def handoffThen38Env (env : Env) (v : ForBodyValues) (v38 : IfThen38Values) : Env :=
  ifThen38Out (handoffIfEndEnv env v) v38

/-- The hand-off's join: the fused loop's incoming environment. -/
def handoffOut (env : Env) (v : ForBodyValues) (v38 : IfThen38Values)
    (shr : BitVec 64) : Env :=
  ifEnd50Out (handoffThen38Env env v v38) v.shr17 v.shrII v.conv13II v.shrI
    v38.or291 v38.or284 v38.inc49 shr

/-- The register reads the four steps make, resolved through the cell chains the
runs built: the block definitions are unfolded into their cell lists and the
lookup's own equations read the chain, so the name's cell comes out of the lists
the segments stated. -/
macro "handoff_lk" : tactic => `(tactic|
  (first
   | assumption
   | (simp (config := { failIfUnchanged := false }) only [forBodyOut, fbEnv1,
        fbEnv2, fbEnv3, fbEnv4, fbEnv5, fbEnv6, fbEnv7, ifThenOut, ifEndEnv,
        ifThen38Out, iftEnv1, iftEnv2, iftEnv3, iftEnv4, iftEnv5, iftEnv6,
        iftEnv7, iftEnv8, iftEnv9, handoffIfThenEnv, handoffIfEndEnv,
        handoffThen38Env, cells]
      all_goals
        (repeat
          (first
           | exact lookupName_cons_self _ _ _
           | assumption
           | rfl
           | rw [lookupName_cons_ne _ _ (by decide)])))))

theorem lookupName_forBodyOut_2 (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%2" = some (.vec 4 64 v.w2) := by
  handoff_lk

theorem lookupName_forBodyOut_3 (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%3" = some (.vec 4 64 v.w3) := by
  handoff_lk

theorem lookupName_forBodyOut_or14 (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%or14.i" = some (.int 64 v.or14) := by
  handoff_lk

theorem lookupName_forBodyOut_xor (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%xor.i" = some (.int 64 v.xorI) := by
  handoff_lk

theorem lookupName_forBodyOut_i (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%i.0510" = some (.int 64 v.i) := by
  handoff_lk

theorem lookupName_forBodyOut_addPtr (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%add.ptr" = some (.ptr v.addPtr) := by
  handoff_lk

theorem lookupName_forBodyOut_tobool (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%tobool.not" = lookupName env "%tobool.not" := by
  handoff_lk

theorem lookupName_forBodyOut_xp (env : Env) (v : ForBodyValues) {xp : Nat}
    (h : lookupName env "%xp" = some (.ptr xp)) :
    lookupName (forBodyOut env v) "%xp" = some (.ptr xp) := by
  have hread : lookupName (forBodyOut env v) "%xp" = lookupName env "%xp" := by
    handoff_lk
  rw [hread, h]

theorem lookupName_forBodyOut_nxp (env : Env) (v : ForBodyValues) {nxp : Nat}
    (h : lookupName env "%nxp" = some (.ptr nxp)) :
    lookupName (forBodyOut env v) "%nxp" = some (.ptr nxp) := by
  have hread : lookupName (forBodyOut env v) "%nxp" = lookupName env "%nxp" := by
    handoff_lk
  rw [hread, h]

theorem lookupName_forBodyOut_xcarry (env : Env) (v : ForBodyValues) {xcarry : Nat}
    (h : lookupName env "%xcarry" = some (.ptr xcarry)) :
    lookupName (forBodyOut env v) "%xcarry" = some (.ptr xcarry) := by
  have hread : lookupName (forBodyOut env v) "%xcarry" = lookupName env "%xcarry" := by
    handoff_lk
  rw [hread, h]

theorem lookupName_handoffIfThen_2 (env : Env) (v : ForBodyValues) :
    lookupName (handoffIfThenEnv env v) "%2" = some (.vec 4 64 v.w2) := by
  handoff_lk

theorem lookupName_handoffIfThen_3 (env : Env) (v : ForBodyValues) :
    lookupName (handoffIfThenEnv env v) "%3" = some (.vec 4 64 v.w3) := by
  handoff_lk

theorem lookupName_handoffIfEnd_addPtr (env : Env) (v : ForBodyValues) :
    lookupName (handoffIfEndEnv env v) "%add.ptr" = some (.ptr v.addPtr) := by
  handoff_lk

theorem lookupName_handoffIfEnd_i (env : Env) (v : ForBodyValues) :
    lookupName (handoffIfEndEnv env v) "%i.0510" = some (.int 64 v.i) := by
  handoff_lk

theorem lookupName_handoffThen38_shr17 (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%shr17" = some (.int 64 v.shr17) := by
  handoff_lk

theorem lookupName_handoffThen38_shrII (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%shr.i.i" = some (.int 64 v.shrII) := by
  handoff_lk

theorem lookupName_handoffThen38_conv13 (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%conv13.i.i" = some (.int 64 v.conv13II) := by
  handoff_lk

theorem lookupName_handoffThen38_shrI (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%shr.i" = some (.int 64 v.shrI) := by
  handoff_lk

theorem lookupName_handoffThen38_or291 (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%or.i.i291"
      = some (.vec 4 64 v38.or291) := by
  handoff_lk

theorem lookupName_handoffThen38_or284 (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%or.i284"
      = some (.vec 4 64 v38.or284) := by
  handoff_lk

theorem lookupName_handoffThen38_inc49 (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%inc49" = some (.int 64 v38.inc49) := by
  handoff_lk

/-- The loop's exit test reads through the whole hand-off to the incoming
environment. -/
theorem lookupName_handoffThen38_shr (env : Env) (v : ForBodyValues)
    (v38 : IfThen38Values) :
    lookupName (handoffThen38Env env v v38) "%shr" = lookupName env "%shr" := by
  handoff_lk

/-! ### The hand-off chain

The trace from the body's block to the fused loop's entry: the body's escape
branch, the escape list, the class test, the hand-off's DFA step and the join.
The escape arm's call outcome is the caller's, so it is a parameter with the one
call fact; the four windows the hand-off reads are premises at the returned
memory, because the escape list may have written its own regions. -/

theorem for_body_handoff (esc : Calls) (env : Env) (s : State) (p : String)
    (op1 op2 op3 op4 op5 : Operand)
    (prevS i st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat)
    (xp nxp xcarry : Nat) (r : CallOutcome) (shr : BitVec 64)
    (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hpc : s.pc = "for.body")
    (hpre : s.pre = some p)
    (hinc1 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr17")] = some op1)
    (hop1 : evalOperand (stateAt env s) op1 = some (.int 64 prevS))
    (hinc2 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%inc")] = some op2)
    (hop2 : evalOperand (stateAt env s) op2 = some (.int 64 i))
    (hinc3 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr.i.i")] = some op3)
    (hop3 : evalOperand (stateAt env s) op3 = some (.int 64 st0))
    (hinc4 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%conv13.i.i")] = some op4)
    (hop4 : evalOperand (stateAt env s) op4 = some (.int 64 st9))
    (hinc5 : phiIncoming p [("for.body.lr.ph", .imm (.int 64 0x0000000000000000#64)),
      ("for.inc", .reg "%shr.i")] = some op5)
    (hop5 : evalOperand (stateAt env s) op5 = some (.int 64 st15))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hi63 : (i.signExtend 64).toNat < 2 ^ 63)
    (hshl63 : ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat < 2 ^ 63)
    (hread2 : readBytes s.mem
      (b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat) 32 = some bs2)
    (hread3 : readBytes s.mem
      ((b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat)
        + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs3)
    (htobool : lookupName env "%tobool.not" = some (.int 1 0))
    (hxp : lookupName env "%xp" = some (.ptr xp))
    (hnxp : lookupName env "%nxp" = some (.ptr nxp))
    (hxcarry : lookupName env "%xcarry" = some (.ptr xcarry))
    (hbit : evalICmp .eq
      (ifEndTest (forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent).w2
        (forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent).w3) 0 = 1)
    (h1 : 1 ≤ (forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent).addPtr)
    (h2 : 2 ≤ (forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent).addPtr)
    (h3 : 3 ≤ (forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent).addPtr)
    (hshr : lookupName env "%shr" = some (.int 64 shr)) :
    let v := forBodyValues prevS i st0 st9 st15 bs2 bs3 b ent
    let s1 := stateAt (forBodyOut env v)
      { s with
        pc := "if.then",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    let s2 := stateAt (handoffIfThenEnv env v)
      { s1 with
        pc := "if.end",
        pre := some "if.then",
        mem := r.mem,
        next := r.next }
    let s3 := stateAt (handoffIfEndEnv env v)
      { s2 with
        pc := "if.then38",
        pre := some "if.end" }
    let v38 := ifThen38Values v.addPtr v.i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
    let s4 := stateAt (handoffThen38Env env v v38)
      { s3 with
        pc := "if.end50",
        pre := some "if.then38" }
    (hc : esc escapeListCallee
      [.int 64 v.or14, .int 64 (ifThenQuoteWord v.w2 v.w3), .int 64 v.xorI,
       .int 64 v.i, .ptr xp, .ptr nxp, .ptr xcarry] s1.mem s1.next = some r) →
    (hread39 : readBytes r.mem v.addPtr 32 = some bs39) →
    (hread40 : readBytes r.mem
      (v.addPtr + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs40) →
    (hread41 : readBytes r.mem (v.addPtr - 1) 32 = some bs41) →
    (hread42 : readBytes r.mem (v.addPtr - 2) 32 = some bs42) →
    (hread43 : readBytes r.mem (v.addPtr - 3) 32 = some bs43) →
    (hread57 : readBytes r.mem
      (v.addPtr + ((0x000000000000001f#64).signExtend 64).toNat) 32 = some bs57) →
    (hread58 : readBytes r.mem
      (v.addPtr + ((0x000000000000001e#64).signExtend 64).toNat) 32 = some bs58) →
    (hread59 : readBytes r.mem
      (v.addPtr + ((0x000000000000001d#64).signExtend 64).toNat) 32 = some bs59) →
    step (s1BlocksCallsEsc esc) s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step (s1BlocksCallsEsc esc) s1BlocksFunction s1 = .jump s2 ∧
    step (s1BlocksCallsEsc esc) s1BlocksFunction s2 = .jump s3 ∧
    step (s1BlocksCallsEsc esc) s1BlocksFunction s3 = .jump s4 ∧
    denoteCode s1BlocksCalls if_end50Instrs s4 =
      some (stateAt (handoffOut env v v38 shr) s4) := by
  intro v s1 s2 s3 v38 s4 hc hread39 hread40 hread41 hread42 hread43
    hread57 hread58 hread59
  have h2len : v.w2.length = 4 := unpackLanes_length 64 4 (bytesToNat bs2)
  have h3len : v.w3.length = 4 := unpackLanes_length 64 4 (bytesToNat bs3)
  have htobool' : lookupName (forBodyOut env v) "%tobool.not" = some (.int 1 0) := by
    rw [lookupName_forBodyOut_tobool]
    exact htobool
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_bodyBlock := by
      rw [show (stateAt env s).pc = s.pc from rfl, hpc]
      exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_body
    rw [step_esc_of_free esc s1BlocksFunction (stateAt env s) for_bodyBlock hfind
      (by decide)]
    exact for_body_step_then env s v hpc htobool'
      (for_body_denote env s p op1 op2 op3 op4 op5 prevS i st0 st9 st15 bs2 bs3 b ent
        hpre hinc1 hop1 hinc2 hop2 hinc3 hop3 hinc4 hop4 hinc5 hop5 hb hent hi63
        hshl63 hread2 hread3)
  · exact if_then_step_at esc (forBodyOut env v) s1 v.w2 v.w3 h2len h3len
      v.or14 v.xorI v.i xp nxp xcarry r rfl
      (lookupName_forBodyOut_2 env v) (lookupName_forBodyOut_3 env v)
      (lookupName_forBodyOut_or14 env v) (lookupName_forBodyOut_xor env v)
      (lookupName_forBodyOut_i env v) (lookupName_forBodyOut_xp env v hxp)
      (lookupName_forBodyOut_nxp env v hnxp) (lookupName_forBodyOut_xcarry env v hxcarry)
      hc
  · have hfind : s1BlocksFunction.findBlock s2.pc = some if_endBlock := by
      rw [show s2.pc = "if.end" from rfl]
      exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end
    rw [step_esc_of_free esc s1BlocksFunction s2 if_endBlock hfind (by decide)]
    exact if_end_step_handoff (handoffIfThenEnv env v) s2 v.w2 v.w3 h2len h3len rfl
      (lookupName_handoffIfThen_2 env v) (lookupName_handoffIfThen_3 env v) hbit
  · have hfind : s1BlocksFunction.findBlock s3.pc = some if_then38Block := by
      rw [show s3.pc = "if.then38" from rfl]
      exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_then38
    rw [step_esc_of_free esc s1BlocksFunction s3 if_then38Block hfind (by decide)]
    exact if_then38_step (handoffIfEndEnv env v) s3 v.addPtr v.i
      bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 rfl
      (lookupName_handoffIfEnd_addPtr env v) (lookupName_handoffIfEnd_i env v)
      hread39 hread40 h1 hread41 h2 h3 hread42 hread43 hread57 hread58 hread59
  · exact if_end50_denote (handoffThen38Env env v v38) s4
      v.shr17 v.shrII v.conv13II v.shrI v38.or291 v38.or284 v38.inc49 shr rfl
      (lookupName_handoffThen38_shr17 env v v38)
      (lookupName_handoffThen38_shrII env v v38)
      (lookupName_handoffThen38_conv13 env v v38)
      (lookupName_handoffThen38_shrI env v v38)
      (lookupName_handoffThen38_or291 env v v38)
      (lookupName_handoffThen38_or284 env v v38)
      (lookupName_handoffThen38_inc49 env v v38)
      (by rw [lookupName_handoffThen38_shr]; exact hshr)

/-! ### The preheader's first page

The preheader edge is the body's first iteration: its five phis select the
preheader's zero arm, so the index, the carried DFA state and the word enter at
`0`, and the two `<4 x i64>` loads read the block's words at `%b` and
`%b + 32`.  The body's terminator is the escape gate, taken set here, so the
iteration reaches the class test; the test either finds a high bit and hands the
block to `if.then38`, or finds none and the latch takes it.  The page is one
lemma and the arms are two more, each stated from the preheader so that an
induction over the phase can consume either without re-deriving the body. -/

/-- The escape gate's cell as the preheader leaves it: the body's terminator
test. -/
theorem lookupName_lrPhEnv_tobool (env : Env) (arm : BitVec 64) :
    lookupName (lrPhEnv env arm) "%tobool.not"
      = some (.int 1 (evalICmp .eq (arm &&& 2) 0)) := by
  simp [lrPhEnv, cells]

/-- A register read through the preheader's two cells to the environment beneath
them. -/
theorem lookupName_lrPhEnv_of (env : Env) (arm : BitVec 64) {n : String}
    {v : Value} (h : lookupName env n = some v)
    (h1 : "%tobool.not" ≠ n) (h2 : "%and18" ≠ n) :
    lookupName (lrPhEnv env arm) n = some v := by
  simp only [lrPhEnv, cells]
  rw [lookupName_cons_ne _ _ h1, lookupName_cons_ne _ _ h2, h]

/-- **The body's first iteration, to the class test.**  The preheader's step,
then the body's run from the state its edge hands over — five zero phis, the two
word reads at `%b` and `%b + 32` — then the body's step at the set escape
gate. -/
theorem for_body_lr_ph_page (env : Env) (s : State) (arm : BitVec 64)
    (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpc : s.pc = "for.body.lr.ph")
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hgate : evalICmp .eq (arm &&& 2) 0 = 1)
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hread2 : readBytes s.mem b 32 = some bs2)
    (hread3 : readBytes s.mem (b + 32) 32 = some bs3) :
    let v := forBodyValues 0 0 0 0 0 bs2 bs3 b ent
    let s1 := stateAt (lrPhEnv env arm)
      { s with pc := "for.body", pre := some "for.body.lr.ph" }
    let s2 := stateAt (forBodyOut (lrPhEnv env arm) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    step s1BlocksCalls s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step s1BlocksCalls s1BlocksFunction s1 = .jump s2 := by
  intro v s1 s2
  have hb' : lookupName (lrPhEnv env arm) "%b" = some (.ptr b) :=
    lookupName_lrPhEnv_of env arm hb (by decide) (by decide)
  have hent' : lookupName (lrPhEnv env arm) "%ent" = some (.ptr ent) :=
    lookupName_lrPhEnv_of env arm hent (by decide) (by decide)
  have htobool : lookupName (forBodyOut (lrPhEnv env arm) v) "%tobool.not"
      = some (.int 1 1) := by
    rw [lookupName_forBodyOut_tobool, lookupName_lrPhEnv_tobool, hgate]
  have hoff : (((0x0000000000000000#64 : BitVec 64) <<<
      (0x0000000000000006#64).toNat).signExtend 64).toNat = 0 := by decide
  have hoff5 : ((0x0000000000000020#64).signExtend 64).toNat = 32 := by decide
  have hread2' : readBytes s.mem
      (b + (((0x0000000000000000#64 : BitVec 64) <<<
        (0x0000000000000006#64).toNat).signExtend 64).toNat) 32 = some bs2 := by
    rw [hoff, Nat.add_zero]
    exact hread2
  have hread3' : readBytes s.mem
      ((b + (((0x0000000000000000#64 : BitVec 64) <<<
        (0x0000000000000006#64).toNat).signExtend 64).toNat)
        + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs3 := by
    rw [hoff, hoff5, Nat.add_zero]
    exact hread3
  refine ⟨for_body_lr_ph_step env s arm hpc harm, ?_⟩
  exact for_body_step_end (lrPhEnv env arm)
    { s with pc := "for.body", pre := some "for.body.lr.ph" } v rfl htobool
    (for_body_denote (lrPhEnv env arm)
      { s with pc := "for.body", pre := some "for.body.lr.ph" } "for.body.lr.ph"
      (.imm (.int 64 0)) (.imm (.int 64 0)) (.imm (.int 64 0)) (.imm (.int 64 0))
      (.imm (.int 64 0)) 0 0 0 0 0 bs2 bs3 b ent rfl
      (by simp [phiIncoming]) (by rfl)
      (by simp [phiIncoming]) (by rfl)
      (by simp [phiIncoming]) (by rfl)
      (by simp [phiIncoming]) (by rfl)
      (by simp [phiIncoming]) (by rfl)
      hb' hent' (by decide) (by decide) hread2' hread3')

/-- **The first page at the latch.**  The body's run and the class test with no
high bit in the block: `%tobool22.not` is clear, so its branch takes the latch
and the iteration ends at `for.inc`. -/
theorem for_body_lr_ph_page_ascii (env : Env) (s : State) (arm : BitVec 64)
    (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpc : s.pc = "for.body.lr.ph")
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hgate : evalICmp .eq (arm &&& 2) 0 = 1)
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hread2 : readBytes s.mem b 32 = some bs2)
    (hread3 : readBytes s.mem (b + 32) 32 = some bs3) :
    let v := forBodyValues 0 0 0 0 0 bs2 bs3 b ent
    let s1 := stateAt (lrPhEnv env arm)
      { s with pc := "for.body", pre := some "for.body.lr.ph" }
    let s2 := stateAt (forBodyOut (lrPhEnv env arm) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    let s3 := stateAt (ifEndEnv (forBodyOut (lrPhEnv env arm) v) v.w2 v.w3)
      { s with
        pc := "for.inc",
        pre := some "if.end",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    (hbit : evalICmp .eq (ifEndTest v.w2 v.w3) 0 = 0) →
    step s1BlocksCalls s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step s1BlocksCalls s1BlocksFunction s1 = .jump s2 ∧
    step s1BlocksCalls s1BlocksFunction s2 = .jump s3 := by
  intro v s1 s2 s3 hbit
  obtain ⟨h01, h12⟩ :=
    for_body_lr_ph_page env s arm bs2 bs3 b ent hpc harm hgate hb hent hread2 hread3
  refine ⟨h01, h12, ?_⟩
  exact if_end_step_ascii (forBodyOut (lrPhEnv env arm) v)
    { s with
      pc := "if.end",
      pre := some "for.body",
      mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    v.w2 v.w3
    (unpackLanes_length 64 4 (bytesToNat bs2))
    (unpackLanes_length 64 4 (bytesToNat bs3))
    rfl
    (lookupName_forBodyOut_2 (lrPhEnv env arm) v)
    (lookupName_forBodyOut_3 (lrPhEnv env arm) v)
    hbit

/-- **The first page at the hand-off.**  The body's run and the class test with
a high bit in the block: `%tobool22.not` is set, so its branch hands the block
to `if.then38`. -/
theorem for_body_lr_ph_page_handoff (env : Env) (s : State) (arm : BitVec 64)
    (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpc : s.pc = "for.body.lr.ph")
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hgate : evalICmp .eq (arm &&& 2) 0 = 1)
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hread2 : readBytes s.mem b 32 = some bs2)
    (hread3 : readBytes s.mem (b + 32) 32 = some bs3) :
    let v := forBodyValues 0 0 0 0 0 bs2 bs3 b ent
    let s1 := stateAt (lrPhEnv env arm)
      { s with pc := "for.body", pre := some "for.body.lr.ph" }
    let s2 := stateAt (forBodyOut (lrPhEnv env arm) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    let s3 := stateAt (ifEndEnv (forBodyOut (lrPhEnv env arm) v) v.w2 v.w3)
      { s with
        pc := "if.then38",
        pre := some "if.end",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    (hbit : evalICmp .eq (ifEndTest v.w2 v.w3) 0 = 1) →
    step s1BlocksCalls s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step s1BlocksCalls s1BlocksFunction s1 = .jump s2 ∧
    step s1BlocksCalls s1BlocksFunction s2 = .jump s3 := by
  intro v s1 s2 s3 hbit
  obtain ⟨h01, h12⟩ :=
    for_body_lr_ph_page env s arm bs2 bs3 b ent hpc harm hgate hb hent hread2 hread3
  refine ⟨h01, h12, ?_⟩
  exact if_end_step_handoff (forBodyOut (lrPhEnv env arm) v)
    { s with
      pc := "if.end",
      pre := some "for.body",
      mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    v.w2 v.w3
    (unpackLanes_length 64 4 (bytesToNat bs2))
    (unpackLanes_length 64 4 (bytesToNat bs3))
    rfl
    (lookupName_forBodyOut_2 (lrPhEnv env arm) v)
    (lookupName_forBodyOut_3 (lrPhEnv env arm) v)
    hbit

/-! ### The ASCII phase's latch edge

The latch closes the phase's iteration.  `for.inc` increments the index it reads
and tests the successor against the loop bound, `for.body` runs the block the
successor addresses, and `if.end` sends the iteration back to the latch when the
block is all ASCII or to the hand-off when it is not.  The body's five `phi`s
select the latch's register arm — `%shr17`, `%inc`, `%shr.i.i`, `%conv13.i.i` and
`%shr.i` — so the iteration enters the block at the four words the previous
iteration left, at the successor index, with the reads at `%b + 64*(i + 1)` and
its `+32` word. -/

/-- `%inc`, the latch's successor index. -/
theorem lookupName_forIncEnv_inc (env : Env) (i shr : BitVec 64) :
    lookupName (forIncEnv env i shr) "%inc" = some (.int 64 (i + 1)) := by
  simp only [forIncEnv, cells]
  rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]

/-- A register read through the latch's two cells to the environment beneath
them. -/
theorem lookupName_forIncEnv_of (env : Env) (i shr : BitVec 64) {n : String}
    {v : Value} (h : lookupName env n = some v)
    (h1 : "%exitcond.not" ≠ n) (h2 : "%inc" ≠ n) :
    lookupName (forIncEnv env i shr) n = some v := by
  simp only [forIncEnv, cells]
  rw [lookupName_cons_ne _ _ h1, lookupName_cons_ne _ _ h2]
  exact h

/-- A register read through `if.end`'s three cells to the environment beneath
them. -/
theorem lookupName_ifEndEnv_of (env : Env) (a2 a3 : List (BitVec 64)) {n : String}
    {v : Value} (h : lookupName env n = some v)
    (h1 : "%tobool22.not" ≠ n) (h2 : "%38" ≠ n) (h3 : "%or.i285" ≠ n) :
    lookupName (ifEndEnv env a2 a3) n = some v := by
  simp only [ifEndEnv, cells]
  rw [lookupName_cons_ne _ _ h1, lookupName_cons_ne _ _ h2,
    lookupName_cons_ne _ _ h3]
  exact h

/-- The shift register, as the body leaves it. -/
theorem lookupName_forBodyOut_shr17 (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%shr17" = some (.int 64 v.shr17) := by
  handoff_lk

/-- The DFA's first carried word, as the body leaves it. -/
theorem lookupName_forBodyOut_shrII (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%shr.i.i" = some (.int 64 v.shrII) := by
  handoff_lk

/-- The DFA's second carried word, as the body leaves it. -/
theorem lookupName_forBodyOut_conv13 (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%conv13.i.i" = some (.int 64 v.conv13II) := by
  handoff_lk

/-- The DFA's third carried word, as the body leaves it. -/
theorem lookupName_forBodyOut_shrI (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%shr.i" = some (.int 64 v.shrI) := by
  handoff_lk

/-- The block pointer rides through the body. -/
theorem lookupName_forBodyOut_b (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%b" = lookupName env "%b" := by
  handoff_lk

/-- The emit pointer rides through the body. -/
theorem lookupName_forBodyOut_ent (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%ent" = lookupName env "%ent" := by
  handoff_lk

/-- The loop bound rides through the body. -/
theorem lookupName_forBodyOut_shr (env : Env) (v : ForBodyValues) :
    lookupName (forBodyOut env v) "%shr" = lookupName env "%shr" := by
  handoff_lk

/-- **The block's own address.**  `for.body` shifts its index by six and reads at
`%b` plus the sign-extended shift, so a successor index below `2 ^ 57` addresses
`64 * i` bytes past `%b`.  The bound is what keeps the shift inside the
sign-extension's non-negative range. -/
theorem for_body_offset_toNat (j : BitVec 64) (hj : j.toNat < 2 ^ 57) :
    ((j <<< (0x0000000000000006#64).toNat).signExtend 64).toNat = 64 * j.toNat := by
  rw [BitVec.signExtend_eq, BitVec.toNat_shiftLeft,
    show (0x0000000000000006#64 : BitVec 64).toNat = 6 from by decide,
    Nat.shiftLeft_eq]
  omega

/-- **The latch's edge to the class test.**  The latch's increment and its exit
test taken false, then the body's run from the state the back edge hands over —
the five phis selecting the latch's register arm and the two word reads at
`%b + 64*(i + 1)` — then the body's step at the set escape gate. -/
theorem for_inc_page (env : Env) (s : State) (i shr : BitVec 64)
    (prevS st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpc : s.pc = "for.inc")
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hprevS : lookupName env "%shr17" = some (.int 64 prevS))
    (hst0 : lookupName env "%shr.i.i" = some (.int 64 st0))
    (hst9 : lookupName env "%conv13.i.i" = some (.int 64 st9))
    (hst15 : lookupName env "%shr.i" = some (.int 64 st15))
    (htobool : lookupName env "%tobool.not" = some (.int 1 1))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hloop : evalICmp .eq (i + 1) shr = 0)
    (hj : (i + 1).toNat < 2 ^ 57)
    (hread2 : readBytes s.mem (b + 64 * (i + 1).toNat) 32 = some bs2)
    (hread3 : readBytes s.mem (b + 64 * (i + 1).toNat + 32) 32 = some bs3) :
    let v := forBodyValues prevS (i + 1) st0 st9 st15 bs2 bs3 b ent
    let s1 := stateAt (forIncEnv env i shr)
      { s with pc := "for.body", pre := some "for.inc" }
    let s2 := stateAt (forBodyOut (forIncEnv env i shr) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    step s1BlocksCalls s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step s1BlocksCalls s1BlocksFunction s1 = .jump s2 := by
  intro v s1 s2
  have hinc : lookupName (forIncEnv env i shr) "%inc" = some (.int 64 (i + 1)) :=
    lookupName_forIncEnv_inc env i shr
  have hprevS' : lookupName (forIncEnv env i shr) "%shr17" = some (.int 64 prevS) :=
    lookupName_forIncEnv_of env i shr hprevS (by decide) (by decide)
  have hst0' : lookupName (forIncEnv env i shr) "%shr.i.i" = some (.int 64 st0) :=
    lookupName_forIncEnv_of env i shr hst0 (by decide) (by decide)
  have hst9' : lookupName (forIncEnv env i shr) "%conv13.i.i" = some (.int 64 st9) :=
    lookupName_forIncEnv_of env i shr hst9 (by decide) (by decide)
  have hst15' : lookupName (forIncEnv env i shr) "%shr.i" = some (.int 64 st15) :=
    lookupName_forIncEnv_of env i shr hst15 (by decide) (by decide)
  have hb' : lookupName (forIncEnv env i shr) "%b" = some (.ptr b) :=
    lookupName_forIncEnv_of env i shr hb (by decide) (by decide)
  have hent' : lookupName (forIncEnv env i shr) "%ent" = some (.ptr ent) :=
    lookupName_forIncEnv_of env i shr hent (by decide) (by decide)
  have htobool' : lookupName (forBodyOut (forIncEnv env i shr) v) "%tobool.not"
      = some (.int 1 1) := by
    rw [lookupName_forBodyOut_tobool]
    exact lookupName_forIncEnv_of env i shr htobool (by decide) (by decide)
  refine ⟨for_inc_step_loop env s i shr hpc hi hshr hloop, ?_⟩
  exact for_body_step_end (forIncEnv env i shr)
    { s with pc := "for.body", pre := some "for.inc" } v rfl htobool'
    (for_body_denote (forIncEnv env i shr)
      { s with pc := "for.body", pre := some "for.inc" } "for.inc"
      (.reg "%shr17") (.reg "%inc") (.reg "%shr.i.i") (.reg "%conv13.i.i")
      (.reg "%shr.i") prevS (i + 1) st0 st9 st15 bs2 bs3 b ent rfl
      (by decide) (BlockEval.evalOperand_reg_of _ _ _ _ hprevS')
      (by decide) (BlockEval.evalOperand_reg_of _ _ _ _ hinc)
      (by decide) (BlockEval.evalOperand_reg_of _ _ _ _ hst0')
      (by decide) (BlockEval.evalOperand_reg_of _ _ _ _ hst9')
      (by decide) (BlockEval.evalOperand_reg_of _ _ _ _ hst15')
      hb' hent'
      (by rw [BitVec.signExtend_eq]; omega)
      (by rw [for_body_offset_toNat _ hj]; omega)
      (by rw [for_body_offset_toNat _ hj]; exact hread2)
      (by
        rw [for_body_offset_toNat _ hj,
          show ((0x0000000000000020#64 : BitVec 64).signExtend 64).toNat = 32
            from by decide]
        exact hread3))

/-- **The latch's edge at the class test, ASCII arm.**  The body's run and the
class test with no high bit in the block: `%tobool22.not` is clear, so the test
sends the iteration back to the latch. -/
theorem for_inc_page_ascii (env : Env) (s : State) (i shr : BitVec 64)
    (prevS st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpc : s.pc = "for.inc")
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hprevS : lookupName env "%shr17" = some (.int 64 prevS))
    (hst0 : lookupName env "%shr.i.i" = some (.int 64 st0))
    (hst9 : lookupName env "%conv13.i.i" = some (.int 64 st9))
    (hst15 : lookupName env "%shr.i" = some (.int 64 st15))
    (htobool : lookupName env "%tobool.not" = some (.int 1 1))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hloop : evalICmp .eq (i + 1) shr = 0)
    (hj : (i + 1).toNat < 2 ^ 57)
    (hread2 : readBytes s.mem (b + 64 * (i + 1).toNat) 32 = some bs2)
    (hread3 : readBytes s.mem (b + 64 * (i + 1).toNat + 32) 32 = some bs3) :
    let v := forBodyValues prevS (i + 1) st0 st9 st15 bs2 bs3 b ent
    let s1 := stateAt (forIncEnv env i shr)
      { s with pc := "for.body", pre := some "for.inc" }
    let s2 := stateAt (forBodyOut (forIncEnv env i shr) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    let s3 := stateAt (ifEndEnv (forBodyOut (forIncEnv env i shr) v) v.w2 v.w3)
      { s with
        pc := "for.inc",
        pre := some "if.end",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    (hbit : evalICmp .eq (ifEndTest v.w2 v.w3) 0 = 0) →
    step s1BlocksCalls s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step s1BlocksCalls s1BlocksFunction s1 = .jump s2 ∧
    step s1BlocksCalls s1BlocksFunction s2 = .jump s3 := by
  intro v s1 s2 s3 hbit
  obtain ⟨h01, h12⟩ := for_inc_page env s i shr prevS st0 st9 st15 bs2 bs3 b ent
    hpc hi hshr hprevS hst0 hst9 hst15 htobool hb hent hloop hj hread2 hread3
  exact ⟨h01, h12,
    if_end_step_ascii (forBodyOut (forIncEnv env i shr) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
      v.w2 v.w3
      (unpackLanes_length 64 4 (bytesToNat bs2))
      (unpackLanes_length 64 4 (bytesToNat bs3))
      rfl
      (lookupName_forBodyOut_2 (forIncEnv env i shr) v)
      (lookupName_forBodyOut_3 (forIncEnv env i shr) v)
      hbit⟩

/-- **The latch's edge at the class test, hand-off arm.**  The block has a high
bit, so the class test hands it to `if.then38`. -/
theorem for_inc_page_handoff (env : Env) (s : State) (i shr : BitVec 64)
    (prevS st0 st9 st15 : BitVec 64) (bs2 bs3 : List UInt8) (b ent : Nat)
    (hpc : s.pc = "for.inc")
    (hi : lookupName env "%i.0510" = some (.int 64 i))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hprevS : lookupName env "%shr17" = some (.int 64 prevS))
    (hst0 : lookupName env "%shr.i.i" = some (.int 64 st0))
    (hst9 : lookupName env "%conv13.i.i" = some (.int 64 st9))
    (hst15 : lookupName env "%shr.i" = some (.int 64 st15))
    (htobool : lookupName env "%tobool.not" = some (.int 1 1))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hloop : evalICmp .eq (i + 1) shr = 0)
    (hj : (i + 1).toNat < 2 ^ 57)
    (hread2 : readBytes s.mem (b + 64 * (i + 1).toNat) 32 = some bs2)
    (hread3 : readBytes s.mem (b + 64 * (i + 1).toNat + 32) 32 = some bs3) :
    let v := forBodyValues prevS (i + 1) st0 st9 st15 bs2 bs3 b ent
    let s1 := stateAt (forIncEnv env i shr)
      { s with pc := "for.body", pre := some "for.inc" }
    let s2 := stateAt (forBodyOut (forIncEnv env i shr) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    let s3 := stateAt (ifEndEnv (forBodyOut (forIncEnv env i shr) v) v.w2 v.w3)
      { s with
        pc := "if.then38",
        pre := some "if.end",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    (hbit : evalICmp .eq (ifEndTest v.w2 v.w3) 0 = 1) →
    step s1BlocksCalls s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step s1BlocksCalls s1BlocksFunction s1 = .jump s2 ∧
    step s1BlocksCalls s1BlocksFunction s2 = .jump s3 := by
  intro v s1 s2 s3 hbit
  obtain ⟨h01, h12⟩ := for_inc_page env s i shr prevS st0 st9 st15 bs2 bs3 b ent
    hpc hi hshr hprevS hst0 hst9 hst15 htobool hb hent hloop hj hread2 hread3
  exact ⟨h01, h12,
    if_end_step_handoff (forBodyOut (forIncEnv env i shr) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
      v.w2 v.w3
      (unpackLanes_length 64 4 (bytesToNat bs2))
      (unpackLanes_length 64 4 (bytesToNat bs3))
      rfl
      (lookupName_forBodyOut_2 (forIncEnv env i shr) v)
      (lookupName_forBodyOut_3 (forIncEnv env i shr) v)
      hbit⟩

/-! ### The phase's carried invariant

One ASCII pass is `for.inc` → `for.body` → `if.end` → `for.inc`.  What it hands
the next pass is the successor index, the four words the body left — the shift
register `%prevS` and the DFA's three carried words — the two pointers the block
addresses, the loop bound, and the memory the pass's store wrote.  `AsciiCarry`
is that tuple and `AsciiInv` is its reading at the latch: the cells the next pass
looks up, all of them in the state's own environment.  `asciiValues` is the
block's computation at the pass's index and `asciiNext` the carry the pass hands
on, so the successor invariant is the iteration's own definition rather than a
re-derivation.

The two arms of the pass are `asciiInv_step`, which takes the latch's back edge
and proves the invariant at the next latch with the index advanced by one inside
the bound, and `asciiInv_exit`, which is the bound `i + 1 = shr`: the latch's own
exit test, read as its proposition by `for_inc_exitcond_iff`, which leaves the
phase for `for.end101`.  The hand-off arm is `for_inc_page_handoff`, whose
successor is the hand-off chain's `if.then38`, and `asciiInv_seed` is the
invariant the preheader's first pass establishes.  An induction on the distance
to the bound consumes those and the pass's two word reads at the carry's
memory. -/

/-- The ASCII phase's carried tuple at its latch. -/
structure AsciiCarry where
  /-- The index the latch reads: the block the last pass processed. -/
  i : BitVec 64
  /-- The shift register the last pass left. -/
  prevS : BitVec 64
  /-- The DFA's first carried word. -/
  st0 : BitVec 64
  /-- The DFA's second carried word. -/
  st9 : BitVec 64
  /-- The DFA's third carried word. -/
  st15 : BitVec 64
  /-- The base the block's words are read at. -/
  b : Nat
  /-- The base the pass's emit word is stored at. -/
  ent : Nat
  /-- The loop bound the latch's exit test compares the successor index with. -/
  shr : BitVec 64
  /-- The memory the pass reads at. -/
  mem : Mem

/-- **The phase's invariant at the latch.**  The state is at `for.inc` and its
environment binds the cells the latch and the next block read: the index, the
bound, the four words the last pass left, the two pointers, and the escape gate,
which is set for the whole phase so that the body always reaches the class test.
The index is inside the bound, so a pass that takes the back edge advances inside
it. -/
structure AsciiInv (env : Env) (s : State) (c : AsciiCarry) : Prop where
  /-- The state is at the latch. -/
  pc : s.pc = "for.inc"
  /-- The state's memory is the one the pass's reads are stated at. -/
  mem : s.mem = c.mem
  /-- The index the latch increments. -/
  index : lookupName env "%i.0510" = some (.int 64 c.i)
  /-- The loop bound. -/
  bound : lookupName env "%shr" = some (.int 64 c.shr)
  /-- The shift register the last pass left. -/
  prevS : lookupName env "%shr17" = some (.int 64 c.prevS)
  /-- The DFA's first carried word. -/
  st0 : lookupName env "%shr.i.i" = some (.int 64 c.st0)
  /-- The DFA's second carried word. -/
  st9 : lookupName env "%conv13.i.i" = some (.int 64 c.st9)
  /-- The DFA's third carried word. -/
  st15 : lookupName env "%shr.i" = some (.int 64 c.st15)
  /-- The block's base. -/
  base : lookupName env "%b" = some (.ptr c.b)
  /-- The pass's emit base. -/
  emit : lookupName env "%ent" = some (.ptr c.ent)
  /-- The escape gate: set for the whole phase. -/
  gate : lookupName env "%tobool.not" = some (.int 1 1)
  /-- The index is inside the bound. -/
  index_lt : c.i.toNat < c.shr.toNat

/-- The values one ASCII pass binds: the block's own computation at the latch's
successor index, from the four carried words and the two words the pass reads. -/
def asciiValues (c : AsciiCarry) (bs2 bs3 : List UInt8) : ForBodyValues :=
  forBodyValues c.prevS (c.i + 1) c.st0 c.st9 c.st15 bs2 bs3 c.b c.ent

/-- The carry one ASCII pass hands the next latch: the successor index, the four
words the body left, and the memory the pass's store wrote. -/
def asciiNext (c : AsciiCarry) (bs2 bs3 : List UInt8) : AsciiCarry :=
  { i := (asciiValues c bs2 bs3).i
    prevS := (asciiValues c bs2 bs3).shr17
    st0 := (asciiValues c bs2 bs3).shrII
    st9 := (asciiValues c bs2 bs3).conv13II
    st15 := (asciiValues c bs2 bs3).shrI
    b := c.b
    ent := c.ent
    shr := c.shr
    mem := writeBytes c.mem (asciiValues c bs2 bs3).arrayidx
      (natToBytes (asciiValues c bs2 bs3).or16.toNat 8) }

/-- The pass's index is the latch's increment. -/
theorem asciiNext_i (c : AsciiCarry) (bs2 bs3 : List UInt8) :
    (asciiNext c bs2 bs3).i = c.i + 1 := rfl

/-- A pass that takes the back edge advances the index inside the bound: the
successor index's `Nat` reading grows by one without leaving the bound, because
the latch's test is false exactly when it has not reached it. -/
theorem asciiNext_index_lt (c : AsciiCarry) (bs2 bs3 : List UInt8)
    (hlt : c.i.toNat < c.shr.toNat) (hne : c.i + 1 ≠ c.shr) :
    (asciiNext c bs2 bs3).i.toNat < c.shr.toNat := by
  have hsucc : (c.i + 1).toNat = c.i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from by decide]
    omega
  have hneNat : c.i.toNat + 1 ≠ c.shr.toNat := fun h =>
    hne (BitVec.eq_of_toNat_eq (by rw [hsucc]; exact h))
  rw [asciiNext_i, hsucc]
  omega

/-- **The ASCII pass's back edge.**  The invariant at the latch, the latch's exit
test taken false, the successor index inside the shift's range, and the pass's
two word reads at the carry's memory: the latch's step, the body's run from the
latch's register arm at `%b + 64*(i + 1)`, and the class test's ASCII branch —
then the invariant at the next latch, with the index advanced by one and the
pass's store in the memory. -/
theorem asciiInv_step (env : Env) (s : State) (c : AsciiCarry)
    (bs2 bs3 : List UInt8)
    (hinv : AsciiInv env s c)
    (hloop : evalICmp .eq (c.i + 1) c.shr = 0)
    (hj : (c.i + 1).toNat < 2 ^ 57)
    (hread2 : readBytes c.mem (c.b + 64 * (c.i + 1).toNat) 32 = some bs2)
    (hread3 : readBytes c.mem (c.b + 64 * (c.i + 1).toNat + 32) 32 = some bs3)
    (hbit : evalICmp .eq (ifEndTest (asciiValues c bs2 bs3).w2
      (asciiValues c bs2 bs3).w3) 0 = 0) :
    let v := asciiValues c bs2 bs3
    let s1 := stateAt (forIncEnv env c.i c.shr)
      { s with pc := "for.body", pre := some "for.inc" }
    let s2 := stateAt (forBodyOut (forIncEnv env c.i c.shr) v)
      { s with
        pc := "if.end",
        pre := some "for.body",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    let s3 := stateAt (ifEndEnv (forBodyOut (forIncEnv env c.i c.shr) v) v.w2 v.w3)
      { s with
        pc := "for.inc",
        pre := some "if.end",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    step s1BlocksCalls s1BlocksFunction (stateAt env s) = .jump s1 ∧
    step s1BlocksCalls s1BlocksFunction s1 = .jump s2 ∧
    step s1BlocksCalls s1BlocksFunction s2 = .jump s3 ∧
    AsciiInv (ifEndEnv (forBodyOut (forIncEnv env c.i c.shr) v) v.w2 v.w3) s3
      (asciiNext c bs2 bs3) := by
  intro v s1 s2 s3
  have hread2' : readBytes s.mem (c.b + 64 * (c.i + 1).toNat) 32 = some bs2 := by
    rw [hinv.mem]; exact hread2
  have hread3' : readBytes s.mem (c.b + 64 * (c.i + 1).toNat + 32) 32 = some bs3 := by
    rw [hinv.mem]; exact hread3
  obtain ⟨h01, h12, h23⟩ := for_inc_page_ascii env s c.i c.shr c.prevS c.st0 c.st9
    c.st15 bs2 bs3 c.b c.ent hinv.pc hinv.index hinv.bound hinv.prevS hinv.st0
    hinv.st9 hinv.st15 hinv.gate hinv.base hinv.emit hloop hj hread2' hread3' hbit
  refine ⟨h01, h12, h23, ?_⟩
  refine
    { pc := rfl
      mem := by
        simp only [asciiNext, asciiValues]
        rw [← hinv.mem]
        rfl
      index := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_i (forIncEnv env c.i c.shr) v)
        (by decide) (by decide) (by decide)
      bound := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_shr]
        exact lookupName_forIncEnv_of env c.i c.shr hinv.bound (by decide) (by decide))
        (by decide) (by decide) (by decide)
      prevS := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_shr17 (forIncEnv env c.i c.shr) v)
        (by decide) (by decide) (by decide)
      st0 := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_shrII (forIncEnv env c.i c.shr) v)
        (by decide) (by decide) (by decide)
      st9 := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_conv13 (forIncEnv env c.i c.shr) v)
        (by decide) (by decide) (by decide)
      st15 := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_shrI (forIncEnv env c.i c.shr) v)
        (by decide) (by decide) (by decide)
      base := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_b]
        exact lookupName_forIncEnv_of env c.i c.shr hinv.base (by decide) (by decide))
        (by decide) (by decide) (by decide)
      emit := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_ent]
        exact lookupName_forIncEnv_of env c.i c.shr hinv.emit (by decide) (by decide))
        (by decide) (by decide) (by decide)
      gate := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_tobool]
        exact lookupName_forIncEnv_of env c.i c.shr hinv.gate (by decide) (by decide))
        (by decide) (by decide) (by decide)
      index_lt := asciiNext_index_lt c bs2 bs3 hinv.index_lt
        ((evalICmp_eq_zero_iff (c.i + 1) c.shr).mp hloop) }

/-- **The latch's exit test is the phase's bound.**  The latch leaves for
`for.end101` exactly when the successor index reaches `%shr`, and takes the back
edge exactly when it has not. -/
theorem for_inc_exitcond_iff (i shr : BitVec 64) :
    (evalICmp .eq (i + 1) shr = 1 ↔ i + 1 = shr) ∧
    (evalICmp .eq (i + 1) shr = 0 ↔ i + 1 ≠ shr) :=
  ⟨evalICmp_eq_one_iff (i + 1) shr, evalICmp_eq_zero_iff (i + 1) shr⟩

/-- **The phase's last pass.**  The bound holds, so the latch's exit test is true
and the pass leaves the phase for `for.end101` at the latch's own increment. -/
theorem asciiInv_exit (env : Env) (s : State) (c : AsciiCarry)
    (hinv : AsciiInv env s c) (hbound : c.i + 1 = c.shr) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (forIncEnv env c.i c.shr)
        { s with pc := "for.end101", pre := some "for.inc" }) :=
  for_inc_step_exit env s c.i c.shr hinv.pc hinv.index hinv.bound
    ((for_inc_exitcond_iff c.i c.shr).1.mpr hbound)

/-- **The phase's seed.**  The preheader's first pass ends at the latch with the
index advanced to one, the four words the first body left and its store in the
memory.  With a nonempty block count the index is inside the bound, which is the
invariant's own reading of `for_body_lr_ph_page_ascii`'s successor. -/
theorem asciiInv_seed (env : Env) (s : State) (arm : BitVec 64)
    (bs2 bs3 : List UInt8) (b ent : Nat) (shr : BitVec 64)
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hgate : evalICmp .eq (arm &&& 2) 0 = 1)
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hnpos : 0 < shr.toNat) :
    let v := forBodyValues 0 0 0 0 0 bs2 bs3 b ent
    let s1 := stateAt (ifEndEnv (forBodyOut (lrPhEnv env arm) v) v.w2 v.w3)
      { s with
        pc := "for.inc",
        pre := some "if.end",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    AsciiInv (ifEndEnv (forBodyOut (lrPhEnv env arm) v) v.w2 v.w3) s1
      { i := v.i, prevS := v.shr17, st0 := v.shrII, st9 := v.conv13II,
        st15 := v.shrI, b := b, ent := ent, shr := shr,
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) } := by
  intro v s1
  have hb' : lookupName (lrPhEnv env arm) "%b" = some (.ptr b) :=
    lookupName_lrPhEnv_of env arm hb (by decide) (by decide)
  have hent' : lookupName (lrPhEnv env arm) "%ent" = some (.ptr ent) :=
    lookupName_lrPhEnv_of env arm hent (by decide) (by decide)
  have hshr' : lookupName (lrPhEnv env arm) "%shr" = some (.int 64 shr) :=
    lookupName_lrPhEnv_of env arm hshr (by decide) (by decide)
  have hgate' : lookupName (lrPhEnv env arm) "%tobool.not" = some (.int 1 1) := by
    rw [lookupName_lrPhEnv_tobool, hgate]
  refine
    { pc := rfl
      mem := rfl
      index := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_i (lrPhEnv env arm) v)
        (by decide) (by decide) (by decide)
      bound := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_shr]
        exact hshr') (by decide) (by decide) (by decide)
      prevS := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_shr17 (lrPhEnv env arm) v)
        (by decide) (by decide) (by decide)
      st0 := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_shrII (lrPhEnv env arm) v)
        (by decide) (by decide) (by decide)
      st9 := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_conv13 (lrPhEnv env arm) v)
        (by decide) (by decide) (by decide)
      st15 := lookupName_ifEndEnv_of _ _ _
        (lookupName_forBodyOut_shrI (lrPhEnv env arm) v)
        (by decide) (by decide) (by decide)
      base := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_b]
        exact hb') (by decide) (by decide) (by decide)
      emit := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_ent]
        exact hent') (by decide) (by decide) (by decide)
      gate := lookupName_ifEndEnv_of _ _ _ (by
        rw [lookupName_forBodyOut_tobool]
        exact hgate') (by decide) (by decide) (by decide)
      index_lt := hnpos }

/-! ### The pass's store and the document

Each pass stores one eight-byte word into the emit area at `%ent + 8*i`, and the
next pass reads the document at `%b + 64*(i + 1)`.  The two areas are disjoint:
`s1BlocksPre` stages the emit area at or above the document window's end — the
`b + 64 * blocksOf n ≤ ent` arm of its separation — and the phase states that
premise as `%b + 64 * shr ≤ ent`, `shr` being the block count.  Every store the
phase makes therefore sits above every block it reads, so the document the next
pass reads is the caller's own. -/

/-- **The document survives the emit area's stores.**  A store at or above `%ent`
does not reach a block read at `%b + 64*j`: the block ends at `%b + 64*(j + 1)`,
which is at or below `%ent` for every block the phase processes. -/
theorem readBytes_writeBytes_doc (m : Mem) (bs : List UInt8) (start b shr : Nat)
    (doc : Nat → List UInt8)
    (h : ∀ j, j < shr → readBytes m (b + 64 * j) 64 = some (doc j))
    (hgap : b + 64 * shr ≤ start) :
    ∀ j, j < shr → readBytes (writeBytes m start bs) (b + 64 * j) 64 = some (doc j) := by
  intro j hj
  rw [readBytes_writeBytes_below m bs 64 (b + 64 * j) start (by omega)]
  exact h j hj

/-- **The pass's store leaves the next block's words intact.**  The emit word is
stored at `%ent + 8*i`, eight bytes; the document's next block — `%b + 64*(i + 1)`
and its `+32` word — lies below the emit area, so both reads survive the store.
The premises are the staging's: the document window ends at or before `%ent`, and
the read's span ends inside that window. -/
theorem readBytes_writeBytes_emitWord (m : Mem) (bs : List UInt8) (b ent shr i : Nat)
    (hgap : b + 64 * shr ≤ ent) (hi : i + 2 ≤ shr) :
    readBytes (writeBytes m (ent + 8 * i) bs) (b + 64 * (i + 1)) 32
        = readBytes m (b + 64 * (i + 1)) 32 ∧
    readBytes (writeBytes m (ent + 8 * i) bs) (b + 64 * (i + 1) + 32) 32
        = readBytes m (b + 64 * (i + 1) + 32) 32 := by
  refine ⟨?_, ?_⟩
  · rw [readBytes_writeBytes_below m bs 32 (b + 64 * (i + 1)) (ent + 8 * i) (by omega)]
  · rw [readBytes_writeBytes_below m bs 32 (b + 64 * (i + 1) + 32) (ent + 8 * i)
      (by omega)]

/-- **The pass's emit address.**  The body's `gep` scales the sign-extended index
by the integer word's eight bytes, and the pass's index is inside the shift's
range, so the sign extension is the index itself: the store lands at
`%ent + 8 * i`. -/
theorem asciiValues_arrayidx (c : AsciiCarry) (bs2 bs3 : List UInt8)
    (hj : (c.i + 1).toNat < 2 ^ 57) :
    (asciiValues c bs2 bs3).arrayidx = c.ent + 8 * (c.i + 1).toNat := by
  show c.ent + ((c.i + 1).signExtend 64).toNat * (Ty.int 64).sizeBytes
      = c.ent + 8 * (c.i + 1).toNat
  rw [BitVec.signExtend_eq, show (Ty.int 64).sizeBytes = 8 from by decide]
  omega

/-- **The preheader's first pass stores at `%ent`.**  Its index is zero, so the
`gep` it computes is `%ent + 0`. -/
theorem forBodyValues_zero_arrayidx (bs2 bs3 : List UInt8) (b ent : Nat) :
    (forBodyValues 0 0 0 0 0 bs2 bs3 b ent).arrayidx = ent := by
  show ent + ((0 : BitVec 64).signExtend 64).toNat * (Ty.int 64).sizeBytes = ent
  rw [BitVec.signExtend_eq, show (Ty.int 64).sizeBytes = 8 from by decide]
  simp

/-- **The pass's index is inside the shift's range.**  The phase's bound is below
`2 ^ 57` — the entry's `%shr = n >>> 6` with the document's length below `2 ^ 63`
— and the latch's index is inside it, so the successor index is too.  That is
what the body's shift and its `gep` need, and it is where the phase's `hj` comes
from: nothing per-pass has to be assumed. -/
theorem asciiPass_hj (c : AsciiCarry) (hshr : c.shr.toNat < 2 ^ 57)
    (hlt : c.i.toNat < c.shr.toNat) : (c.i + 1).toNat < 2 ^ 57 := by
  have hsucc : (c.i + 1).toNat = c.i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from by decide]
    omega
  omega

/-- Three admitted jumps are a `runFuel` prefix of three control steps. -/
theorem runFuel_jump3 {calls : Calls} {f : Function} {s0 s1 s2 s3 : State}
    (h01 : step calls f s0 = .jump s1) (h12 : step calls f s1 = .jump s2)
    (h23 : step calls f s2 = .jump s3) (k : Nat) :
    runFuel calls (3 + k) f s0 = runFuel calls k f s3 := by
  rw [show 3 + k = 1 + (1 + (1 + k)) from by omega,
    runFuel_jump_prefix h01 (1 + (1 + k)),
    runFuel_jump_prefix h12 (1 + k),
    runFuel_jump_prefix h23 k]

/-! ### The phase's terminals

The phase leaves in one of two ways, and each hands its successor the state the
last pass left rather than the phase's entry.  At the bound the latch leaves for
`for.end101` at its own environment; a block that is not all ASCII leaves for
`if.then38` at the class test's environment, with the pass's values and the two
words it read. -/

/-- The state the phase hands `for.end101`: the final latch's environment with the
loop's exit taken. -/
def asciiExitState (env : Env) (s : State) (c : AsciiCarry) : State :=
  stateAt (forIncEnv env c.i c.shr) { s with pc := "for.end101", pre := some "for.inc" }

/-- The state the phase hands `if.then38`: the class test's environment over the
pass's body, with the store the pass made. -/
def asciiHandoffState (env : Env) (s : State) (c : AsciiCarry)
    (v : ForBodyValues) : State :=
  stateAt (ifEndEnv (forBodyOut (forIncEnv env c.i c.shr) v) v.w2 v.w3)
    { s with
      pc := "if.then38",
      pre := some "if.end",
      mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }

/-- **The phase's two terminals.**  Either the latch reached its bound and left
for `for.end101` at the final latch's environment, or a block was not all ASCII
and the class test handed it to `if.then38` with that pass's values and its two
words.  Both carry the final latch's invariant, so a successor reads the cells and
the memory the last pass left. -/
inductive AsciiTerm : State → Prop where
  | exit (env : Env) (s : State) (c : AsciiCarry) :
      AsciiInv env s c → c.i + 1 = c.shr → AsciiTerm (asciiExitState env s c)
  | handoff (env : Env) (s : State) (c : AsciiCarry) (bs2 bs3 : List UInt8)
      (v : ForBodyValues) :
      AsciiInv env s c →
      readBytes c.mem (c.b + 64 * (c.i + 1).toNat) 32 = some bs2 →
      readBytes c.mem (c.b + 64 * (c.i + 1).toNat + 32) 32 = some bs3 →
      v = asciiValues c bs2 bs3 →
      AsciiTerm (asciiHandoffState env s c v)

/-- The block's address at the hand-off's terminal, as the body left it.  It is
the window `if.then38` loads its neighboring words at. -/
theorem lookupName_asciiHandoff_addPtr (env : Env) (s : State) (c : AsciiCarry)
    (v : ForBodyValues) :
    lookupName (ifEndEnv (forBodyOut (forIncEnv env c.i c.shr) v) v.w2 v.w3) "%add.ptr"
      = some (.ptr v.addPtr) :=
  lookupName_ifEndEnv_of _ _ _ (lookupName_forBodyOut_addPtr _ _)
    (by decide) (by decide) (by decide)

/-- The index the hand-off's terminal reads, as the body left it. -/
theorem lookupName_asciiHandoff_i (env : Env) (s : State) (c : AsciiCarry)
    (v : ForBodyValues) :
    lookupName (ifEndEnv (forBodyOut (forIncEnv env c.i c.shr) v) v.w2 v.w3) "%i.0510"
      = some (.int 64 v.i) :=
  lookupName_ifEndEnv_of _ _ _ (lookupName_forBodyOut_i _ _)
    (by decide) (by decide) (by decide)

/-! ### The phase's run

The recursion consumes `asciiInv_seed` and, at each latch, either the bound's
one-step exit (`asciiInv_exit`), the back edge's three steps at the class test's
ASCII arm (`asciiInv_step`), or the hand-off's three steps to `if.then38`
(`for_inc_page_handoff`).  Its measure is the distance to the bound,
`shr - (i + 1)`, one per pass.  Each pass stores its emit word above the
document, so `readBytes_writeBytes_doc` carries the document the next pass reads
from the latch's memory to the one its own store leaves, and `asciiPass_hj`
derives the pass's sign-extension bound from the phase's. -/

/-- **The phase's run.**  From any latch inside the bound — with the document's
blocks readable, the emit area above them, and the bound below `2 ^ 57` — the run
reaches one of the phase's terminals in at most `3` steps per remaining pass plus
`4` for the terminal itself: the bound's latch leaves in one step, and a block
that is not all ASCII in three.  The terminal carries the final latch's
invariant, its values and its words, so the successor reads what the last pass
left. -/
theorem asciiInv_runFuel_aux :
    ∀ (r : Nat) (env : Env) (s : State) (c : AsciiCarry) (doc : Nat → List UInt8),
      c.shr.toNat - (c.i.toNat + 1) = r →
      c.shr.toNat < 2 ^ 57 →
      AsciiInv env s c →
      c.b + 64 * c.shr.toNat ≤ c.ent →
      (∀ j, j < c.shr.toNat → readBytes c.mem (c.b + 64 * j) 64 = some (doc j)) →
      ∃ (e : State) (j : Nat), j ≤ 3 * r + 4 ∧ AsciiTerm e ∧
        ∀ k, runFuel s1BlocksCalls (j + k) s1BlocksFunction (stateAt env s)
          = runFuel s1BlocksCalls k s1BlocksFunction e
  | 0, env, s, c, doc, hmeasure, hshr, hinv, hgap, hdoc => by
      have hsucc : (c.i + 1).toNat = c.i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from by decide]
        have hl := hinv.index_lt
        omega
      have hbound : c.i + 1 = c.shr := by
        apply BitVec.eq_of_toNat_eq
        rw [hsucc]
        have hl := hinv.index_lt
        omega
      refine ⟨asciiExitState env s c, 1, by omega,
        AsciiTerm.exit env s c hinv hbound, fun k => ?_⟩
      exact runFuel_jump_prefix (asciiInv_exit env s c hinv hbound) k
  | r + 1, env, s, c, doc, hmeasure, hshr, hinv, hgap, hdoc => by
      have hlt : c.i.toNat < c.shr.toNat := hinv.index_lt
      have hsucc : (c.i + 1).toNat = c.i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from by decide]
        omega
      have hne : c.i + 1 ≠ c.shr := by
        intro heq
        have hcongr := congrArg BitVec.toNat heq
        rw [hsucc] at hcongr
        omega
      have hloop : evalICmp .eq (c.i + 1) c.shr = 0 :=
        (for_inc_exitcond_iff c.i c.shr).2.mpr hne
      have hj57 : (c.i + 1).toNat < 2 ^ 57 := asciiPass_hj c hshr hlt
      have hneNat : c.i.toNat + 1 ≠ c.shr.toNat := by
        intro heq
        exact hne (BitVec.eq_of_toNat_eq (by rw [hsucc]; exact heq))
      have hblock : c.i.toNat + 1 < c.shr.toNat := by omega
      let blk := doc (c.i.toNat + 1)
      let bs2 := blk.take 32
      let bs3 := blk.drop 32
      have hblk : readBytes c.mem (c.b + 64 * (c.i + 1).toNat) 64 = some blk := by
        rw [hsucc]
        exact hdoc (c.i.toNat + 1) hblock
      obtain ⟨hread2, hread3⟩ :=
        readBytes_split c.mem (c.b + 64 * (c.i + 1).toNat) 32 32
          (by rw [show 32 + 32 = 64 from rfl]; exact hblk)
      have hread2' : readBytes s.mem (c.b + 64 * (c.i + 1).toNat) 32 = some bs2 := by
        rw [hinv.mem]
        exact hread2
      have hread3' : readBytes s.mem (c.b + 64 * (c.i + 1).toNat + 32) 32 = some bs3 := by
        rw [hinv.mem]
        exact hread3
      let v := asciiValues c bs2 bs3
      let E' := ifEndEnv (forBodyOut (forIncEnv env c.i c.shr) v) v.w2 v.w3
      let s3 := stateAt E'
        { s with
          pc := "for.inc",
          pre := some "if.end",
          mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
      by_cases hbit : evalICmp .eq (ifEndTest v.w2 v.w3) 0 = (1 : BitVec 1)
      · -- the hand-off: three steps to `if.then38`
        obtain ⟨h01, h12, h23⟩ :=
          for_inc_page_handoff env s c.i c.shr c.prevS c.st0 c.st9 c.st15 bs2 bs3
            c.b c.ent hinv.pc hinv.index hinv.bound hinv.prevS hinv.st0 hinv.st9
            hinv.st15 hinv.gate hinv.base hinv.emit hloop hj57 hread2' hread3' hbit
        refine ⟨asciiHandoffState env s c v, 3, by omega,
          AsciiTerm.handoff env s c bs2 bs3 v hinv hread2 hread3 rfl, fun k => ?_⟩
        exact runFuel_jump3 h01 h12 h23 k
      · -- the back edge: three steps to the next latch, then the same induction
        have hbit0 : evalICmp .eq (ifEndTest v.w2 v.w3) 0 = 0 := by
          rcases bitVec1_eq_zero_or_one (evalICmp .eq (ifEndTest v.w2 v.w3) 0) with h | h
          · exact h
          · exact absurd h hbit
        obtain ⟨h01, h12, h23, hinv'⟩ :=
          asciiInv_step env s c bs2 bs3 hinv hloop hj57 hread2 hread3 hbit0
        have hgap' : (asciiNext c bs2 bs3).b
            + 64 * (asciiNext c bs2 bs3).shr.toNat ≤ (asciiNext c bs2 bs3).ent := by
          simpa only [asciiNext] using hgap
        have hdoc' : ∀ j, j < (asciiNext c bs2 bs3).shr.toNat →
            readBytes (asciiNext c bs2 bs3).mem ((asciiNext c bs2 bs3).b + 64 * j) 64
              = some (doc j) := by
          intro j hj
          have hmem : (asciiNext c bs2 bs3).mem
              = writeBytes c.mem (c.ent + 8 * (c.i + 1).toNat) (natToBytes v.or16.toNat 8) := by
            simp only [asciiNext, v]
            rw [asciiValues_arrayidx c bs2 bs3 hj57]
          have hb' : (asciiNext c bs2 bs3).b = c.b := rfl
          have hshr' : (asciiNext c bs2 bs3).shr = c.shr := rfl
          have hj' : j < c.shr.toNat := by simpa only [hshr'] using hj
          rw [hmem, hb']
          exact readBytes_writeBytes_doc c.mem _ (c.ent + 8 * (c.i + 1).toNat)
            c.b c.shr.toNat doc hdoc (by omega) j hj'
        have hmeasure' : (asciiNext c bs2 bs3).shr.toNat
            - ((asciiNext c bs2 bs3).i.toNat + 1) = r := by
          rw [show (asciiNext c bs2 bs3).shr = c.shr from rfl,
            show (asciiNext c bs2 bs3).i = c.i + 1 from rfl, hsucc]
          omega
        obtain ⟨e, j, hjle, hterm, hfuel⟩ :=
          asciiInv_runFuel_aux r E' s3 (asciiNext c bs2 bs3) doc hmeasure' hshr
            hinv' hgap' hdoc'
        refine ⟨e, 3 + j, by omega, hterm, fun k => ?_⟩
        rw [show 3 + j + k = 3 + (j + k) from by omega,
          runFuel_jump3 h01 h12 h23 (j + k)]
        exact hfuel k

/-- **The phase's run from a latch.**  The auxiliary form at the latch's own
measure, `shr - (i + 1)` passes to go. -/
theorem asciiInv_runFuel (env : Env) (s : State) (c : AsciiCarry)
    (doc : Nat → List UInt8) (hshr : c.shr.toNat < 2 ^ 57) (hinv : AsciiInv env s c)
    (hgap : c.b + 64 * c.shr.toNat ≤ c.ent)
    (hdoc : ∀ j, j < c.shr.toNat → readBytes c.mem (c.b + 64 * j) 64 = some (doc j)) :
    ∃ (e : State) (j : Nat),
      j ≤ 3 * (c.shr.toNat - (c.i.toNat + 1)) + 4 ∧ AsciiTerm e ∧
        ∀ k, runFuel s1BlocksCalls (j + k) s1BlocksFunction (stateAt env s)
          = runFuel s1BlocksCalls k s1BlocksFunction e :=
  asciiInv_runFuel_aux (c.shr.toNat - (c.i.toNat + 1)) env s c doc rfl hshr hinv hgap hdoc

/-- **The phase from the preheader's seed.**  The preheader's first pass lands in
`asciiInv_seed`'s invariant with the index at one, so the phase runs from there to
`for.end101` or `if.then38` within `3 * (shr - 1) + 4` control steps — three per
remaining pass and the terminal's charge.  The seed's own store is at `%ent`, above
the document, so the blocks the recursion reads are the caller's. -/
theorem asciiPhase_from_seed (env : Env) (s : State) (arm : BitVec 64)
    (bs2 bs3 : List UInt8) (b ent : Nat) (shr : BitVec 64) (doc : Nat → List UInt8)
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hgate : evalICmp .eq (arm &&& 2) 0 = 1)
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hnpos : 0 < shr.toNat) (hshr57 : shr.toNat < 2 ^ 57)
    (hgap : b + 64 * shr.toNat ≤ ent)
    (hdoc : ∀ j, j < shr.toNat → readBytes s.mem (b + 64 * j) 64 = some (doc j)) :
    let v := forBodyValues 0 0 0 0 0 bs2 bs3 b ent
    let E := ifEndEnv (forBodyOut (lrPhEnv env arm) v) v.w2 v.w3
    let s1 := stateAt E
      { s with
        pc := "for.inc",
        pre := some "if.end",
        mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
    ∃ (e : State) (j : Nat), j ≤ 3 * (shr.toNat - 1) + 4 ∧ AsciiTerm e ∧
      ∀ k, runFuel s1BlocksCalls (j + k) s1BlocksFunction (stateAt E s1)
        = runFuel s1BlocksCalls k s1BlocksFunction e := by
  intro v E s1
  let c0 : AsciiCarry :=
    { i := v.i, prevS := v.shr17, st0 := v.shrII, st9 := v.conv13II, st15 := v.shrI,
      b := b, ent := ent, shr := shr,
      mem := writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) }
  have hseed : AsciiInv E s1 c0 :=
    asciiInv_seed env s arm bs2 bs3 b ent shr harm hgate hshr hb hent hnpos
  have hgap0 : c0.b + 64 * c0.shr.toNat ≤ c0.ent := hgap
  have hmem : c0.mem = writeBytes s.mem ent (natToBytes v.or16.toNat 8) := by
    show writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) = _
    rw [forBodyValues_zero_arrayidx]
  have hdoc0 : ∀ j, j < c0.shr.toNat →
      readBytes c0.mem (c0.b + 64 * j) 64 = some (doc j) := by
    intro j hj
    have hb0 : c0.b = b := rfl
    have hshr0 : c0.shr = shr := rfl
    have hj' : j < shr.toNat := by simpa only [hshr0] using hj
    rw [hmem, hb0]
    rw [readBytes_writeBytes_below s.mem (natToBytes v.or16.toNat 8) 64
      (b + 64 * j) ent (by omega)]
    exact hdoc j hj'
  obtain ⟨e, j, hjle, hterm, hfuel⟩ :=
    asciiInv_runFuel_aux (c0.shr.toNat - (c0.i.toNat + 1)) E s1 c0 doc rfl hshr57
      hseed hgap0 hdoc0
  refine ⟨e, j, ?_, hterm, fun k => hfuel k⟩
  have hcz : c0.i = 0 := rfl
  have hczs : c0.shr = shr := rfl
  rw [hczs, hcz] at hjle
  simpa using hjle

/-! ### The phase's charge in the record's budget

The phase's run is three steps per remaining pass and four for the terminal, so
from the preheader's seed its charge is `3 * (shr - 1) + 4`.  The entry's
`%shr = n >>> 6` makes `shr` the document's block count `blocksOf n`, and the
record's budget — eight steps per block plus the constant blocks around the loops
(`s1BlocksBudget`) — contains that charge with room to spare: three of the eight
per block cover the phase, and the constant covers the entry, the preheader, the
cleanup, the peeled block and the done block.  `s1_blocks_refines` is the
composition this term is spent in: the bound's arm continues at `for.end101`'s
`phi` run, and the hand-off's at `if.then38`, whose window is the terminal's
`%add.ptr` and index above. -/

/-- **The phase's charge inside the record's budget.**  With the block count the
unit's arguments name, the phase's `3 * (blocksOf n - 1) + 4` fits in
`Γ_s1_blocks`'s budget `8 * blocksOf n + 32`. -/
theorem asciiPhase_charge_le (args : List Value) (mem : Mem) (n : Nat)
    (hn : s1BlocksLength args = some n) :
    3 * (JsonScanSpec.blocksOf n - 1) + 4 ≤ s1BlocksBudget args mem := by
  simp only [s1BlocksBudget, hn]
  omega

/-! ### The entry's bound and the document's blocks

The entry binds the phase's bound: `%shr = n >>> 6` is the document's whole-block
count `n / 64`.  `blocksOf` counts one more block when the length is not a
multiple of sixty-four, and that block is the peel's at `if.then103`, not the
phase's; the phase's count is therefore at most `blocksOf`, with equality exactly
when the length is block-aligned.  The staging reads the padded window in one go,
and splitting that read at the block boundaries is the phase's document premise.

`readBytes` at the window gives the blocks one at a time: the read is longer than
any block, so a block's own sixty-four bytes are the window's at its offset. -/

/-- The entry's shift, as a `Nat` division. -/
theorem ushr_six_toNat (x : BitVec 64) : (x >>> 6).toNat = x.toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 6 = 64 from by decide]

/-- A document below `2 ^ 63` bytes has fewer than `2 ^ 57` whole blocks. -/
theorem ushr_six_lt (x : BitVec 64) (h : x.toNat < 2 ^ 63) : (x >>> 6).toNat < 2 ^ 57 := by
  rw [ushr_six_toNat, Nat.div_lt_iff_lt_mul (by decide : 0 < 64)]
  have h64 : (2 : Nat) ^ 57 * 64 = 2 ^ 63 := by decide
  rw [h64]
  exact h

/-- The whole-block count is at most the padded window's block count. -/
theorem ushr_six_le_blocksOf (n : Nat) : n / 64 ≤ JsonScanSpec.blocksOf n := by
  unfold JsonScanSpec.blocksOf
  exact Nat.div_le_div_right (by omega)

/-- The two counts coincide when the length is block-aligned. -/
theorem blocksOf_eq_div {n : Nat} (h : n % 64 = 0) : JsonScanSpec.blocksOf n = n / 64 := by
  unfold JsonScanSpec.blocksOf
  have hq : n = 64 * (n / 64) := by
    have hdm := Nat.div_add_mod n 64
    omega
  rw [hq, Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt (by decide : 63 < 64)]
  omega

/-- The entry's bound is the window's block count on a block-aligned document. -/
theorem ushr_six_eq_blocksOf (x : BitVec 64) (h : x.toNat % 64 = 0) :
    (x >>> 6).toNat = JsonScanSpec.blocksOf x.toNat := by
  rw [ushr_six_toNat, blocksOf_eq_div h]

/-- The document's block at `j`, as the padded window holds it. -/
def docBlock (bs : List UInt8) (j : Nat) : List UInt8 :=
  ((JsonScanSpec.padded bs).drop (64 * j)).take 64

/-- The window read gives each block its own sixty-four bytes. -/
theorem readBytes_docBlock (m : Mem) (bs : List UInt8) (b : Nat) {j : Nat}
    (h : readBytes m b (64 * JsonScanSpec.blocksOf bs.length) =
      some (JsonScanSpec.padded bs))
    (hj : j < JsonScanSpec.blocksOf bs.length) :
    readBytes m (b + 64 * j) 64 = some (docBlock bs j) := by
  have hle : 64 * j + 64 ≤ 64 * JsonScanSpec.blocksOf bs.length := by
    have hstep : j + 1 ≤ JsonScanSpec.blocksOf bs.length := by omega
    have hmul := Nat.mul_le_mul_left 64 hstep
    omega
  obtain ⟨k, hk⟩ := Nat.le.dest hle
  rw [show 64 * JsonScanSpec.blocksOf bs.length = 64 * j + (64 + k) from by omega] at h
  obtain ⟨-, h2⟩ := readBytes_split m b (64 * j) (64 + k) h
  obtain ⟨h3, -⟩ := readBytes_split m (b + 64 * j) 64 k h2
  simpa only [docBlock] using h3

/-- The window read splits a block into its two thirty-two-byte words. -/
theorem readBytes_docBlock_halves (m : Mem) (bs : List UInt8) (b : Nat) {j : Nat}
    (h : readBytes m b (64 * JsonScanSpec.blocksOf bs.length) =
      some (JsonScanSpec.padded bs))
    (hj : j < JsonScanSpec.blocksOf bs.length) :
    readBytes m (b + 64 * j) 32 = some ((docBlock bs j).take 32) ∧
      readBytes m (b + 64 * j + 32) 32 = some ((docBlock bs j).drop 32) := by
  have h64 := readBytes_docBlock m bs b h hj
  exact readBytes_split m (b + 64 * j) 32 32 (by simpa using h64)

/-- A document read through the entry's six cells. -/
theorem lookupName_entryEnv_of (env : Env) (n arm : BitVec 64) {k : String} {v : Value}
    (h : lookupName env k = some v)
    (h1 : "%cmp2506.not" ≠ k) (h2 : "%conv" ≠ k) (h3 : "%1" ≠ k) (h4 : "%0" ≠ k)
    (h5 : "%and" ≠ k) (h6 : "%shr" ≠ k) :
    lookupName (entryEnv env n arm) k = some v := by
  simp only [entryEnv, cells]
  rw [lookupName_cons_ne _ _ h1, lookupName_cons_ne _ _ h2, lookupName_cons_ne _ _ h3,
    lookupName_cons_ne _ _ h4, lookupName_cons_ne _ _ h5, lookupName_cons_ne _ _ h6]
  exact h

/-- The entry's bound, `%shr = n >>> 6`. -/
theorem lookupName_entryEnv_shr (env : Env) (n arm : BitVec 64) :
    lookupName (entryEnv env n arm) "%shr" = some (.int 64 (n >>> 6)) := by
  simp only [entryEnv, cells]
  rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
    lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
    lookupName_cons_ne _ _ (by decide), lookupName_cons_self]

/-- The first pass's values: the padded window's first block, at the two pointers
the entry hands the preheader. -/
def firstBlockValues (bs : List UInt8) (b ent : Nat) : ForBodyValues :=
  forBodyValues 0 0 0 0 0 ((docBlock bs 0).take 32) ((docBlock bs 0).drop 32) b ent

/-- **The entry hands the phase its bound and its blocks.**  The entry branches to
the preheader on a document of at least one block, and the shift it binds is the
whole-block count.  The staging's window read splits into the phase's document
premise and the first pass's two words, and the staging's gap between the window
and the emit area gives the phase's.  The preheader's first pass enters the
latch, and the phase runs from there to its terminal.  The charge is the entry's
own step, the first pass's three, and the phase's `3 * (shr - 1) + 4`. -/
theorem entry_ascii_phase (env : Env) (s : State) (n arm : BitVec 64)
    (bs : List UInt8) (b ent : Nat)
    (hpc : s.pc = "entry")
    (hn : lookupName env "%n" = some (.int 64 n))
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hbs : n = BitVec.ofNat 64 bs.length)
    (hlen : 64 ≤ bs.length)
    (hbs63 : bs.length < 2 ^ 63)
    (hgate : evalICmp .eq (arm &&& 2) 0 = 1)
    (hread : readBytes s.mem b (64 * JsonScanSpec.blocksOf bs.length) =
      some (JsonScanSpec.padded bs))
    (hgap : b + 64 * JsonScanSpec.blocksOf bs.length ≤ ent)
    (hbit : evalICmp .eq
      (ifEndTest (firstBlockValues bs b ent).w2 (firstBlockValues bs b ent).w3) 0 = 0) :
    ∃ (e : State) (j : Nat), j ≤ 3 * (bs.length / 64) + 5 ∧ AsciiTerm e ∧
      ∀ k, runFuel s1BlocksCalls (j + k) s1BlocksFunction (stateAt env s) =
        runFuel s1BlocksCalls k s1BlocksFunction e := by
  have hnval : n.toNat = bs.length := by
    rw [hbs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshrEq : (n >>> 6).toNat = bs.length / 64 := by rw [ushr_six_toNat, hnval]
  have hshrLe : (n >>> 6).toNat ≤ JsonScanSpec.blocksOf bs.length := by
    rw [hshrEq]
    exact ushr_six_le_blocksOf bs.length
  have hshrPos : 0 < (n >>> 6).toNat := by
    rw [hshrEq]
    exact Nat.div_pos_iff.2 ⟨by decide, hlen⟩
  have hshr57 : (n >>> 6).toNat < 2 ^ 57 :=
    ushr_six_lt n (by rw [hnval]; exact hbs63)
  have hblkPos : 0 < JsonScanSpec.blocksOf bs.length := by omega
  have hread2 : readBytes s.mem b 32 = some ((docBlock bs 0).take 32) := by
    have h := (readBytes_docBlock_halves s.mem bs b hread (j := 0) hblkPos).1
    simpa using h
  have hread3 : readBytes s.mem (b + 32) 32 = some ((docBlock bs 0).drop 32) := by
    have h := (readBytes_docBlock_halves s.mem bs b hread (j := 0) hblkPos).2
    simpa using h
  have hdoc : ∀ j, j < (n >>> 6).toNat →
      readBytes s.mem (b + 64 * j) 64 = some (docBlock bs j) := by
    intro j hj
    exact readBytes_docBlock s.mem bs b hread (by omega)
  have hgapPhase : b + 64 * (n >>> 6).toNat ≤ ent := by
    have hmul := Nat.mul_le_mul_left 64 hshrLe
    omega
  have hult : ¬ BitVec.ult n (64 : BitVec 64) := by
    intro hlt
    rw [BitVec.ult_iff_toNat_lt] at hlt
    have h64 : (64 : BitVec 64).toNat = 64 := by decide
    rw [h64, hnval] at hlt
    omega
  have hbitEntry : evalICmp .ult n (64 : BitVec 64) = 0 := by
    show BitVec.ofBool (BitVec.ult n (64 : BitVec 64)) = (0 : BitVec 1)
    cases h : BitVec.ult n (64 : BitVec 64) with
    | false => rfl
    | true => exact absurd h hult
  have hstep := entry_step_blocks env s n arm hpc hn harm hbitEntry
  obtain ⟨h01, h12, h23⟩ :=
    for_body_lr_ph_page_ascii (entryEnv env n arm)
      { s with pc := "for.body.lr.ph", pre := some "entry" } arm
      ((docBlock bs 0).take 32) ((docBlock bs 0).drop 32) b ent rfl
      (lookupName_entryEnv_of env n arm harm (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      hgate
      (lookupName_entryEnv_of env n arm hb (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (lookupName_entryEnv_of env n arm hent (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      hread2 hread3 hbit
  obtain ⟨e, j, hjle, hterm, hfuel⟩ :=
    asciiPhase_from_seed (entryEnv env n arm)
      { s with pc := "for.body.lr.ph", pre := some "entry" } arm
      ((docBlock bs 0).take 32) ((docBlock bs 0).drop 32) b ent (n >>> 6) (docBlock bs)
      (lookupName_entryEnv_of env n arm harm (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      hgate (lookupName_entryEnv_shr env n arm)
      (lookupName_entryEnv_of env n arm hb (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (lookupName_entryEnv_of env n arm hent (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      hshrPos hshr57 hgapPhase hdoc
  refine ⟨e, 1 + (3 + j), ?_, hterm, fun k => ?_⟩
  · rw [hshrEq] at hjle
    omega
  · rw [show 1 + (3 + j) + k = 1 + (3 + (j + k)) from by omega]
    rw [runFuel_jump_prefix hstep (3 + (j + k)), runFuel_jump3 h01 h12 h23 (j + k)]
    exact hfuel k

/-! ### The bound's arm at `for.end101`

The phase leaves at the latch's bound; `for.end101` merges the seven words the
loops carry and tests the document's length for a partial block.  Its `for.inc`
arm is the invariant's own four words and the latch's store, and its branch is
the peel: a block-aligned length has no partial block, so the exit goes straight
to `if.end153`; otherwise `if.then103` peels the last block. -/

/-- `for.end101`'s output: the seven merged words and the peel's test. -/
def forEnd101Out (env : Env) (c : AsciiCarry) (andv : BitVec 64) : Env :=
  cells [("%tobool102.not", .int 1 (evalICmp .eq andv 0)),
         ("%prevS.2.lcssa", .int 64 c.prevS),
         ("%ascii.1.lcssa", .vec 4 64 (List.replicate 4 0)),
         ("%u8k.1.lcssa", .vec 4 64 (List.replicate 4 0)),
         ("%prev_ascii.1.lcssa", .int 32 1),
         ("%st.sroa.0.2.lcssa", .int 64 c.st0),
         ("%st.sroa.9.2.lcssa", .int 64 c.st9),
         ("%st.sroa.15.2.lcssa", .int 64 c.st15)] env

/-- **`for.end101`'s run.**  The seven phis merge the loops' carried words —
here the latch's four — and the block's own load of `%and` is the peel's test. -/
theorem for_end101_denote (env : Env) (s : State) (c : AsciiCarry) (andv : BitVec 64)
    (hpre : s.pre = some "for.inc")
    (hprevS : lookupName env "%shr17" = some (.int 64 c.prevS))
    (hst0 : lookupName env "%shr.i.i" = some (.int 64 c.st0))
    (hst9 : lookupName env "%conv13.i.i" = some (.int 64 c.st9))
    (hst15 : lookupName env "%shr.i" = some (.int 64 c.st15))
    (hand : lookupName env "%and" = some (.int 64 andv)) :
    denoteCode s1BlocksCalls for_end101Instrs (stateAt env s) =
      some (stateAt (forEnd101Out env c andv) s) := by
  simp only [for_end101Instrs, forEnd101Out]
  block_eval_b

/-- The exit terminal's `for.end101` run: `AsciiInv` supplies the latch's four
carried words through the latch's own cells. -/
theorem asciiExit_denote (env : Env) (s : State) (c : AsciiCarry) (andv : BitVec 64)
    (hinv : AsciiInv env s c) (hand : lookupName env "%and" = some (.int 64 andv)) :
    denoteCode s1BlocksCalls for_end101Instrs
        (stateAt (forIncEnv env c.i c.shr)
          { s with pc := "for.end101", pre := some "for.inc" }) =
      some (stateAt (forEnd101Out (forIncEnv env c.i c.shr) c andv)
        { s with pc := "for.end101", pre := some "for.inc" }) := by
  have hprevS := lookupName_forIncEnv_of env c.i c.shr hinv.prevS (by decide) (by decide)
  have hst0 := lookupName_forIncEnv_of env c.i c.shr hinv.st0 (by decide) (by decide)
  have hst9 := lookupName_forIncEnv_of env c.i c.shr hinv.st9 (by decide) (by decide)
  have hst15 := lookupName_forIncEnv_of env c.i c.shr hinv.st15 (by decide) (by decide)
  have hand' := lookupName_forIncEnv_of env c.i c.shr hand (by decide) (by decide)
  exact for_end101_denote (forIncEnv env c.i c.shr)
    { s with pc := "for.end101", pre := some "for.inc" } c andv rfl
    hprevS hst0 hst9 hst15 hand'

/-- **The bound's arm, block-aligned.**  `%and = 0` means the length is a whole
number of blocks, so there is no partial block: the exit leaves for `if.end153`. -/
theorem asciiExit_step_aligned (env : Env) (s : State) (c : AsciiCarry) (andv : BitVec 64)
    (hinv : AsciiInv env s c) (hand : lookupName env "%and" = some (.int 64 andv))
    (hbit : evalICmp .eq andv 0 = 1) :
    step s1BlocksCalls s1BlocksFunction (asciiExitState env s c) =
      .jump (stateAt (forEnd101Out (forIncEnv env c.i c.shr) c andv)
        { s with pc := "if.end153", pre := some "for.end101" }) := by
  show step s1BlocksCalls s1BlocksFunction
      (stateAt (forIncEnv env c.i c.shr)
        { s with pc := "for.end101", pre := some "for.inc" }) =
    .jump (stateAt (forEnd101Out (forIncEnv env c.i c.shr) c andv)
      { s with pc := "if.end153", pre := some "for.end101" })
  have hfind : s1BlocksFunction.findBlock
      (stateAt (forIncEnv env c.i c.shr)
        { s with pc := "for.end101", pre := some "for.inc" }).pc = some for_end101Block := by
    rw [show (stateAt (forIncEnv env c.i c.shr)
      { s with pc := "for.end101", pre := some "for.inc" }).pc = "for.end101" from rfl]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_end101
  rw [step_at hfind (asciiExit_denote env s c andv hinv hand)]
  rw [show for_end101Block.term = for_end101Term from rfl]
  simp only [for_end101Term]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by rw [forEnd101Out]; simp [cells])) hbit]
  rfl

/-- **The bound's arm, with a partial block.**  `%and ≠ 0` means the length
leaves a partial block, so the exit leaves for the peel at `if.then103`. -/
theorem asciiExit_step_peel (env : Env) (s : State) (c : AsciiCarry) (andv : BitVec 64)
    (hinv : AsciiInv env s c) (hand : lookupName env "%and" = some (.int 64 andv))
    (hbit : evalICmp .eq andv 0 = 0) :
    step s1BlocksCalls s1BlocksFunction (asciiExitState env s c) =
      .jump (stateAt (forEnd101Out (forIncEnv env c.i c.shr) c andv)
        { s with pc := "if.then103", pre := some "for.end101" }) := by
  show step s1BlocksCalls s1BlocksFunction
      (stateAt (forIncEnv env c.i c.shr)
        { s with pc := "for.end101", pre := some "for.inc" }) =
    .jump (stateAt (forEnd101Out (forIncEnv env c.i c.shr) c andv)
      { s with pc := "if.then103", pre := some "for.end101" })
  have hfind : s1BlocksFunction.findBlock
      (stateAt (forIncEnv env c.i c.shr)
        { s with pc := "for.end101", pre := some "for.inc" }).pc = some for_end101Block := by
    rw [show (stateAt (forIncEnv env c.i c.shr)
      { s with pc := "for.end101", pre := some "for.inc" }).pc = "for.end101" from rfl]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_end101
  rw [step_at hfind (asciiExit_denote env s c andv hinv hand)]
  rw [show for_end101Block.term = for_end101Term from rfl]
  simp only [for_end101Term]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ (by rw [forEnd101Out]; simp [cells])) hbit]
  rfl

/-! ### The phase's hand-off arm

The terminal `AsciiTerm.handoff` stands at `if.then38` with the pass's store in
the memory.  The block's DFA step loads eight windows around `%add.ptr`: the
block's own two words, three windows whose left bytes are the previous block's
last bytes, and three more above the pointer.  Every byte those loads read is
below the emit area, so the pass's store does not reach them and the document
the phase reads is the caller's own.  The join at `if.end50` then selects the
fused loop's carried state; its test asks whether a block follows the hand-off
block, which is the fused loop's entry. -/

/-- The hand-off's environment: the class test's cells over the pass's body. -/
abbrev asciiHandoffEnv (env : Env) (c : AsciiCarry) (v : ForBodyValues) : Env :=
  ifEndEnv (forBodyOut (forIncEnv env c.i c.shr) v) v.w2 v.w3

/-- A read through the hand-off's cells and the block's own ones: the lookup
peels the definitions and stops at whatever the base environment holds. -/
macro "ift_lk" : tactic => `(tactic|
  (first
   | assumption
   | (simp (config := { failIfUnchanged := false }) only [ifThen38Out, iftEnv1,
        iftEnv2, iftEnv3, iftEnv4, iftEnv5, iftEnv6, iftEnv7, iftEnv8, iftEnv9,
        cells]
      all_goals
        (repeat
          (first
           | exact lookupName_cons_self _ _ _
           | assumption
           | rfl
           | rw [lookupName_cons_ne _ _ (by decide)])))))

/-- The shift register, as the hand-off's class test leaves it. -/
theorem lookupName_asciiHandoffEnv_shr17 (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) :
    lookupName (asciiHandoffEnv env c v) "%shr17" = some (.int 64 v.shr17) :=
  lookupName_ifEndEnv_of _ _ _ (lookupName_forBodyOut_shr17 _ _)
    (by decide) (by decide) (by decide)

/-- The DFA's first carried word, as the hand-off's class test leaves it. -/
theorem lookupName_asciiHandoffEnv_shrII (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) :
    lookupName (asciiHandoffEnv env c v) "%shr.i.i" = some (.int 64 v.shrII) :=
  lookupName_ifEndEnv_of _ _ _ (lookupName_forBodyOut_shrII _ _)
    (by decide) (by decide) (by decide)

/-- The DFA's second carried word, as the hand-off's class test leaves it. -/
theorem lookupName_asciiHandoffEnv_conv13 (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) :
    lookupName (asciiHandoffEnv env c v) "%conv13.i.i" = some (.int 64 v.conv13II) :=
  lookupName_ifEndEnv_of _ _ _ (lookupName_forBodyOut_conv13 _ _)
    (by decide) (by decide) (by decide)

/-- The DFA's third carried word, as the hand-off's class test leaves it. -/
theorem lookupName_asciiHandoffEnv_shrI (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) :
    lookupName (asciiHandoffEnv env c v) "%shr.i" = some (.int 64 v.shrI) :=
  lookupName_ifEndEnv_of _ _ _ (lookupName_forBodyOut_shrI _ _)
    (by decide) (by decide) (by decide)

/-- The loop bound rides through the hand-off's class test. -/
theorem lookupName_asciiHandoffEnv_shr (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) {shr : BitVec 64}
    (h : lookupName env "%shr" = some (.int 64 shr)) :
    lookupName (asciiHandoffEnv env c v) "%shr" = some (.int 64 shr) :=
  lookupName_ifEndEnv_of _ _ _ (by
    rw [lookupName_forBodyOut_shr]
    exact lookupName_forIncEnv_of env c.i c.shr h (by decide) (by decide))
    (by decide) (by decide) (by decide)

/-- The shift register through the block's own cells. -/
theorem lookupName_asciiHandoffOut_shr17 (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%shr17"
      = some (.int 64 v.shr17) := by
  have h := lookupName_asciiHandoffEnv_shr17 env c v
  ift_lk

/-- The DFA's first carried word through the block's own cells. -/
theorem lookupName_asciiHandoffOut_shrII (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%shr.i.i"
      = some (.int 64 v.shrII) := by
  have h := lookupName_asciiHandoffEnv_shrII env c v
  ift_lk

/-- The DFA's second carried word through the block's own cells. -/
theorem lookupName_asciiHandoffOut_conv13 (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%conv13.i.i"
      = some (.int 64 v.conv13II) := by
  have h := lookupName_asciiHandoffEnv_conv13 env c v
  ift_lk

/-- The DFA's third carried word through the block's own cells. -/
theorem lookupName_asciiHandoffOut_shrI (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%shr.i"
      = some (.int 64 v.shrI) := by
  have h := lookupName_asciiHandoffEnv_shrI env c v
  ift_lk

/-- The loop bound through the block's own cells. -/
theorem lookupName_asciiHandoffOut_shr (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) {shr : BitVec 64}
    (h : lookupName env "%shr" = some (.int 64 shr)) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%shr"
      = some (.int 64 shr) := by
  have hE := lookupName_asciiHandoffEnv_shr env c v h
  ift_lk

/-- The state mask's join, as the block binds it. -/
theorem lookupName_asciiHandoffOut_or291 (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%or.i.i291"
      = some (.vec 4 64 v38.or291) := by
  ift_lk

/-- The block's two words, as the block binds them. -/
theorem lookupName_asciiHandoffOut_or284 (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%or.i284"
      = some (.vec 4 64 v38.or284) := by
  ift_lk

/-- The successor index, as the block binds it. -/
theorem lookupName_asciiHandoffOut_inc49 (env : Env) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%inc49"
      = some (.int 64 v38.inc49) := by
  ift_lk

/-- **The join, taken to the fused loop.**  The eight phis select the carried
state and the block's two words, the increment word and the successor index; the
test taken true sends the run to the fused loop's preheader. -/
theorem if_end50_step_loop (env : Env) (s : State)
    (shr17 st0 st9 st15 : BitVec 64) (oii or284 : List (BitVec 64))
    (inc49 shr : BitVec 64)
    (hpc : s.pc = "if.end50")
    (hpre : s.pre = some "if.then38")
    (hshr17 : lookupName env "%shr17" = some (.int 64 shr17))
    (hst0 : lookupName env "%shr.i.i" = some (.int 64 st0))
    (hst9 : lookupName env "%conv13.i.i" = some (.int 64 st9))
    (hst15 : lookupName env "%shr.i" = some (.int 64 st15))
    (hoii : lookupName env "%or.i.i291" = some (.vec 4 64 oii))
    (hor284 : lookupName env "%or.i284" = some (.vec 4 64 or284))
    (hinc : lookupName env "%inc49" = some (.int 64 inc49))
    (hshr : lookupName env "%shr" = some (.int 64 shr))
    (hbit : evalICmp .ult inc49 shr = 1) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr)
        { s with pc := "for.body54.lr.ph", pre := some "if.end50" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_end50Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_end50
  rw [step_at hfind (if_end50_denote env s shr17 st0 st9 st15 oii or284 inc49 shr
    hpre hshr17 hst0 hst9 hst15 hoii hor284 hinc hshr)]
  rw [show if_end50Block.term = if_end50Term from rfl]
  simp only [if_end50Term]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ (by
      rw [ifEnd50Out]
      simp [cells])) hbit]
  simp only [stateAt, hpc]

/-- A window inside a block: a sixty-four byte read gives the range read at any
interior offset, by splitting twice. -/
theorem readBytes_docBlock_inside {m : Mem} {addr : Nat} {blk : List UInt8}
    (h : readBytes m addr 64 = some blk) {k n : Nat} (hkn : k + n ≤ 64) :
    readBytes m (addr + k) n = some ((blk.drop k).take n) := by
  obtain ⟨-, h2⟩ := readBytes_split m addr k (64 - k) (by
    rw [show k + (64 - k) = 64 from by omega]; exact h)
  obtain ⟨h3, -⟩ := readBytes_split m (addr + k) n (64 - k - n) (by
    rw [show n + (64 - k - n) = 64 - k from by omega]; exact h2)
  exact h3

/-- A window that starts below a block boundary: the previous block's last `d`
bytes, then the block's first `32 - d` bytes.  The DFA's load-form carry reads
the three bytes at `p - 3` exactly this way. -/
theorem readBytes_docBlock_carry {m : Mem} {addr : Nat} {prev blk : List UInt8}
    {d : Nat} (haddr : 64 ≤ addr)
    (hprev : readBytes m (addr - 64) 64 = some prev)
    (hblk : readBytes m addr 64 = some blk) (hpos : 1 ≤ d) (hd : d ≤ 3) :
    readBytes m (addr - d) 32
      = some ((prev.drop (64 - d)) ++ (blk.take (32 - d))) := by
  have h1 : readBytes m (addr - d) d = some (prev.drop (64 - d)) := by
    obtain ⟨-, h2⟩ := readBytes_split m (addr - 64) (64 - d) d (by
      rw [show 64 - d + d = 64 from by omega]; exact hprev)
    rwa [show addr - 64 + (64 - d) = addr - d from by omega] at h2
  have h3 : readBytes m addr (32 - d) = some (blk.take (32 - d)) := by
    obtain ⟨h4, -⟩ := readBytes_split m addr (32 - d) (64 - (32 - d)) (by
      rw [show 32 - d + (64 - (32 - d)) = 64 from by omega]; exact hblk)
    exact h4
  have h3' : readBytes m ((addr - d) + d) (32 - d) = some (blk.take (32 - d)) := by
    rwa [show addr - d + d = addr from by omega]
  have happ := LeanLLVM.Refinement.JsonEntrySteps.readBytes_append m d (addr - d)
    (prev.drop (64 - d)) (32 - d) (blk.take (32 - d)) h1 h3'
  rw [show d + (32 - d) = 32 from by omega] at happ
  exact happ

/-- **The hand-off's eight windows.**  The terminal's two words are the reads
its own pass left at `%add.ptr`; the three windows below the pointer are the
previous block's last bytes and the block's first ones; the three above it are
interior windows of the block.  Every read ends below the emit area, so the
pass's store does not reach it, and every block read is the document's own. -/
theorem asciiHandoff_reads (env : Env) (s : State) (c : AsciiCarry)
    (v : ForBodyValues) (bs2 bs3 : List UInt8) (doc : Nat → List UInt8)
    (hinv : AsciiInv env s c) (hv : v = asciiValues c bs2 bs3)
    (hread2 : readBytes c.mem (c.b + 64 * (c.i + 1).toNat) 32 = some bs2)
    (hread3 : readBytes c.mem (c.b + 64 * (c.i + 1).toNat + 32) 32 = some bs3)
    (hshr57 : c.shr.toNat < 2 ^ 57)
    (hne : c.i + 1 ≠ c.shr)
    (hgap : c.b + 64 * c.shr.toNat ≤ c.ent)
    (hdoc : ∀ j, j < c.shr.toNat →
      readBytes c.mem (c.b + 64 * j) 64 = some (doc j)) :
    readBytes (asciiHandoffState env s c v).mem v.addPtr 32 = some bs2 ∧
    readBytes (asciiHandoffState env s c v).mem
        (v.addPtr + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs3 ∧
    1 ≤ v.addPtr ∧ 2 ≤ v.addPtr ∧ 3 ≤ v.addPtr ∧
    readBytes (asciiHandoffState env s c v).mem (v.addPtr - 1) 32
      = some ((doc ((c.i + 1).toNat - 1)).drop 63
          ++ (doc ((c.i + 1).toNat)).take 31) ∧
    readBytes (asciiHandoffState env s c v).mem (v.addPtr - 2) 32
      = some ((doc ((c.i + 1).toNat - 1)).drop 62
          ++ (doc ((c.i + 1).toNat)).take 30) ∧
    readBytes (asciiHandoffState env s c v).mem (v.addPtr - 3) 32
      = some ((doc ((c.i + 1).toNat - 1)).drop 61
          ++ (doc ((c.i + 1).toNat)).take 29) ∧
    readBytes (asciiHandoffState env s c v).mem
        (v.addPtr + ((0x000000000000001f#64).signExtend 64).toNat) 32
      = some (((doc ((c.i + 1).toNat)).drop 31).take 32) ∧
    readBytes (asciiHandoffState env s c v).mem
        (v.addPtr + ((0x000000000000001e#64).signExtend 64).toNat) 32
      = some (((doc ((c.i + 1).toNat)).drop 30).take 32) ∧
    readBytes (asciiHandoffState env s c v).mem
        (v.addPtr + ((0x000000000000001d#64).signExtend 64).toNat) 32
      = some (((doc ((c.i + 1).toNat)).drop 29).take 32) := by
  have hlt : c.i.toNat < c.shr.toNat := hinv.index_lt
  have hsucc : (c.i + 1).toNat = c.i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from by decide]
    omega
  have hJpos : 1 ≤ (c.i + 1).toNat := by omega
  have hJle : (c.i + 1).toNat ≤ c.shr.toNat := by
    rw [hsucc]; omega
  have hJne : (c.i + 1).toNat ≠ c.shr.toNat := fun h =>
    hne (BitVec.eq_of_toNat_eq h)
  have hJlt : (c.i + 1).toNat < c.shr.toNat := by omega
  have hJ1 : (c.i + 1).toNat + 1 ≤ c.shr.toNat := by omega
  have ha : v.addPtr = c.b + 64 * (c.i + 1).toNat := by
    rw [hv]
    show c.b + (((c.i + 1) <<< (0x0000000000000006#64).toNat).signExtend 64).toNat
        = c.b + 64 * (c.i + 1).toNat
    rw [for_body_offset_toNat _ (asciiPass_hj c hshr57 hinv.index_lt)]
  have harr : v.arrayidx = c.ent + 8 * (c.i + 1).toNat := by
    rw [hv]
    exact asciiValues_arrayidx c bs2 bs3 (asciiPass_hj c hshr57 hinv.index_lt)
  have hmem : (asciiHandoffState env s c v).mem
      = writeBytes c.mem (c.ent + 8 * (c.i + 1).toNat)
          (natToBytes v.or16.toNat 8) := by
    show writeBytes s.mem v.arrayidx (natToBytes v.or16.toNat 8) = _
    rw [hinv.mem, harr]
  have hdocJ : readBytes c.mem (c.b + 64 * (c.i + 1).toNat) 64
      = some (doc ((c.i + 1).toNat)) := hdoc _ hJlt
  have hdocPrev : readBytes c.mem (c.b + 64 * ((c.i + 1).toNat - 1)) 64
      = some (doc ((c.i + 1).toNat - 1)) := hdoc _ (by omega)
  have hprevAddr : (c.b + 64 * (c.i + 1).toNat) - 64
      = c.b + 64 * ((c.i + 1).toNat - 1) := by omega
  have h39 : readBytes (asciiHandoffState env s c v).mem v.addPtr 32 = some bs2 := by
    rw [hmem, ha]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      (c.b + 64 * (c.i + 1).toNat) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    exact hread2
  have h40 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs3 := by
    rw [hmem, ha, show ((0x0000000000000020#64).signExtend 64).toNat = 32 from by decide]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      ((c.b + 64 * (c.i + 1).toNat) + 32) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    exact hread3
  have h1 : 1 ≤ v.addPtr := by rw [ha]; omega
  have h2 : 2 ≤ v.addPtr := by rw [ha]; omega
  have h3 : 3 ≤ v.addPtr := by rw [ha]; omega
  have h41 : readBytes (asciiHandoffState env s c v).mem (v.addPtr - 1) 32
      = some ((doc ((c.i + 1).toNat - 1)).drop 63
          ++ (doc ((c.i + 1).toNat)).take 31) := by
    rw [hmem, ha]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      (c.b + 64 * (c.i + 1).toNat - 1) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    have hcarry := readBytes_docBlock_carry (m := c.mem)
      (addr := c.b + 64 * (c.i + 1).toNat)
      (prev := doc ((c.i + 1).toNat - 1)) (blk := doc ((c.i + 1).toNat))
      (d := 1) (by omega) (by rw [hprevAddr]; exact hdocPrev) hdocJ (by omega) (by omega)
    simpa using hcarry
  have h42 : readBytes (asciiHandoffState env s c v).mem (v.addPtr - 2) 32
      = some ((doc ((c.i + 1).toNat - 1)).drop 62
          ++ (doc ((c.i + 1).toNat)).take 30) := by
    rw [hmem, ha]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      (c.b + 64 * (c.i + 1).toNat - 2) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    have hcarry := readBytes_docBlock_carry (m := c.mem)
      (addr := c.b + 64 * (c.i + 1).toNat)
      (prev := doc ((c.i + 1).toNat - 1)) (blk := doc ((c.i + 1).toNat))
      (d := 2) (by omega) (by rw [hprevAddr]; exact hdocPrev) hdocJ (by omega) (by omega)
    simpa using hcarry
  have h43 : readBytes (asciiHandoffState env s c v).mem (v.addPtr - 3) 32
      = some ((doc ((c.i + 1).toNat - 1)).drop 61
          ++ (doc ((c.i + 1).toNat)).take 29) := by
    rw [hmem, ha]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      (c.b + 64 * (c.i + 1).toNat - 3) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    have hcarry := readBytes_docBlock_carry (m := c.mem)
      (addr := c.b + 64 * (c.i + 1).toNat)
      (prev := doc ((c.i + 1).toNat - 1)) (blk := doc ((c.i + 1).toNat))
      (d := 3) (by omega) (by rw [hprevAddr]; exact hdocPrev) hdocJ (by omega) (by omega)
    simpa using hcarry
  have h57 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x000000000000001f#64).signExtend 64).toNat) 32
      = some (((doc ((c.i + 1).toNat)).drop 31).take 32) := by
    rw [hmem, ha, show ((0x000000000000001f#64).signExtend 64).toNat = 31 from by decide]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      ((c.b + 64 * (c.i + 1).toNat) + 31) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    exact readBytes_docBlock_inside hdocJ (k := 31) (n := 32) (by omega)
  have h58 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x000000000000001e#64).signExtend 64).toNat) 32
      = some (((doc ((c.i + 1).toNat)).drop 30).take 32) := by
    rw [hmem, ha, show ((0x000000000000001e#64).signExtend 64).toNat = 30 from by decide]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      ((c.b + 64 * (c.i + 1).toNat) + 30) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    exact readBytes_docBlock_inside hdocJ (k := 30) (n := 32) (by omega)
  have h59 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x000000000000001d#64).signExtend 64).toNat) 32
      = some (((doc ((c.i + 1).toNat)).drop 29).take 32) := by
    rw [hmem, ha, show ((0x000000000000001d#64).signExtend 64).toNat = 29 from by decide]
    rw [readBytes_writeBytes_below c.mem (natToBytes v.or16.toNat 8) 32
      ((c.b + 64 * (c.i + 1).toNat) + 29) (c.ent + 8 * (c.i + 1).toNat) (by omega)]
    exact readBytes_docBlock_inside hdocJ (k := 29) (n := 32) (by omega)
  exact ⟨h39, h40, h1, h2, h3, h41, h42, h43, h57, h58, h59⟩

/-- **The hand-off's two steps.**  The DFA block's run and its branch to the
join, then the join's eight phis and its branch to the fused loop's preheader.
The join's test is the successor index's bound, the block after the hand-off
block being the one the fused loop starts on. -/
theorem asciiHandoff_step (env : Env) (s : State) (c : AsciiCarry)
    (v : ForBodyValues) (bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hinv : AsciiInv env s c)
    (h39 : readBytes (asciiHandoffState env s c v).mem v.addPtr 32 = some bs39)
    (h40 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs40)
    (h1 : 1 ≤ v.addPtr) (h2 : 2 ≤ v.addPtr) (h3 : 3 ≤ v.addPtr)
    (h41 : readBytes (asciiHandoffState env s c v).mem (v.addPtr - 1) 32 = some bs41)
    (h42 : readBytes (asciiHandoffState env s c v).mem (v.addPtr - 2) 32 = some bs42)
    (h43 : readBytes (asciiHandoffState env s c v).mem (v.addPtr - 3) 32 = some bs43)
    (h57 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x000000000000001f#64).signExtend 64).toNat) 32 = some bs57)
    (h58 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x000000000000001e#64).signExtend 64).toNat) 32 = some bs58)
    (h59 : readBytes (asciiHandoffState env s c v).mem
      (v.addPtr + ((0x000000000000001d#64).signExtend 64).toNat) 32 = some bs59)
    (hbit : evalICmp .ult (v.i + 1) c.shr = 1) :
    (let v38 := ifThen38Values v.addPtr v.i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59
     let s4 := stateAt (ifThen38Out (asciiHandoffEnv env c v) v38)
       { (asciiHandoffState env s c v) with pc := "if.end50", pre := some "if.then38" }
     let s5 := stateAt (ifEnd50Out (ifThen38Out (asciiHandoffEnv env c v) v38)
         v.shr17 v.shrII v.conv13II v.shrI v38.or291 v38.or284 v38.inc49 c.shr)
       { s4 with pc := "for.body54.lr.ph", pre := some "if.end50" }
     step s1BlocksCalls s1BlocksFunction (asciiHandoffState env s c v) = .jump s4 ∧
     step s1BlocksCalls s1BlocksFunction s4 = .jump s5) := by
  intro v38 s4 s5
  have hbit' : evalICmp .ult v38.inc49 c.shr = 1 := by
    show evalICmp .ult (v.i + 1) c.shr = 1
    exact hbit
  refine ⟨?_, ?_⟩
  · exact if_then38_step (asciiHandoffEnv env c v) (asciiHandoffState env s c v)
      v.addPtr v.i bs39 bs40 bs41 bs42 bs43 bs57 bs58 bs59 rfl
      (lookupName_asciiHandoff_addPtr env s c v)
      (lookupName_asciiHandoff_i env s c v)
      h39 h40 h1 h41 h2 h3 h42 h43 h57 h58 h59
  · exact if_end50_step_loop (ifThen38Out (asciiHandoffEnv env c v) v38) s4
      v.shr17 v.shrII v.conv13II v.shrI v38.or291 v38.or284 v38.inc49 c.shr
      rfl rfl
      (lookupName_asciiHandoffOut_shr17 env c v v38)
      (lookupName_asciiHandoffOut_shrII env c v v38)
      (lookupName_asciiHandoffOut_conv13 env c v v38)
      (lookupName_asciiHandoffOut_shrI env c v v38)
      (lookupName_asciiHandoffOut_or291 env c v v38)
      (lookupName_asciiHandoffOut_or284 env c v v38)
      (lookupName_asciiHandoffOut_inc49 env c v v38)
      (lookupName_asciiHandoffOut_shr env c v v38 hinv.bound)
      hbit'

/-- **The phase's hand-off, from its terminal to the fused loop's entry.**  The
terminal's own two words and the document supply the DFA block's eight windows,
the block's branch reaches the join, and the join's test — taken true — sends
the run to `for.body54.lr.ph` at the carried state. -/
theorem asciiHandoff_run (env : Env) (s : State) (c : AsciiCarry)
    (v : ForBodyValues) (bs2 bs3 : List UInt8) (doc : Nat → List UInt8)
    (hinv : AsciiInv env s c) (hv : v = asciiValues c bs2 bs3)
    (hread2 : readBytes c.mem (c.b + 64 * (c.i + 1).toNat) 32 = some bs2)
    (hread3 : readBytes c.mem (c.b + 64 * (c.i + 1).toNat + 32) 32 = some bs3)
    (hshr57 : c.shr.toNat < 2 ^ 57)
    (hne : c.i + 1 ≠ c.shr)
    (hgap : c.b + 64 * c.shr.toNat ≤ c.ent)
    (hdoc : ∀ j, j < c.shr.toNat →
      readBytes c.mem (c.b + 64 * j) 64 = some (doc j))
    (hbit : evalICmp .ult (v.i + 1) c.shr = 1) :
    (let v38 := ifThen38Values v.addPtr v.i bs2 bs3
        ((doc ((c.i + 1).toNat - 1)).drop 63 ++ (doc ((c.i + 1).toNat)).take 31)
        ((doc ((c.i + 1).toNat - 1)).drop 62 ++ (doc ((c.i + 1).toNat)).take 30)
        ((doc ((c.i + 1).toNat - 1)).drop 61 ++ (doc ((c.i + 1).toNat)).take 29)
        (((doc ((c.i + 1).toNat)).drop 31).take 32)
        (((doc ((c.i + 1).toNat)).drop 30).take 32)
        (((doc ((c.i + 1).toNat)).drop 29).take 32)
     let s4 := stateAt (ifThen38Out (asciiHandoffEnv env c v) v38)
       { (asciiHandoffState env s c v) with pc := "if.end50", pre := some "if.then38" }
     let s5 := stateAt (ifEnd50Out (ifThen38Out (asciiHandoffEnv env c v) v38)
         v.shr17 v.shrII v.conv13II v.shrI v38.or291 v38.or284 v38.inc49 c.shr)
       { s4 with pc := "for.body54.lr.ph", pre := some "if.end50" }
     step s1BlocksCalls s1BlocksFunction (asciiHandoffState env s c v) = .jump s4 ∧
     step s1BlocksCalls s1BlocksFunction s4 = .jump s5) := by
  obtain ⟨h39, h40, h1, h2, h3, h41, h42, h43, h57, h58, h59⟩ :=
    asciiHandoff_reads env s c v bs2 bs3 doc hinv hv hread2 hread3 hshr57 hne hgap hdoc
  exact asciiHandoff_step env s c v bs2 bs3
    ((doc ((c.i + 1).toNat - 1)).drop 63 ++ (doc ((c.i + 1).toNat)).take 31)
    ((doc ((c.i + 1).toNat - 1)).drop 62 ++ (doc ((c.i + 1).toNat)).take 30)
    ((doc ((c.i + 1).toNat - 1)).drop 61 ++ (doc ((c.i + 1).toNat)).take 29)
    (((doc ((c.i + 1).toNat)).drop 31).take 32)
    (((doc ((c.i + 1).toNat)).drop 30).take 32)
    (((doc ((c.i + 1).toNat)).drop 29).take 32)
    hinv h39 h40 h1 h2 h3 h41 h42 h43 h57 h58 h59 hbit

/-! ### `for.body54.lr.ph` — the fused loop's entry

The preheader is three instructions and an unconditional branch: the gate bit
`%tobool87 = (%conv = 0)`, the arm's escape bit `%and94 = %arm & 2`, and that
word's zero test `%tobool95.not`.  The block reads none of them — its branch to
`for.body54` is unconditional — so they are carried as cells for the loop body's
`select`. -/

/-- The entry's environment: the three cells the preheader writes. -/
def forBody54LrPhEnv (env : Env) (arm : BitVec 64) (conv : BitVec 32) : Env :=
  cells [("%tobool95.not", .int 1 (evalICmp .eq (arm &&& 2) 0)),
         ("%and94", .int 64 (arm &&& 2)),
         ("%tobool87", .int 1 (evalICmp .eq conv 0))] env

theorem for_body54_lr_ph_denote (env : Env) (s : State) (arm : BitVec 64)
    (conv : BitVec 32)
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hconv : lookupName env "%conv" = some (.int 32 conv)) :
    denoteCode s1BlocksCalls for_body54_lr_phInstrs (stateAt env s) =
      some (stateAt (forBody54LrPhEnv env arm conv) s) := by
  unfold for_body54_lr_phInstrs forBody54LrPhEnv
  block_eval_b

theorem for_body54_lr_ph_step (env : Env) (s : State) (arm : BitVec 64)
    (conv : BitVec 32)
    (hpc : s.pc = "for.body54.lr.ph")
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hconv : lookupName env "%conv" = some (.int 32 conv)) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (forBody54LrPhEnv env arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc
      = some for_body54_lr_phBlock := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_body54_lr_ph
  rw [step_at hfind (for_body54_lr_ph_denote env s arm conv harm hconv)]
  rw [show for_body54_lr_phBlock.term = for_body54_lr_phTerm from rfl]
  simp only [for_body54_lr_phTerm, execTerm]
  simp only [stateAt, hpc]

/-- The gate bit as the preheader leaves it. -/
theorem lookupName_forBody54LrPhEnv_tobool87 (env : Env) (arm : BitVec 64)
    (conv : BitVec 32) :
    lookupName (forBody54LrPhEnv env arm conv) "%tobool87"
      = some (.int 1 (evalICmp .eq conv 0)) := by
  simp only [forBody54LrPhEnv, cells]
  rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
    lookupName_cons_self]

/-- The arm's escape bit as the preheader leaves it. -/
theorem lookupName_forBody54LrPhEnv_and94 (env : Env) (arm : BitVec 64)
    (conv : BitVec 32) :
    lookupName (forBody54LrPhEnv env arm conv) "%and94"
      = some (.int 64 (arm &&& 2)) := by
  simp only [forBody54LrPhEnv, cells]
  rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]

/-- The escape bit's zero test as the preheader leaves it. -/
theorem lookupName_forBody54LrPhEnv_tobool95 (env : Env) (arm : BitVec 64)
    (conv : BitVec 32) :
    lookupName (forBody54LrPhEnv env arm conv) "%tobool95.not"
      = some (.int 1 (evalICmp .eq (arm &&& 2) 0)) := by
  simp [forBody54LrPhEnv, cells]

/-- A register read through the preheader's three cells to the environment
beneath them. -/
theorem lookupName_forBody54LrPhEnv_of (env : Env) (arm : BitVec 64)
    (conv : BitVec 32) {n : String} {v : Value}
    (h : lookupName env n = some v)
    (h1 : "%tobool95.not" ≠ n) (h2 : "%and94" ≠ n) (h3 : "%tobool87" ≠ n) :
    lookupName (forBody54LrPhEnv env arm conv) n = some v := by
  simp only [forBody54LrPhEnv, cells]
  rw [lookupName_cons_ne _ _ h1, lookupName_cons_ne _ _ h2,
    lookupName_cons_ne _ _ h3, h]

/-! ### `for.body54` — the fused loop's body

The fused iteration's head binds the eight phis the edge carries, loads the
row's two thirty-two-byte words at `%b + 64 * i`, and probes their byte-wise
disjunction; the byte class then runs on the loaded bytes exactly as the ASCII
phase's `for.body` runs it on the two words it loads.  The run is split at the
segments below, each one `denoteCode` equation at an explicit intermediate
environment, so every cell is the block's own computation. -/

/-- The two words' lane-wise disjunction, in the operand order the block spells
(`%74` first). -/
def fb54Or (a b : List (BitVec 64)) : List (BitVec 64) :=
  List.zipWith (fun x y => x ||| y) a b

/-- The probe's zero test: `ptestz` of the join against the high-bit mask. -/
def fb54Probe (a : List (BitVec 64)) : BitVec 32 :=
  ptestz (BitVec.ofNat 256 (packLanes a))
    (BitVec.ofNat 256 (packLanes (List.replicate 4 0x8080808080808080#64)))

/-- The values `for.body54` binds, one field per destination, in binding order.
The first eight are the phis, the two loads' bytes, and the pointers the block
addresses. -/
structure ForBody54Values where
  prevS : BitVec 64
  i : BitVec 64
  ascii : List (BitVec 64)
  u8k : List (BitVec 64)
  prevAscii : BitVec 32
  st0 : BitVec 64
  st9 : BitVec 64
  st15 : BitVec 64
  shl56 : BitVec 64
  addPtr57 : Nat
  w73 : List (BitVec 64)
  addPtr61 : Nat
  w74 : List (BitVec 64)
  byte73 : List (BitVec 8)
  byte74 : List (BitVec 8)
  join : List (BitVec 64)
  joinBytes : List (BitVec 8)
  cmp8 : List (BitVec 1)
  or297 : BitVec 64
  cmp39 : List (BitVec 1)
  mask81 : BitVec 32
  conv9 : BitVec 64
  cmpii : List (BitVec 1)
  mask82 : BitVec 32
  conv12 : BitVec 64
  shl13 : BitVec 64
  or14 : BitVec 64
  andII : BitVec 64
  shlII : BitVec 64
  notII : BitVec 64
  and1II : BitVec 64
  xorII : BitVec 64
  and2II : BitVec 64
  xor3II : BitVec 64
  not4II : BitVec 64
  addII : BitVec 64
  add5II : BitVec 64
  and6II : BitVec 64
  and7II : BitVec 64
  and8II : BitVec 64
  and9II : BitVec 64
  and11II : BitVec 64
  orII : BitVec 64
  or12II : BitVec 64
  cmp45 : BitVec 1
  conv13II : BitVec 64
  shrII : BitVec 64
  notI : BitVec 64
  andI : BitVec 64
  half83 : List (BitVec 16)
  shr84 : List (BitVec 16)
  low85 : List (BitVec 8)
  shuf86 : List (BitVec 8)
  byte87 : List (BitVec 8)
  low88 : List (BitVec 8)
  shuf89 : List (BitVec 8)
  andClass1 : List (BitVec 8)
  and90 : List (BitVec 8)
  cmp21 : List (BitVec 1)
  mask91 : BitVec 32
  not46 : BitVec 32
  half92 : List (BitVec 16)
  shr93 : List (BitVec 16)
  low94 : List (BitVec 8)
  shuf95 : List (BitVec 8)
  byte96 : List (BitVec 8)
  low97 : List (BitVec 8)
  shuf98 : List (BitVec 8)
  andClass2 : List (BitVec 8)
  and99 : List (BitVec 8)
  cmp48 : List (BitVec 1)
  mask100 : BitVec 32
  not49 : BitVec 32
  conv16 : BitVec 64
  conv17 : BitVec 64
  shl18 : BitVec 64
  or19 : BitVec 64
  join64 : List (BitVec 8)
  cmp30 : List (BitVec 1)
  or23 : BitVec 64
  vecinit : List (BitVec 64)
  pclmul : List (BitVec 64)
  vecext : BitVec 64
  xorI : BitVec 64
  shrI : BitVec 64
  not74 : BitVec 64
  v104 : BitVec 64
  v105 : BitVec 64
  and75 : BitVec 64
  and78 : BitVec 64
  shl80 : BitVec 64
  or81 : BitVec 64
  not82 : BitVec 64
  and83 : BitVec 64
  v106 : BitVec 64
  or84 : BitVec 64
  shr85 : BitVec 64
  tobool88 : BitVec 1
  tobool89 : BitVec 1
  v107 : BitVec 1
  arrayidx : Nat

/-- The block's computation, from the eight phis and the two loaded words. -/
def forBody54Values (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64) (bs73 bs74 : List UInt8)
    (b ent : Nat) : ForBody54Values :=
  let shl56 := i <<< (0x0000000000000006#64).toNat
  let addPtr57 := b + (shl56.signExtend 64).toNat
  let w73 := unpackLanes 64 4 (bytesToNat bs73)
  let addPtr61 := addPtr57 + ((0x0000000000000020#64).signExtend 64).toNat
  let w74 := unpackLanes 64 4 (bytesToNat bs74)
  let byte73 := bitcastVecLanes 8 32 w73
  let byte74 := bitcastVecLanes 8 32 w74
  let join := w73 ++ w74
  let joinBytes := bitcastVecLanes 8 64 join
  let cmp8 := icmpLanes .eq joinBytes (List.replicate 64 0x22#8)
  let or297 := BitVec.ofNat 64 (lanesToNat cmp8)
  let cmp39 := icmpLanes .eq byte73 (List.replicate 32 0x5c#8)
  let mask81 := BitVec.ofNat 32 (lanesToNat cmp39)
  let conv9 := BitVec.ofNat 64 mask81.toNat
  let cmpii := icmpLanes .eq byte74 (List.replicate 32 0x5c#8)
  let mask82 := BitVec.ofNat 32 (lanesToNat cmpii)
  let conv12 := BitVec.ofNat 64 mask82.toNat
  let shl13 := conv12 <<< (0x0000000000000020#64).toNat
  let or14 := shl13 ||| conv9
  let andII := st0 &&& st9
  let shlII := or14 <<< (0x0000000000000001#64).toNat
  let notII := shlII ^^^ 0xffffffffffffffff#64
  let and1II := or14 &&& notII
  let xorII := andII ^^^ 0x5555555555555555#64
  let and2II := and1II &&& xorII
  let xor3II := and2II ^^^ and1II
  let not4II := or14 ^^^ 0xffffffffffffffff#64
  let addII := and2II + or14
  let add5II := xor3II + or14
  let and6II := not4II &&& 0xaaaaaaaaaaaaaaaa#64
  let and7II := and6II &&& addII
  let and8II := not4II &&& 0x5555555555555555#64
  let and9II := and8II &&& add5II
  let and11II := andII &&& not4II
  let orII := and7II ||| and11II
  let or12II := orII ||| and9II
  let cmp45 := evalICmp .ult add5II or14
  let conv13II := BitVec.ofNat 64 cmp45.toNat
  let shrII := conv12 >>> (0x000000000000001f#64).toNat
  let notI := or12II ^^^ 0xffffffffffffffff#64
  let andI := or297 &&& notI
  let half83 := bitcastVecLanes 16 16 w73
  let shr84 := half83.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let low85 := byte73.map fun x => x &&& 0x0f#8
  let shuf86 := pshufbLanes forBodyTableA low85
  let byte87 := bitcastVecLanes 8 32 shr84
  let low88 := byte87.map fun x => x &&& 0x0f#8
  let shuf89 := pshufbLanes forBodyTableB low88
  let andClass1 := List.zipWith (fun x y => x &&& y) shuf89 shuf86
  let and90 := andClass1.map fun x => x &&& 0x3f#8
  let cmp21 := icmpLanes .eq and90 (List.replicate 32 0x00#8)
  let mask91 := BitVec.ofNat 32 (lanesToNat cmp21)
  let not46 := mask91 ^^^ 0xffffffff#32
  let half92 := bitcastVecLanes 16 16 w74
  let shr93 := half92.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let low94 := byte74.map fun x => x &&& 0x0f#8
  let shuf95 := pshufbLanes forBodyTableA low94
  let byte96 := bitcastVecLanes 8 32 shr93
  let low97 := byte96.map fun x => x &&& 0x0f#8
  let shuf98 := pshufbLanes forBodyTableB low97
  let andClass2 := List.zipWith (fun x y => x &&& y) shuf98 shuf95
  let and99 := andClass2.map fun x => x &&& 0x3f#8
  let cmp48 := icmpLanes .eq and99 (List.replicate 32 0x00#8)
  let mask100 := BitVec.ofNat 32 (lanesToNat cmp48)
  let not49 := mask100 ^^^ 0xffffffff#32
  let conv16 := BitVec.ofNat 64 not46.toNat
  let conv17 := BitVec.ofNat 64 not49.toNat
  let shl18 := conv17 <<< (0x0000000000000020#64).toNat
  let or19 := shl18 ||| conv16
  let join64 := andClass1 ++ andClass2
  let cmp30 := icmpLanes .eq join64 (List.replicate 64 0x00#8)
  let or23 := BitVec.ofNat 64 (lanesToNat cmp30)
  let vecinit := [BitVec.ofNat 64 andI.toNat, 0x0000000000000000#64]
  let pclmul := [Pclmul.clmul (BitVec.ofNat 64 andI.toNat) (BitVec.allOnes 64),
    0x0000000000000000#64]
  let vecext := Pclmul.clmul (BitVec.ofNat 64 andI.toNat) (BitVec.allOnes 64)
  let xorI := vecext ^^^ st15
  let shrI := BitVec.sshiftRight xorI (0x000000000000003f#64).toNat
  let not74 := xorI ^^^ 0xffffffffffffffff#64
  let v104 := andI ||| xorI
  let v105 := v104 ^^^ 0xffffffffffffffff#64
  let and75 := or23 &&& v105
  let and78 := or19 &&& not74
  let shl80 := and75 <<< (0x0000000000000001#64).toNat
  let or81 := shl80 ||| prevS
  let not82 := or81 ^^^ 0xffffffffffffffff#64
  let and83 := and75 &&& not82
  let v106 := and78 ||| and83
  let or84 := v106 ||| andI
  let shr85 := and75 >>> (0x000000000000003f#64).toNat
  let tobool88 := evalICmp .ne (fb54Probe (fb54Or w74 w73)) 0
  let tobool89 := evalICmp .ne prevAscii 0
  let v107 := tobool89 &&& tobool88
  let arrayidx := ent + (i.signExtend 64).toNat * (Ty.int 64).sizeBytes
  { prevS, i, ascii, u8k, prevAscii, st0, st9, st15, shl56, addPtr57, w73,
    addPtr61, w74, byte73, byte74, join, joinBytes, cmp8,
    or297, cmp39, mask81, conv9, cmpii, mask82, conv12, shl13, or14,
    andII, shlII, notII, and1II, xorII, and2II, xor3II, not4II, addII,
    add5II, and6II, and7II, and8II, and9II, and11II, orII, or12II, cmp45,
    conv13II, shrII, notI, andI, half83, shr84, low85, shuf86, byte87,
    low88, shuf89, andClass1, and90, cmp21, mask91, not46, half92, shr93,
    low94, shuf95, byte96, low97, shuf98, andClass2, and99, cmp48, mask100,
    not49, conv16, conv17, shl18, or19, join64, cmp30, or23, vecinit,
    pclmul, vecext, xorI, shrI, not74, v104, v105, and75, and78, shl80,
    or81, not82, and83, v106, or84, shr85, tobool88, tobool89, v107,
    arrayidx }

/-- The fused loop's leading `phi` run, as the specs the block writes. -/
def forBody54Phis : List PhiSpec :=
  [{ dst := "%prevS.2524", ty := .int 64,
     incoming := [("for.body54.lr.ph", .reg "%prevS.1491"),
       ("if.end98", .reg "%shr85")] },
   { dst := "%i.2523", ty := .int 64,
     incoming := [("for.body54.lr.ph", .reg "%i.1"),
       ("if.end98", .reg "%inc100")] },
   { dst := "%ascii.1522", ty := .vec 4 (.int 64),
     incoming := [("for.body54.lr.ph", .reg "%ascii.0"),
       ("if.end98", .reg "%or.i282")] },
   { dst := "%u8k.1521", ty := .vec 4 (.int 64),
     incoming := [("for.body54.lr.ph", .reg "%u8k.0"),
       ("if.end98", .reg "%u8k.2")] },
   { dst := "%prev_ascii.1520", ty := .int 32,
     incoming := [("for.body54.lr.ph", .reg "%prev_ascii.0"),
       ("if.end98", .reg "%75")] },
   { dst := "%st.sroa.0.2519", ty := .int 64,
     incoming := [("for.body54.lr.ph", .reg "%st.sroa.0.1489"),
       ("if.end98", .reg "%shr.i.i325")] },
   { dst := "%st.sroa.9.2518", ty := .int 64,
     incoming := [("for.body54.lr.ph", .reg "%st.sroa.9.1487"),
       ("if.end98", .reg "%conv13.i.i324")] },
   { dst := "%st.sroa.15.2517", ty := .int 64,
     incoming := [("for.body54.lr.ph", .reg "%st.sroa.15.1485"),
       ("if.end98", .reg "%shr.i348")] }]

/-- The bindings the phi run above installs, in the order the block writes them. -/
def forBody54PhiCells (v : ForBody54Values) : List (String × Value) :=
  [("%prevS.2524", .int 64 v.prevS),
   ("%i.2523", .int 64 v.i),
   ("%ascii.1522", .vec 4 64 v.ascii),
   ("%u8k.1521", .vec 4 64 v.u8k),
   ("%prev_ascii.1520", .int 32 v.prevAscii),
   ("%st.sroa.0.2519", .int 64 v.st0),
   ("%st.sroa.9.2518", .int 64 v.st9),
   ("%st.sroa.15.2517", .int 64 v.st15)]

/-- The instructions after `for.body54`'s leading `phi` run: the shifted index,
the two pointer offsets and the two word loads. -/
def forBody54Seg1Tail : List Instr :=
[LeanLLVM.Instr.binop
                            "%shl56"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%i.2523")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000006#64)),
                          LeanLLVM.Instr.gep
                            "%add.ptr57"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%b")
                            (LeanLLVM.Operand.reg "%shl56"),
                          LeanLLVM.Instr.load
                            "%73"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr57"),
                          LeanLLVM.Instr.gep
                            "%add.ptr61"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr57")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.load
                            "%74"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr61"),]

/-- The fused loop's `phi` run and the two word loads (instructions 0-12). -/
def forBody54Seg1 : List Instr :=
[LeanLLVM.Instr.phi
                            "%prevS.2524"
                            (LeanLLVM.Ty.int 64)
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%prevS.1491"),
                             ("if.end98", LeanLLVM.Operand.reg "%shr85")],
                          LeanLLVM.Instr.phi
                            "%i.2523"
                            (LeanLLVM.Ty.int 64)
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%i.1"),
                             ("if.end98", LeanLLVM.Operand.reg "%inc100")],
                          LeanLLVM.Instr.phi
                            "%ascii.1522"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%ascii.0"),
                             ("if.end98", LeanLLVM.Operand.reg "%or.i282")],
                          LeanLLVM.Instr.phi
                            "%u8k.1521"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%u8k.0"),
                             ("if.end98", LeanLLVM.Operand.reg "%u8k.2")],
                          LeanLLVM.Instr.phi
                            "%prev_ascii.1520"
                            (LeanLLVM.Ty.int 32)
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%prev_ascii.0"),
                             ("if.end98", LeanLLVM.Operand.reg "%75")],
                          LeanLLVM.Instr.phi
                            "%st.sroa.0.2519"
                            (LeanLLVM.Ty.int 64)
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%st.sroa.0.1489"),
                             ("if.end98", LeanLLVM.Operand.reg "%shr.i.i325")],
                          LeanLLVM.Instr.phi
                            "%st.sroa.9.2518"
                            (LeanLLVM.Ty.int 64)
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%st.sroa.9.1487"),
                             ("if.end98", LeanLLVM.Operand.reg "%conv13.i.i324")],
                          LeanLLVM.Instr.phi
                            "%st.sroa.15.2517"
                            (LeanLLVM.Ty.int 64)
                            [("for.body54.lr.ph", LeanLLVM.Operand.reg "%st.sroa.15.1485"),
                             ("if.end98", LeanLLVM.Operand.reg "%shr.i348")],
                          LeanLLVM.Instr.binop
                            "%shl56"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%i.2523")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000006#64)),
                          LeanLLVM.Instr.gep
                            "%add.ptr57"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%b")
                            (LeanLLVM.Operand.reg "%shl56"),
                          LeanLLVM.Instr.load
                            "%73"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr57"),
                          LeanLLVM.Instr.gep
                            "%add.ptr61"
                            (LeanLLVM.Ty.int 8)
                            (LeanLLVM.Operand.reg "%add.ptr57")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.load
                            "%74"
                            (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64))
                            (LeanLLVM.Operand.reg "%add.ptr61"),]

/-- The environment after the phi run and the two loads. -/
def fb54Env1 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%74", .vec 4 64 v.w74),
         ("%add.ptr61", .ptr v.addPtr61),
         ("%73", .vec 4 64 v.w73),
         ("%add.ptr57", .ptr v.addPtr57),
         ("%shl56", .int 64 v.shl56)]
    (cells [("%st.sroa.15.2517", .int 64 v.st15),
            ("%st.sroa.9.2518", .int 64 v.st9),
            ("%st.sroa.0.2519", .int 64 v.st0),
            ("%prev_ascii.1520", .int 32 v.prevAscii),
            ("%u8k.1521", .vec 4 64 v.u8k),
            ("%ascii.1522", .vec 4 64 v.ascii),
            ("%i.2523", .int 64 v.i),
            ("%prevS.2524", .int 64 v.prevS)] env)

/-- **The fused loop's first segment.**  The eight phis select the carried
values off the incoming edge, the shifted index addresses the block's row, and
the two `<4 x i64>` loads read its two words. -/
theorem for_body54_seg1 (env : Env) (s : State) (p : String)
    (op1 op2 op3 op4 op5 op6 op7 op8 : Operand)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat)
    (hpre : s.pre = some p)
    (hinc1 : phiIncoming p
      [("for.body54.lr.ph", .reg "%prevS.1491"), ("if.end98", .reg "%shr85")]
      = some op1)
    (hop1 : evalOperand (stateAt env s) op1 = some (.int 64 prevS))
    (hinc2 : phiIncoming p
      [("for.body54.lr.ph", .reg "%i.1"), ("if.end98", .reg "%inc100")]
      = some op2)
    (hop2 : evalOperand (stateAt env s) op2 = some (.int 64 i))
    (hinc3 : phiIncoming p
      [("for.body54.lr.ph", .reg "%ascii.0"), ("if.end98", .reg "%or.i282")]
      = some op3)
    (hop3 : evalOperand (stateAt env s) op3 = some (.vec 4 64 ascii))
    (hinc4 : phiIncoming p
      [("for.body54.lr.ph", .reg "%u8k.0"), ("if.end98", .reg "%u8k.2")]
      = some op4)
    (hop4 : evalOperand (stateAt env s) op4 = some (.vec 4 64 u8k))
    (hinc5 : phiIncoming p
      [("for.body54.lr.ph", .reg "%prev_ascii.0"), ("if.end98", .reg "%75")]
      = some op5)
    (hop5 : evalOperand (stateAt env s) op5 = some (.int 32 prevAscii))
    (hinc6 : phiIncoming p
      [("for.body54.lr.ph", .reg "%st.sroa.0.1489"),
        ("if.end98", .reg "%shr.i.i325")] = some op6)
    (hop6 : evalOperand (stateAt env s) op6 = some (.int 64 st0))
    (hinc7 : phiIncoming p
      [("for.body54.lr.ph", .reg "%st.sroa.9.1487"),
        ("if.end98", .reg "%conv13.i.i324")] = some op7)
    (hop7 : evalOperand (stateAt env s) op7 = some (.int 64 st9))
    (hinc8 : phiIncoming p
      [("for.body54.lr.ph", .reg "%st.sroa.15.1485"),
        ("if.end98", .reg "%shr.i348")] = some op8)
    (hop8 : evalOperand (stateAt env s) op8 = some (.int 64 st15))
    (hb : lookupName env "%b" = some (.ptr b))
    (hshl63 : ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat < 2 ^ 63)
    (hread73 : readBytes s.mem
      (b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat) 32
      = some bs73)
    (hread74 : readBytes s.mem
      ((b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat)
        + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs74) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg1 (stateAt env s) =
      some (stateAt (fb54Env1 env v) s) := by
  intro v
  unfold fb54Env1
  rw [show forBody54Seg1
      = forBody54Phis.map PhiSpec.instr ++ forBody54Seg1Tail from rfl]
  rw [denoteCode_phiRun (calls := s1BlocksCalls) (s := stateAt env s) (p := p)
    (specs := forBody54Phis) (vs := forBody54PhiCells v)
    (rest := forBody54Seg1Tail) hpre
    (PhiSelects.cons hinc1 hop1
      (PhiSelects.cons hinc2 hop2
        (PhiSelects.cons hinc3 hop3
          (PhiSelects.cons hinc4 hop4
            (PhiSelects.cons hinc5 hop5
              (PhiSelects.cons hinc6 hop6
                (PhiSelects.cons hinc7 hop7
                  (PhiSelects.cons hinc8 hop8 PhiSelects.nil))))))))
    (by rfl)]
  rw [stateAt_bindAll_runCells]
  unfold forBody54Seg1Tail
  block_eval_b

/-- The loop's second segment: the byte-wise disjunction of the two words, the
probe's zero test over it, and its union with the carried ASCII word
(instructions 13-15). -/
def forBody54Seg2 : List Instr :=
[LeanLLVM.Instr.binopVec
                            "%or.i283"
                            (LeanLLVM.BinOp.or)
                            4
                            64
                            (LeanLLVM.Operand.reg "%74")
                            (LeanLLVM.Operand.reg "%73"),
                          LeanLLVM.Instr.call
                            "%75"
                            (LeanLLVM.Ty.int 32)
                            "llvm.x86.avx.ptestz.256"
                            [(LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64),
                               LeanLLVM.Operand.reg "%or.i283"),
                             (LeanLLVM.Ty.vec 4 (LeanLLVM.Ty.int 64),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.splat 4 64 0x8080808080808080#64))],
                          LeanLLVM.Instr.binopVec
                            "%or.i282"
                            (LeanLLVM.BinOp.or)
                            4
                            64
                            (LeanLLVM.Operand.reg "%or.i283")
                            (LeanLLVM.Operand.reg "%ascii.1522")]

/-- The environment after the probe and the ASCII word's update. -/
def fb54Env2 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%or.i282", .vec 4 64 (fb54Or (fb54Or v.w74 v.w73) v.ascii)),
         ("%75", .int 32 (fb54Probe (fb54Or v.w74 v.w73))),
         ("%or.i283", .vec 4 64 (fb54Or v.w74 v.w73))] (fb54Env1 env v)

/-- `%or.i283`: the lane-wise disjunction of the two loaded words. -/
theorem forBody54_or283 (env : Env) (s : State) (a b : List (BitVec 64))
    (ha : lookupName env "%74" = some (.vec 4 64 a))
    (hb : lookupName env "%73" = some (.vec 4 64 b))
    (halen : a.length = 4) (hblen : b.length = 4) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.binopVec "%or.i283" .or 4 64 (.reg "%74") (.reg "%73") :: is)
        (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%or.i283", .vec 4 64 (fb54Or a b)) :: env) s) := by
  unfold fb54Or
  rw [denoteCode_binopVec s1BlocksCalls env s "%or.i283" .or 4 64
      (.reg "%74") (.reg "%73")
      (va := .vec 4 64 a) (vb := .vec 4 64 b)
      (l1 := a) (l2 := b)
      (ls := List.zipWith (fun x y => x ||| y) a b)
      (BlockEval.evalOperand_reg_of env s "%74" (.vec 4 64 a) ha)
      (BlockEval.evalOperand_reg_of env s "%73" (.vec 4 64 b) hb)
      (vecLanes_self halen) (vecLanes_self hblen)
      (binopLanes_zipWith .or (fun x y => x ||| y) (fun x y => rfl) a b
        (by rw [halen, hblen]))]

/-- `%75`: the probe's zero test over the joined words. -/
theorem forBody54_probe (env : Env) (s : State) (a : List (BitVec 64))
    (h : lookupName env "%or.i283" = some (.vec 4 64 a)) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.call "%75" (.int 32) "llvm.x86.avx.ptestz.256"
          [(.vec 4 (.int 64), .reg "%or.i283"),
           (.vec 4 (.int 64), .imm (.splat 4 64 0x8080808080808080#64))] :: is)
        (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%75", .int 32 (fb54Probe a)) :: env) s) := by
  unfold fb54Probe
  rw [denoteCode_ptestz_b _ s "%75" (.reg "%or.i283")
      (.imm (.splat 4 64 0x8080808080808080#64))
      (a := a) (b := List.replicate 4 0x8080808080808080#64)
      (BlockEval.evalOperand_reg_of env s "%or.i283" (.vec 4 64 a) h)
      (by simp only [evalOperand, Const.toValue]) _]

/-- `%or.i282`: the join's union with the carried ASCII word. -/
theorem forBody54_or282 (env : Env) (s : State) (a c : List (BitVec 64))
    (ha : lookupName env "%or.i283" = some (.vec 4 64 a))
    (hc : lookupName env "%ascii.1522" = some (.vec 4 64 c))
    (halen : a.length = 4) (hclen : c.length = 4) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.binopVec "%or.i282" .or 4 64 (.reg "%or.i283") (.reg "%ascii.1522")
          :: is)
        (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%or.i282", .vec 4 64 (fb54Or a c)) :: env) s) := by
  unfold fb54Or
  rw [denoteCode_binopVec s1BlocksCalls env s "%or.i282" .or 4 64
      (.reg "%or.i283") (.reg "%ascii.1522")
      (va := .vec 4 64 a) (vb := .vec 4 64 c)
      (l1 := a) (l2 := c)
      (ls := List.zipWith (fun x y => x ||| y) a c)
      (BlockEval.evalOperand_reg_of env s "%or.i283" (.vec 4 64 a) ha)
      (BlockEval.evalOperand_reg_of env s "%ascii.1522" (.vec 4 64 c) hc)
      (vecLanes_self halen) (vecLanes_self hclen)
      (binopLanes_zipWith .or (fun x y => x ||| y) (fun x y => rfl) a c
        (by rw [halen, hclen]))]

/-- **The fused loop's second segment.**  The two words' lane-wise disjunction
is the probe's operand; the probe's word and the carried ASCII update are the
next iteration's phi inputs. -/
theorem for_body54_seg2 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat)
    (h73len : (unpackLanes 64 4 (bytesToNat bs73)).length = 4)
    (h74len : (unpackLanes 64 4 (bytesToNat bs74)).length = 4)
    (hascii : ascii.length = 4) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg2 (stateAt (fb54Env1 env v) s) =
      some (stateAt (fb54Env2 env v) s) := by
  intro v
  unfold forBody54Seg2 fb54Env2
  rw [forBody54_or283 (fb54Env1 env v) s v.w74 v.w73
      (by simp only [fb54Env1, cells]; block_lk_cons)
      (by simp only [fb54Env1, cells]; block_lk_cons)
      h74len h73len]
  rw [forBody54_probe
      (("%or.i283", .vec 4 64 (fb54Or v.w74 v.w73)) :: fb54Env1 env v) s
      (fb54Or v.w74 v.w73) (lookupName_cons_self _ _ _)]
  rw [forBody54_or282
      (("%75", .int 32 (fb54Probe (fb54Or v.w74 v.w73))) ::
        (("%or.i283", .vec 4 64 (fb54Or v.w74 v.w73)) :: fb54Env1 env v)) s
      (fb54Or v.w74 v.w73) v.ascii
      (by rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self])
      (by simp only [fb54Env1, cells]; block_lk_cons)
      (by have h1 : v.w74.length = 4 := h74len
          have h2 : v.w73.length = 4 := h73len
          simp [fb54Or, List.length_zipWith, h1, h2]) hascii]
  rfl

/-- The loop's third segment: the two loaded words' byte views, their
sixty-four-lane join with the quote compare, and the escape mask's two halves
(instructions 16-29). -/
def forBody54Seg3 : List Instr :=
[LeanLLVM.Instr.vecBitcast "%76" 4 64 32 8 (LeanLLVM.Operand.reg "%73"),
                          LeanLLVM.Instr.vecBitcast "%77" 4 64 32 8 (LeanLLVM.Operand.reg "%74"),
                          LeanLLVM.Instr.shuffleVec
                            "%78"
                            4
                            64
                            (LeanLLVM.Operand.reg "%73")
                            (LeanLLVM.Operand.reg "%74")
                            [0, 1, 2, 3, 4, 5, 6, 7],
                          LeanLLVM.Instr.vecBitcast "%79" 8 64 64 8 (LeanLLVM.Operand.reg "%78"),
                          LeanLLVM.Instr.icmpVec
                            "%80"
                            (LeanLLVM.IPred.eq)
                            64
                            8
                            (LeanLLVM.Operand.reg "%79")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 64 8 0x22#8)),
                          LeanLLVM.Instr.bitcastMask "%or.i297" 64 (LeanLLVM.Operand.reg "%80"),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i39.i298"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%76")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x5c#8)),
                          LeanLLVM.Instr.bitcastMask "%81" 32 (LeanLLVM.Operand.reg "%cmp.i39.i298"),
                          LeanLLVM.Instr.zext "%conv9.i299" 32 64 (LeanLLVM.Operand.reg "%81"),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i.i300"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%77")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x5c#8)),
                          LeanLLVM.Instr.bitcastMask "%82" 32 (LeanLLVM.Operand.reg "%cmp.i.i300"),
                          LeanLLVM.Instr.zext "%conv12.i301" 32 64 (LeanLLVM.Operand.reg "%82"),
                          LeanLLVM.Instr.binop
                            "%shl13.i302"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%conv12.i301")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.binop
                            "%or14.i303"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%shl13.i302")
                            (LeanLLVM.Operand.reg "%conv9.i299")]

/-- The environment after the byte views, the quote compare and the escape
masks. -/
def fb54Env3 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%or14.i303", .int 64 v.or14),
         ("%shl13.i302", .int 64 v.shl13),
         ("%conv12.i301", .int 64 v.conv12),
         ("%82", .int 32 v.mask82),
         ("%cmp.i.i300", .vec 32 1 v.cmpii),
         ("%conv9.i299", .int 64 v.conv9),
         ("%81", .int 32 v.mask81),
         ("%cmp.i39.i298", .vec 32 1 v.cmp39),
         ("%or.i297", .int 64 v.or297),
         ("%80", .vec 64 1 v.cmp8),
         ("%79", .vec 64 8 v.joinBytes),
         ("%78", .vec 8 64 v.join),
         ("%77", .vec 32 8 v.byte74),
         ("%76", .vec 32 8 v.byte73)] (fb54Env2 env v)

/-- **The fused loop's third segment.**  The bytes of both words are compared
with the quote and the escape byte, and the two masks are packed into the
escape word the arms read. -/
theorem for_body54_seg3 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat)
    (h73 : (unpackLanes 64 4 (bytesToNat bs73)).length = 4)
    (h74 : (unpackLanes 64 4 (bytesToNat bs74)).length = 4) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg3 (stateAt (fb54Env2 env v) s) =
      some (stateAt (fb54Env3 env v) s) := by
  intro v
  unfold forBody54Seg3 fb54Env2 fb54Env3
  block_eval_b

/-- The loop's fourth segment: the DFA's carried-state arithmetic, the byte-class
carry, the escape word's negated mask and the state's two new words
(instructions 30-51). -/
def forBody54Seg4 : List Instr :=
[LeanLLVM.Instr.binop
                            "%and.i.i305"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%st.sroa.0.2519")
                            (LeanLLVM.Operand.reg "%st.sroa.9.2518"),
                          LeanLLVM.Instr.binop
                            "%shl.i.i306"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%or14.i303")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
                          LeanLLVM.Instr.binop
                            "%not.i.i307"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%shl.i.i306")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and1.i.i308"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or14.i303")
                            (LeanLLVM.Operand.reg "%not.i.i307"),
                          LeanLLVM.Instr.binop
                            "%xor.i.i309"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%and.i.i305")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x5555555555555555#64)),
                          LeanLLVM.Instr.binop
                            "%and2.i.i310"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and1.i.i308")
                            (LeanLLVM.Operand.reg "%xor.i.i309"),
                          LeanLLVM.Instr.binop
                            "%xor3.i.i311"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%and2.i.i310")
                            (LeanLLVM.Operand.reg "%and1.i.i308"),
                          LeanLLVM.Instr.binop
                            "%not4.i.i312"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%or14.i303")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%add.i.i313"
                            (LeanLLVM.BinOp.add)
                            64
                            (LeanLLVM.Operand.reg "%and2.i.i310")
                            (LeanLLVM.Operand.reg "%or14.i303"),
                          LeanLLVM.Instr.binop
                            "%add5.i.i314"
                            (LeanLLVM.BinOp.add)
                            64
                            (LeanLLVM.Operand.reg "%xor3.i.i311")
                            (LeanLLVM.Operand.reg "%or14.i303"),
                          LeanLLVM.Instr.binop
                            "%and6.i.i315"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%not4.i.i312")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xaaaaaaaaaaaaaaaa#64)),
                          LeanLLVM.Instr.binop
                            "%and7.i.i316"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and6.i.i315")
                            (LeanLLVM.Operand.reg "%add.i.i313"),
                          LeanLLVM.Instr.binop
                            "%and8.i.i317"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%not4.i.i312")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x5555555555555555#64)),
                          LeanLLVM.Instr.binop
                            "%and9.i.i318"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and8.i.i317")
                            (LeanLLVM.Operand.reg "%add5.i.i314"),
                          LeanLLVM.Instr.binop
                            "%and11.i.i320"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and.i.i305")
                            (LeanLLVM.Operand.reg "%not4.i.i312"),
                          LeanLLVM.Instr.binop
                            "%or.i.i321"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%and7.i.i316")
                            (LeanLLVM.Operand.reg "%and11.i.i320"),
                          LeanLLVM.Instr.binop
                            "%or12.i.i322"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%or.i.i321")
                            (LeanLLVM.Operand.reg "%and9.i.i318"),
                          LeanLLVM.Instr.icmp
                            "%cmp.i45.i323"
                            (LeanLLVM.IPred.ult)
                            64
                            (LeanLLVM.Operand.reg "%add5.i.i314")
                            (LeanLLVM.Operand.reg "%or14.i303"),
                          LeanLLVM.Instr.zext "%conv13.i.i324" 1 64 (LeanLLVM.Operand.reg "%cmp.i45.i323"),
                          LeanLLVM.Instr.binop
                            "%shr.i.i325"
                            (LeanLLVM.BinOp.lshr)
                            64
                            (LeanLLVM.Operand.reg "%conv12.i301")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000001f#64)),
                          LeanLLVM.Instr.binop
                            "%not.i326"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%or12.i.i322")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and.i327"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or.i297")
                            (LeanLLVM.Operand.reg "%not.i326")]

/-- The environment after the state arithmetic and the escape word. -/
def fb54Env4 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%and.i327", .int 64 v.andI),
         ("%not.i326", .int 64 v.notI),
         ("%shr.i.i325", .int 64 v.shrII),
         ("%conv13.i.i324", .int 64 v.conv13II),
         ("%cmp.i45.i323", .int 1 v.cmp45),
         ("%or12.i.i322", .int 64 v.or12II),
         ("%or.i.i321", .int 64 v.orII),
         ("%and11.i.i320", .int 64 v.and11II),
         ("%and9.i.i318", .int 64 v.and9II),
         ("%and8.i.i317", .int 64 v.and8II),
         ("%and7.i.i316", .int 64 v.and7II),
         ("%and6.i.i315", .int 64 v.and6II),
         ("%add5.i.i314", .int 64 v.add5II),
         ("%add.i.i313", .int 64 v.addII),
         ("%not4.i.i312", .int 64 v.not4II),
         ("%xor3.i.i311", .int 64 v.xor3II),
         ("%and2.i.i310", .int 64 v.and2II),
         ("%xor.i.i309", .int 64 v.xorII),
         ("%and1.i.i308", .int 64 v.and1II),
         ("%not.i.i307", .int 64 v.notII),
         ("%shl.i.i306", .int 64 v.shlII),
         ("%and.i.i305", .int 64 v.andII)] (fb54Env3 env v)

/-- **The fused loop's fourth segment.**  The DFA's state update runs on the two
masks the previous segment packed; the escape word's negated mask is the byte
class's carry-in for the next iteration. -/
theorem for_body54_seg4 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg4 (stateAt (fb54Env3 env v) s) =
      some (stateAt (fb54Env4 env v) s) := by
  intro v
  unfold forBody54Seg4 fb54Env3 fb54Env4
  block_eval_b

/-- The loop's fifth segment: the first loaded word's byte class — the table
lookup on the high nibbles, its word masked against the low-nibble lookup, and
the class byte's zero test (instructions 52-63). -/
def forBody54Seg5 : List Instr :=
[LeanLLVM.Instr.vecBitcast "%83" 4 64 16 16 (LeanLLVM.Operand.reg "%73"),
                          LeanLLVM.Instr.binopVec
                            "%84"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%83")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.binopVec
                            "%85"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%76")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%86"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                               LeanLLVM.Operand.imm
                                 (LeanLLVM.Const.vector 8 forBodyTableA)),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.reg "%85")],
                          LeanLLVM.Instr.vecBitcast "%87" 16 16 32 8 (LeanLLVM.Operand.reg "%84"),
                          LeanLLVM.Instr.binopVec
                            "%88"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%87")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%89"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                               LeanLLVM.Operand.imm
                                 (LeanLLVM.Const.vector 8 forBodyTableB)),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.reg "%88")],
                          LeanLLVM.Instr.binopVec
                            "%and.i2326.i.i328"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%89")
                            (LeanLLVM.Operand.reg "%86"),
                          LeanLLVM.Instr.binopVec
                            "%90"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i2326.i.i328")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x3f#8)),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i21.i.i329"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%90")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x00#8)),
                          LeanLLVM.Instr.bitcastMask "%91" 32 (LeanLLVM.Operand.reg "%cmp.i21.i.i329"),
                          LeanLLVM.Instr.binop
                            "%not.i46.i330"
                            (LeanLLVM.BinOp.xor)
                            32
                            (LeanLLVM.Operand.reg "%91")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32))]

/-- The environment after the first byte class. -/
def fb54Env5 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%not.i46.i330", .int 32 v.not46),
         ("%91", .int 32 v.mask91),
         ("%cmp.i21.i.i329", .vec 32 1 v.cmp21),
         ("%90", .vec 32 8 v.and90),
         ("%and.i2326.i.i328", .vec 32 8 v.andClass1),
         ("%89", .vec 32 8 v.shuf89),
         ("%88", .vec 32 8 v.low88),
         ("%87", .vec 32 8 v.byte87),
         ("%86", .vec 32 8 v.shuf86),
         ("%85", .vec 32 8 v.low85),
         ("%84", .vec 16 16 v.shr84),
         ("%83", .vec 16 16 v.half83)] (fb54Env4 env v)

/-- **The fused loop's fifth segment.**  The first word's bytes take the two
nibble lookups, and the class byte's zero test marks the ASCII bytes. -/
theorem for_body54_seg5 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg5 (stateAt (fb54Env4 env v) s) =
      some (stateAt (fb54Env5 env v) s) := by
  intro v
  unfold forBody54Seg5 fb54Env4 fb54Env5
  block_eval_b

/-- The loop's sixth segment: the second loaded word's byte class, through the
class byte's zero test (instructions 64-75). -/
def forBody54Seg6 : List Instr :=
[LeanLLVM.Instr.vecBitcast "%92" 4 64 16 16 (LeanLLVM.Operand.reg "%74"),
                          LeanLLVM.Instr.binopVec
                            "%93"
                            (LeanLLVM.BinOp.lshr)
                            16
                            16
                            (LeanLLVM.Operand.reg "%92")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 16 16 0x0004#16)),
                          LeanLLVM.Instr.binopVec
                            "%94"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%77")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%95"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                               LeanLLVM.Operand.imm
                                 (LeanLLVM.Const.vector 8 forBodyTableA)),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.reg "%94")],
                          LeanLLVM.Instr.vecBitcast "%96" 16 16 32 8 (LeanLLVM.Operand.reg "%93"),
                          LeanLLVM.Instr.binopVec
                            "%97"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%96")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x0f#8)),
                          LeanLLVM.Instr.call
                            "%98"
                            (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8))
                            "llvm.x86.avx2.pshuf.b"
                            [(LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                               LeanLLVM.Operand.imm
                                 (LeanLLVM.Const.vector 8 forBodyTableB)),
                             (LeanLLVM.Ty.vec 32 (LeanLLVM.Ty.int 8),
                              LeanLLVM.Operand.reg "%97")],
                          LeanLLVM.Instr.binopVec
                            "%and.i2326.i47.i332"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%98")
                            (LeanLLVM.Operand.reg "%95"),
                          LeanLLVM.Instr.binopVec
                            "%99"
                            (LeanLLVM.BinOp.and)
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i2326.i47.i332")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x3f#8)),
                          LeanLLVM.Instr.icmpVec
                            "%cmp.i21.i48.i333"
                            (LeanLLVM.IPred.eq)
                            32
                            8
                            (LeanLLVM.Operand.reg "%99")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 32 8 0x00#8)),
                          LeanLLVM.Instr.bitcastMask "%100" 32 (LeanLLVM.Operand.reg "%cmp.i21.i48.i333"),
                          LeanLLVM.Instr.binop
                            "%not.i49.i334"
                            (LeanLLVM.BinOp.xor)
                            32
                            (LeanLLVM.Operand.reg "%100")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32))]

/-- The environment after the second byte class. -/
def fb54Env6 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%not.i49.i334", .int 32 v.not49),
         ("%100", .int 32 v.mask100),
         ("%cmp.i21.i48.i333", .vec 32 1 v.cmp48),
         ("%99", .vec 32 8 v.and99),
         ("%and.i2326.i47.i332", .vec 32 8 v.andClass2),
         ("%98", .vec 32 8 v.shuf98),
         ("%97", .vec 32 8 v.low97),
         ("%96", .vec 32 8 v.byte96),
         ("%95", .vec 32 8 v.shuf95),
         ("%94", .vec 32 8 v.low94),
         ("%93", .vec 16 16 v.shr93),
         ("%92", .vec 16 16 v.half92)] (fb54Env5 env v)

/-- **The fused loop's sixth segment.**  The second word's bytes take the same
two nibble lookups, so the two class words are the pair the state reads. -/
theorem for_body54_seg6 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg6 (stateAt (fb54Env5 env v) s) =
      some (stateAt (fb54Env6 env v) s) := by
  intro v
  unfold forBody54Seg6 fb54Env5 fb54Env6
  block_eval_b

/-- The loop's seventh segment: the two class words packed into the DFA's input
word and tested against zero, and the row's sixty-four-lane byte join
(instructions 76-82). -/
def forBody54Seg7 : List Instr :=
[LeanLLVM.Instr.zext "%conv16.i336" 32 64 (LeanLLVM.Operand.reg "%not.i46.i330"),
                          LeanLLVM.Instr.zext "%conv17.i337" 32 64 (LeanLLVM.Operand.reg "%not.i49.i334"),
                          LeanLLVM.Instr.binop
                            "%shl18.i338"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%conv17.i337")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000020#64)),
                          LeanLLVM.Instr.binop
                            "%or19.i339"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%shl18.i338")
                            (LeanLLVM.Operand.reg "%conv16.i336"),
                          LeanLLVM.Instr.shuffleVec
                            "%101"
                            32
                            8
                            (LeanLLVM.Operand.reg "%and.i2326.i.i328")
                            (LeanLLVM.Operand.reg "%and.i2326.i47.i332")
                            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
                             25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
                             48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
                          LeanLLVM.Instr.icmpVec
                            "%102"
                            (LeanLLVM.IPred.eq)
                            64
                            8
                            (LeanLLVM.Operand.reg "%101")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 64 8 0x00#8)),
                          LeanLLVM.Instr.bitcastMask "%or23.i343" 64 (LeanLLVM.Operand.reg "%102")]

/-- The environment after the packed class word and the zero test. -/
def fb54Env7 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%or23.i343", .int 64 v.or23),
         ("%102", .vec 64 1 v.cmp30),
         ("%101", .vec 64 8 v.join64),
         ("%or19.i339", .int 64 v.or19),
         ("%shl18.i338", .int 64 v.shl18),
         ("%conv17.i337", .int 64 v.conv17),
         ("%conv16.i336", .int 64 v.conv16)] (fb54Env6 env v)

/-- **The fused loop's seventh segment.**  The two class words pack into the
DFA's input word, and their sixty-four-lane join is the zero test the state
reads. -/
theorem for_body54_seg7 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg7 (stateAt (fb54Env6 env v) s) =
      some (stateAt (fb54Env7 env v) s) := by
  intro v
  unfold forBody54Seg7 fb54Env6 fb54Env7
  block_eval_b

/-- `%vecinit1.i.i.i344`: the state word inserted at lane zero of a zero pair. -/
theorem forBody54_vecinit (env : Env) (s : State) (x : BitVec 64)
    (h : lookupName env "%and.i327" = some (.int 64 x)) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.insertelement "%vecinit1.i.i.i344" 2 64
          (.imm (.splat 2 64 0x0000000000000000#64)) (.reg "%and.i327")
          (.imm (.int 64 0x0000000000000000#64)) :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%vecinit1.i.i.i344",
          .vec 2 64 [BitVec.ofNat 64 x.toNat, 0x0000000000000000#64]) :: env) s) := by
  rw [denoteCode_insertelement (calls := s1BlocksCalls) (env := env) (s := s)
    (d := "%vecinit1.i.i.i344") (n := 2) (w := 64)
    (v := .imm (.splat 2 64 0x0000000000000000#64)) (elt := .reg "%and.i327")
    (idx := .imm (.int 64 0x0000000000000000#64))
    (vv := .vec 2 64 (List.replicate 2 0x0000000000000000#64))
    (lanes := List.replicate 2 0x0000000000000000#64)
    (ev := .int 64 x) (x := x.toNat) (wi := 64) (k := 0x0000000000000000#64)
    (hv := by simp [evalOperand, Const.toValue])
    (hl := vecLanes_self (by simp))
    (helt := evalOperand_reg_of env s "%and.i327" (.int 64 x) h)
    (hx := rfl) (hi := rfl) (hk := by decide)]
  rfl

/-- `%103`: the carry-less product of the written lane against all ones. -/
theorem forBody54_pclmul (env : Env) (s : State) (a : BitVec 64)
    (h : lookupName env "%vecinit1.i.i.i344"
      = some (.vec 2 64 [a, 0x0000000000000000#64])) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.call "%103" (.vec 2 (.int 64)) "llvm.x86.pclmulqdq"
          [(.vec 2 (.int 64), .reg "%vecinit1.i.i.i344"),
           (.vec 2 (.int 64),
             .imm (.vector 64 [0xffffffffffffffff#64, 0x0000000000000000#64])),
           (.int 8, .imm (.int 8 0x00#8))] :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%103",
          .vec 2 64 [Pclmul.clmul a (BitVec.allOnes 64),
            0x0000000000000000#64]) :: env) s) := by
  exact denoteCode_pclmul_b env s "%vecinit1.i.i.i344" "%103"
    (a0 := a) (a1 := 0x0000000000000000#64)
    (evalOperand_reg_of env s "%vecinit1.i.i.i344"
      (.vec 2 64 [a, 0x0000000000000000#64]) h) is

/-- `%vecext.i.i.i345`: lane zero of the product, which is the product itself. -/
theorem forBody54_vecext (env : Env) (s : State) (a : BitVec 64)
    (h : lookupName env "%103" = some (.vec 2 64 [a, 0x0000000000000000#64])) (is : List Instr) :
    denoteCode s1BlocksCalls
        (.extractelement "%vecext.i.i.i345" 2 64 (.reg "%103")
          (.imm (.int 64 0x0000000000000000#64)) :: is) (stateAt env s) =
      denoteCode s1BlocksCalls is
        (stateAt (("%vecext.i.i.i345", .int 64 a) :: env) s) := by
  exact denoteCode_extractelement (calls := s1BlocksCalls) (env := env) (s := s)
    (d := "%vecext.i.i.i345") (n := 2) (w := 64) (v := .reg "%103")
    (idx := .imm (.int 64 0x0000000000000000#64))
    (vv := .vec 2 64 [a, 0x0000000000000000#64])
    (lanes := [a, 0x0000000000000000#64]) (wi := 64)
    (k := 0x0000000000000000#64) (x := a)
    (hv := evalOperand_reg_of env s "%103" (.vec 2 64 [a, 0x0000000000000000#64]) h)
    (hl := vecLanes_self (by simp)) (hi := rfl) (hx := by simp) is

/-- The block steps, with the three lane-shape steps of the state word ahead of
the generic battery so their lane lists come out named. -/
macro "fb54_step" : tactic => `(tactic|
  (first
   | rw [forBody54_vecinit _ _ _ ?_ _]
   | rw [forBody54_pclmul _ _ _ ?_ _]
   | rw [forBody54_vecext _ _ _ ?_ _]
   | block_step_b
   | rw [denoteCode_and_reg_w _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_select_bit_reg_imm_w _ _ _ _ _ _ _ ?_ ?_ _]))

/-- A segment's chain, closed by the block's close. -/
macro "fb54_eval" : tactic => `(tactic|
  (repeat fb54_step
   block_close_v))

/-- The loop's eighth segment: the state's carry-less product, its shift, the
negated carry and the successor's two words (instructions 83-99). -/
def forBody54Seg8 : List Instr :=
[LeanLLVM.Instr.insertelement
                            "%vecinit1.i.i.i344"
                            2
                            64
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.splat 2 64 0x0000000000000000#64))
                            (LeanLLVM.Operand.reg "%and.i327")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                          LeanLLVM.Instr.call
                            "%103"
                            (LeanLLVM.Ty.vec 2 (LeanLLVM.Ty.int 64))
                            "llvm.x86.pclmulqdq"
                            [(LeanLLVM.Ty.vec 2 (LeanLLVM.Ty.int 64), LeanLLVM.Operand.reg "%vecinit1.i.i.i344"),
                             (LeanLLVM.Ty.vec 2 (LeanLLVM.Ty.int 64),
                              LeanLLVM.Operand.imm
                                (LeanLLVM.Const.vector 64 [0xffffffffffffffff#64, 0x0000000000000000#64])),
                             (LeanLLVM.Ty.int 8, LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x00#8))],
                          LeanLLVM.Instr.extractelement
                            "%vecext.i.i.i345"
                            2
                            64
                            (LeanLLVM.Operand.reg "%103")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                          LeanLLVM.Instr.binop
                            "%xor.i347"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%vecext.i.i.i345")
                            (LeanLLVM.Operand.reg "%st.sroa.15.2517"),
                          LeanLLVM.Instr.binop
                            "%shr.i348"
                            (LeanLLVM.BinOp.ashr)
                            64
                            (LeanLLVM.Operand.reg "%xor.i347")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000003f#64)),
                          LeanLLVM.Instr.binop
                            "%not74"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%xor.i347")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%104"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%and.i327")
                            (LeanLLVM.Operand.reg "%xor.i347"),
                          LeanLLVM.Instr.binop
                            "%105"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%104")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and75"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or23.i343")
                            (LeanLLVM.Operand.reg "%105"),
                          LeanLLVM.Instr.binop
                            "%and78"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%or19.i339")
                            (LeanLLVM.Operand.reg "%not74"),
                          LeanLLVM.Instr.binop
                            "%shl80"
                            (LeanLLVM.BinOp.shl)
                            64
                            (LeanLLVM.Operand.reg "%and75")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
                          LeanLLVM.Instr.binop
                            "%or81"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%shl80")
                            (LeanLLVM.Operand.reg "%prevS.2524"),
                          LeanLLVM.Instr.binop
                            "%not82"
                            (LeanLLVM.BinOp.xor)
                            64
                            (LeanLLVM.Operand.reg "%or81")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
                          LeanLLVM.Instr.binop
                            "%and83"
                            (LeanLLVM.BinOp.and)
                            64
                            (LeanLLVM.Operand.reg "%and75")
                            (LeanLLVM.Operand.reg "%not82"),
                          LeanLLVM.Instr.binop
                            "%106"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%and78")
                            (LeanLLVM.Operand.reg "%and83"),
                          LeanLLVM.Instr.binop
                            "%or84"
                            (LeanLLVM.BinOp.or)
                            64
                            (LeanLLVM.Operand.reg "%106")
                            (LeanLLVM.Operand.reg "%and.i327"),
                          LeanLLVM.Instr.binop
                            "%shr85"
                            (LeanLLVM.BinOp.lshr)
                            64
                            (LeanLLVM.Operand.reg "%and75")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000003f#64))]

/-- The environment after the state's and the successor's words. -/
def fb54Env8 (env : Env) (v : ForBody54Values) : Env :=
  cells [("%shr85", .int 64 v.shr85),
         ("%or84", .int 64 v.or84),
         ("%106", .int 64 v.v106),
         ("%and83", .int 64 v.and83),
         ("%not82", .int 64 v.not82),
         ("%or81", .int 64 v.or81),
         ("%shl80", .int 64 v.shl80),
         ("%and78", .int 64 v.and78),
         ("%and75", .int 64 v.and75),
         ("%105", .int 64 v.v105),
         ("%104", .int 64 v.v104),
         ("%not74", .int 64 v.not74),
         ("%shr.i348", .int 64 v.shrI),
         ("%xor.i347", .int 64 v.xorI),
         ("%vecext.i.i.i345", .int 64 v.vecext),
         ("%103", .vec 2 64 v.pclmul),
         ("%vecinit1.i.i.i344", .vec 2 64 v.vecinit)] (fb54Env7 env v)

/-- **The fused loop's eighth segment.**  The state's written lane takes the
carry-less product, and the two masks pack the successor's carried words. -/
theorem for_body54_seg8 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    denoteCode s1BlocksCalls forBody54Seg8 (stateAt (fb54Env7 env v) s) =
      some (stateAt (fb54Env8 env v) s) := by
  intro v
  unfold forBody54Seg8 fb54Env7 fb54Env8
  fb54_eval

/-- The escape decision's `select` at `i1`: the gate picks the escape bit, or a
zero when the gate is clear. -/
def fb54Select (gate x : BitVec 1) : BitVec 1 := if gate = 1 then x else 0

/-- The loop's ninth segment: the emitted word's store at the row's slot and the
escape decision (instructions 100-105). -/
def forBody54Seg9 : List Instr :=
[LeanLLVM.Instr.gep
                            "%arrayidx86"
                            (LeanLLVM.Ty.int 64)
                            (LeanLLVM.Operand.reg "%ent")
                            (LeanLLVM.Operand.reg "%i.2523"),
                          LeanLLVM.Instr.store
                            (LeanLLVM.Ty.int 64)
                            (LeanLLVM.Operand.reg "%or84")
                            (LeanLLVM.Operand.reg "%arrayidx86"),
                          LeanLLVM.Instr.icmp
                            "%tobool88"
                            (LeanLLVM.IPred.ne)
                            32
                            (LeanLLVM.Operand.reg "%75")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32)),
                          LeanLLVM.Instr.icmp
                            "%tobool89"
                            (LeanLLVM.IPred.ne)
                            32
                            (LeanLLVM.Operand.reg "%prev_ascii.1520")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32)),
                          LeanLLVM.Instr.binop
                            "%107"
                            (LeanLLVM.BinOp.and)
                            1
                            (LeanLLVM.Operand.reg "%tobool89")
                            (LeanLLVM.Operand.reg "%tobool88"),
                          LeanLLVM.Instr.select
                            "%or.cond189"
                            (LeanLLVM.Ty.int 1)
                            (LeanLLVM.Operand.reg "%tobool87")
                            (LeanLLVM.Operand.reg "%107")
                            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 1 0x0#1))]

/-- The environment after the store and the escape decision.  The store leaves
no cell, so the index it wrote through is the last one the segment adds before
the decision's cells. -/
def fb54Env9 (env : Env) (v : ForBody54Values) (gate : BitVec 1) : Env :=
  cells [("%or.cond189", .int 1 (fb54Select gate v.v107)),
         ("%107", .int 1 v.v107),
         ("%tobool89", .int 1 v.tobool89),
         ("%tobool88", .int 1 v.tobool88),
         ("%arrayidx86", .ptr v.arrayidx)] (fb54Env8 env v)

/-- **The fused loop's ninth segment.**  The emitted word is written at the
row's slot, and the escape decision is the gate's conjunction with the probe's
and the carried byte's non-zero tests. -/
theorem for_body54_seg9 (env : Env) (s : State)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat) (gate : BitVec 1) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    lookupName (fb54Env8 env v) "%ent" = some (.ptr ent) →
    (i.signExtend 64).toNat < 2 ^ 63 →
    lookupName (fb54Env8 env v) "%tobool87" = some (.int 1 gate) →
    denoteCode s1BlocksCalls forBody54Seg9 (stateAt (fb54Env8 env v) s) =
      some (stateAt (fb54Env9 env v gate)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or84.toNat 8) }) := by
  intro v hent hi63 hgate
  unfold forBody54Seg9 fb54Env9 fb54Select
  fb54_eval

/-- The block's instruction list, split at the nine segment boundaries. -/
theorem for_body54Instrs_split :
    for_body54Instrs =
      forBody54Seg1 ++ (forBody54Seg2 ++ (forBody54Seg3 ++ (forBody54Seg4 ++
        (forBody54Seg5 ++ (forBody54Seg6 ++ (forBody54Seg7 ++
          (forBody54Seg8 ++ forBody54Seg9))))))) := rfl

/-- **The fused loop's run.**  The nine segments compose: the phis and the two
loads hand their environment to the probe, which hands its own to the byte
class, whose class words are the DFA's input; the last segment stores the
emitted word and takes the escape decision. -/
theorem for_body54_denote (env : Env) (s : State) (p : String)
    (op1 op2 op3 op4 op5 op6 op7 op8 : Operand)
    (prevS i : BitVec 64) (ascii u8k : List (BitVec 64))
    (prevAscii : BitVec 32) (st0 st9 st15 : BitVec 64)
    (bs73 bs74 : List UInt8) (b ent : Nat) (gate : BitVec 1)
    (hpre : s.pre = some p)
    (hinc1 : phiIncoming p
      [("for.body54.lr.ph", .reg "%prevS.1491"), ("if.end98", .reg "%shr85")]
      = some op1)
    (hop1 : evalOperand (stateAt env s) op1 = some (.int 64 prevS))
    (hinc2 : phiIncoming p
      [("for.body54.lr.ph", .reg "%i.1"), ("if.end98", .reg "%inc100")]
      = some op2)
    (hop2 : evalOperand (stateAt env s) op2 = some (.int 64 i))
    (hinc3 : phiIncoming p
      [("for.body54.lr.ph", .reg "%ascii.0"), ("if.end98", .reg "%or.i282")]
      = some op3)
    (hop3 : evalOperand (stateAt env s) op3 = some (.vec 4 64 ascii))
    (hinc4 : phiIncoming p
      [("for.body54.lr.ph", .reg "%u8k.0"), ("if.end98", .reg "%u8k.2")]
      = some op4)
    (hop4 : evalOperand (stateAt env s) op4 = some (.vec 4 64 u8k))
    (hinc5 : phiIncoming p
      [("for.body54.lr.ph", .reg "%prev_ascii.0"), ("if.end98", .reg "%75")]
      = some op5)
    (hop5 : evalOperand (stateAt env s) op5 = some (.int 32 prevAscii))
    (hinc6 : phiIncoming p
      [("for.body54.lr.ph", .reg "%st.sroa.0.1489"),
        ("if.end98", .reg "%shr.i.i325")] = some op6)
    (hop6 : evalOperand (stateAt env s) op6 = some (.int 64 st0))
    (hinc7 : phiIncoming p
      [("for.body54.lr.ph", .reg "%st.sroa.9.1487"),
        ("if.end98", .reg "%conv13.i.i324")] = some op7)
    (hop7 : evalOperand (stateAt env s) op7 = some (.int 64 st9))
    (hinc8 : phiIncoming p
      [("for.body54.lr.ph", .reg "%st.sroa.15.1485"),
        ("if.end98", .reg "%shr.i348")] = some op8)
    (hop8 : evalOperand (stateAt env s) op8 = some (.int 64 st15))
    (hb : lookupName env "%b" = some (.ptr b))
    (hshl63 : ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat < 2 ^ 63)
    (hread73 : readBytes s.mem
      (b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat) 32
      = some bs73)
    (hread74 : readBytes s.mem
      ((b + ((i <<< (0x0000000000000006#64).toNat).signExtend 64).toNat)
        + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs74)
    (h73len : (unpackLanes 64 4 (bytesToNat bs73)).length = 4)
    (h74len : (unpackLanes 64 4 (bytesToNat bs74)).length = 4)
    (hascii : ascii.length = 4) :
    let v := forBody54Values prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent
    lookupName (fb54Env8 env v) "%ent" = some (.ptr ent) →
    (i.signExtend 64).toNat < 2 ^ 63 →
    lookupName (fb54Env8 env v) "%tobool87" = some (.int 1 gate) →
    denoteCode s1BlocksCalls for_body54Instrs (stateAt env s) =
      some (stateAt (fb54Env9 env v gate)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or84.toNat 8) }) := by
  intro v hent hi63 hgate
  have h1 := for_body54_seg1 env s p op1 op2 op3 op4 op5 op6 op7 op8
    prevS i ascii u8k prevAscii st0 st9 st15 bs73 bs74 b ent hpre
    hinc1 hop1 hinc2 hop2 hinc3 hop3 hinc4 hop4 hinc5 hop5 hinc6 hop6
    hinc7 hop7 hinc8 hop8 hb hshl63 hread73 hread74
  have h2 := for_body54_seg2 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent h73len h74len hascii
  have h3 := for_body54_seg3 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent h73len h74len
  have h4 := for_body54_seg4 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent
  have h5 := for_body54_seg5 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent
  have h6 := for_body54_seg6 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent
  have h7 := for_body54_seg7 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent
  have h8 := for_body54_seg8 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent
  have h9 := for_body54_seg9 env s prevS i ascii u8k prevAscii st0 st9 st15
    bs73 bs74 b ent gate hent hi63 hgate
  calc denoteCode s1BlocksCalls for_body54Instrs (stateAt env s)
      = denoteCode s1BlocksCalls
          (forBody54Seg1 ++ (forBody54Seg2 ++ (forBody54Seg3 ++ (forBody54Seg4 ++
            (forBody54Seg5 ++ (forBody54Seg6 ++ (forBody54Seg7 ++
              (forBody54Seg8 ++ forBody54Seg9)))))))) (stateAt env s) := by
        rw [for_body54Instrs_split]
    _ = denoteCode s1BlocksCalls
          (forBody54Seg2 ++ (forBody54Seg3 ++ (forBody54Seg4 ++
            (forBody54Seg5 ++ (forBody54Seg6 ++ (forBody54Seg7 ++
              (forBody54Seg8 ++ forBody54Seg9)))))))
          (stateAt (fb54Env1 env v) s) := denoteCode_append_apply h1 (by rfl)
    _ = denoteCode s1BlocksCalls
          (forBody54Seg3 ++ (forBody54Seg4 ++ (forBody54Seg5 ++
            (forBody54Seg6 ++ (forBody54Seg7 ++
              (forBody54Seg8 ++ forBody54Seg9))))))
          (stateAt (fb54Env2 env v) s) := denoteCode_append_apply h2 (by rfl)
    _ = denoteCode s1BlocksCalls
          (forBody54Seg4 ++ (forBody54Seg5 ++ (forBody54Seg6 ++
            (forBody54Seg7 ++ (forBody54Seg8 ++ forBody54Seg9)))))
          (stateAt (fb54Env3 env v) s) := denoteCode_append_apply h3 (by rfl)
    _ = denoteCode s1BlocksCalls
          (forBody54Seg5 ++ (forBody54Seg6 ++ (forBody54Seg7 ++
            (forBody54Seg8 ++ forBody54Seg9))))
          (stateAt (fb54Env4 env v) s) := denoteCode_append_apply h4 (by rfl)
    _ = denoteCode s1BlocksCalls
          (forBody54Seg6 ++ (forBody54Seg7 ++ (forBody54Seg8 ++ forBody54Seg9)))
          (stateAt (fb54Env5 env v) s) := denoteCode_append_apply h5 (by rfl)
    _ = denoteCode s1BlocksCalls
          (forBody54Seg7 ++ (forBody54Seg8 ++ forBody54Seg9))
          (stateAt (fb54Env6 env v) s) := denoteCode_append_apply h6 (by rfl)
    _ = denoteCode s1BlocksCalls (forBody54Seg8 ++ forBody54Seg9)
          (stateAt (fb54Env7 env v) s) := denoteCode_append_apply h7 (by rfl)
    _ = denoteCode s1BlocksCalls forBody54Seg9
          (stateAt (fb54Env8 env v) s) := denoteCode_append_apply h8 (by rfl)
    _ = some (stateAt (fb54Env9 env v gate)
          { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or84.toNat 8) }) := h9

/-! ### The fused loop's two exits

The terminator is the escape decision: `%or.cond189` is the gate's conjunction
with the probe's and the carried byte's non-zero tests, so the run leaves for
`if.end93` when it is set and for `if.then90` when it is clear. -/

/-- **The fused loop's step past the escape arm.**  The decision is set: the
class word's high bit survives the masks, so `if.end93` packs it. -/
theorem for_body54_step_end (env : Env) (s : State) (v : ForBody54Values)
    (gate : BitVec 1)
    (hpc : s.pc = "for.body54")
    (hbit : lookupName (fb54Env9 env v gate) "%or.cond189" = some (.int 1 1))
    (hout : denoteCode s1BlocksCalls for_body54Instrs (stateAt env s) =
      some (stateAt (fb54Env9 env v gate)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or84.toNat 8) })) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (fb54Env9 env v gate)
        { s with
          pc := "if.end93",
          pre := some "for.body54",
          mem := writeBytes s.mem v.arrayidx (natToBytes v.or84.toNat 8) }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_body54Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_body54
  rw [step_at hfind hout]
  rw [show for_body54Block.term = for_body54Term from rfl]
  simp only [for_body54Term]
  rw [execTerm_condbr_true
    (BlockEval.evalOperand_reg_of _ _ _ _ hbit) rfl]
  simp only [stateAt, hpc]

/-- **The fused loop's step into the escape arm.**  The decision is clear: the
block is the first with a high bit, and `if.then90` runs the escape list. -/
theorem for_body54_step_escape (env : Env) (s : State) (v : ForBody54Values)
    (gate : BitVec 1)
    (hpc : s.pc = "for.body54")
    (hbit : lookupName (fb54Env9 env v gate) "%or.cond189" = some (.int 1 0))
    (hout : denoteCode s1BlocksCalls for_body54Instrs (stateAt env s) =
      some (stateAt (fb54Env9 env v gate)
        { s with mem := writeBytes s.mem v.arrayidx (natToBytes v.or84.toNat 8) })) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (fb54Env9 env v gate)
        { s with
          pc := "if.then90",
          pre := some "for.body54",
          mem := writeBytes s.mem v.arrayidx (natToBytes v.or84.toNat 8) }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some for_body54Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_for_body54
  rw [step_at hfind hout]
  rw [show for_body54Block.term = for_body54Term from rfl]
  simp only [for_body54Term]
  rw [execTerm_condbr_false
    (BlockEval.evalOperand_reg_of _ _ _ _ hbit) rfl]
  simp only [stateAt, hpc]

/-- The store's `%ent`, read beneath the loop's own cells: the block never
rebinds it, so it is still the preheader's pointer at the store. -/
theorem lookupName_fb54Env8_ent (env : Env) (v : ForBody54Values) {ent : Nat}
    (h : lookupName env "%ent" = some (.ptr ent)) :
    lookupName (fb54Env8 env v) "%ent" = some (.ptr ent) := by
  unfold fb54Env8 fb54Env7 fb54Env6 fb54Env5 fb54Env4 fb54Env3 fb54Env2 fb54Env1
  simp only [cells]
  block_lk_cons

/-- The decision's gate bit, read beneath the loop's own cells: the preheader's
`%tobool87` is still the select's condition. -/
theorem lookupName_fb54Env8_tobool87 (env : Env) (v : ForBody54Values)
    {gate : BitVec 1} (h : lookupName env "%tobool87" = some (.int 1 gate)) :
    lookupName (fb54Env8 env v) "%tobool87" = some (.int 1 gate) := by
  unfold fb54Env8 fb54Env7 fb54Env6 fb54Env5 fb54Env4 fb54Env3 fb54Env2 fb54Env1
  simp only [cells]
  block_lk_cons

/-! ### The join's edge into the fused loop

`if.end50`'s eight phis are the preheader's incoming cells.  Each phi name is a
cell the join wrote, read directly from the join's environment; the registers
the preheader and the body read beneath them — `%b`, `%ent`, `%arm`, `%conv` —
ride through the join's nine cells and the preheader's three.

The first pass enters with `%prev_ascii.0` zero, so the carried-byte test is
clear, the probe's conjunction is zero, and the escape decision is clear: the
pass leaves for `if.then90`.  The decision's set form is stated for the iterations
that enter from `if.end98` with a non-zero carried byte. -/

/-- The shift register, as the join writes it. -/
theorem lookupName_ifEnd50Out_prevS (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr) "%prevS.1491"
      = some (.int 64 shr17) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- The successor index, as the join writes it. -/
theorem lookupName_ifEnd50Out_i (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr) "%i.1"
      = some (.int 64 inc49) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- The carried state mask, as the join writes it. -/
theorem lookupName_ifEnd50Out_ascii (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr) "%ascii.0"
      = some (.vec 4 64 or284) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- The carried accumulator, as the join writes it. -/
theorem lookupName_ifEnd50Out_u8k (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr) "%u8k.0"
      = some (.vec 4 64 oii) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- The carried byte, as the join writes it: the edge enters the fused loop at
zero. -/
theorem lookupName_ifEnd50Out_prevAscii (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr) "%prev_ascii.0"
      = some (.int 32 0) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- The third carried word, as the join writes it. -/
theorem lookupName_ifEnd50Out_st15 (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr)
        "%st.sroa.15.1485" = some (.int 64 st15) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- The second carried word, as the join writes it. -/
theorem lookupName_ifEnd50Out_st9 (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr)
        "%st.sroa.9.1487" = some (.int 64 st9) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- The first carried word, as the join writes it. -/
theorem lookupName_ifEnd50Out_st0 (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr)
        "%st.sroa.0.1489" = some (.int 64 st0) := by
  simp only [ifEnd50Out, cells]
  block_lk_cons

/-- A register read through the join's nine cells to the environment beneath
them. -/
theorem lookupName_ifEnd50Out_of (env : Env) (shr17 st0 st9 st15 : BitVec 64)
    (oii or284 : List (BitVec 64)) (inc49 shr : BitVec 64) {n : String} {val : Value}
    (h : lookupName env n = some val)
    (h1 : "%cmp52516" ≠ n) (h2 : "%i.1" ≠ n) (h3 : "%ascii.0" ≠ n)
    (h4 : "%u8k.0" ≠ n) (h5 : "%prev_ascii.0" ≠ n) (h6 : "%st.sroa.15.1485" ≠ n)
    (h7 : "%st.sroa.9.1487" ≠ n) (h8 : "%st.sroa.0.1489" ≠ n)
    (h9 : "%prevS.1491" ≠ n) :
    lookupName (ifEnd50Out env shr17 st0 st9 st15 oii or284 inc49 shr) n = some val := by
  simp only [ifEnd50Out, cells]
  rw [lookupName_cons_ne _ _ h1, lookupName_cons_ne _ _ h2, lookupName_cons_ne _ _ h3,
    lookupName_cons_ne _ _ h4, lookupName_cons_ne _ _ h5, lookupName_cons_ne _ _ h6,
    lookupName_cons_ne _ _ h7, lookupName_cons_ne _ _ h8, lookupName_cons_ne _ _ h9]
  exact h

/-- The page's entry environment: the join's cells over the hand-off's. -/
abbrev fb54PageEnv (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) : Env :=
  ifEnd50Out (ifThen38Out (asciiHandoffEnv env c v) v38)
    v.shr17 v.shrII v.conv13II v.shrI v38.or291 v38.or284 v38.inc49 c.shr

/-- `%b` through the hand-off's class test, the pass's body and the latch. -/
theorem lookupName_asciiHandoffOut_b (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {b : Nat} (h : lookupName env "%b" = some (.ptr b)) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%b" = some (.ptr b) := by
  have hInc : lookupName (forIncEnv env c.i c.shr) "%b" = some (.ptr b) :=
    lookupName_forIncEnv_of env c.i c.shr h (by decide) (by decide)
  have hBody : lookupName (forBodyOut (forIncEnv env c.i c.shr) v) "%b"
      = some (.ptr b) := by
    handoff_lk
  have hEnd : lookupName (asciiHandoffEnv env c v) "%b" = some (.ptr b) :=
    lookupName_ifEndEnv_of _ _ _ hBody (by decide) (by decide) (by decide)
  ift_lk

/-- `%ent` through the hand-off's class test, the pass's body and the latch. -/
theorem lookupName_asciiHandoffOut_ent (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {ent : Nat} (h : lookupName env "%ent" = some (.ptr ent)) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%ent" = some (.ptr ent) := by
  have hInc : lookupName (forIncEnv env c.i c.shr) "%ent" = some (.ptr ent) :=
    lookupName_forIncEnv_of env c.i c.shr h (by decide) (by decide)
  have hBody : lookupName (forBodyOut (forIncEnv env c.i c.shr) v) "%ent"
      = some (.ptr ent) := by
    handoff_lk
  have hEnd : lookupName (asciiHandoffEnv env c v) "%ent" = some (.ptr ent) :=
    lookupName_ifEndEnv_of _ _ _ hBody (by decide) (by decide) (by decide)
  ift_lk

/-- `%arm` through the hand-off's class test, the pass's body and the latch. -/
theorem lookupName_asciiHandoffOut_arm (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {arm : BitVec 64}
    (h : lookupName env "%arm" = some (.int 64 arm)) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%arm"
      = some (.int 64 arm) := by
  have hInc : lookupName (forIncEnv env c.i c.shr) "%arm" = some (.int 64 arm) :=
    lookupName_forIncEnv_of env c.i c.shr h (by decide) (by decide)
  have hBody : lookupName (forBodyOut (forIncEnv env c.i c.shr) v) "%arm"
      = some (.int 64 arm) := by
    handoff_lk
  have hEnd : lookupName (asciiHandoffEnv env c v) "%arm" = some (.int 64 arm) :=
    lookupName_ifEndEnv_of _ _ _ hBody (by decide) (by decide) (by decide)
  ift_lk

/-- `%conv` through the hand-off's class test, the pass's body and the latch. -/
theorem lookupName_asciiHandoffOut_conv (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {conv : BitVec 32}
    (h : lookupName env "%conv" = some (.int 32 conv)) :
    lookupName (ifThen38Out (asciiHandoffEnv env c v) v38) "%conv"
      = some (.int 32 conv) := by
  have hInc : lookupName (forIncEnv env c.i c.shr) "%conv" = some (.int 32 conv) :=
    lookupName_forIncEnv_of env c.i c.shr h (by decide) (by decide)
  have hBody : lookupName (forBodyOut (forIncEnv env c.i c.shr) v) "%conv"
      = some (.int 32 conv) := by
    handoff_lk
  have hEnd : lookupName (asciiHandoffEnv env c v) "%conv" = some (.int 32 conv) :=
    lookupName_ifEndEnv_of _ _ _ hBody (by decide) (by decide) (by decide)
  ift_lk

/-- `%b` through the join's cells. -/
theorem lookupName_fb54PageEnv_b (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {b : Nat} (h : lookupName env "%b" = some (.ptr b)) :
    lookupName (fb54PageEnv env c v v38) "%b" = some (.ptr b) :=
  lookupName_ifEnd50Out_of _ _ _ _ _ _ _ _ _
    (lookupName_asciiHandoffOut_b env c v v38 h)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `%ent` through the join's cells. -/
theorem lookupName_fb54PageEnv_ent (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {ent : Nat} (h : lookupName env "%ent" = some (.ptr ent)) :
    lookupName (fb54PageEnv env c v v38) "%ent" = some (.ptr ent) :=
  lookupName_ifEnd50Out_of _ _ _ _ _ _ _ _ _
    (lookupName_asciiHandoffOut_ent env c v v38 h)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `%arm` through the join's cells. -/
theorem lookupName_fb54PageEnv_arm (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {arm : BitVec 64}
    (h : lookupName env "%arm" = some (.int 64 arm)) :
    lookupName (fb54PageEnv env c v v38) "%arm" = some (.int 64 arm) :=
  lookupName_ifEnd50Out_of _ _ _ _ _ _ _ _ _
    (lookupName_asciiHandoffOut_arm env c v v38 h)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `%conv` through the join's cells. -/
theorem lookupName_fb54PageEnv_conv (env : Env) (c : AsciiCarry) (v : ForBodyValues)
    (v38 : IfThen38Values) {conv : BitVec 32}
    (h : lookupName env "%conv" = some (.int 32 conv)) :
    lookupName (fb54PageEnv env c v v38) "%conv" = some (.int 32 conv) :=
  lookupName_ifEnd50Out_of _ _ _ _ _ _ _ _ _
    (lookupName_asciiHandoffOut_conv env c v v38 h)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The terminator's condition cell, as the block's last segment leaves it. -/
theorem lookupName_fb54Env9_cond189 (env : Env) (v : ForBody54Values)
    (gate : BitVec 1) :
    lookupName (fb54Env9 env v gate) "%or.cond189"
      = some (.int 1 (fb54Select gate v.v107)) :=
  lookupName_cons_self _ _ _

/-- The decision taken: a set gate returns the conjunction, and a set conjunction
is set. -/
theorem fb54Select_one (gate x : BitVec 1) (hg : gate = 1) (hx : x = 1) :
    fb54Select gate x = 1 := by
  unfold fb54Select
  rw [hg, if_pos rfl, hx]

/-- The decision's set form, with the conjunction written out: the gate and both
non-zero tests taken. -/
theorem fb54Select_gate_conj_one (gate x89 x88 : BitVec 1)
    (hg : gate = 1) (h89 : x89 = 1) (h88 : x88 = 1) :
    fb54Select gate (x89 &&& x88) = 1 :=
  fb54Select_one gate _ hg (by rw [h89, h88]; rfl)

/-- The decision clear at a clear gate. -/
theorem fb54Select_zero_gate (gate x : BitVec 1) (hg : gate = 0) :
    fb54Select gate x = 0 := by
  unfold fb54Select
  rw [hg]
  exact if_neg (by decide)

/-- The decision clear at a clear conjunction, whatever the gate. -/
theorem fb54Select_zero_conj (gate x : BitVec 1) (hx : x = 0) :
    fb54Select gate x = 0 := by
  rw [hx]
  unfold fb54Select
  split <;> rfl

/-- The first pass's values: the join's cells at the preheader's zero carried
byte. -/
def fb54FirstPassValues (v : ForBodyValues) (v38 : IfThen38Values)
    (bs73 bs74 : List UInt8) (b ent : Nat) : ForBody54Values :=
  forBody54Values v.shr17 v38.inc49 v38.or284 v38.or291 0 v.shrII v.conv13II v.shrI
    bs73 bs74 b ent

/-- The first pass's carried-byte test is clear: the join hands the loop zero. -/
theorem fb54FirstPassValues_tobool89 (v : ForBodyValues) (v38 : IfThen38Values)
    (bs73 bs74 : List UInt8) (b ent : Nat) :
    (fb54FirstPassValues v v38 bs73 bs74 b ent).tobool89 = 0 := by
  unfold fb54FirstPassValues
  show evalICmp .ne (0 : BitVec 32) 0 = 0
  decide

/-- With the carried byte zero the probe's conjunction is zero, whatever the
probe found. -/
theorem fb54FirstPassValues_v107 (v : ForBodyValues) (v38 : IfThen38Values)
    (bs73 bs74 : List UInt8) (b ent : Nat) :
    (fb54FirstPassValues v v38 bs73 bs74 b ent).v107 = 0 := by
  unfold fb54FirstPassValues
  show evalICmp .ne (0 : BitVec 32) 0 &&&
      evalICmp .ne (fb54Probe (fb54Or (unpackLanes 64 4 (bytesToNat bs74))
        (unpackLanes 64 4 (bytesToNat bs73)))) 0 = 0
  have h : evalICmp .ne (0 : BitVec 32) 0 = (0 : BitVec 1) := by decide
  rw [h]
  simp

/-- **The fused loop's first pass, to `if.then90`.**  The preheader's step, then
the body's run from the join's eight cells and the two word reads, then the
body's step at the cleared escape decision: the carried byte is zero, so the
conjunction is zero and the gate cannot set it. -/
theorem for_body54_lr_ph_page (env : Env) (s : State) (c : AsciiCarry)
    (v : ForBodyValues) (v38 : IfThen38Values) (arm : BitVec 64) (conv : BitVec 32)
    (bs73 bs74 : List UInt8) (b ent : Nat)
    (hpc : s.pc = "for.body54.lr.ph")
    (harm : lookupName env "%arm" = some (.int 64 arm))
    (hconv : lookupName env "%conv" = some (.int 32 conv))
    (hb : lookupName env "%b" = some (.ptr b))
    (hent : lookupName env "%ent" = some (.ptr ent))
    (hi63 : (v38.inc49.signExtend 64).toNat < 2 ^ 63)
    (hshl63 : ((v38.inc49 <<< (0x0000000000000006#64).toNat).signExtend 64).toNat
      < 2 ^ 63)
    (hread73 : readBytes s.mem
      (b + ((v38.inc49 <<< (0x0000000000000006#64).toNat).signExtend 64).toNat) 32
      = some bs73)
    (hread74 : readBytes s.mem
      ((b + ((v38.inc49 <<< (0x0000000000000006#64).toNat).signExtend 64).toNat)
        + ((0x0000000000000020#64).signExtend 64).toNat) 32 = some bs74)
    (h73len : (unpackLanes 64 4 (bytesToNat bs73)).length = 4)
    (h74len : (unpackLanes 64 4 (bytesToNat bs74)).length = 4)
    (hascii : v38.or284.length = 4) :
    step s1BlocksCalls s1BlocksFunction (stateAt (fb54PageEnv env c v v38) s) =
      .jump (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" }) ∧
    step s1BlocksCalls s1BlocksFunction
        (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
          { s with pc := "for.body54", pre := some "for.body54.lr.ph" }) =
      .jump (stateAt
        (fb54Env9 (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
          (fb54FirstPassValues v v38 bs73 bs74 b ent) (evalICmp .eq conv 0))
        { s with
          pc := "if.then90",
          pre := some "for.body54",
          mem := writeBytes s.mem (fb54FirstPassValues v v38 bs73 bs74 b ent).arrayidx
            (natToBytes (fb54FirstPassValues v v38 bs73 bs74 b ent).or84.toNat 8) }) := by
  have harm' := lookupName_fb54PageEnv_arm env c v v38 harm
  have hconv' := lookupName_fb54PageEnv_conv env c v v38 hconv
  have hb' : lookupName (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv) "%b"
      = some (.ptr b) :=
    lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_fb54PageEnv_b env c v v38 hb) (by decide) (by decide) (by decide)
  have hent' : lookupName (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv) "%ent"
      = some (.ptr ent) :=
    lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_fb54PageEnv_ent env c v v38 hent) (by decide) (by decide) (by decide)
  have hop1 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%prevS.1491") = some (.int 64 v.shr17) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_prevS _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hop2 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%i.1") = some (.int 64 v38.inc49) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_i _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hop3 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%ascii.0") = some (.vec 4 64 v38.or284) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_ascii _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hop4 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%u8k.0") = some (.vec 4 64 v38.or291) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_u8k _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hop5 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%prev_ascii.0") = some (.int 32 0) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_prevAscii _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hop6 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%st.sroa.0.1489") = some (.int 64 v.shrII) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_st0 _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hop7 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%st.sroa.9.1487") = some (.int 64 v.conv13II) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_st9 _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hop8 : evalOperand
      (stateAt (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        { s with pc := "for.body54", pre := some "for.body54.lr.ph" })
      (.reg "%st.sroa.15.1485") = some (.int 64 v.shrI) :=
    evalOperand_reg_of _ _ _ _ (lookupName_forBody54LrPhEnv_of _ arm conv
      (lookupName_ifEnd50Out_st15 _ _ _ _ _ _ _ _ _)
      (by decide) (by decide) (by decide))
  have hinc1 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%prevS.1491"), ("if.end98", .reg "%shr85")]
      = some (.reg "%prevS.1491") := by simp [phiIncoming]
  have hinc2 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%i.1"), ("if.end98", .reg "%inc100")]
      = some (.reg "%i.1") := by simp [phiIncoming]
  have hinc3 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%ascii.0"), ("if.end98", .reg "%or.i282")]
      = some (.reg "%ascii.0") := by simp [phiIncoming]
  have hinc4 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%u8k.0"), ("if.end98", .reg "%u8k.2")]
      = some (.reg "%u8k.0") := by simp [phiIncoming]
  have hinc5 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%prev_ascii.0"), ("if.end98", .reg "%75")]
      = some (.reg "%prev_ascii.0") := by simp [phiIncoming]
  have hinc6 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%st.sroa.0.1489"),
        ("if.end98", .reg "%shr.i.i325")] = some (.reg "%st.sroa.0.1489") := by
    simp [phiIncoming]
  have hinc7 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%st.sroa.9.1487"),
        ("if.end98", .reg "%conv13.i.i324")] = some (.reg "%st.sroa.9.1487") := by
    simp [phiIncoming]
  have hinc8 : phiIncoming "for.body54.lr.ph"
      [("for.body54.lr.ph", .reg "%st.sroa.15.1485"),
        ("if.end98", .reg "%shr.i348")] = some (.reg "%st.sroa.15.1485") := by
    simp [phiIncoming]
  have hgate : lookupName
      (fb54Env8 (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        (fb54FirstPassValues v v38 bs73 bs74 b ent)) "%tobool87"
      = some (.int 1 (evalICmp .eq conv 0)) :=
    lookupName_fb54Env8_tobool87 _ _
      (lookupName_forBody54LrPhEnv_tobool87 _ arm conv)
  have hent8 : lookupName
      (fb54Env8 (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        (fb54FirstPassValues v v38 bs73 bs74 b ent)) "%ent" = some (.ptr ent) :=
    lookupName_fb54Env8_ent _ _ hent'
  have hbody := for_body54_denote
    (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
    { s with pc := "for.body54", pre := some "for.body54.lr.ph" }
    "for.body54.lr.ph"
    (.reg "%prevS.1491") (.reg "%i.1") (.reg "%ascii.0") (.reg "%u8k.0")
    (.reg "%prev_ascii.0") (.reg "%st.sroa.0.1489") (.reg "%st.sroa.9.1487")
    (.reg "%st.sroa.15.1485")
    v.shr17 v38.inc49 v38.or284 v38.or291 0 v.shrII v.conv13II v.shrI
    bs73 bs74 b ent (evalICmp .eq conv 0) rfl
    hinc1 hop1 hinc2 hop2 hinc3 hop3 hinc4 hop4 hinc5 hop5 hinc6 hop6 hinc7 hop7
    hinc8 hop8 hb' hshl63 hread73 hread74 h73len h74len hascii
  have hbit : lookupName
      (fb54Env9 (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
        (fb54FirstPassValues v v38 bs73 bs74 b ent) (evalICmp .eq conv 0))
      "%or.cond189" = some (.int 1 0) := by
    rw [lookupName_fb54Env9_cond189]
    show some (Value.int 1 (fb54Select (evalICmp .eq conv 0)
      (fb54FirstPassValues v v38 bs73 bs74 b ent).v107)) = some (Value.int 1 0)
    rw [fb54FirstPassValues_v107]
    show some (Value.int 1 (fb54Select (evalICmp .eq conv 0) 0)) = some (Value.int 1 0)
    rw [fb54Select_zero_conj _ _ rfl]
  refine ⟨?_, ?_⟩
  · exact for_body54_lr_ph_step (fb54PageEnv env c v v38) s arm conv hpc harm' hconv'
  · exact for_body54_step_escape
      (forBody54LrPhEnv (fb54PageEnv env c v v38) arm conv)
      { s with pc := "for.body54", pre := some "for.body54.lr.ph" }
      (fb54FirstPassValues v v38 bs73 bs74 b ent) (evalICmp .eq conv 0) rfl hbit
      (hbody hent8 hi63 hgate)

/-! ### `if.then90` — the fused loop's escape arm

The arm reads the six shifted windows the hand-off reads — three below the row's
pointer and three above it — and runs the classifier's class masks on them.  The
two lookups the body already made at `%88` and `%97` supply the low-nibble
controls, so the arm binds only the masks' joins; its two saturating subtracts
give the state word, and the combined mask joins the incoming accumulator at
`%u8k.1521`.

The values are stated once, in `IfThen90Values`; the environment is one cell list
per instruction.  The four proved segments carry the six window loads, the two
class-mask lookups and the subtracts' window values; the two low-table joins and
the accumulator's join are not yet proved, so the arm's whole run is not composed
here. -/

/-- The values `if.then90` binds, one field per destination. -/
structure IfThen90Values where
  addPtrII : Nat
  w41 : List (BitVec 64)
  addPtr3II : Nat
  byte42 : List (BitVec 8)
  addPtr5II : Nat
  byte43 : List (BitVec 8)
  byte44 : List (BitVec 8)
  low45 : List (BitVec 8)
  shuf46 : List (BitVec 8)
  half47 : List (BitVec 16)
  shr48 : List (BitVec 16)
  byte49 : List (BitVec 8)
  low50 : List (BitVec 8)
  shuf51 : List (BitVec 8)
  and1 : List (BitVec 8)
  shufLo1 : List (BitVec 8)
  and2 : List (BitVec 8)
  andHi : List (BitVec 64)
  sat60 : List (BitVec 8)
  sat70 : List (BitVec 8)
  orSat : List (BitVec 8)
  orVec : List (BitVec 64)
  andMask : List (BitVec 64)
  xor1 : List (BitVec 64)
  addPtr4 : Nat
  w57 : List (BitVec 64)
  addPtr3_5 : Nat
  byte58 : List (BitVec 8)
  addPtr5_6 : Nat
  byte59 : List (BitVec 8)
  byte60 : List (BitVec 8)
  low61 : List (BitVec 8)
  shuf62 : List (BitVec 8)
  half63 : List (BitVec 16)
  shr64 : List (BitVec 16)
  byte65 : List (BitVec 8)
  low66 : List (BitVec 8)
  shuf67 : List (BitVec 8)
  and3 : List (BitVec 8)
  shufLo2 : List (BitVec 8)
  and4 : List (BitVec 8)
  andHi2 : List (BitVec 64)
  sat60b : List (BitVec 8)
  sat70b : List (BitVec 8)
  orSat2 : List (BitVec 8)
  orVec2 : List (BitVec 64)
  andMask2 : List (BitVec 64)
  xor2 : List (BitVec 64)
  or132 : List (BitVec 64)
  or281 : List (BitVec 64)

/-- The arm's computation, from the row's pointer, the two low-nibble controls
the body left, the carried accumulator and the six loaded windows. -/
def ifThen90Values (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    IfThen90Values :=
  let addPtrII := a - 1
  let w41 := unpackLanes 64 4 (bytesToNat bs41)
  let addPtr3II := a - 2
  let byte42 := bs42.map fun b => BitVec.ofNat 8 b.toNat
  let addPtr5II := a - 3
  let byte43 := bs43.map fun b => BitVec.ofNat 8 b.toNat
  let byte44 := bitcastVecLanes 8 32 w41
  let low45 := byte44.map fun x => x &&& 0x0f#8
  let shuf46 := pshufbLanes ifThen38TableHi low45
  let half47 := bitcastVecLanes 16 16 w41
  let shr48 := half47.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let byte49 := bitcastVecLanes 8 32 shr48
  let low50 := byte49.map fun x => x &&& 0x0f#8
  let shuf51 := pshufbLanes ifThen38TableMid low50
  let and1 := List.zipWith (fun x y => x &&& y) shuf51 shuf46
  let shufLo1 := pshufbLanes ifThen38TableLo low88
  let and2 := List.zipWith (fun x y => x &&& y) and1 shufLo1
  let andHi := bitcastVecLanes 64 4 and2
  let sat60 := List.zipWith BitLanes.subsSat byte42 (List.replicate 32 0x60#8)
  let sat70 := List.zipWith BitLanes.subsSat byte43 (List.replicate 32 0x70#8)
  let orSat := List.zipWith (fun x y => x ||| y) sat70 sat60
  let orVec := bitcastVecLanes 64 4 orSat
  let andMask := orVec.map fun x => x &&& 0x8080808080808080#64
  let xor1 := List.zipWith (fun x y => x ^^^ y) andMask andHi
  let addPtr4 := a + ((0x000000000000001f#64).signExtend 64).toNat
  let w57 := unpackLanes 64 4 (bytesToNat bs57)
  let addPtr3_5 := a + ((0x000000000000001e#64).signExtend 64).toNat
  let byte58 := bs58.map fun b => BitVec.ofNat 8 b.toNat
  let addPtr5_6 := a + ((0x000000000000001d#64).signExtend 64).toNat
  let byte59 := bs59.map fun b => BitVec.ofNat 8 b.toNat
  let byte60 := bitcastVecLanes 8 32 w57
  let low61 := byte60.map fun x => x &&& 0x0f#8
  let shuf62 := pshufbLanes ifThen38TableHi low61
  let half63 := bitcastVecLanes 16 16 w57
  let shr64 := half63.map fun x : BitVec 16 => x >>> (0x0004#16).toNat
  let byte65 := bitcastVecLanes 8 32 shr64
  let low66 := byte65.map fun x => x &&& 0x0f#8
  let shuf67 := pshufbLanes ifThen38TableMid low66
  let and3 := List.zipWith (fun x y => x &&& y) shuf67 shuf62
  let shufLo2 := pshufbLanes ifThen38TableLo low97
  let and4 := List.zipWith (fun x y => x &&& y) and3 shufLo2
  let andHi2 := bitcastVecLanes 64 4 and4
  let sat60b := List.zipWith BitLanes.subsSat byte58 (List.replicate 32 0x60#8)
  let sat70b := List.zipWith BitLanes.subsSat byte59 (List.replicate 32 0x70#8)
  let orSat2 := List.zipWith (fun x y => x ||| y) sat70b sat60b
  let orVec2 := bitcastVecLanes 64 4 orSat2
  let andMask2 := orVec2.map fun x => x &&& 0x8080808080808080#64
  let xor2 := List.zipWith (fun x y => x ^^^ y) andMask2 andHi2
  let or132 := List.zipWith (fun x y => x ||| y) xor1 xor2
  let or281 := List.zipWith (fun x y => x ||| y) or132 u8k
  { addPtrII, w41, addPtr3II, byte42, addPtr5II, byte43, byte44, low45, shuf46,
    half47, shr48, byte49, low50, shuf51, and1, shufLo1, and2, andHi, sat60,
    sat70, orSat, orVec, andMask, xor1, addPtr4, w57, addPtr3_5, byte58,
    addPtr5_6, byte59, byte60, low61, shuf62, half63, shr64, byte65, low66,
    shuf67, and3, shufLo2, and4, andHi2, sat60b, sat70b, orSat2, orVec2,
    andMask2, xor2, or132, or281 }

/-- The environment after the three windows below the pointer. -/
def ift90Env1 (env : Env) (v : IfThen90Values) : Env :=
  cells [("%110", .vec 32 8 v.byte43),
         ("%add.ptr5.i.i351", .ptr v.addPtr5II),
         ("%109", .vec 32 8 v.byte42),
         ("%add.ptr3.i.i350", .ptr v.addPtr3II),
         ("%108", .vec 4 64 v.w41),
         ("%add.ptr.i.i349", .ptr v.addPtrII)] env

/-- The environment after the first window's two table lookups and their join. -/
def ift90Env2 (env : Env) (v : IfThen90Values) : Env :=
  cells [("%and.i3741.i.i352", .vec 32 8 v.and1),
         ("%118", .vec 32 8 v.shuf51),
         ("%117", .vec 32 8 v.low50),
         ("%116", .vec 32 8 v.byte49),
         ("%115", .vec 16 16 v.shr48),
         ("%114", .vec 16 16 v.half47),
         ("%113", .vec 32 8 v.shuf46),
         ("%112", .vec 32 8 v.low45),
         ("%111", .vec 32 8 v.byte44)] (ift90Env1 env v)

/-- The environment after the low-table join, the first window's subtracts and
their high-bit mask. -/
def ift90Env3 (env : Env) (v : IfThen90Values) : Env :=
  cells [("%xor.i.i.i360", .vec 4 64 v.xor1),
         ("%and.i.i.i359", .vec 4 64 v.andMask),
         ("%or.i.i.i358", .vec 4 64 v.orVec),
         ("%or.i43.i.i357", .vec 32 8 v.orSat),
         ("%elt.sat.i.i.i356", .vec 32 8 v.sat70),
         ("%elt.sat.i40.i.i355", .vec 32 8 v.sat60),
         ("%and.i35.i.i354", .vec 4 64 v.andHi),
         ("%and.i3542.i.i353", .vec 32 8 v.and2),
         ("%119", .vec 32 8 v.shufLo1)] (ift90Env2 env v)

/-- The environment after the three windows above the pointer are loaded. -/
def ift90Env4 (env : Env) (v : IfThen90Values) : Env :=
  cells [("%122", .vec 32 8 v.byte59),
         ("%add.ptr5.i6.i363", .ptr v.addPtr5_6),
         ("%121", .vec 32 8 v.byte58),
         ("%add.ptr3.i5.i362", .ptr v.addPtr3_5),
         ("%120", .vec 4 64 v.w57),
         ("%add.ptr.i4.i361", .ptr v.addPtr4)] (ift90Env3 env v)

/-- The environment after the second window's two table lookups and their
join. -/
def ift90Env5 (env : Env) (v : IfThen90Values) : Env :=
  cells [("%and.i3741.i7.i364", .vec 32 8 v.and3),
         ("%130", .vec 32 8 v.shuf67),
         ("%129", .vec 32 8 v.low66),
         ("%128", .vec 32 8 v.byte65),
         ("%127", .vec 16 16 v.shr64),
         ("%126", .vec 16 16 v.half63),
         ("%125", .vec 32 8 v.shuf62),
         ("%124", .vec 32 8 v.low61),
         ("%123", .vec 32 8 v.byte60)] (ift90Env4 env v)

/-- The environment after the second low-table join, the second window's
subtracts, the two state masks and the accumulator's join. -/
def ift90Env6 (env : Env) (v : IfThen90Values) : Env :=
  cells [("%or.i281", .vec 4 64 v.or281),
         ("%132", .vec 4 64 v.or132),
         ("%xor.i.i15.i372", .vec 4 64 v.xor2),
         ("%and.i.i14.i371", .vec 4 64 v.andMask2),
         ("%or.i.i13.i370", .vec 4 64 v.orVec2),
         ("%or.i43.i12.i369", .vec 32 8 v.orSat2),
         ("%elt.sat.i.i11.i368", .vec 32 8 v.sat70b),
         ("%elt.sat.i40.i10.i367", .vec 32 8 v.sat60b),
         ("%and.i35.i9.i366", .vec 4 64 v.andHi2),
         ("%and.i3542.i8.i365", .vec 32 8 v.and4),
         ("%131", .vec 32 8 v.shufLo2)] (ift90Env5 env v)

/-- `if.then90`'s environment: everything the arm binds. -/
def ifThen90Out (env : Env) (v : IfThen90Values) : Env := ift90Env6 env v

/-- `if.then90`'s run at its six segment boundaries: the three windows below the
pointer, the first window's class masks, the row's low table joins and state
mask, the three windows above the pointer, the second window's class masks, and
the second low-table join through the accumulator's word. -/
def ifThen90Seg1 : List Instr := if_then90Instrs.take 6
def ifThen90Seg2 : List Instr := (if_then90Instrs.drop 6).take 9
def ifThen90Seg3 : List Instr := (if_then90Instrs.drop 15).take 9
def ifThen90Seg4 : List Instr := (if_then90Instrs.drop 24).take 6
def ifThen90Seg5 : List Instr := (if_then90Instrs.drop 30).take 9
def ifThen90Seg6 : List Instr := (if_then90Instrs.drop 39).take 11

/-! ### `if.then90`'s lane-list lengths

Each stored vector's lane count is structural from the loaded window or the
carried control it was shuffled with, so these projections close from the two
controls' and the four byte windows' lengths. -/

/-- The first window's class-mask join. -/
theorem ifThen90Values_and1_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).and1.length = 32 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, JsonS1MasksSteps.pshufbLanes_length,
    List.length_zipWith, List.length_map]

/-- The first control's low-table lookup. -/
theorem ifThen90Values_shufLo1_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h88 : low88.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).shufLo1.length = 32 := by
  simp [ifThen90Values, JsonS1MasksSteps.pshufbLanes_length, h88]

/-- The first window's join with the low-table lookup. -/
theorem ifThen90Values_and2_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h88 : low88.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).and2.length = 32 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, JsonS1MasksSteps.pshufbLanes_length,
    List.length_zipWith, List.length_map, h88]

/-- The first window's `- 0x60` subtract. -/
theorem ifThen90Values_sat60_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h42 : bs42.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).sat60.length = 32 := by
  simp [ifThen90Values, List.length_zipWith, List.length_map, h42]

/-- The first window's `- 0x70` subtract. -/
theorem ifThen90Values_sat70_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h43 : bs43.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).sat70.length = 32 := by
  simp [ifThen90Values, List.length_zipWith, List.length_map, h43]

/-- The two subtracts' union. -/
theorem ifThen90Values_orSat_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h42 : bs42.length = 32) (h43 : bs43.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).orSat.length = 32 := by
  simp [ifThen90Values, List.length_zipWith, List.length_map, h42, h43]

/-- The first window's class-window bitcast. -/
theorem ifThen90Values_andHi_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).andHi.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_zipWith,
    List.length_map, List.length_replicate]

/-- The subtracts' union's bitcast. -/
theorem ifThen90Values_orVec_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).orVec.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_map, List.length_replicate]

/-- The first window's high-bit mask. -/
theorem ifThen90Values_andMask_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).andMask.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_map, List.length_replicate]

/-- The first window's state word. -/
theorem ifThen90Values_xor1_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).xor1.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_zipWith,
    List.length_map, List.length_replicate]

/-- The second window's class-mask join. -/
theorem ifThen90Values_and3_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).and3.length = 32 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, JsonS1MasksSteps.pshufbLanes_length,
    List.length_zipWith, List.length_map]

/-- The second control's low-table lookup. -/
theorem ifThen90Values_shufLo2_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h97 : low97.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).shufLo2.length = 32 := by
  simp [ifThen90Values, JsonS1MasksSteps.pshufbLanes_length, h97]

/-- The second window's join with the low-table lookup. -/
theorem ifThen90Values_and4_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h97 : low97.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).and4.length = 32 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, JsonS1MasksSteps.pshufbLanes_length,
    List.length_zipWith, List.length_map, h97]

/-- The second window's `- 0x60` subtract. -/
theorem ifThen90Values_sat60b_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h58 : bs58.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).sat60b.length = 32 := by
  simp [ifThen90Values, List.length_zipWith, List.length_map, h58]

/-- The second window's `- 0x70` subtract. -/
theorem ifThen90Values_sat70b_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h59 : bs59.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).sat70b.length = 32 := by
  simp [ifThen90Values, List.length_zipWith, List.length_map, h59]

/-- The second window's subtracts' union. -/
theorem ifThen90Values_orSat2_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h58 : bs58.length = 32) (h59 : bs59.length = 32) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).orSat2.length = 32 := by
  simp [ifThen90Values, List.length_zipWith, List.length_map, h58, h59]

/-- The second window's class-window bitcast. -/
theorem ifThen90Values_andHi2_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).andHi2.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_zipWith,
    List.length_map, List.length_replicate]

/-- The second window's subtracts' bitcast. -/
theorem ifThen90Values_orVec2_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).orVec2.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_map, List.length_replicate]

/-- The second window's high-bit mask. -/
theorem ifThen90Values_andMask2_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).andMask2.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_map, List.length_replicate]

/-- The second window's state word. -/
theorem ifThen90Values_xor2_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).xor2.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_zipWith,
    List.length_map, List.length_replicate]

/-- The two state words' union. -/
theorem ifThen90Values_or132_length (a : Nat) (low88 low97 : List (BitVec 8))
    (u8k : List (BitVec 64)) (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    (ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59).or132.length = 4 := by
  simp [ifThen90Values, bitcastVecLanes, unpackLanes_length, List.length_zipWith,
    List.length_map, List.length_replicate]

/-- `%add.ptr57` through the third segment's entry cells. -/
theorem lookupName_ift90Env3_addptr57 (env : Env) (v : IfThen90Values) {a : Nat}
    (h : lookupName env "%add.ptr57" = some (.ptr a)) :
    lookupName (ift90Env3 env v) "%add.ptr57" = some (.ptr a) := by
  unfold ift90Env3 ift90Env2 ift90Env1
  simp only [cells]
  block_lk_cons

/-- **`if.then90`'s first segment.**  The row's `-1` word and the `-2` and `-3`
byte windows. -/
theorem if_then90_seg1 (env : Env) (s : State) (a : Nat)
    (low88 low97 : List (BitVec 8)) (u8k : List (BitVec 64))
    (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hadd : lookupName env "%add.ptr57" = some (.ptr a))
    (h1 : 1 ≤ a) (h41 : readBytes s.mem (a - 1) 32 = some bs41)
    (h2 : 2 ≤ a) (h42 : readBytes s.mem (a - 2) 32 = some bs42)
    (h3 : 3 ≤ a) (h43 : readBytes s.mem (a - 3) 32 = some bs43) :
    let v := ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen90Seg1 (stateAt env s) =
      some (stateAt (ift90Env1 env v) s) := by
  intro v
  unfold ifThen90Seg1 ift90Env1
  simp only [if_then90Instrs, List.take, List.drop]
  block_eval_b

/-- **`if.then90`'s second segment.**  The first window's two table lookups and
their join. -/
theorem if_then90_seg2 (env : Env) (s : State) (a : Nat)
    (low88 low97 : List (BitVec 8)) (u8k : List (BitVec 64))
    (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    let v := ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen90Seg2 (stateAt (ift90Env1 env v) s) =
      some (stateAt (ift90Env2 env v) s) := by
  intro v
  unfold ifThen90Seg2 ift90Env1 ift90Env2
  simp only [if_then90Instrs, List.take, List.drop]
  block_eval_b

/-- **`if.then90`'s fourth segment.**  The word and the two byte windows above
the pointer. -/
theorem if_then90_seg4 (env : Env) (s : State) (a : Nat)
    (low88 low97 : List (BitVec 8)) (u8k : List (BitVec 64))
    (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h57 : readBytes s.mem
      (a + ((0x000000000000001f#64).signExtend 64).toNat) 32 = some bs57)
    (h58 : readBytes s.mem
      (a + ((0x000000000000001e#64).signExtend 64).toNat) 32 = some bs58)
    (h59 : readBytes s.mem
      (a + ((0x000000000000001d#64).signExtend 64).toNat) 32 = some bs59) :
    let v := ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    lookupName (ift90Env3 env v) "%add.ptr57" = some (.ptr a) →
    denoteCode s1BlocksCalls ifThen90Seg4 (stateAt (ift90Env3 env v) s) =
      some (stateAt (ift90Env4 env v) s) := by
  intro v hadd
  unfold ifThen90Seg4 ift90Env3 ift90Env4
  simp only [if_then90Instrs, List.take, List.drop]
  block_eval_b

/-- **`if.then90`'s fifth segment.**  The second window's two table lookups and
their join. -/
theorem if_then90_seg5 (env : Env) (s : State) (a : Nat)
    (low88 low97 : List (BitVec 8)) (u8k : List (BitVec 64))
    (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8) :
    let v := ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen90Seg5 (stateAt (ift90Env4 env v) s) =
      some (stateAt (ift90Env5 env v) s) := by
  intro v
  unfold ifThen90Seg5 ift90Env4 ift90Env5
  simp only [if_then90Instrs, List.take, List.drop]
  block_eval_b

/-- **`if.then90`'s third segment.**  The row's low table lookup at its first
control, that lookup's join with the class masks, and the first window's two
subtracts and state mask. -/
theorem if_then90_seg3 (env : Env) (s : State) (a : Nat)
    (low88 low97 : List (BitVec 8)) (u8k : List (BitVec 64))
    (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h88 : lookupName env "%88" = some (.vec 32 8 low88))
    (h88len : low88.length = 32)
    (h42len : bs42.length = 32) (h43len : bs43.length = 32) :
    let v := ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen90Seg3 (stateAt (ift90Env2 env v) s) =
      some (stateAt (ift90Env3 env v) s) := by
  intro v
  have htabFold : ifThen38TableLo =
      [0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
       0xe6#8, 0xae#8, 0xba#8, 0xba#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
       0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
       0xe6#8, 0xae#8, 0xba#8, 0xba#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8] := rfl
  unfold ifThen90Seg3
  simp only [if_then90Instrs, List.take, List.drop]
  rw [← htabFold]
  block_step_b
  rw [denoteCode_binopVec s1BlocksCalls _ s "%and.i3542.i.i353" .and 32 8
        (.reg "%and.i3741.i.i352") (.reg "%119")
        (va := .vec 32 8 v.and1) (vb := .vec 32 8 (pshufbLanes ifThen38TableLo low88))
        (l1 := v.and1) (l2 := pshufbLanes ifThen38TableLo low88) (ls := v.and2)
        (BlockEval.evalOperand_reg_of _ _ "%and.i3741.i.i352" (.vec 32 8 v.and1)
          (by simp only [ift90Env2, ift90Env1, cells]; block_lk_cons))
        (BlockEval.evalOperand_reg_of _ _ "%119"
          (.vec 32 8 (pshufbLanes ifThen38TableLo low88))
          (lookupName_cons_self _ _ _))
        (vecLanes_self (ifThen90Values_and1_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59))
        (vecLanes_self (by rw [JsonS1MasksSteps.pshufbLanes_length]; omega))
        (by rw [binopLanes_zipWith .and (fun x y => x &&& y) (fun x y => rfl)
              v.and1 (pshufbLanes ifThen38TableLo low88) (by
                rw [ifThen90Values_and1_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59,
                  JsonS1MasksSteps.pshufbLanes_length]
                omega)]
            rfl)]
  rw [denoteCode_vecBitcast s1BlocksCalls _ s "%and.i35.i.i354" 32 8 4 64
        (.reg "%and.i3542.i.i353")
        (BlockEval.evalOperand_reg_of _ _ "%and.i3542.i.i353" (.vec 32 8 v.and2)
          (lookupName_cons_self _ _ _))
        (vecLanes_self
          (ifThen90Values_and2_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59 h88len))
        (by decide)]
  rw [denoteCode_usubSat_b _ s "%elt.sat.i40.i.i355" (.reg "%109")
        (.imm (.splat 32 8 0x60#8))
        (a := v.byte42) (b := List.replicate 32 0x60#8)
        (BlockEval.evalOperand_reg_of _ _ "%109" (.vec 32 8 v.byte42)
          (by simp only [ift90Env2, ift90Env1, cells]; block_lk_cons))
        (by simp only [evalOperand, Const.toValue, lanesOf, splatOf])]
  rw [denoteCode_usubSat_b _ s "%elt.sat.i.i.i356" (.reg "%110")
        (.imm (.splat 32 8 0x70#8))
        (a := v.byte43) (b := List.replicate 32 0x70#8)
        (BlockEval.evalOperand_reg_of _ _ "%110" (.vec 32 8 v.byte43)
          (by simp only [ift90Env2, ift90Env1, cells]; block_lk_cons))
        (by simp only [evalOperand, Const.toValue, lanesOf, splatOf])]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%or.i43.i.i357" .or 32 8
        (.reg "%elt.sat.i.i.i356") (.reg "%elt.sat.i40.i.i355")
        (va := .vec 32 8 (List.zipWith BitLanes.subsSat v.byte43 (List.replicate 32 0x70#8)))
        (vb := .vec 32 8 (List.zipWith BitLanes.subsSat v.byte42 (List.replicate 32 0x60#8)))
        (l1 := List.zipWith BitLanes.subsSat v.byte43 (List.replicate 32 0x70#8))
        (l2 := List.zipWith BitLanes.subsSat v.byte42 (List.replicate 32 0x60#8))
        (ls := v.orSat)
        (BlockEval.evalOperand_reg_of _ _ "%elt.sat.i.i.i356"
          (.vec 32 8 (List.zipWith BitLanes.subsSat v.byte43 (List.replicate 32 0x70#8)))
          (lookupName_cons_self _ _ _))
        (BlockEval.evalOperand_reg_of _ _ "%elt.sat.i40.i.i355"
          (.vec 32 8 (List.zipWith BitLanes.subsSat v.byte42 (List.replicate 32 0x60#8)))
          (by block_lk_cons))
        (vecLanes_self
          (by simp (config := { zetaDelta := true }) only [ifThen90Values, List.length_zipWith,
                List.length_map, List.length_replicate, h43len]; decide))
        (vecLanes_self
          (by simp (config := { zetaDelta := true }) only [ifThen90Values, List.length_zipWith,
                List.length_map, List.length_replicate, h42len]; decide))
        (by rw [binopLanes_zipWith .or (fun x y => x ||| y) (fun x y => rfl)
              (List.zipWith BitLanes.subsSat v.byte43 (List.replicate 32 0x70#8))
              (List.zipWith BitLanes.subsSat v.byte42 (List.replicate 32 0x60#8))
              (by simp (config := { zetaDelta := true }) only [ifThen90Values,
                    List.length_zipWith, List.length_map, List.length_replicate, h42len, h43len])]
            rfl)]
  rw [denoteCode_vecBitcast s1BlocksCalls _ s "%or.i.i.i358" 32 8 4 64
        (.reg "%or.i43.i.i357")
        (BlockEval.evalOperand_reg_of _ _ "%or.i43.i.i357" (.vec 32 8 v.orSat)
          (lookupName_cons_self _ _ _))
        (vecLanes_self
          (ifThen90Values_orSat_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
            h42len h43len))
        (by decide)]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%and.i.i.i359" .and 4 64
        (.reg "%or.i.i.i358") (.imm (.splat 4 64 0x8080808080808080#64))
        (va := .vec 4 64 (bitcastVecLanes 64 4 v.orSat))
        (vb := .vec 4 64 (List.replicate 4 0x8080808080808080#64))
        (l1 := bitcastVecLanes 64 4 v.orSat)
        (l2 := List.replicate 4 0x8080808080808080#64)
        (ls := v.andMask)
        (BlockEval.evalOperand_reg_of _ _ "%or.i.i.i358"
          (.vec 4 64 (bitcastVecLanes 64 4 v.orSat))
          (lookupName_cons_self _ _ _))
        (by simp only [evalOperand, Const.toValue, lanesOf, splatOf])
        (vecLanes_self (by simp [bitcastVecLanes, unpackLanes_length]))
        (vecLanes_self (by decide))
        (by rw [binopLanes_replicate .and (fun x y => x &&& y) (fun x y => rfl)
              (bitcastVecLanes 64 4 v.orSat) 4
              (by simp [bitcastVecLanes, unpackLanes_length])
              0x8080808080808080#64]
            rfl)]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%xor.i.i.i360" .xor 4 64
        (.reg "%and.i.i.i359") (.reg "%and.i35.i.i354")
        (va := .vec 4 64 v.andMask)
        (vb := .vec 4 64 (bitcastVecLanes 64 4 v.and2))
        (l1 := v.andMask) (l2 := bitcastVecLanes 64 4 v.and2) (ls := v.xor1)
        (BlockEval.evalOperand_reg_of _ _ "%and.i.i.i359" (.vec 4 64 v.andMask)
          (lookupName_cons_self _ _ _))
        (BlockEval.evalOperand_reg_of _ _ "%and.i35.i.i354"
          (.vec 4 64 (bitcastVecLanes 64 4 v.and2))
          (by block_lk_cons))
        (vecLanes_self
          (ifThen90Values_andMask_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59))
        (vecLanes_self (by simp [bitcastVecLanes, unpackLanes_length]))
        (by rw [binopLanes_zipWith .xor (fun x y => x ^^^ y) (fun x y => rfl)
              v.andMask (bitcastVecLanes 64 4 v.and2) (by
                rw [ifThen90Values_andMask_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59]
                simp [bitcastVecLanes, unpackLanes_length])]
            rfl)]
  rfl
  all_goals (first
    | exact BlockEval.evalOperand_reg_of _ _ "%88" (.vec 32 8 low88) h88
    | decide)

/-- **`if.then90`'s sixth segment.**  The second window's low table lookup at
the body's second control, its joins, and the accumulator's joins through the
carried word. -/
theorem if_then90_seg6 (env : Env) (s : State) (a : Nat)
    (low88 low97 : List (BitVec 8)) (u8k : List (BitVec 64))
    (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (h97 : lookupName env "%97" = some (.vec 32 8 low97))
    (hu : lookupName env "%u8k.1521" = some (.vec 4 64 u8k))
    (h97len : low97.length = 32)
    (h58len : bs58.length = 32) (h59len : bs59.length = 32)
    (huk : u8k.length = 4) :
    let v := ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls ifThen90Seg6 (stateAt (ift90Env5 env v) s) =
      some (stateAt (ift90Env6 env v) s) := by
  intro v
  have htabFold : ifThen38TableLo =
      [0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
       0xe6#8, 0xae#8, 0xba#8, 0xba#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
       0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8,
       0xe6#8, 0xae#8, 0xba#8, 0xba#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8] := rfl
  unfold ifThen90Seg6
  simp only [if_then90Instrs, List.take, List.drop]
  rw [← htabFold]
  block_step_b
  rw [denoteCode_binopVec s1BlocksCalls _ s "%and.i3542.i8.i365" .and 32 8
        (.reg "%and.i3741.i7.i364") (.reg "%131")
        (va := .vec 32 8 v.and3) (vb := .vec 32 8 (pshufbLanes ifThen38TableLo low97))
        (l1 := v.and3) (l2 := pshufbLanes ifThen38TableLo low97) (ls := v.and4)
        (BlockEval.evalOperand_reg_of _ _ "%and.i3741.i7.i364" (.vec 32 8 v.and3)
          (by simp only [ift90Env5, ift90Env4, ift90Env3, ift90Env2, ift90Env1, cells];
              block_lk_cons))
        (BlockEval.evalOperand_reg_of _ _ "%131"
          (.vec 32 8 (pshufbLanes ifThen38TableLo low97))
          (lookupName_cons_self _ _ _))
        (vecLanes_self (ifThen90Values_and3_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59))
        (vecLanes_self (by rw [JsonS1MasksSteps.pshufbLanes_length]; omega))
        (by rw [binopLanes_zipWith .and (fun x y => x &&& y) (fun x y => rfl)
              v.and3 (pshufbLanes ifThen38TableLo low97) (by
                rw [ifThen90Values_and3_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59,
                  JsonS1MasksSteps.pshufbLanes_length]
                omega)]
            rfl)]
  rw [denoteCode_vecBitcast s1BlocksCalls _ s "%and.i35.i9.i366" 32 8 4 64
        (.reg "%and.i3542.i8.i365")
        (BlockEval.evalOperand_reg_of _ _ "%and.i3542.i8.i365" (.vec 32 8 v.and4)
          (lookupName_cons_self _ _ _))
        (vecLanes_self
          (ifThen90Values_and4_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59 h97len))
        (by decide)]
  rw [denoteCode_usubSat_b _ s "%elt.sat.i40.i10.i367" (.reg "%121")
        (.imm (.splat 32 8 0x60#8))
        (a := v.byte58) (b := List.replicate 32 0x60#8)
        (BlockEval.evalOperand_reg_of _ _ "%121" (.vec 32 8 v.byte58)
          (by simp only [ift90Env5, ift90Env4, ift90Env3, ift90Env2, ift90Env1, cells];
              block_lk_cons))
        (by simp only [evalOperand, Const.toValue, lanesOf, splatOf])]
  rw [denoteCode_usubSat_b _ s "%elt.sat.i.i11.i368" (.reg "%122")
        (.imm (.splat 32 8 0x70#8))
        (a := v.byte59) (b := List.replicate 32 0x70#8)
        (BlockEval.evalOperand_reg_of _ _ "%122" (.vec 32 8 v.byte59)
          (by simp only [ift90Env5, ift90Env4, ift90Env3, ift90Env2, ift90Env1, cells];
              block_lk_cons))
        (by simp only [evalOperand, Const.toValue, lanesOf, splatOf])]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%or.i43.i12.i369" .or 32 8
        (.reg "%elt.sat.i.i11.i368") (.reg "%elt.sat.i40.i10.i367")
        (va := .vec 32 8 (List.zipWith BitLanes.subsSat v.byte59 (List.replicate 32 0x70#8)))
        (vb := .vec 32 8 (List.zipWith BitLanes.subsSat v.byte58 (List.replicate 32 0x60#8)))
        (l1 := List.zipWith BitLanes.subsSat v.byte59 (List.replicate 32 0x70#8))
        (l2 := List.zipWith BitLanes.subsSat v.byte58 (List.replicate 32 0x60#8))
        (ls := v.orSat2)
        (BlockEval.evalOperand_reg_of _ _ "%elt.sat.i.i11.i368"
          (.vec 32 8 (List.zipWith BitLanes.subsSat v.byte59 (List.replicate 32 0x70#8)))
          (lookupName_cons_self _ _ _))
        (BlockEval.evalOperand_reg_of _ _ "%elt.sat.i40.i10.i367"
          (.vec 32 8 (List.zipWith BitLanes.subsSat v.byte58 (List.replicate 32 0x60#8)))
          (by block_lk_cons))
        (vecLanes_self
          (by simp (config := { zetaDelta := true }) only [ifThen90Values, List.length_zipWith,
                List.length_map, List.length_replicate, h59len]; decide))
        (vecLanes_self
          (by simp (config := { zetaDelta := true }) only [ifThen90Values, List.length_zipWith,
                List.length_map, List.length_replicate, h58len]; decide))
        (by rw [binopLanes_zipWith .or (fun x y => x ||| y) (fun x y => rfl)
              (List.zipWith BitLanes.subsSat v.byte59 (List.replicate 32 0x70#8))
              (List.zipWith BitLanes.subsSat v.byte58 (List.replicate 32 0x60#8))
              (by simp (config := { zetaDelta := true }) only [ifThen90Values,
                    List.length_zipWith, List.length_map, List.length_replicate, h58len, h59len])]
            rfl)]
  rw [denoteCode_vecBitcast s1BlocksCalls _ s "%or.i.i13.i370" 32 8 4 64
        (.reg "%or.i43.i12.i369")
        (BlockEval.evalOperand_reg_of _ _ "%or.i43.i12.i369" (.vec 32 8 v.orSat2)
          (lookupName_cons_self _ _ _))
        (vecLanes_self
          (by simp (config := { zetaDelta := true }) only [ifThen90Values, List.length_zipWith,
                List.length_map, List.length_replicate, h58len, h59len]; decide))
        (by decide)]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%and.i.i14.i371" .and 4 64
        (.reg "%or.i.i13.i370") (.imm (.splat 4 64 0x8080808080808080#64))
        (va := .vec 4 64 (bitcastVecLanes 64 4 v.orSat2))
        (vb := .vec 4 64 (List.replicate 4 0x8080808080808080#64))
        (l1 := bitcastVecLanes 64 4 v.orSat2)
        (l2 := List.replicate 4 0x8080808080808080#64)
        (ls := v.andMask2)
        (BlockEval.evalOperand_reg_of _ _ "%or.i.i13.i370"
          (.vec 4 64 (bitcastVecLanes 64 4 v.orSat2))
          (lookupName_cons_self _ _ _))
        (by simp only [evalOperand, Const.toValue, lanesOf, splatOf])
        (vecLanes_self (by simp [bitcastVecLanes, unpackLanes_length]))
        (vecLanes_self (by decide))
        (by rw [binopLanes_replicate .and (fun x y => x &&& y) (fun x y => rfl)
              (bitcastVecLanes 64 4 v.orSat2) 4
              (by simp [bitcastVecLanes, unpackLanes_length])
              0x8080808080808080#64]
            rfl)]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%xor.i.i15.i372" .xor 4 64
        (.reg "%and.i.i14.i371") (.reg "%and.i35.i9.i366")
        (va := .vec 4 64 v.andMask2)
        (vb := .vec 4 64 (bitcastVecLanes 64 4 v.and4))
        (l1 := v.andMask2) (l2 := bitcastVecLanes 64 4 v.and4) (ls := v.xor2)
        (BlockEval.evalOperand_reg_of _ _ "%and.i.i14.i371" (.vec 4 64 v.andMask2)
          (lookupName_cons_self _ _ _))
        (BlockEval.evalOperand_reg_of _ _ "%and.i35.i9.i366"
          (.vec 4 64 (bitcastVecLanes 64 4 v.and4))
          (by block_lk_cons))
        (vecLanes_self
          (ifThen90Values_andMask2_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59))
        (vecLanes_self (by simp [bitcastVecLanes, unpackLanes_length]))
        (by rw [binopLanes_zipWith .xor (fun x y => x ^^^ y) (fun x y => rfl)
              v.andMask2 (bitcastVecLanes 64 4 v.and4) (by
                rw [ifThen90Values_andMask2_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59]
                simp [bitcastVecLanes, unpackLanes_length])]
            rfl)]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%132" .or 4 64
        (.reg "%xor.i.i.i360") (.reg "%xor.i.i15.i372")
        (va := .vec 4 64 v.xor1) (vb := .vec 4 64 v.xor2)
        (l1 := v.xor1) (l2 := v.xor2) (ls := v.or132)
        (BlockEval.evalOperand_reg_of _ _ "%xor.i.i.i360" (.vec 4 64 v.xor1)
          (by simp only [ift90Env5, ift90Env4, ift90Env3, ift90Env2, ift90Env1, cells];
              block_lk_cons))
        (BlockEval.evalOperand_reg_of _ _ "%xor.i.i15.i372" (.vec 4 64 v.xor2)
          (lookupName_cons_self _ _ _))
        (vecLanes_self
          (ifThen90Values_xor1_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59))
        (vecLanes_self
          (ifThen90Values_xor2_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59))
        (by rw [binopLanes_zipWith .or (fun x y => x ||| y) (fun x y => rfl)
              v.xor1 v.xor2 (by
                rw [ifThen90Values_xor1_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59,
                  ifThen90Values_xor2_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59])]
            rfl)]
  rw [denoteCode_binopVec s1BlocksCalls _ s "%or.i281" .or 4 64
        (.reg "%132") (.reg "%u8k.1521")
        (va := .vec 4 64 v.or132) (vb := .vec 4 64 u8k)
        (l1 := v.or132) (l2 := u8k) (ls := v.or281)
        (BlockEval.evalOperand_reg_of _ _ "%132" (.vec 4 64 v.or132)
          (lookupName_cons_self _ _ _))
        (BlockEval.evalOperand_reg_of _ _ "%u8k.1521" (.vec 4 64 u8k)
          (by simp only [ift90Env5, ift90Env4, ift90Env3, ift90Env2, ift90Env1, cells];
              block_lk_cons))
        (vecLanes_self
          (ifThen90Values_or132_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59))
        (vecLanes_self huk)
        (by rw [binopLanes_zipWith .or (fun x y => x ||| y) (fun x y => rfl)
              v.or132 u8k (by
                rw [ifThen90Values_or132_length a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59,
                  huk])]
            rfl)]
  rfl
  all_goals (first
    | exact BlockEval.evalOperand_reg_of _ _ "%97" (.vec 32 8 low97)
        (by simp only [ift90Env5, ift90Env4, ift90Env3, ift90Env2, ift90Env1, cells];
            block_lk_cons)
    | decide)

/-- `if.then90`'s six segments, in order. -/
theorem if_then90Instrs_split :
    if_then90Instrs =
      ifThen90Seg1 ++ (ifThen90Seg2 ++ (ifThen90Seg3 ++
        (ifThen90Seg4 ++ (ifThen90Seg5 ++ ifThen90Seg6)))) := rfl

/-- **`if.then90`'s run.**  The three windows below the pointer and the first
window's class masks hand their environment to the three windows above the
pointer, whose class masks and the row's second control leave the accumulator's
word. -/
theorem if_then90_denote (env : Env) (s : State) (a : Nat)
    (low88 low97 : List (BitVec 8)) (u8k : List (BitVec 64))
    (bs41 bs42 bs43 bs57 bs58 bs59 : List UInt8)
    (hadd : lookupName env "%add.ptr57" = some (.ptr a))
    (h1 : 1 ≤ a) (h41 : readBytes s.mem (a - 1) 32 = some bs41)
    (h2 : 2 ≤ a) (h42 : readBytes s.mem (a - 2) 32 = some bs42)
    (h3 : 3 ≤ a) (h43 : readBytes s.mem (a - 3) 32 = some bs43)
    (h88 : lookupName env "%88" = some (.vec 32 8 low88))
    (h88len : low88.length = 32)
    (h97 : lookupName env "%97" = some (.vec 32 8 low97))
    (h97len : low97.length = 32)
    (hu : lookupName env "%u8k.1521" = some (.vec 4 64 u8k))
    (huk : u8k.length = 4)
    (h57 : readBytes s.mem
      (a + ((0x000000000000001f#64).signExtend 64).toNat) 32 = some bs57)
    (h58 : readBytes s.mem
      (a + ((0x000000000000001e#64).signExtend 64).toNat) 32 = some bs58)
    (h59 : readBytes s.mem
      (a + ((0x000000000000001d#64).signExtend 64).toNat) 32 = some bs59) :
    let v := ifThen90Values a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    denoteCode s1BlocksCalls if_then90Instrs (stateAt env s) =
      some (stateAt (ifThen90Out env v) s) := by
  intro v
  have h42len : bs42.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem (a - 2) 32 h42
  have h43len : bs43.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem (a - 3) 32 h43
  have h58len : bs58.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem
      (a + ((0x000000000000001e#64).signExtend 64).toNat) 32 h58
  have h59len : bs59.length = 32 :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_length s.mem
      (a + ((0x000000000000001d#64).signExtend 64).toNat) 32 h59
  have hs1 := if_then90_seg1 env s a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    hadd h1 h41 h2 h42 h3 h43
  have hs2 := if_then90_seg2 env s a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
  have hs3 := if_then90_seg3 env s a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    h88 h88len h42len h43len
  have hs4 := if_then90_seg4 env s a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    h57 h58 h59 (lookupName_ift90Env3_addptr57 env v hadd)
  have hs5 := if_then90_seg5 env s a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
  have hs6 := if_then90_seg6 env s a low88 low97 u8k bs41 bs42 bs43 bs57 bs58 bs59
    h97 hu h97len h58len h59len huk
  calc denoteCode s1BlocksCalls if_then90Instrs (stateAt env s)
      = denoteCode s1BlocksCalls
          (ifThen90Seg1 ++ (ifThen90Seg2 ++ (ifThen90Seg3 ++
            (ifThen90Seg4 ++ (ifThen90Seg5 ++ ifThen90Seg6)))))
          (stateAt env s) := by rw [if_then90Instrs_split]
    _ = denoteCode s1BlocksCalls
          (ifThen90Seg2 ++ (ifThen90Seg3 ++ (ifThen90Seg4 ++
            (ifThen90Seg5 ++ ifThen90Seg6))))
          (stateAt (ift90Env1 env v) s) := denoteCode_append_apply hs1 (by rfl)
    _ = denoteCode s1BlocksCalls
          (ifThen90Seg3 ++ (ifThen90Seg4 ++ (ifThen90Seg5 ++ ifThen90Seg6)))
          (stateAt (ift90Env2 env v) s) := denoteCode_append_apply hs2 (by rfl)
    _ = denoteCode s1BlocksCalls
          (ifThen90Seg4 ++ (ifThen90Seg5 ++ ifThen90Seg6))
          (stateAt (ift90Env3 env v) s) := denoteCode_append_apply hs3 (by rfl)
    _ = denoteCode s1BlocksCalls (ifThen90Seg5 ++ ifThen90Seg6)
          (stateAt (ift90Env4 env v) s) := denoteCode_append_apply hs4 (by rfl)
    _ = denoteCode s1BlocksCalls ifThen90Seg6
          (stateAt (ift90Env5 env v) s) := denoteCode_append_apply hs5 (by rfl)
    _ = some (stateAt (ifThen90Out env v) s) := hs6

/-- **`if.then90`'s step.**  The arm's terminator is an unconditional branch to
the accumulator merge. -/
theorem if_then90_step (env : Env) (s : State) (v : IfThen90Values)
    (hpc : s.pc = "if.then90")
    (hout : denoteCode s1BlocksCalls if_then90Instrs (stateAt env s) =
      some (stateAt (ifThen90Out env v) s)) :
    step s1BlocksCalls s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifThen90Out env v)
        { s with pc := "if.end93", pre := some "if.then90" }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_then90Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_then90
  rw [step_at hfind hout]
  rw [show if_then90Block.term = if_then90Term from rfl]
  simp only [if_then90Term]
  rw [execTerm_br]
  simp only [stateAt, hpc]

/-! ### `if.then96` — the escape arm

The arm joins the loop's two words, packs the byte comparison against `0x20` into
a lane mask and hands the escape unit its seven arguments.  The call is the
caller's selection, so the arm's run and step are stated at `s1BlocksCallsEsc`. -/

/-- The packed lane mask the escape call receives. -/
def ifThen96Mask (a2 a3 : List (BitVec 64)) : BitVec 64 :=
  BitVec.ofNat 64 (lanesToNat
    (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
      (List.replicate 64 0x20#8)))

/-- The four cells `if.then96` binds before the call. -/
def ifThen96Out (env : Env) (a2 a3 : List (BitVec 64)) : Env :=
  cells [("%or.i379", .int 64 (ifThen96Mask a2 a3)),
         ("%135", .vec 64 1
           (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
             (List.replicate 64 0x20#8))),
         ("%134", .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3))),
         ("%133", .vec 8 64 (a2 ++ a3))] env

/-- **`if.then96`'s run.**  The join, the byte comparison, the packed lane mask
and the escape call, which leaves the caller's memory and cursor at `r`. -/
theorem if_then96_denote (calls : Calls) (env : Env) (s : State)
    (a2 a3 : List (BitVec 64)) (h2len : a2.length = 4) (h3len : a3.length = 4)
    (or14 xs i : BitVec 64) (xp nxp xcarry : Nat) (r : CallOutcome)
    (h2 : lookupName env "%73" = some (.vec 4 64 a2))
    (h3 : lookupName env "%74" = some (.vec 4 64 a3))
    (hor : lookupName env "%or14.i303" = some (.int 64 or14))
    (hxs : lookupName env "%xor.i347" = some (.int 64 xs))
    (hi : lookupName env "%i.2523" = some (.int 64 i))
    (hxp : lookupName env "%xp" = some (.ptr xp))
    (hnxp : lookupName env "%nxp" = some (.ptr nxp))
    (hxcarry : lookupName env "%xcarry" = some (.ptr xcarry))
    (hc : calls "leanllvm_json_escape_list"
      [.int 64 or14, .int 64 (ifThen96Mask a2 a3), .int 64 xs, .int 64 i,
       .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next = some r) :
    denoteCode calls if_then96Instrs (stateAt env s) =
      some (stateAt (ifThen96Out env a2 a3)
        { s with mem := r.mem, next := r.next }) := by
  simp only [if_then96Instrs]
  rw [denoteCode_shuffleVec (calls := calls) (env := env) (s := s) (d := "%133")
      (n := 4) (w := 64) (a := .reg "%73") (b := .reg "%74")
      (mask := [0, 1, 2, 3, 4, 5, 6, 7]) (l1 := a2) (l2 := a3) (ls := a2 ++ a3)
      (ha := evalOperand_reg_of env s "%73" (.vec 4 64 a2) h2)
      (hb := evalOperand_reg_of env s "%74" (.vec 4 64 a3) h3)
      (h1 := vecLanes_self h2len) (h2 := vecLanes_self h3len)
      (hm := mapM_pick8 h2len h3len)]
  try simp only [List.length_cons, List.length_nil]
  rw [denoteCode_vecBitcast (calls := calls)
      (env := ("%133", .vec 8 64 (a2 ++ a3)) :: env) (s := s) (d := "%134")
      (n := 8) (w := 64) (m := 64) (jw := 8) (v := .reg "%133")
      (vv := .vec 8 64 (a2 ++ a3)) (lanes := a2 ++ a3)
      (hv := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hl := vecLanes_self (by simp [List.length_append, h2len, h3len]))
      (hwidth := by decide)]
  try simp only [List.length_cons, List.length_nil]
  rw [denoteCode_icmpVec (calls := calls)
      (env := ("%134", .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
        :: ("%133", .vec 8 64 (a2 ++ a3)) :: env) (s := s) (d := "%135")
      (pred := .ult) (n := 64) (w := 8) (a := .reg "%134")
      (b := .imm (.splat 64 8 0x20#8))
      (va := .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
      (vb := .vec 64 8 (List.replicate 64 0x20#8))
      (l1 := bitcastVecLanes 8 64 (a2 ++ a3))
      (l2 := List.replicate 64 0x20#8)
      (ha := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hb := by simp [evalOperand, Const.toValue])
      (h1 := vecLanes_self (by simp [bitcastVecLanes, unpackLanes_length]))
      (h2 := vecLanes_self (by simp))]
  try simp only [List.length_cons, List.length_nil]
  rw [denoteCode_bitcastMask (calls := calls)
      (env := ("%135", .vec 64 1
          (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
            (List.replicate 64 0x20#8)))
        :: ("%134", .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
        :: ("%133", .vec 8 64 (a2 ++ a3)) :: env) (s := s) (d := "%or.i379")
      (n := 64) (v := .reg "%135")
      (l := icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
        (List.replicate 64 0x20#8))
      (hv := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hlen := by simp [icmpLanes, bitcastVecLanes, List.length_zip, List.length_map,
        unpackLanes_length])]
  try simp only [List.length_cons, List.length_nil]
  rw [denoteCode_callVoid7 (calls := calls)
      (env := ("%or.i379", .int 64 (BitVec.ofNat 64
          (lanesToNat (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
            (List.replicate 64 0x20#8)))))
        :: ("%135", .vec 64 1
          (icmpLanes .ult (bitcastVecLanes 8 64 (a2 ++ a3))
            (List.replicate 64 0x20#8)))
        :: ("%134", .vec 64 8 (bitcastVecLanes 8 64 (a2 ++ a3)))
        :: ("%133", .vec 8 64 (a2 ++ a3)) :: env)
      (s := s) (callee := "leanllvm_json_escape_list")
      (o1 := .reg "%or14.i303") (o2 := .reg "%or.i379") (o3 := .reg "%xor.i347")
      (o4 := .reg "%i.2523") (o5 := .reg "%xp") (o6 := .reg "%nxp")
      (o7 := .reg "%xcarry")
      (v1 := .int 64 or14) (v2 := .int 64 (ifThen96Mask a2 a3))
      (v3 := .int 64 xs) (v4 := .int 64 i)
      (v5 := .ptr xp) (v6 := .ptr nxp) (v7 := .ptr xcarry) (r := r)
      (h1 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h2 := evalOperand_reg_of _ _ _ _ (by block_lk; rfl))
      (h3 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h4 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h5 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h6 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (h7 := evalOperand_reg_of _ _ _ _ (by block_lk))
      (hc := hc)]
  try simp only [List.length_cons, List.length_nil]
  simp only [ifThen96Out, cells]
  rfl

/-- **`if.then96`'s step, at the caller's escape entry.**  The arm's computation
and its one call; the block hands `if.end98` the escape unit's memory and
cursor. -/
theorem if_then96_step (esc : Calls) (env : Env) (s : State)
    (a2 a3 : List (BitVec 64)) (h2len : a2.length = 4) (h3len : a3.length = 4)
    (or14 xs i : BitVec 64) (xp nxp xcarry : Nat) (r : CallOutcome)
    (hpc : s.pc = "if.then96")
    (h2 : lookupName env "%73" = some (.vec 4 64 a2))
    (h3 : lookupName env "%74" = some (.vec 4 64 a3))
    (hor : lookupName env "%or14.i303" = some (.int 64 or14))
    (hxs : lookupName env "%xor.i347" = some (.int 64 xs))
    (hi : lookupName env "%i.2523" = some (.int 64 i))
    (hxp : lookupName env "%xp" = some (.ptr xp))
    (hnxp : lookupName env "%nxp" = some (.ptr nxp))
    (hxcarry : lookupName env "%xcarry" = some (.ptr xcarry))
    (hc : esc escapeListCallee
      [.int 64 or14, .int 64 (ifThen96Mask a2 a3), .int 64 xs, .int 64 i,
       .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next = some r) :
    step (s1BlocksCallsEsc esc) s1BlocksFunction (stateAt env s) =
      .jump (stateAt (ifThen96Out env a2 a3)
        { s with pc := "if.end98", pre := some "if.then96", mem := r.mem, next := r.next }) := by
  have hfind : s1BlocksFunction.findBlock (stateAt env s).pc = some if_then96Block := by
    rw [show (stateAt env s).pc = s.pc from rfl, hpc]
    exact LeanLLVM.Refinement.JsonS1BlocksIR.findBlock_if_then96
  have hc' : s1BlocksCallsEsc esc "leanllvm_json_escape_list"
      [.int 64 or14, .int 64 (ifThen96Mask a2 a3), .int 64 xs, .int 64 i,
       .ptr xp, .ptr nxp, .ptr xcarry] s.mem s.next = some r := by
    rw [show "leanllvm_json_escape_list" = escapeListCallee from rfl,
      s1BlocksCallsEsc_escape]
    exact hc
  rw [step_at hfind (if_then96_denote (s1BlocksCallsEsc esc) env s a2 a3 h2len h3len
    or14 xs i xp nxp xcarry r h2 h3 hor hxs hi hxp hnxp hxcarry hc')]
  rw [show if_then96Block.term = if_then96Term from rfl]
  simp only [if_then96Term]
  rw [execTerm_br]
  simp only [stateAt, hpc]

/-! ### Axiom footprints

The block runs and the branch lemmas compute from the block's own literal lists;
none of them reads a choice principle.  The call steps are the unit's four
intrinsic arms. -/

#print axioms denoteCode_ptestz_b
#print axioms denoteCode_load8
#print axioms denoteCode_select_bit_imm_imm
#print axioms entry_denote
#print axioms entry_step_short
#print axioms for_body_lr_ph_denote
#print axioms for_inc_step_exit
#print axioms if_end93_denote
#print axioms if_end98_step_loop
#print axioms if_end147_step_thread
#print axioms if_end153_thread_denote
#print axioms if_end153_denote
#print axioms if_end170_denote
#print axioms if_end170_step
#print axioms for_body_denote
#print axioms for_body_step_end
#print axioms for_body_step_then
#print axioms if_end_denote
#print axioms if_end_step_handoff
#print axioms if_end_step_ascii
#print axioms if_then38_denote
#print axioms if_then38_step
#print axioms for_body_handoff
#print axioms lookupName_lrPhEnv_of
#print axioms for_body_lr_ph_page
#print axioms for_body_lr_ph_page_ascii
#print axioms for_body_lr_ph_page_handoff
#print axioms lookupName_forIncEnv_of
#print axioms lookupName_ifEndEnv_of
#print axioms for_body_offset_toNat
#print axioms for_inc_page
#print axioms for_inc_page_ascii
#print axioms for_inc_page_handoff
#print axioms asciiNext_index_lt
#print axioms asciiInv_step
#print axioms for_inc_exitcond_iff
#print axioms asciiInv_exit
#print axioms asciiInv_seed
#print axioms readBytes_writeBytes_doc
#print axioms readBytes_writeBytes_emitWord
#print axioms asciiValues_arrayidx
#print axioms forBodyValues_zero_arrayidx
#print axioms asciiPass_hj
#print axioms runFuel_jump3
#print axioms lookupName_asciiHandoff_addPtr
#print axioms lookupName_asciiHandoff_i
#print axioms asciiInv_runFuel
#print axioms asciiPhase_from_seed
#print axioms asciiPhase_charge_le
#print axioms ushr_six_toNat
#print axioms ushr_six_lt
#print axioms ushr_six_le_blocksOf
#print axioms blocksOf_eq_div
#print axioms ushr_six_eq_blocksOf
#print axioms readBytes_docBlock
#print axioms readBytes_docBlock_halves
#print axioms lookupName_entryEnv_of
#print axioms lookupName_entryEnv_shr
#print axioms entry_ascii_phase
#print axioms for_end101_denote
#print axioms asciiExit_denote
#print axioms asciiExit_step_aligned
#print axioms asciiExit_step_peel
#print axioms lookupName_asciiHandoffOut_or291
#print axioms if_end50_step_loop
#print axioms readBytes_docBlock_inside
#print axioms readBytes_docBlock_carry
#print axioms asciiHandoff_reads
#print axioms asciiHandoff_step
#print axioms asciiHandoff_run
#print axioms for_body54_lr_ph_denote
#print axioms for_body54_lr_ph_step
#print axioms lookupName_forBody54LrPhEnv_tobool87
#print axioms lookupName_forBody54LrPhEnv_and94
#print axioms lookupName_forBody54LrPhEnv_tobool95
#print axioms lookupName_forBody54LrPhEnv_of
#print axioms for_body54_seg1
#print axioms for_body54_seg2
#print axioms for_body54_seg3
#print axioms for_body54_seg4
#print axioms for_body54_seg5
#print axioms for_body54_seg6
#print axioms for_body54_seg7
#print axioms for_body54_seg8
#print axioms for_body54_seg9
#print axioms denoteCode_and_reg_w
#print axioms denoteCode_select_bit_reg_imm_w
#print axioms forBody54_vecinit
#print axioms forBody54_pclmul
#print axioms forBody54_vecext
#print axioms for_body54Instrs_split
#print axioms for_body54_denote
#print axioms for_body54_step_end
#print axioms for_body54_step_escape
#print axioms lookupName_fb54Env8_ent
#print axioms lookupName_fb54Env8_tobool87
#print axioms lookupName_ifEnd50Out_prevS
#print axioms lookupName_ifEnd50Out_of
#print axioms lookupName_fb54PageEnv_b
#print axioms lookupName_fb54PageEnv_arm
#print axioms lookupName_fb54Env9_cond189
#print axioms fb54Select_gate_conj_one
#print axioms fb54Select_zero_conj
#print axioms fb54FirstPassValues_tobool89
#print axioms fb54FirstPassValues_v107
#print axioms for_body54_lr_ph_page
#print axioms lookupName_ift90Env3_addptr57
#print axioms if_then90_seg1
#print axioms if_then90_seg2
#print axioms if_then90_seg3
#print axioms if_then90_seg4
#print axioms if_then90_seg5
#print axioms if_then90_seg6
#print axioms if_then90_denote
#print axioms if_then90_step
#print axioms if_then96_denote
#print axioms if_then96_step

end LeanLLVM.Refinement.JsonS1BlocksRefine
