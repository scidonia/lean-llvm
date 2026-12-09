/-
The staging gate's `malloc`-failure refusal: the third arm of the frozen
`staging_gate_refusalsStatement`, proved against the staging base module.
The gate rejects an input with status 5 and a zeroed header when the arena's
`malloc` returns null. This module supplies the instruction-step lemmas that
block needs alongside the arm's own run, header and frame facts, and exports
`staging_gate_refusals_arm3` for the assembly of `staging_gate_refusals`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 0

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.JsonS1MasksSteps
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonB8Steps
open LeanLLVM.Refinement.JsonEscapeIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonPipelineIR (firstFunction parsedDeclCount callTargets
  allocaTypes)


private theorem step_alloca (calls : Calls) (env : Env) (s : State) (d : String) (ty : Ty) (al : Nat) :
    evalInstr calls (stateAt env s) (.alloca d ty al) =
      some (stateAt ((d, .ptr s.next) :: env)
        { s with next := s.next + ty.sizeBytes }) := by
  simp only [evalInstr, stateAt, State.bind]

private theorem denoteCode_alloca (calls : Calls) (env : Env) (s : State) (d : String)
    (ty : Ty) (al : Nat) (is : List Instr) :
    denoteCode calls (.alloca d ty al :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr s.next) :: env)
        { s with next := s.next + ty.sizeBytes }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_alloca calls env s d ty al)]

private theorem loadValue_i8_of_readBytes {m : Mem} {a : Nat} {b : UInt8}
    (hr : readBytes m a 1 = some [b]) :
    loadValue m (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
  simp only [loadValue, show (8 + 7) / 8 = 1 from rfl, show (8 = 0) = False from by decide,
    ite_false, hr, bytesToNat, Nat.add_zero, Nat.mul_zero]

private theorem step_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a)) (hv : readBytes s.mem a 1 = some [b]) :
    evalInstr calls (stateAt env s) (.load d (.int 8) (.reg p)) =
      some (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  have hv' : loadValue s.mem (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat)) :=
    loadValue_i8_of_readBytes hv
  rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_load (hp := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (hv := by simpa only [stateAt] using hv')]
  simp only [stateAt, State.bind]

private theorem denoteCode_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a)) (hv : readBytes s.mem a 1 = some [b])
    (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_load8 calls env s d p hp hv)]

private theorem step_store_imm64 (calls : Calls) (env : Env) (s : State) (p : String)
    {c : BitVec 64} {a : Nat} (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.store (.int 64) (.imm (.int 64 c)) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes c.toNat 8) }) := by
  rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_store (vv := .int 64 c) (a := a)
    (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes c.toNat 8) })
    (hv := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt env s) 64 c)
    (hp := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)]
  simp [storeValue, stateAt]

private theorem denoteCode_store_imm64 (calls : Calls) (env : Env) (s : State) (p : String)
    {c : BitVec 64} {a : Nat} (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (.imm (.int 64 c)) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := writeBytes s.mem a (natToBytes c.toNat 8) }) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (step_store_imm64 calls env s p hp (c := c) (a := a))]

private theorem step_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} {c : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (hpos : (c.signExtend 64).toNat < 2 ^ 63) :
    evalInstr calls (stateAt env s) (.gep d (.int 8) (.reg base) (.imm (.int 64 c))) =
      some (stateAt ((d, .ptr (a + (c.signExtend 64).toNat)) :: env) s) := by
  rw [evalInstr_gep_i8 (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
    (ho := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt env s) 64 c) (hpos := hpos)]
  simp only [stateAt, State.bind]

private theorem denoteCode_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} {c : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (hpos : (c.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.imm (.int 64 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + (c.signExtend 64).toNat)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_gep8_imm calls env s d base hb hpos)]

private theorem step_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y)) :
    evalInstr calls (stateAt env s) (.icmp d .ugt 64 (.reg a) (.reg b)) =
      some (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  simpa only [stateAt, State.bind]
    using LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s b (.int 64 y) hb)

private theorem denoteCode_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y))
    (is : List Instr) :
    denoteCode calls (.icmp d .ugt 64 (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_ugt_reg calls env s d a b ha hb)]

private theorem step_icmp_ugt_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 64} (ha : lookupName env a = some (.int 64 x)) :
    evalInstr calls (stateAt env s) (.icmp d .ugt 64 (.reg a) (.imm (.int 64 c))) =
      some (stateAt ((d, .int 1 (evalICmp .ugt x c)) :: env) s) := by
  simpa only [stateAt, State.bind]
    using LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt env s) 64 c)

private theorem denoteCode_icmp_ugt_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 64} (ha : lookupName env a = some (.int 64 x)) (is : List Instr) :
    denoteCode calls (.icmp d .ugt 64 (.reg a) (.imm (.int 64 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_ugt_imm calls env s d a ha)]

private theorem step_icmp_eq_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.icmp d .eq w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  simpa only [stateAt, State.bind]
    using LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int w x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt env s) w c)

private theorem denoteCode_icmp_eq_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.icmp d .eq w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_eq_imm_w calls env s d a w ha)]

private theorem step_or1_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 1}
    (ha : lookupName env a = some (.int 1 x)) (hb : lookupName env b = some (.int 1 y)) :
    evalInstr calls (stateAt env s) (.binop d .or 1 (.reg a) (.reg b)) =
      some (stateAt ((d, .int 1 (x ||| y)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
    using LeanLLVM.Refinement.BlockSemantics.evalInstr_binop (r := (x ||| y).toNat)
      (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int 1 x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s b (.int 1 y) hb)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem denoteCode_or1_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 1}
    (ha : lookupName env a = some (.int 1 x)) (hb : lookupName env b = some (.int 1 y))
    (is : List Instr) :
    denoteCode calls (.binop d .or 1 (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (x ||| y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_or1_reg calls env s d a b ha hb)]

private theorem denoteCode_callVoid2 (calls : Calls) (env : Env) (s : State) (callee : String)
    (o1 o2 : Operand) {v1 v2 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (hc : calls callee [v1, v2] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.callVoid callee [(Ty.int 64, o1), (Ty.ptr, o2)] :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env s) [(Ty.int 64, o1), (Ty.ptr, o2)] =
      some [v1, v2] := by
    simp only [evalOperands, h1, h2]
  have hstep : evalInstr calls (stateAt env s)
      (.callVoid callee [(Ty.int 64, o1), (Ty.ptr, o2)]) =
      some (stateAt env { s with mem := r.mem, next := r.next }) := by
    simp only [stateAt] at hargs hc ⊢
    simp only [evalInstr, hargs, hc]
  exact denoteCode_cons_of calls _ is _ _ hstep (by rfl)

private theorem denoteCode_callVoid4 (calls : Calls) (env : Env) (s : State) (callee : String)
    (o1 o2 o3 o4 : Operand) {v1 v2 v3 v4 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (h3 : evalOperand (stateAt env s) o3 = some v3)
    (h4 : evalOperand (stateAt env s) o4 = some v4)
    (hc : calls callee [v1, v2, v3, v4] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.callVoid callee [(Ty.ptr, o1), (Ty.int 8, o2),
        (Ty.int 64, o3), (Ty.int 1, o4)] :: is) (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env s) [(Ty.ptr, o1), (Ty.int 8, o2),
      (Ty.int 64, o3), (Ty.int 1, o4)] = some [v1, v2, v3, v4] := by
    simp only [evalOperands, h1, h2, h3, h4]
  have hstep : evalInstr calls (stateAt env s)
      (.callVoid callee [(Ty.ptr, o1), (Ty.int 8, o2),
        (Ty.int 64, o3), (Ty.int 1, o4)]) =
      some (stateAt env { s with mem := r.mem, next := r.next }) := by
    simp only [stateAt] at hargs hc ⊢
    simp only [evalInstr, hargs, hc]
  exact denoteCode_cons_of calls _ is _ _ hstep (by rfl)

private theorem denoteCode_call1 (calls : Calls) (env : Env) (s : State) (d callee : String)
    (ty : Ty) (o : Operand) {v : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o = some v)
    (hc : calls callee [v] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.call d ty callee [(Ty.int 64, o)] :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env s) [(Ty.int 64, o)] = some [v] := by
    simp only [evalOperands, h1]
  have hstep : evalInstr calls (stateAt env s) (.call d ty callee [(Ty.int 64, o)]) =
      some (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
    simp only [stateAt] at hargs hc ⊢
    simp only [evalInstr, hargs, hc]
  exact denoteCode_cons_of calls _ is _ _ hstep (by rfl)

private theorem step_icmpPtr_eq_null (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.icmpPtr d .eq (.reg p) (.imm .null)) =
      some (stateAt ((d, .int 1 (BitVec.ofBool (a = 0))) :: env) s) := by
  rw [evalInstr_icmpPtr (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (hb := by simp only [evalOperand, Const.toValue]) (hr := evalICmpPtr_eq a 0)]
  simp only [stateAt, State.bind]

private theorem denoteCode_icmpPtr_eq_null (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.icmpPtr d .eq (.reg p) (.imm .null) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (BitVec.ofBool (a = 0))) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmpPtr_eq_null calls env s d p hp)]

/-! ### Bit facts -/

private theorem evalICmp_ugt_eq_one {x y : BitVec 64} (h : y.toNat < x.toNat) :
    evalICmp .ugt x y = 1 := by
  simp only [evalICmp, BitVec.ult_eq_decide,
    show decide (y.toNat < x.toNat) = true from by simp [h]]
  rfl

private theorem evalICmp_ugt_eq_zero {x y : BitVec 64} (h : ¬ y.toNat < x.toNat) :
    evalICmp .ugt x y = 0 := by
  simp only [evalICmp, BitVec.ult_eq_decide,
    show decide (y.toNat < x.toNat) = false from by simp [h]]
  rfl

private theorem evalICmp_eq_eq_one {w : Nat} {x y : BitVec w} (h : x = y) : evalICmp .eq x y = 1 := by
  subst h
  show BitVec.ofBool (decide (x = x)) = 1
  rw [show decide (x = x) = true from by simp]
  rfl

private theorem evalICmp_eq_eq_zero {w : Nat} {x y : BitVec w} (h : x ≠ y) : evalICmp .eq x y = 0 := by
  show BitVec.ofBool (decide (x = y)) = 0
  rw [show decide (x = y) = false from by simp [h]]
  rfl

private theorem or1_eq_one_l {x y : BitVec 1} (h : x = 1) : (x ||| y) = 1 := by
  rcases BitVec.eq_zero_or_eq_one y with hy | hy <;> rw [h, hy] <;> decide

private theorem or1_eq_one_r {x y : BitVec 1} (h : y = 1) : (x ||| y) = 1 := by
  rcases BitVec.eq_zero_or_eq_one x with hx | hx <;> rw [hx, h] <;> decide

private theorem or1_eq_zero {x y : BitVec 1} (hx : x = 0) (hy : y = 0) : (x ||| y) = 0 := by
  rw [hx, hy]; decide

private theorem evalICmp_eq_one {w : Nat} {x y : BitVec w} (h : evalICmp .eq x y = 1) : x = y := by
  by_contra hne
  have h0 : evalICmp .eq x y = 0 := by
    show BitVec.ofBool (decide (x = y)) = 0
    rw [show decide (x = y) = false from by simp [hne]]
    rfl
  rw [h0] at h
  exact absurd h (by decide)

private theorem eq8_ef_of_one {b : UInt8}
    (h : evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-17)) = 1) : b = 0xEF := by
  have htoNat := congrArg BitVec.toNat (evalICmp_eq_one h)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    Nat.mod_eq_of_lt b.toNat_lt] at htoNat
  have h239 : b.toNat = 239 := by rw [htoNat]; decide
  exact UInt8.toNat_inj.mp (by simpa using h239)

private theorem eq8_bb_of_one {b : UInt8}
    (h : evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-69)) = 1) : b = 0xBB := by
  have htoNat := congrArg BitVec.toNat (evalICmp_eq_one h)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    Nat.mod_eq_of_lt b.toNat_lt] at htoNat
  have h187 : b.toNat = 187 := by rw [htoNat]; decide
  exact UInt8.toNat_inj.mp (by simpa using h187)

private theorem eq8_bf_of_one {b : UInt8}
    (h : evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-65)) = 1) : b = 0xBF := by
  have htoNat := congrArg BitVec.toNat (evalICmp_eq_one h)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    Nat.mod_eq_of_lt b.toNat_lt] at htoNat
  have h191 : b.toNat = 191 := by rw [htoNat]; decide
  exact UInt8.toNat_inj.mp (by simpa using h191)

/-! ### Memory facts -/

private theorem c3_unchangedOutside_comp {m0 m1 m2 : Mem} {R : List (Nat × Nat)}
    (h1 : UnchangedOutside m0 m1 R) (h2 : UnchangedOutside m1 m2 R) :
    UnchangedOutside m0 m2 R :=
  fun a ha => (h2 a ha).trans (h1 a ha)

private theorem unchangedOutside_writeBytes_same {mem : Mem} {a n : Nat} {bs : List UInt8}
    (h : readBytes mem a n = some bs) (hlen : bs.length = n) (R : List (Nat × Nat)) :
    UnchangedOutside mem (writeBytes mem a bs) R := by
  intro x _
  by_cases hx : a ≤ x ∧ x < a + bs.length
  · rw [show x = a + (x - a) from by omega]
    rw [readByte_writeBytes_at mem bs a (x - a) (by omega)]
    rw [readByte_of_readBytes h (k := x - a) (by omega)]
  · rw [readByte_writeBytes_outside mem bs (by omega)]

private theorem unchangedOutside_writeBytes_region {mem : Mem} {a : Nat} {bs : List UInt8} :
    UnchangedOutside mem (writeBytes mem a bs) [(a, bs.length)] := by
  intro x hx
  rw [readByte_writeBytes_outside mem bs (by
    by_cases h : x < a
    · exact Or.inl h
    · right; by_contra hlt; exact hx (a, bs.length) (by simp) ⟨by omega, by omega⟩)]

private theorem unchangedOutside_writeBytes_inside {m0 m : Mem} {R : List (Nat × Nat)}
    (h : UnchangedOutside m0 m R) {a : Nat} {bs : List UInt8}
    (hin : ∀ k, k < bs.length → ∃ r ∈ R, r.1 ≤ a + k ∧ a + k < r.1 + r.2) :
    UnchangedOutside m0 (writeBytes m a bs) R := by
  intro x hx
  rw [readByte_writeBytes_outside m bs (by
    by_cases h : x < a
    · exact Or.inl h
    · right
      by_contra hlt
      obtain ⟨r, hr, h1, h2⟩ := hin (x - a) (by omega)
      exact hx r hr ⟨by omega, by omega⟩)]
  exact h x hx

private theorem readBytes_replicate_zero {mem : Mem} (a : Nat) :
    ∀ (n k : Nat), k + 8 ≤ n →
      readBytes (writeBytes mem a (List.replicate n 0)) (a + k) 8 =
        some (List.replicate 8 0)
  | n, k, hk => by
      rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_seg mem (List.replicate n 0) a (a + k) 8 (by omega) (by
        simp only [List.length_replicate]; omega)]
      congr 1
      rw [show a + k - a = k from by omega, List.drop_replicate, List.take_replicate]
      congr 1
      omega

private theorem wordBytes_zero : wordBytes 8 0 = List.replicate 8 0 := by decide

private theorem readBytes_one_of_readByte {m : Mem} {a : Nat} {b : UInt8}
    (h : readByte m a = some b) : readBytes m a 1 = some [b] := by
  simp only [readBytes, h, readBytes]

private theorem getD_zero_of_getElem?_some {bs : List UInt8} {b : UInt8}
    (h : bs[0]? = some b) : bs.getD 0 0 = b := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

private theorem getD_one_of_length {bs : List UInt8} (h : 1 < bs.length) :
    bs[1]? = some (bs.getD 1 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hb : bs[1]? with
  | none => rw [List.getElem?_eq_none_iff] at hb; omega
  | some b => rfl

private theorem getD_two_of_length {bs : List UInt8} (h : 2 < bs.length) :
    bs[2]? = some (bs.getD 2 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hb : bs[2]? with
  | none => rw [List.getElem?_eq_none_iff] at hb; omega
  | some b => rfl

private theorem getD_zero_of_length {bs : List UInt8} (h : 0 < bs.length) :
    bs[0]? = some (bs.getD 0 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hb : bs[0]? with
  | none => rw [List.getElem?_eq_none_iff] at hb; omega
  | some b => rfl

/-! ### Terminator and run facts -/

private theorem execTerm_ret_int {s : State} {w : Nat} {o : Operand} {v : Value}
    (h : evalOperand s o = some v) :
    execTerm s (.ret (.int w) (some o)) = .ret (some v) s := by
  simp only [execTerm, h]

private theorem runFuel_jump_succ {calls : Calls} {f : Function} {s s' : State} {o : Outcome}
    {n : Nat} (hs : LeanLLVM.step calls f s = .jump s')
    (h : runFuel calls n f s' = some o) : runFuel calls (n + 1) f s = some o := by
  simp only [runFuel, hs]; exact h

private theorem runFuel_ret_succ {calls : Calls} {f : Function} {s s' : State}
    {v : Option Value} {n : Nat} (hs : LeanLLVM.step calls f s = .ret v s') :
    runFuel calls (n + 1) f s = some (.ret v s'.mem) := by
  simp only [runFuel, hs]
private def entryBlk : Block :=
    { name := "entry"
      instrs :=
        [.alloca "%9" (.int 64) 8,
         .alloca "%10" (.struct "TapeWriter" 72) 8,
         .alloca "%11" (.struct "loads_limits" 24) 8,
         .alloca "%12" (.struct "loads_error" 16) 8,
         .alloca "%13" (.struct "s1_carry" 24) 8,
         .alloca "%14" (.struct "s1_masks" 48) 8,
         .alloca "%15" (.array 2 (.int 64)) 16,
         .alloca "%16" (.int 64) 8,
         .alloca "%17" (.struct "loads_sink" 80) 8,
         .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 8), (.ptr, .reg "%9")],
         .store (.int 64) (lit 64 0) (.reg "%9"),
         .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 72), (.ptr, .reg "%10")],
         .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%11")],
         .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%12")],
         .gep "%18" (.int 8) (.reg "%7") (lit 64 8),
         .gep "%19" (.int 8) (.reg "%7") (lit 64 16),
         .gep "%20" (.int 8) (.reg "%7") (lit 64 24),
         .gep "%21" (.int 8) (.reg "%7") (lit 64 32),
         .gep "%22" (.int 8) (.reg "%7") (lit 64 40),
         .icmp "%23" .ugt 64 (.reg "%1") (.reg "%2"),
         .icmp "%24" .ugt 64 (.reg "%1") (lit 64 1073741823),
         .binop "%25" .or 1 (.reg "%24") (.reg "%23"),
         .callVoid "llvm.memset.p0.i64"
           [(.ptr, .reg "%7"), (.int 8, lit 8 0), (.int 64, lit 64 48), (.int 1, lit 1 0)]]
      term := .condbr (.reg "%25") "26" "27" }
private def blk27 : Block :=
    { name := "27"
      instrs := [.icmp "%28" .ugt 64 (.reg "%1") (lit 64 2)]
      term := .condbr (.reg "%28") "29" "41" }
private def blk29 : Block :=
    { name := "29"
      instrs := [.load "%30" (.int 8) (.reg "%0"),
                 .icmp "%31" .eq 8 (.reg "%30") (lit 8 (-17))]
      term := .condbr (.reg "%31") "32" "41" }
private def blk32 : Block :=
    { name := "32"
      instrs := [.gep "%33" (.int 8) (.reg "%0") (lit 64 1),
                 .load "%34" (.int 8) (.reg "%33"),
                 .icmp "%35" .eq 8 (.reg "%34") (lit 8 (-69))]
      term := .condbr (.reg "%35") "36" "41" }
private def blk36 : Block :=
    { name := "36"
      instrs := [.gep "%37" (.int 8) (.reg "%0") (lit 64 2),
                 .load "%38" (.int 8) (.reg "%37"),
                 .icmp "%39" .eq 8 (.reg "%38") (lit 8 (-65))]
      term := .condbr (.reg "%39") "40" "41" }
private def blk40 : Block :=
    { name := "40"
      instrs := [.store (.int 64) (lit 64 1) (.reg "%7"),
                 .store (.int 64) (lit 64 16) (.reg "%18")]
      term := .br "245" }
private def blk41 : Block :=
    { name := "41"
      instrs :=
        [.binop "%42" .add 64 (.reg "%1") (lit 64 63),
         .binop "%43" .lshr 64 (.reg "%42") (lit 64 6),
         .binop "%44" .and 64 (.reg "%42") (lit 64 2147483584),
         .binop "%45" .or 64 (.reg "%44") (lit 64 8),
         .binop "%46" .add 64 (.reg "%44") (lit 64 72),
         .binop "%47" .add 64 (.reg "%1") (lit 64 64),
         .binop "%48" .add 64 (.reg "%45") (.reg "%46"),
         .binop "%49" .shl 64 (.reg "%48") (lit 64 2),
         .binop "%50" .add 64 (.reg "%1") (lit 64 163),
         .binop "%51" .add 64 (.reg "%50") (.reg "%47"),
         .binop "%52" .add 64 (.reg "%51") (.reg "%49"),
         .call "%53" (.ptr) "malloc" [(.int 64, .reg "%52")],
         .icmpPtr "%54" .eq (.reg "%53") (.imm .null)]
      term := .condbr (.reg "%54") "55" "56" }
private def blk55 : Block :=
    { name := "55"
      instrs := [.store (.int 64) (lit 64 5) (.reg "%7")]
      term := .br "245" }
private def blk245 : Block :=
    { name := "245"
      instrs := [.phi "%246" (.int 64)
        [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)]]
      term := .ret (.int 64) (some (.reg "%246")) }
private def c63 : BitVec 64 :=
BitVec.ofInt 64 63
private def c6 : BitVec 64 :=
BitVec.ofInt 64 6
private def c2147483584 : BitVec 64 :=
BitVec.ofInt 64 2147483584
private def c8 : BitVec 64 :=
BitVec.ofInt 64 8
private def c72 : BitVec 64 :=
BitVec.ofInt 64 72
private def c64 : BitVec 64 :=
BitVec.ofInt 64 64
private def c2 : BitVec 64 :=
BitVec.ofInt 64 2
private def c163 : BitVec 64 :=
BitVec.ofInt 64 163
private def envInOf {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Env :=
    [("%0", .ptr fr.data), ("%1", .int 64 (BitVec.ofNat 64 bs.length)),
     ("%2", .int 64 (BitVec.ofNat 64 l.maxInput)),
     ("%3", .int 64 (BitVec.ofNat 64 l.maxDepth)),
     ("%4", .int 64 (BitVec.ofNat 64 l.maxTokens)),
     ("%5", .ptr fr.recv), ("%6", .int 64 (BitVec.ofNat 64 fr.cap)),
     ("%7", .ptr fr.out)]
private def v23Of (l : Limits) (bs : List UInt8) : BitVec 1 :=
    evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 l.maxInput)
private def v24Of (bs : List UInt8) : BitVec 1 :=
    evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 1073741823)
private def v25Of (l : Limits) (bs : List UInt8) : BitVec 1 :=
(v24Of bs) ||| (v23Of l bs)
private def envEndOf {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Env :=
    cells [("%25", .int 1 (v25Of l bs)), ("%24", .int 1 (v24Of bs)), ("%23", .int 1 (v23Of l bs)),
      ("%22", .ptr (fr.out + 40)), ("%21", .ptr (fr.out + 32)),
      ("%20", .ptr (fr.out + 24)), ("%19", .ptr (fr.out + 16)),
      ("%18", .ptr (fr.out + 8)),
      ("%17", .ptr (fr.alloc + 8 + 72 + 24 + 16 + 24 + 48 + 16 + 8)),
      ("%16", .ptr (fr.alloc + 8 + 72 + 24 + 16 + 24 + 48 + 16)),
      ("%15", .ptr (fr.alloc + 8 + 72 + 24 + 16 + 24 + 48)),
      ("%14", .ptr (fr.alloc + 8 + 72 + 24 + 16 + 24)),
      ("%13", .ptr (fr.alloc + 8 + 72 + 24 + 16)),
      ("%12", .ptr (fr.alloc + 8 + 72 + 24)),
      ("%11", .ptr (fr.alloc + 8 + 72)),
      ("%10", .ptr (fr.alloc + 8)),
      ("%9", .ptr fr.alloc)] (envInOf fr)
private def nextAOf {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Nat :=
fr.alloc + 8 + 72 + 24 + 16 + 24 + 48 + 16 + 8 + 80
private def memAllocOf {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Mem :=
writeBytes mem fr.alloc (wordBytes 8 0)
private def memEntryOf {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Mem :=
writeBytes (memAllocOf fr mem) fr.out (List.replicate 48 0)
private def s0Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := mem, next := fr.alloc, pc := "entry", pre := none }
private def s1Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := (memEntryOf fr mem), next := (nextAOf fr), pc := "entry", pre := none }
  -- normalisation facts the chains need at their ends
private def env27Of (l : Limits) (bs : List UInt8) : Env → Env :=
fun env0 =>
    cells [("%28", .int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2)))] env0
private def env29Of : UInt8 → Env → Env :=
fun b env0 =>
    cells [("%31", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-17)))),
           ("%30", .int 8 (BitVec.ofNat 8 b.toNat))] env0
private def env32Of (a : Nat) : UInt8 → Env → Env :=
fun b env0 =>
    cells [("%35", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-69)))),
           ("%34", .int 8 (BitVec.ofNat 8 b.toNat)),
           ("%33", .ptr (a + 1))] env0
private def env36Of (a : Nat) : UInt8 → Env → Env :=
fun b env0 =>
    cells [("%39", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-65)))),
           ("%38", .int 8 (BitVec.ofNat 8 b.toNat)),
           ("%37", .ptr (a + 2))] env0
private def env246Of : BitVec 64 → Env → Env :=
fun v env0 => cells [("%246", .int 64 v)] env0
  -- the arena block's arithmetic
private def x0Of (bs : List UInt8) : BitVec 64 :=
BitVec.ofNat 64 bs.length
private def w42Of (bs : List UInt8) : BitVec 64 :=
(x0Of bs) + c63
private def w43Of (bs : List UInt8) : BitVec 64 :=
(w42Of bs) >>> c6.toNat
private def w44Of (bs : List UInt8) : BitVec 64 :=
(w42Of bs) &&& c2147483584
private def w45Of (bs : List UInt8) : BitVec 64 :=
(w44Of bs) ||| c8
private def w46Of (bs : List UInt8) : BitVec 64 :=
(w44Of bs) + c72
private def w47Of (bs : List UInt8) : BitVec 64 :=
(x0Of bs) + c64
private def w48Of (bs : List UInt8) : BitVec 64 :=
(w45Of bs) + (w46Of bs)
private def w49Of (bs : List UInt8) : BitVec 64 :=
(w48Of bs) <<< c2.toNat
private def w50Of (bs : List UInt8) : BitVec 64 :=
(x0Of bs) + c163
private def w51Of (bs : List UInt8) : BitVec 64 :=
(w50Of bs) + (w47Of bs)
private def w52Of (bs : List UInt8) : BitVec 64 :=
(w51Of bs) + (w49Of bs)
private def env41FnOf (bs : List UInt8) : Env → Env :=
fun env0 =>
    cells [("%54", .int 1 (BitVec.ofBool ((0 : Nat) = 0))),
           ("%53", .ptr 0),
           ("%52", .int 64 (w52Of bs)), ("%51", .int 64 (w51Of bs)), ("%50", .int 64 (w50Of bs)),
           ("%49", .int 64 (w49Of bs)), ("%48", .int 64 (w48Of bs)), ("%47", .int 64 (w47Of bs)),
           ("%46", .int 64 (w46Of bs)), ("%45", .int 64 (w45Of bs)), ("%44", .int 64 (w44Of bs)),
           ("%43", .int 64 (w43Of bs)), ("%42", .int 64 (w42Of bs))] env0
  -- block runs
private theorem hpow : 2 ^ 30 - 1 = 1073741823 := by decide
private theorem htoNat0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
private theorem hstore1 : (BitVec.ofInt 64 1).toNat = 1 := by decide
private theorem hstore2 : (BitVec.ofInt 64 2).toNat = 2 := by decide
private theorem hstore5 : (BitVec.ofInt 64 5).toNat = 5 := by decide
private theorem hstore16 : (BitVec.ofInt 64 16).toNat = 16 := by decide
private theorem h48nat : (BitVec.ofInt 64 48).toNat = 48 := by decide
private theorem h8nat0 : (BitVec.ofInt 8 0).toNat = 0 := by decide
private theorem hgep1 : ((BitVec.ofInt 64 1).signExtend 64).toNat = 1 := by decide
private theorem hgep2 : ((BitVec.ofInt 64 2).signExtend 64).toNat = 2 := by decide
private theorem hgep8 : ((BitVec.ofInt 64 8).signExtend 64).toNat = 8 := by decide
private theorem hgep16 : ((BitVec.ofInt 64 16).signExtend 64).toNat = 16 := by decide
private theorem hgep24 : ((BitVec.ofInt 64 24).signExtend 64).toNat = 24 := by decide
private theorem hgep32 : ((BitVec.ofInt 64 32).signExtend 64).toNat = 32 := by decide
private theorem hgep40 : ((BitVec.ofInt 64 40).signExtend 64).toNat = 40 := by decide
private theorem hpos8 : (BitVec.signExtend 64 (BitVec.ofInt 64 8)).toNat < 2 ^ 63 := by decide
private theorem hpos16 : (BitVec.signExtend 64 (BitVec.ofInt 64 16)).toNat < 2 ^ 63 := by decide
private theorem hpos24 : (BitVec.signExtend 64 (BitVec.ofInt 64 24)).toNat < 2 ^ 63 := by decide
private theorem hpos32 : (BitVec.signExtend 64 (BitVec.ofInt 64 32)).toNat < 2 ^ 63 := by decide
private theorem hpos40 : (BitVec.signExtend 64 (BitVec.ofInt 64 40)).toNat < 2 ^ 63 := by decide
private theorem hszInt : Ty.sizeBytes (.int 64) = 8 := by decide
private theorem hszTW : Ty.sizeBytes (.struct "TapeWriter" 72) = 72 := by decide
private theorem hszLim : Ty.sizeBytes (.struct "loads_limits" 24) = 24 := by decide
private theorem hszErr : Ty.sizeBytes (.struct "loads_error" 16) = 16 := by decide
private theorem hszCar : Ty.sizeBytes (.struct "s1_carry" 24) = 24 := by decide
private theorem hszMsk : Ty.sizeBytes (.struct "s1_masks" 48) = 48 := by decide
private theorem hszArr : Ty.sizeBytes (.array 2 (.int 64)) = 16 := by decide
private theorem hszSnk : Ty.sizeBytes (.struct "loads_sink" 80) = 80 := by decide
private theorem hfindEntry : tapeStagingFunction.findBlock "entry" = some entryBlk := by decide
private theorem hfind27 : tapeStagingFunction.findBlock "27" = some blk27 := by decide
private theorem hfind29 : tapeStagingFunction.findBlock "29" = some blk29 := by decide
private theorem hfind32 : tapeStagingFunction.findBlock "32" = some blk32 := by decide
private theorem hfind36 : tapeStagingFunction.findBlock "36" = some blk36 := by decide
private theorem hfind40 : tapeStagingFunction.findBlock "40" = some blk40 := by decide
private theorem hfind41 : tapeStagingFunction.findBlock "41" = some blk41 := by decide
private theorem hfind55 : tapeStagingFunction.findBlock "55" = some blk55 := by decide
private theorem hfind245 : tapeStagingFunction.findBlock "245" = some blk245 := by decide
private theorem hwordN {bs : List UInt8} (hbslt : bs.length < 2 ^ 64) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbslt]
private theorem hmaxNat {l : Limits} (hmaxlt : l.maxInput < 2 ^ 64) :
    (BitVec.ofNat 64 l.maxInput).toNat = l.maxInput := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmaxlt]
private theorem hEntryState {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    EntryState tapeStagingFunction fr.args mem fr.alloc = stateAt (envInOf fr) (s0Of fr mem) := by
  simp only [EntryState, tapeStagingFunction, StageFrame.args, envInOf, s0Of, stateAt,
    Function.entry?]
  rfl
private theorem entryRun {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    ∀ (calls : Calls)
      (hlife : ∀ (a : List Value) (m : Mem) (nx : Nat),
        calls "llvm.lifetime.start.p0" a m nx = some { ret := voidRet, mem := m, next := nx })
      (hset : ∀ (m : Mem) (nx : Nat),
        calls "llvm.memset.p0.i64"
          [.ptr fr.out, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 48),
            .int 1 (BitVec.ofInt 1 0)] m nx =
          some { ret := voidRet, mem := writeBytes m fr.out (List.replicate 48 0),
                 next := nx }),
      denoteCode calls entryBlk.instrs (stateAt (envInOf fr) (s0Of fr mem)) = some (stateAt (envEndOf fr) (s1Of fr mem)) := by
  intro calls hlife hset
  dsimp only [entryBlk]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_alloca _ _ _ _ _ _ _]
  rw [denoteCode_callVoid2 _ _ _ _ _ _ ?_ ?_ ?_ _]
  rw [denoteCode_store_imm64 (a := fr.alloc) (c := BitVec.ofInt 64 0) _ _ _ _ ?_ _]
  rw [denoteCode_callVoid2 _ _ _ _ _ _ ?_ ?_ ?_ _]
  rw [denoteCode_callVoid2 _ _ _ _ _ _ ?_ ?_ ?_ _]
  rw [denoteCode_callVoid2 _ _ _ _ _ _ ?_ ?_ ?_ _]
  rw [denoteCode_gep8_imm (a := fr.out) _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_gep8_imm (a := fr.out) _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_gep8_imm (a := fr.out) _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_gep8_imm (a := fr.out) _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_gep8_imm (a := fr.out) _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_icmp_ugt_reg (x := BitVec.ofNat 64 bs.length)
    (y := BitVec.ofNat 64 l.maxInput) _ _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_icmp_ugt_imm (x := BitVec.ofNat 64 bs.length)
    (c := BitVec.ofInt 64 1073741823) _ _ _ _ _ ?_ _]
  rw [denoteCode_or1_reg
    (x := evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 1073741823))
    (y := evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 l.maxInput))
    _ _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_callVoid4 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ _]
  all_goals (try (first
    | assumption
    | (simp only [cells]
       repeat rw [lookupName_cons_ne _ _ (by decide)]
       rw [lookupName_cons_self]
       all_goals (try rfl))
    | (unfold evalOperand; rfl)
    | exact hlife _ _ _
    | exact hset _ _
    | exact hpos8
    | exact hpos16
    | exact hpos24
    | exact hpos32
    | exact hpos40))
  all_goals (try (first
    | assumption
    | (simp only [cells]
       repeat rw [lookupName_cons_ne _ _ (by decide)]
       rw [lookupName_cons_self]
       all_goals (try rfl))
    | (unfold evalOperand; rfl)
    | exact hlife _ _ _
    | exact hset _ _
    | exact hpos8
    | exact hpos16
    | exact hpos24
    | exact hpos32
    | exact hpos40))
  all_goals (try (first
    | assumption
    | (simp only [cells]
       repeat rw [lookupName_cons_ne _ _ (by decide)]
       rw [lookupName_cons_self]
       all_goals (try rfl))
    | (unfold evalOperand; rfl)
    | exact hlife _ _ _
    | exact hset _ _
    | exact hpos8
    | exact hpos16
    | exact hpos24
    | exact hpos32
    | exact hpos40))
  all_goals (try (simp only [s1Of, memEntryOf, memAllocOf, nextAOf, envEndOf, cells,
    v23Of, v24Of, v25Of, wordBytes, denoteCode_nil,
    hszInt, hszTW, hszLim, hszErr, hszCar, hszMsk, hszArr, hszSnk,
    htoNat0, hgep8, hgep16, hgep24, hgep32, hgep40]))
  all_goals (try (dsimp only [s0Of, s1Of, memEntryOf, memAllocOf, nextAOf, envEndOf, envInOf, v23Of, v24Of, v25Of]))
  all_goals (try decide)
  all_goals (try rfl)
  all_goals (try (first | exact LeanLLVM.Refinement.BlockEval.evalOperand_lit_of _ _ _ | rfl))

/-! ### The gate's decision slices, as instruction-level steps -/

private theorem h27run (l : Limits) (bs : List UInt8) (calls : Calls) (env0 : Env) (st : State)
    (h1 : lookupName env0 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))) :
    denoteCode calls blk27.instrs (stateAt env0 st) = some (stateAt (env27Of l bs env0) st) := by
  dsimp only [blk27]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_icmp_ugt_imm (x := BitVec.ofNat 64 bs.length) (c := BitVec.ofInt 64 2)
    _ _ _ _ _ h1 _]
  simp only [env27Of, cells, State.bindAll, denoteCode]
  rfl
private theorem h29run (calls : Calls) (env0 : Env) (st : State) (b : UInt8) {a : Nat}
    (h0 : lookupName env0 "%0" = some (.ptr a))
    (hr : readBytes st.mem a 1 = some [b]) :
    denoteCode calls blk29.instrs (stateAt env0 st) = some (stateAt (env29Of b env0) st) := by
  dsimp only [blk29]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_load8 (a := a) (b := b) _ _ _ _ _ h0 hr _]
  rw [denoteCode_icmp_eq_imm_w (w := 8) (x := BitVec.ofNat 8 b.toNat)
    (c := BitVec.ofInt 8 (-17)) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) _]
  simp only [env29Of, cells, State.bindAll, denoteCode]
  rfl
private theorem h32run (calls : Calls) (env0 : Env) (st : State) (b : UInt8) {a : Nat}
    (h0 : lookupName env0 "%0" = some (.ptr a))
    (hr : readBytes st.mem (a + 1) 1 = some [b]) :
    denoteCode calls blk32.instrs (stateAt env0 st) = some (stateAt (env32Of a b env0) st) := by
  dsimp only [blk32]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_gep8_imm (a := a) (c := BitVec.ofInt 64 1)
    _ _ _ _ _ h0 (by rw [hgep1]; decide) _]
  simp only [hgep1]
  rw [denoteCode_load8 (a := a + 1) (b := b) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) hr _]
  rw [denoteCode_icmp_eq_imm_w (w := 8) (x := BitVec.ofNat 8 b.toNat)
    (c := BitVec.ofInt 8 (-69)) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) _]
  simp only [env32Of, cells, State.bindAll, denoteCode, hgep1]
  rfl
private theorem h36run (calls : Calls) (env0 : Env) (st : State) (b : UInt8) {a : Nat}
    (h0 : lookupName env0 "%0" = some (.ptr a))
    (hr : readBytes st.mem (a + 2) 1 = some [b]) :
    denoteCode calls blk36.instrs (stateAt env0 st) = some (stateAt (env36Of a b env0) st) := by
  dsimp only [blk36]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_gep8_imm (a := a) (c := BitVec.ofInt 64 2)
    _ _ _ _ _ h0 (by rw [hgep2]; decide) _]
  simp only [hgep2]
  rw [denoteCode_load8 (a := a + 2) (b := b) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) hr _]
  rw [denoteCode_icmp_eq_imm_w (w := 8) (x := BitVec.ofNat 8 b.toNat)
    (c := BitVec.ofInt 8 (-65)) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) _]
  simp only [env36Of, cells, State.bindAll, denoteCode, hgep2]
  rfl
private theorem h40run (calls : Calls) (env0 : Env) (st : State) {o7 o18 : Nat}
    (h7 : lookupName env0 "%7" = some (.ptr o7))
    (h18 : lookupName env0 "%18" = some (.ptr o18)) :
    denoteCode calls blk40.instrs (stateAt env0 st) = some (stateAt env0
      { st with mem :=
        (writeBytes (writeBytes st.mem o7 (wordBytes 8 1)) o18 (wordBytes 8 16)) }) := by
  dsimp only [blk40]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 1) (a := o7) _ _ _ _ h7 _]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 16) (a := o18) _ _ _ _ h18 _]
  simp only [State.bindAll, denoteCode, hstore1, hstore16]
  rfl
private theorem h55run (calls : Calls) (env0 : Env) (st : State) {o : Nat}
    (h7 : lookupName env0 "%7" = some (.ptr o)) :
    denoteCode calls blk55.instrs (stateAt env0 st) = some (stateAt env0
      { st with mem := writeBytes st.mem o (wordBytes 8 5) }) := by
  dsimp only [blk55]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 5) (a := o) _ _ _ _ h7 _]
  simp only [State.bindAll, denoteCode, hstore5]
  rfl
private theorem h41run (bs : List UInt8) (calls : Calls) (env0 : Env) (st : State)
    (h1 : lookupName env0 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hmalloc : ∀ (n : BitVec 64) (m : Mem) (nx : Nat),
      calls "malloc" [.int 64 n] m nx = some { ret := .ptr 0, mem := m, next := nx }) :
    denoteCode calls blk41.instrs (stateAt env0 st) = some (stateAt (env41FnOf bs env0) st) := by
  dsimp only [blk41, env41FnOf, w42Of, w43Of, w44Of, w45Of, w46Of, w47Of, w48Of, w49Of, w50Of, w51Of, w52Of,
    x0Of, c63, c6, c2147483584, c8, c72, c64, c2, c163]
  simp only [lit, JsonPipelineIR.lit]
  repeat block_step
  rw [denoteCode_call1 _ _ _ _ _ _ _
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of _ _ _ _ (by exact lookupName_cons_self _ _ _))
    (hmalloc _ _ _) _]
  rw [denoteCode_icmpPtr_eq_null _ _ _ _ _ (by exact lookupName_cons_self _ _ _) _]
  block_close
private theorem h245run (calls : Calls) (env0 : Env) (st : State) (p : String)
    (v : BitVec 64) (op : Operand)
    (hpre : st.pre = some p)
    (hinc : phiIncoming p [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)] = some op)
    (hop : evalOperand (stateAt env0 st) op = some (.int 64 v)) :
    denoteCode calls blk245.instrs (stateAt env0 st) = some (stateAt (env246Of v env0) st) := by
  dsimp only [blk245]
  rw [denoteCode_phi (calls := calls) (env := env0) (s := st) (d := "%246")
    (ty := .int 64)
    (inc := [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)])
    (p := p) (op := op) (v := .int 64 v) hpre hinc hop [] (by rfl)]
  simp only [denoteCode_nil, State.bindAll, env246Of, cells]

/-! ### States along the gate's two refusal paths -/

private def s27Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := memEntryOf fr mem, next := nextAOf fr, pc := "27", pre := some "entry" }
private def s29Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := memEntryOf fr mem, next := nextAOf fr, pc := "29", pre := some "27" }
private def s32Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := memEntryOf fr mem, next := nextAOf fr, pc := "32", pre := some "29" }
private def s36Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := memEntryOf fr mem, next := nextAOf fr, pc := "36", pre := some "32" }
private def s40Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := memEntryOf fr mem, next := nextAOf fr, pc := "40", pre := some "36" }
private def s41Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ (s1Of fr mem) with pc := "41", pre := some "27" }
private def M3Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Mem :=
writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 5)

/-! ### The entry step and its call facts -/

private theorem entryStepFalse {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    ∀ (calls : Calls)
      (hlife : ∀ (a : List Value) (m : Mem) (nx : Nat),
        calls "llvm.lifetime.start.p0" a m nx = some { ret := voidRet, mem := m, next := nx })
      (hset : ∀ (m : Mem) (nx : Nat),
        calls "llvm.memset.p0.i64"
          [.ptr fr.out, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 48),
            .int 1 (BitVec.ofInt 1 0)] m nx =
          some { ret := voidRet, mem := writeBytes m fr.out (List.replicate 48 0),
                 next := nx }),
      lookupName (envEndOf fr) "%25" = some (.int 1 0) →
      LeanLLVM.step calls tapeStagingFunction (stateAt (envInOf fr) (s0Of fr mem)) =
        Ctrl.jump (stateAt (envEndOf fr) (s27Of fr mem)) := by
  intro calls hlife hset hlk
  have hfind : tapeStagingFunction.findBlock (stateAt (envInOf fr) (s0Of fr mem)).pc = some entryBlk := by
    show tapeStagingFunction.findBlock "entry" = some entryBlk
    exact hfindEntry
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind ((entryRun fr mem) calls hlife hset)]
  rw [show entryBlk.term = .condbr (.reg "%25") "26" "27" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (envEndOf fr) (s1Of fr mem) "%25" (.int 1 0) hlk) rfl]
  simp only [stateAt, s27Of, s1Of]
private theorem hmemEntry_data {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (p n : Nat), fr.data ≤ p → p + n ≤ fr.data + bs.length →
      readBytes (memEntryOf fr mem) p n = readBytes mem p n := by
  intro p n hp hpn
  simp only [memEntryOf, memAllocOf]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ (List.replicate 48 0) fr.out p n (by
    rcases hsepDataOut with h | h
    · left; omega
    · right; simp only [List.length_replicate]; omega)]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ (wordBytes 8 0) fr.alloc p n (by
    rcases hsepAllocData with h | h
    · right; simp only [wordBytes, natToBytes_length]; omega
    · left; omega)]
private theorem hlifeStage {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    ∀ (a : List Value) (m : Mem) (nx : Nat),
      stageCalls fr.base fr.arena.win "llvm.lifetime.start.p0" a m nx =
        some { ret := voidRet, mem := m, next := nx } := by
  intro a m nx; simp only [stageCalls]; rfl
private theorem hsetStage {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    ∀ (m : Mem) (nx : Nat),
      stageCalls fr.base fr.arena.win "llvm.memset.p0.i64"
        [.ptr fr.out, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 48),
          .int 1 (BitVec.ofInt 1 0)] m nx =
        some { ret := voidRet, mem := writeBytes m fr.out (List.replicate 48 0),
               next := nx } := by
  intro m nx
  simp only [stageCalls, h48nat, h8nat0, show UInt8.ofNat 0 = (0 : UInt8) from by decide]
  rfl
private theorem hlifeNull {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    ∀ (a : List Value) (m : Mem) (nx : Nat),
      stageCallsNull fr.arena.win "llvm.lifetime.start.p0" a m nx =
        some { ret := voidRet, mem := m, next := nx } := by
  intro a m nx; simp only [stageCallsNull, stageCalls]; rfl
private theorem hsetNull {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    ∀ (m : Mem) (nx : Nat),
      stageCallsNull fr.arena.win "llvm.memset.p0.i64"
        [.ptr fr.out, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 48),
          .int 1 (BitVec.ofInt 1 0)] m nx =
        some { ret := voidRet, mem := writeBytes m fr.out (List.replicate 48 0),
               next := nx } := by
  intro m nx
  simp only [stageCallsNull, stageCalls, h48nat, h8nat0,
    show UInt8.ofNat 0 = (0 : UInt8) from by decide]
  rfl
private theorem hmallocNull {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    ∀ (n : BitVec 64) (m : Mem) (nx : Nat),
      stageCallsNull fr.arena.win "malloc" [.int 64 n] m nx =
        some { ret := .ptr 0, mem := m, next := nx } := by
  intro n m nx; simp only [stageCallsNull]; rfl
private theorem hv25zero {l : Limits} {bs : List UInt8} (hbslt : bs.length < 2 ^ 64)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)) :
    v25Of l bs = 0 := by
  have hwN : (BitVec.ofNat 64 bs.length).toNat = bs.length := hwordN hbslt
  have hxN : (BitVec.ofNat 64 l.maxInput).toNat = l.maxInput := hmaxNat hmaxlt
  have hnm : ¬ bs.length > l.maxInput := fun h => hlong (Or.inl h)
  have hn2 : ¬ bs.length > 2 ^ 30 - 1 := fun h => hlong (Or.inr h)
  have hn2' : ¬ (1073741823 < bs.length) := fun hh => hn2 (by rw [hpow]; exact hh)
  simp only [v25Of, v23Of, v24Of]
  apply or1_eq_zero
  · exact evalICmp_ugt_eq_zero (by
      rw [show (BitVec.ofInt 64 1073741823).toNat = 1073741823 from by decide, hwN]
      exact hn2')
  · exact evalICmp_ugt_eq_zero (by rw [hwN, hxN]; exact hnm)
private theorem h25zero {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)) :
    lookupName (envEndOf fr) "%25" = some (.int 1 0) := by
  have hraw : lookupName (envEndOf fr) "%25" = some (.int 1 (v25Of l bs)) := by
    simp only [envEndOf, cells]; exact lookupName_cons_self _ _ _
  rw [hraw, hv25zero hbslt hmaxlt hlong]
private theorem h1At {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    lookupName (envEndOf fr) "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
  simp only [envEndOf, cells]; block_lk
private theorem h7At {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    lookupName (envEndOf fr) "%7" = some (.ptr fr.out) := by
  simp only [envEndOf, cells]; block_lk
private theorem h18At {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    lookupName (envEndOf fr) "%18" = some (.ptr (fr.out + 8)) := by
  simp only [envEndOf, cells]; block_lk
private theorem h0At {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    lookupName (envEndOf fr) "%0" = some (.ptr fr.data) := by
  simp only [envEndOf, cells]; block_lk

/-! ### The narrow blocks' control steps -/

private theorem step27T (l : Limits) (bs : List UInt8) (calls : Calls) (e : Env) (st : State)
    (hpc : st.pc = "27")
    (h1 : lookupName e "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hv : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env27Of l bs e) { st with pc := "29", pre := some st.pc }) := by
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk27 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind27
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (h27run l bs calls e st h1)]
  rw [show blk27.term = .condbr (.reg "%28") "29" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_true
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env27Of l bs e) st "%28"
      (.int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2)))
      (by simp only [env27Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step27F (l : Limits) (bs : List UInt8) (calls : Calls) (e : Env) (st : State)
    (hpc : st.pc = "27")
    (h1 : lookupName e "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hv : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 0) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env27Of l bs e) { st with pc := "41", pre := some st.pc }) := by
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk27 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind27
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (h27run l bs calls e st h1)]
  rw [show blk27.term = .condbr (.reg "%28") "29" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env27Of l bs e) st "%28"
      (.int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2)))
      (by simp only [env27Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step29T (bs : List UInt8) (calls : Calls) (e : Env) (st st' : State) (a : Nat)
    (hpc : st.pc = "29")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem a 1 = some [bs.getD 0 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 1)
    (hst' : st' = { st with pc := "32", pre := some st.pc }) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env29Of (bs.getD 0 0) e) st') := by
  subst hst'
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk29 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind29
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (h29run calls e st (bs.getD 0 0) h0 hr)]
  rw [show blk29.term = .condbr (.reg "%31") "32" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_true
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env29Of (bs.getD 0 0) e) st "%31"
      (.int 1 (evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17))))
      (by simp only [env29Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step29F (bs : List UInt8) (calls : Calls) (e : Env) (st st' : State) (a : Nat)
    (hpc : st.pc = "29")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem a 1 = some [bs.getD 0 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 0)
    (hst' : st' = { st with pc := "41", pre := some st.pc }) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env29Of (bs.getD 0 0) e) st') := by
  subst hst'
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk29 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind29
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (h29run calls e st (bs.getD 0 0) h0 hr)]
  rw [show blk29.term = .condbr (.reg "%31") "32" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env29Of (bs.getD 0 0) e) st "%31"
      (.int 1 (evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17))))
      (by simp only [env29Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step32T (bs : List UInt8) (calls : Calls) (e : Env) (st st' : State) (a : Nat)
    (hpc : st.pc = "32")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem (a + 1) 1 = some [bs.getD 1 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1)
    (hst' : st' = { st with pc := "36", pre := some st.pc }) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env32Of a (bs.getD 1 0) e) st') := by
  subst hst'
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk32 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind32
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (h32run calls e st (bs.getD 1 0) h0 hr)]
  rw [show blk32.term = .condbr (.reg "%35") "36" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_true
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env32Of a (bs.getD 1 0) e) st "%35"
      (.int 1 (evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69))))
      (by simp only [env32Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step32F (bs : List UInt8) (calls : Calls) (e : Env) (st st' : State) (a : Nat)
    (hpc : st.pc = "32")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem (a + 1) 1 = some [bs.getD 1 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 0)
    (hst' : st' = { st with pc := "41", pre := some st.pc }) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env32Of a (bs.getD 1 0) e) st') := by
  subst hst'
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk32 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind32
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (h32run calls e st (bs.getD 1 0) h0 hr)]
  rw [show blk32.term = .condbr (.reg "%35") "36" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env32Of a (bs.getD 1 0) e) st "%35"
      (.int 1 (evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69))))
      (by simp only [env32Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step36T (bs : List UInt8) (calls : Calls) (e : Env) (st : State) {a : Nat}
    (hpc : st.pc = "36")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem (a + 2) 1 = some [bs.getD 2 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 1) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env36Of a (bs.getD 2 0) e)
        { st with pc := "40", pre := some st.pc }) := by
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk36 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind36
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (h36run calls e st (bs.getD 2 0) h0 hr)]
  rw [show blk36.term = .condbr (.reg "%39") "40" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_true
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env36Of a (bs.getD 2 0) e) st "%39"
      (.int 1 (evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65))))
      (by simp only [env36Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step36F (bs : List UInt8) (calls : Calls) (e : Env) (st st' : State) (a : Nat)
    (hpc : st.pc = "36")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem (a + 2) 1 = some [bs.getD 2 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 0)
    (hst' : st' = { st with pc := "41", pre := some st.pc }) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env36Of a (bs.getD 2 0) e) st') := by
  subst hst'
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk36 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind36
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (h36run calls e st (bs.getD 2 0) h0 hr)]
  rw [show blk36.term = .condbr (.reg "%39") "40" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env36Of a (bs.getD 2 0) e) st "%39"
      (.int 1 (evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65))))
      (by simp only [env36Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt]
private theorem step40 (calls : Calls) (e : Env) (st : State) {o7 o18 : Nat}
    (hpc : st.pc = "40")
    (h7 : lookupName e "%7" = some (.ptr o7))
    (h18 : lookupName e "%18" = some (.ptr o18)) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt e { st with
        mem := writeBytes (writeBytes st.mem o7 (wordBytes 8 1)) o18 (wordBytes 8 16)
        pc := "245"
        pre := some st.pc }) := by
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk40 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind40
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (h40run calls e st h7 h18)]
  rw [show blk40.term = .br "245" from rfl, LeanLLVM.Refinement.JsonEntrySteps.execTerm_br]
  simp only [stateAt]
private theorem step55 (calls : Calls) (e : Env) (st : State) {o : Nat}
    (hpc : st.pc = "55")
    (h7 : lookupName e "%7" = some (.ptr o)) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt e { st with
        mem := writeBytes st.mem o (wordBytes 8 5)
        pc := "245"
        pre := some st.pc }) := by
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk55 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind55
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (h55run calls e st h7)]
  rw [show blk55.term = .br "245" from rfl, LeanLLVM.Refinement.JsonEntrySteps.execTerm_br]
  simp only [stateAt]
private theorem step245 (calls : Calls) (e : Env) (st : State) (p : String)
    (v : BitVec 64) (op : Operand)
    (hpc : st.pc = "245") (hpre : st.pre = some p)
    (hinc : phiIncoming p [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)] = some op)
    (hop : evalOperand (stateAt e st) op = some (.int 64 v)) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      .ret (some (.int 64 v)) (stateAt (env246Of v e) st) := by
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk245 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind245
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (h245run calls e st p v op hpre hinc hop)]
  rw [show blk245.term = .ret (.int 64) (some (.reg "%246")) from rfl]
  rw [execTerm_ret_int (v := .int 64 v)
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env246Of v e) st "%246"
      (.int 64 v) (by simp only [env246Of, cells]; exact lookupName_cons_self _ _ _))]

/-! ### The run-fuel successor at a memory state -/

private theorem runFuel_ret_succ_at {calls : Calls} {f : Function} {s s' : State}
    {v : Option Value} {n : Nat} {m : Mem}
    (hs : LeanLLVM.step calls f s = .ret v s') (hm : s'.mem = m) :
    runFuel calls (n + 1) f s = some (.ret v m) := by
  have h := runFuel_ret_succ (n := n) hs
  simpa only [hm] using h

/-! ### Arm 3: the malloc-failure refusal -/

private theorem step41 (bs : List UInt8) (calls : Calls) (e : Env) (st : State)
    (hpc : st.pc = "41")
    (h1 : lookupName e "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hmalloc : ∀ (n : BitVec 64) (m : Mem) (nx : Nat),
      calls "malloc" [.int 64 n] m nx = some { ret := .ptr 0, mem := m, next := nx }) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env41FnOf bs e) { st with pc := "55", pre := some "41" }) := by
  have hfind : tapeStagingFunction.findBlock (stateAt e st).pc = some blk41 := by
    rw [show (stateAt e st).pc = st.pc from rfl, hpc]
    exact hfind41
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (h41run bs calls e st h1 hmalloc)]
  rw [show blk41.term = .condbr (.reg "%54") "55" "56" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_true
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env41FnOf bs e) st "%54"
      (.int 1 (BitVec.ofBool ((0 : Nat) = 0)))
      (by simp only [env41FnOf, cells]; exact lookupName_cons_self _ _ _))
    (show BitVec.ofBool ((0 : Nat) = 0) = 1 from by decide)]
  simp only [stateAt, hpc]

private theorem arm3_tail41 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    ∀ (e : Env) (st : State), st.pc = "41" → st.mem = memEntryOf fr mem →
      lookupName e "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) →
      lookupName e "%7" = some (.ptr fr.out) →
      runFuel (stageCallsNull fr.arena.win) 3 tapeStagingFunction (stateAt e st) =
        some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) := by
  intro e st hpc hst h1 h7
  have hstep41 := step41 bs (stageCallsNull fr.arena.win) e st hpc h1 (hmallocNull fr)
  let s55 : State := { st with pc := "55", pre := some "41" }
  have h7' : lookupName (env41FnOf bs e) "%7" = some (.ptr fr.out) := by
    simp only [env41FnOf, cells]; block_lk
  have hstep55 := step55 (stageCallsNull fr.arena.win) (env41FnOf bs e) s55 rfl h7'
  let s55' : State := { s55 with mem := writeBytes s55.mem fr.out (wordBytes 8 5) }
  let s245 : State := { s55' with pc := "245", pre := some "55" }
  have hstep245 := step245 (stageCallsNull fr.arena.win) (env41FnOf bs e) s245 "55"
    (BitVec.ofNat 64 5) (lit 64 5) rfl rfl (by decide) (by
      have h := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of
        (stateAt (env41FnOf bs e) s245) 64 (BitVec.ofInt 64 5)
      simpa [lit, JsonPipelineIR.lit, show (BitVec.ofInt 64 5) = (BitVec.ofNat 64 5) from by decide] using h)
  have rr1 : runFuel (stageCallsNull fr.arena.win) 1 tapeStagingFunction
      (stateAt (env41FnOf bs e) s245) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) := by
    exact runFuel_ret_succ_at (n := 0) hstep245 (by
      simp only [stateAt, s245, s55', s55, hst, M3Of])
  have rr2 : runFuel (stageCallsNull fr.arena.win) 2 tapeStagingFunction
      (stateAt (env41FnOf bs e) s55) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) :=
    runFuel_jump_succ (n := 1) (by simpa only [s55', s55] using hstep55) rr1
  exact runFuel_jump_succ (n := 2) (by simpa only [s55, hpc] using hstep41) rr2

/-- The state a refusal chain enters block 41 in: the shared memory and next
address, pc `41`, and the predecessor the jump set.  `arm3_tail41` reads only
`pc` and `mem`, so the predecessor stays whatever the entering edge wrote. -/
private def s41From {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (p : String) : State :=
  { env := [], mem := memEntryOf fr mem, next := nextAOf fr, pc := "41", pre := some p }

/-! ### Canonical transition lemmas for the refusal chains

Each lemma states one edge of the gate's decision chain at the exact `sOf`
states the chain walks, so the chains compose with `runFuel_jump_succ` alone:
no `simpa` ever crosses a state or an environment definition between steps. -/

private theorem arm3_g27T {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (calls : Calls)
    (h1 : lookupName (envEndOf fr) "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hv : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1) :
    LeanLLVM.step calls tapeStagingFunction (stateAt (envEndOf fr) (s27Of fr mem)) =
      Ctrl.jump (stateAt (env27Of l bs (envEndOf fr)) (s29Of fr mem)) := by
  have h := step27T l bs calls (envEndOf fr) (s27Of fr mem) (by simp only [s27Of]) h1 hv
  simpa only [s27Of, s29Of] using h

private theorem arm3_g27F {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (calls : Calls)
    (h1 : lookupName (envEndOf fr) "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hv : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 0) :
    LeanLLVM.step calls tapeStagingFunction (stateAt (envEndOf fr) (s27Of fr mem)) =
      Ctrl.jump (stateAt (env27Of l bs (envEndOf fr)) (s41From fr mem "27")) := by
  have h := step27F l bs calls (envEndOf fr) (s27Of fr mem) (by simp only [s27Of]) h1 hv
  simpa only [s27Of, s41From] using h

private theorem arm3_g29T {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (calls : Calls)
    (h0 : lookupName (env27Of l bs (envEndOf fr)) "%0" = some (.ptr fr.data))
    (hr : readBytes (memEntryOf fr mem) fr.data 1 = some [bs.getD 0 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 1) :
    LeanLLVM.step calls tapeStagingFunction
        (stateAt (env27Of l bs (envEndOf fr)) (s29Of fr mem)) =
      Ctrl.jump (stateAt (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))) (s32Of fr mem)) := by
  refine step29T bs calls (env27Of l bs (envEndOf fr)) (s29Of fr mem) (s32Of fr mem) fr.data
    (by simp only [s29Of]) h0 ?_ hv ?_
  · simpa only [s29Of] using hr
  · simp only [s29Of, s32Of]

private theorem arm3_g29F {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (calls : Calls)
    (h0 : lookupName (env27Of l bs (envEndOf fr)) "%0" = some (.ptr fr.data))
    (hr : readBytes (memEntryOf fr mem) fr.data 1 = some [bs.getD 0 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 0) :
    LeanLLVM.step calls tapeStagingFunction
        (stateAt (env27Of l bs (envEndOf fr)) (s29Of fr mem)) =
      Ctrl.jump (stateAt (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))
        (s41From fr mem "29")) := by
  refine step29F bs calls (env27Of l bs (envEndOf fr)) (s29Of fr mem)
    (s41From fr mem "29") fr.data (by simp only [s29Of]) h0 ?_ hv ?_
  · simpa only [s29Of] using hr
  · simp only [s29Of, s41From]

private theorem arm3_g32T {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (calls : Calls)
    (h0 : lookupName (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))) "%0" =
      some (.ptr fr.data))
    (hr : readBytes (memEntryOf fr mem) (fr.data + 1) 1 = some [bs.getD 1 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1) :
    LeanLLVM.step calls tapeStagingFunction
        (stateAt (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))) (s32Of fr mem)) =
      Ctrl.jump (stateAt (env32Of fr.data (bs.getD 1 0)
        (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))) (s36Of fr mem)) := by
  refine step32T bs calls (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))
    (s32Of fr mem) (s36Of fr mem) fr.data (by simp only [s32Of]) h0 ?_ hv ?_
  · simpa only [s32Of] using hr
  · simp only [s32Of, s36Of]

private theorem arm3_g32F {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (calls : Calls)
    (h0 : lookupName (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))) "%0" =
      some (.ptr fr.data))
    (hr : readBytes (memEntryOf fr mem) (fr.data + 1) 1 = some [bs.getD 1 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 0) :
    LeanLLVM.step calls tapeStagingFunction
        (stateAt (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))) (s32Of fr mem)) =
      Ctrl.jump (stateAt (env32Of fr.data (bs.getD 1 0)
        (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))) (s41From fr mem "32")) := by
  refine step32F bs calls (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))
    (s32Of fr mem) (s41From fr mem "32") fr.data (by simp only [s32Of]) h0 ?_ hv ?_
  · simpa only [s32Of] using hr
  · simp only [s32Of, s41From]

private theorem arm3_g36F {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (calls : Calls)
    (h0 : lookupName (env32Of fr.data (bs.getD 1 0)
      (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))) "%0" = some (.ptr fr.data))
    (hr : readBytes (memEntryOf fr mem) (fr.data + 2) 1 = some [bs.getD 2 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 0) :
    LeanLLVM.step calls tapeStagingFunction
        (stateAt (env32Of fr.data (bs.getD 1 0)
          (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))) (s36Of fr mem)) =
      Ctrl.jump (stateAt (env36Of fr.data (bs.getD 2 0)
        (env32Of fr.data (bs.getD 1 0)
          (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))))) (s41From fr mem "36")) := by
  refine step36F bs calls (env32Of fr.data (bs.getD 1 0)
    (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))))
    (s36Of fr mem) (s41From fr mem "36") fr.data (by simp only [s36Of]) h0 ?_ hv ?_
  · simpa only [s36Of] using hr
  · simp only [s36Of, s41From]

private theorem arm3_fuel {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hdata : readBytes mem fr.data bs.length = some bs)
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length)
    (hlong : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF)) :
    runFuel (stageCallsNull fr.arena.win) stageGateBudget tapeStagingFunction
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) := by
  have hstepEntry := entryStepFalse fr mem (stageCallsNull fr.arena.win)
    (hlifeNull fr) (hsetNull fr) (h25zero fr hbslt hmaxlt hlong)
  have h1env27 : lookupName (env27Of l bs (envEndOf fr)) "%1" =
      some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [env27Of, cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h1At fr
  have h7env27 : lookupName (env27Of l bs (envEndOf fr)) "%7" = some (.ptr fr.out) := by
    simp only [env27Of, cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h7At fr
  by_cases hn2 : bs.length > 2
  · have h0env27 : lookupName (env27Of l bs (envEndOf fr)) "%0" = some (.ptr fr.data) := by
      simp only [env27Of, cells]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h0At fr
    have hread0 : readBytes (memEntryOf fr mem) fr.data 1 = some [bs.getD 0 0] := by
      rw [hmemEntry_data fr mem hsepDataOut hsepAllocData fr.data 1 (le_refl _) (by omega)]
      exact readBytes_one_of_readByte (by
        simpa using readByte_of_readBytes hdata (k := 0) (by omega))
    have hread1 : readBytes (memEntryOf fr mem) (fr.data + 1) 1 = some [bs.getD 1 0] := by
      rw [hmemEntry_data fr mem hsepDataOut hsepAllocData (fr.data + 1) 1 (by omega) (by omega)]
      exact readBytes_one_of_readByte (by
        have h := readByte_of_readBytes hdata (k := 1) (by omega)
        simpa using h)
    have hread2 : readBytes (memEntryOf fr mem) (fr.data + 2) 1 = some [bs.getD 2 0] := by
      rw [hmemEntry_data fr mem hsepDataOut hsepAllocData (fr.data + 2) 1 (by omega) (by omega)]
      exact readBytes_one_of_readByte (by
        have h := readByte_of_readBytes hdata (k := 2) (by omega)
        simpa using h)
    have hv28 : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1 :=
      evalICmp_ugt_eq_one (by
        rw [hwordN hbslt, show (BitVec.ofInt 64 2).toNat = 2 from by decide]; omega)
    have hstep27 := arm3_g27T fr mem (stageCallsNull fr.arena.win) (h1At fr) hv28
    have h0e29 : lookupName (env29Of (bs.getD 0 0)
      (env27Of l bs (envEndOf fr))) "%0" = some (.ptr fr.data) := by
      simp only [env29Of, cells]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h0env27
    have h1e29 : lookupName (env29Of (bs.getD 0 0)
      (env27Of l bs (envEndOf fr))) "%1" =
      some (.int 64 (BitVec.ofNat 64 bs.length)) := by
      simp only [env29Of, cells]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h1env27
    have h7e29 : lookupName (env29Of (bs.getD 0 0)
      (env27Of l bs (envEndOf fr))) "%7" = some (.ptr fr.out) := by
      simp only [env29Of, cells]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h7env27
    have h0e32 : lookupName (env32Of fr.data (bs.getD 1 0)
      (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))) "%0" =
      some (.ptr fr.data) := by
      simp only [env32Of, cells]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h0e29
    have h1e32 : lookupName (env32Of fr.data (bs.getD 1 0)
      (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))) "%1" =
      some (.int 64 (BitVec.ofNat 64 bs.length)) := by
      simp only [env32Of, cells]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h1e29
    have h7e32 : lookupName (env32Of fr.data (bs.getD 1 0)
      (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))) "%7" =
      some (.ptr fr.out) := by
      simp only [env32Of, cells]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h7e29
    by_cases hP : BitVec.ofNat 8 (bs.getD 0 0).toNat = BitVec.ofInt 8 (-17)
    · have hv31 := evalICmp_eq_eq_one hP
      have hstep29 := arm3_g29T fr mem (stageCallsNull fr.arena.win) h0env27 hread0 hv31
      by_cases hQ : BitVec.ofNat 8 (bs.getD 1 0).toNat = BitVec.ofInt 8 (-69)
      · have hv35 := evalICmp_eq_eq_one hQ
        have hstep32 := arm3_g32T fr mem (stageCallsNull fr.arena.win) h0e29 hread1 hv35
        by_cases hR : BitVec.ofNat 8 (bs.getD 2 0).toNat = BitVec.ofInt 8 (-65)
        · exfalso
          have hv39 := evalICmp_eq_eq_one hR
          have hb0' : bs[0]? = some 0xEF := by
            have h : bs.getD 0 0 = 0xEF := eq8_ef_of_one hv31
            rw [getD_zero_of_length (by omega)]
            exact congrArg some h
          have hb1' : bs[1]? = some 0xBB := by
            have h : bs.getD 1 0 = 0xBB := eq8_bb_of_one hv35
            rw [getD_one_of_length (by omega)]
            exact congrArg some h
          have hb2' : bs[2]? = some 0xBF := by
            have h : bs.getD 2 0 = 0xBF := eq8_bf_of_one hv39
            rw [getD_two_of_length (by omega)]
            exact congrArg some h
          exact hnotBom ⟨by omega, hb0', hb1', hb2'⟩
        · have hv39 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat)
              (BitVec.ofInt 8 (-65)) = 0 :=
            evalICmp_eq_eq_zero (by simpa using hR)
          have hstep36 := arm3_g36F fr mem (stageCallsNull fr.arena.win) h0e32 hread2 hv39
          have h1e36 : lookupName (env36Of fr.data (bs.getD 2 0)
            (env32Of fr.data (bs.getD 1 0)
              (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))))) "%1" =
            some (.int 64 (BitVec.ofNat 64 bs.length)) := by
            simp only [env36Of, cells]
            rw [lookupName_cons_ne _ _ (by decide)]
            rw [lookupName_cons_ne _ _ (by decide)]
            rw [lookupName_cons_ne _ _ (by decide)]
            exact h1e32
          have h7e36 : lookupName (env36Of fr.data (bs.getD 2 0)
            (env32Of fr.data (bs.getD 1 0)
              (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))))) "%7" =
            some (.ptr fr.out) := by
            simp only [env36Of, cells]
            rw [lookupName_cons_ne _ _ (by decide)]
            rw [lookupName_cons_ne _ _ (by decide)]
            rw [lookupName_cons_ne _ _ (by decide)]
            exact h7e32
          have hrun8 : runFuel (stageCallsNull fr.arena.win) 8 tapeStagingFunction
              (stateAt (envInOf fr) (s0Of fr mem)) =
              some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) := by
            have q36 : runFuel (stageCallsNull fr.arena.win) 3 tapeStagingFunction
                (stateAt (env36Of fr.data (bs.getD 2 0)
                  (env32Of fr.data (bs.getD 1 0)
                    (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr)))))
                  (s41From fr mem "36")) =
                some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) :=
              arm3_tail41 fr mem _
                (s41From fr mem "36") (by simp only [s41From]) (by simp only [s41From])
                h1e36 h7e36
            have q32 := runFuel_jump_succ (n := 3) hstep36 q36
            have q29 := runFuel_jump_succ (n := 4) hstep32 q32
            have q27 := runFuel_jump_succ (n := 5) hstep29 q29
            have qEntry := runFuel_jump_succ (n := 6) hstep27 q27
            exact runFuel_jump_succ (n := 7) hstepEntry qEntry
          have hm := hEntryState fr mem
          rw [show stageGateBudget = 8 from rfl, hm]
          exact hrun8
      · -- 32 -> 41
          have hv35 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat)
              (BitVec.ofInt 8 (-69)) = 0 :=
            evalICmp_eq_eq_zero (by simpa using hQ)
          have hstep32 := arm3_g32F fr mem (stageCallsNull fr.arena.win) h0e29 hread1 hv35
          have hrun : runFuel (stageCallsNull fr.arena.win) 7 tapeStagingFunction
              (stateAt (envInOf fr) (s0Of fr mem)) =
              some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) := by
            have q41 : runFuel (stageCallsNull fr.arena.win) 3 tapeStagingFunction
                (stateAt (env32Of fr.data (bs.getD 1 0)
                  (env29Of (bs.getD 0 0) (env27Of l bs (envEndOf fr))))
                  (s41From fr mem "32")) =
                some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) :=
              arm3_tail41 fr mem _
                (s41From fr mem "32") (by simp only [s41From]) (by simp only [s41From])
                h1e32 h7e32
            have q29 := runFuel_jump_succ (n := 3) hstep32 q41
            have q27 := runFuel_jump_succ (n := 4) hstep29 q29
            have qEntry := runFuel_jump_succ (n := 5) hstep27 q27
            exact runFuel_jump_succ (n := 6) hstepEntry qEntry
          have hm := hEntryState fr mem
          rw [show stageGateBudget = 8 from rfl, hm]
          exact runFuel_mono_le (by decide) hrun
    · -- 29 -> 41
        have hv31 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat)
            (BitVec.ofInt 8 (-17)) = 0 :=
          evalICmp_eq_eq_zero hP
        have hstep29 := arm3_g29F fr mem (stageCallsNull fr.arena.win) h0env27 hread0 hv31
        have hrun : runFuel (stageCallsNull fr.arena.win) 6 tapeStagingFunction
            (stateAt (envInOf fr) (s0Of fr mem)) =
            some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) := by
          have q41 : runFuel (stageCallsNull fr.arena.win) 3 tapeStagingFunction
              (stateAt (env29Of (bs.getD 0 0)
                (env27Of l bs (envEndOf fr))) (s41From fr mem "29")) =
              some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) :=
            arm3_tail41 fr mem _
              (s41From fr mem "29") (by simp only [s41From]) (by simp only [s41From])
              h1e29 h7e29
          have q29 := runFuel_jump_succ (n := 3) hstep29 q41
          have qEntry := runFuel_jump_succ (n := 4) hstep27 q29
          exact runFuel_jump_succ (n := 5) hstepEntry qEntry
        have hm := hEntryState fr mem
        rw [show stageGateBudget = 8 from rfl, hm]
        exact runFuel_mono_le (by decide) hrun
  · -- length at most two: 27 -> 41
    have hv28 : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 0 :=
      evalICmp_ugt_eq_zero (by
        rw [hwordN hbslt, show (BitVec.ofInt 64 2).toNat = 2 from by decide]; omega)
    have hstep27 := arm3_g27F fr mem (stageCallsNull fr.arena.win) (h1At fr) hv28
    have hrun : runFuel (stageCallsNull fr.arena.win) 5 tapeStagingFunction
        (stateAt (envInOf fr) (s0Of fr mem)) =
        some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) := by
      have q41 : runFuel (stageCallsNull fr.arena.win) 3 tapeStagingFunction
          (stateAt (env27Of l bs (envEndOf fr)) (s41From fr mem "27")) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 5))) (M3Of fr mem)) :=
        arm3_tail41 fr mem _
          (s41From fr mem "27") (by simp only [s41From]) (by simp only [s41From])
          h1env27 h7env27
      have qEntry := runFuel_jump_succ (n := 3) hstep27 q41
      exact runFuel_jump_succ (n := 4) hstepEntry qEntry
    have hm := hEntryState fr mem
    rw [show stageGateBudget = 8 from rfl, hm]
    exact runFuel_mono_le (by decide) hrun

private theorem arm3_h48 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    readBytes (M3Of fr mem) fr.out 48 = some (headerBytes 5 0 0 0 0 0) := by
  have hM3 : M3Of fr mem = writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 5) := by
    simp only [M3Of]
  have h0r : readBytes (M3Of fr mem) fr.out 8 = some (wordBytes 8 5) := by
    rw [hM3]
    simpa [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (memEntryOf fr mem) (wordBytes 8 5) (addr := fr.out)
  have h1r : readBytes (M3Of fr mem) (fr.out + 8) 8 = some (wordBytes 8 0) := by
    rw [hM3, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 5) 8
      (fr.out + 8) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 8 (by omega)
  have h2r : readBytes (M3Of fr mem) (fr.out + 16) 8 = some (wordBytes 8 0) := by
    rw [hM3, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 5) 8
      (fr.out + 16) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 16 (by omega)
  have h3r : readBytes (M3Of fr mem) (fr.out + 24) 8 = some (wordBytes 8 0) := by
    rw [hM3, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 5) 8
      (fr.out + 24) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 24 (by omega)
  have h4r : readBytes (M3Of fr mem) (fr.out + 32) 8 = some (wordBytes 8 0) := by
    rw [hM3, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 5) 8
      (fr.out + 32) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 32 (by omega)
  have h5r : readBytes (M3Of fr mem) (fr.out + 40) 8 = some (wordBytes 8 0) := by
    rw [hM3, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 5) 8
      (fr.out + 40) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 40 (by omega)
  have q16 : readBytes (M3Of fr mem) fr.out 16 = some (wordBytes 8 5 ++ wordBytes 8 0) :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 8 fr.out _ 8 _ h0r h1r
  have q24 : readBytes (M3Of fr mem) fr.out 24 =
      some (wordBytes 8 5 ++ (wordBytes 8 0 ++ wordBytes 8 0)) := by
    simpa only [List.append_assoc] using
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 16 fr.out _ 8 _ q16 h2r
  have q32 : readBytes (M3Of fr mem) fr.out 32 =
      some (wordBytes 8 5 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++ wordBytes 8 0))) := by
    simpa only [List.append_assoc] using
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 24 fr.out _ 8 _ q24 h3r
  have q40 : readBytes (M3Of fr mem) fr.out 40 =
      some (wordBytes 8 5 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++
        (wordBytes 8 0 ++ wordBytes 8 0)))) := by
    simpa only [List.append_assoc] using
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 32 fr.out _ 8 _ q32 h4r
  have q48 : readBytes (M3Of fr mem) fr.out 48 =
      some (wordBytes 8 5 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++
        (wordBytes 8 0 ++ (wordBytes 8 0 ++ wordBytes 8 0))))) := by
    simpa only [List.append_assoc] using
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 40 fr.out _ 8 _ q40 h5r
  simpa only [headerBytes, List.append_assoc] using q48
private theorem arm3_hframe {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0)) :
    UnchangedOutside mem (M3Of fr mem) [(fr.out, 48)] := by
  have hM3 : M3Of fr mem = writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 5) := by
    simp only [M3Of]
  rw [hM3]
  have h1' : UnchangedOutside mem (writeBytes mem fr.alloc (wordBytes 8 0))
      [(fr.out, 48)] :=
    unchangedOutside_writeBytes_same hxc0 (by simp only [wordBytes, natToBytes_length]) _
  have h2' : UnchangedOutside (writeBytes mem fr.alloc (wordBytes 8 0)) (memEntryOf fr mem)
      [(fr.out, 48)] := by
    have hreg := unchangedOutside_writeBytes_region (mem := memAllocOf fr mem)
      (a := fr.out) (bs := List.replicate 48 0)
    simpa only [memEntryOf, memAllocOf, List.length_replicate] using hreg
  have h3' : UnchangedOutside (memEntryOf fr mem)
      (writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 5))
      [(fr.out, 48)] :=
    unchangedOutside_writeBytes_inside (m0 := memEntryOf fr mem) (m := memEntryOf fr mem)
      (fun _ _ => rfl) (by
      intro k hk
      simp only [wordBytes, natToBytes_length] at hk
      exact ⟨(fr.out, 48), by simp, by omega, by omega⟩)
  exact c3_unchangedOutside_comp (c3_unchangedOutside_comp h1' h2') h3'
theorem staging_gate_refusals_arm3 (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64) (hbslt : bs.length < 2 ^ 64) :
    (¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
     ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧ bs[2]? = some 0xBF) →
      ∃ M' : Mem,
        runFuel (stageCallsNull fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 5))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 5 0 0 0 0 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)])
  := by
  obtain ⟨hdata, -, hxc0, -, -, hsepDataOut, -, -, hsepAllocData, -, -, -⟩ := hpre
  intro hnl hnotBom
  exact ⟨M3Of fr mem,
    arm3_fuel fr mem hbslt hmaxlt hdata hsepDataOut hsepAllocData hnl hnotBom,
    arm3_h48 fr mem, arm3_hframe fr mem hxc0⟩


/-! ### Non-triviality witness

The empty document's frame and memory satisfy the arm's hypotheses, so the
statement is not vacuous. The two antecedents stay free, as the conditional
statement requires. -/

private def witLimits : Limits := { maxInput := 1, maxDepth := 0, maxTokens := 0 }

private def witBs : List UInt8 := []

private def witArena : StageArena witBs 1000 :=
  let ep := align16 (1000 + 15)
  let xp := align16 (1000 + 15 + 4 * epWordsOf witBs)
  let scratch := xp + 4 * xpWordsOf witBs
  let window := scratch + scratchBytesOf witBs
  let win := window + 3
  { ep := ep, xp := xp, scratch := scratch, window := window, win := win,
    hEp := rfl, hXp := rfl, hScratch := rfl, hWindow := rfl, hWin := rfl }

private def witFrame : StageFrame witLimits witBs :=
  { data := 0, recv := 0, cap := 0, out := 1, base := 1000, alloc := 64,
    arena := witArena }

private def witMem : Mem :=
  writeBytes (writeBytes (writeBytes ([] : Mem) 1 (List.replicate 48 0))
    64 (List.replicate 296 0)) 1000 (List.replicate 547 0)

example : StagePre witFrame witMem ∧ witLimits.maxInput < 2 ^ 64 ∧
    witBs.length < 2 ^ 64 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by decide, by decide⟩
  · rfl
  · simp only [witFrame, witMem]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame
          (m := writeBytes (writeBytes ([] : Mem) 1 (List.replicate 48 0)) 64 (List.replicate 296 0))
          (bs := List.replicate 547 0) (start := 1000) (p := 1) (n := 48)
          (by simp only [List.length_replicate]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame
          (m := writeBytes ([] : Mem) 1 (List.replicate 48 0))
          (bs := List.replicate 296 0) (start := 64) (p := 1) (n := 48)
          (by simp only [List.length_replicate]; omega)]
    exact readBytes_writeBytes_same _ (List.replicate 48 0)
  · simp only [witFrame, witMem, StageFrame.xcount]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame
          (m := writeBytes (writeBytes ([] : Mem) 1 (List.replicate 48 0)) 64 (List.replicate 296 0))
          (bs := List.replicate 547 0) (start := 1000) (p := 64) (n := 8)
          (by simp only [List.length_replicate]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_seg
          (m := writeBytes ([] : Mem) 1 (List.replicate 48 0))
          (bs := List.replicate 296 0) (start := 64) (addr := 64) (n := 8)
          (by decide) (by simp only [List.length_replicate]; omega)]
    decide
  · simp only [witFrame, witMem, StageFrame.xcarry]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame
          (m := writeBytes (writeBytes ([] : Mem) 1 (List.replicate 48 0)) 64 (List.replicate 296 0))
          (bs := List.replicate 547 0) (start := 1000) (p := 256) (n := 16)
          (by simp only [List.length_replicate]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_seg
          (m := writeBytes ([] : Mem) 1 (List.replicate 48 0))
          (bs := List.replicate 296 0) (start := 64) (addr := 256) (n := 16)
          (by decide) (by simp only [List.length_replicate]; omega)]
    decide
  · simp only [witFrame, witMem, StageFrame.carry]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame
          (m := writeBytes (writeBytes ([] : Mem) 1 (List.replicate 48 0)) 64 (List.replicate 296 0))
          (bs := List.replicate 547 0) (start := 1000) (p := 184) (n := 24)
          (by simp only [List.length_replicate]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_seg
          (m := writeBytes ([] : Mem) 1 (List.replicate 48 0))
          (bs := List.replicate 296 0) (start := 64) (addr := 184) (n := 24)
          (by decide) (by simp only [List.length_replicate]; omega)]
    decide
  · simp only [witFrame, witBs, RegionsApart, arenaBytes, epWordsOf, xpWordsOf, scratchBytesOf, blocksOf]
    decide
  · simp only [witFrame, witBs, RegionsApart, arenaBytes, epWordsOf, xpWordsOf, scratchBytesOf, blocksOf]
    decide
  · simp only [witFrame, witBs, RegionsApart, arenaBytes, epWordsOf, xpWordsOf, scratchBytesOf, blocksOf]
    decide
  · simp only [witFrame, witBs, RegionsApart, arenaBytes, epWordsOf, xpWordsOf, scratchBytesOf, blocksOf]
    decide
  · simp only [witFrame, witBs, RegionsApart, arenaBytes, epWordsOf, xpWordsOf, scratchBytesOf, blocksOf]
    decide
  · simp only [witFrame, witBs, RegionsApart, arenaBytes, epWordsOf, xpWordsOf, scratchBytesOf, blocksOf]
    decide
  · show HasBytes witMem 1000 547
    exact ⟨List.replicate 547 0, by
      simpa only [witMem, List.length_replicate] using
        readBytes_writeBytes_same (writeBytes (writeBytes ([] : Mem) 1
          (List.replicate 48 0)) 64 (List.replicate 296 0)) (List.replicate 547 0)⟩

#print axioms staging_gate_refusals_arm3
end LeanLLVM.Refinement.JsonTapeStaging
