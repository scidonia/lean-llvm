/-
The staging gate's input-bound refusal, proved against the frozen statement
record in the staging base module: a document longer than `l.maxInput`, or
longer than `2 ^ 30 - 1`, is refused with status 2, the offset `bs.length`,
and the forty-eight-byte header at `fr.out` as the only memory change.  The
record's remaining two arms and the `staging_gate_refusals` assembly are not
proved here.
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

/-! ### Instruction steps the gate's blocks need -/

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

/-! ### The three refusal arms

Each arm is its own declaration.  The gate prefix and the block-run lemmas are
instantiated per arm, so the kernel checks three small terms instead of one
large one whose type carries the parsed function literal.  The frozen statement
is the theorem at the end of the file; each arm's type is one of its conjuncts. -/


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
private def blk26 : Block :=
    { name := "26"
      instrs := [.store (.int 64) (lit 64 2) (.reg "%7"),
                 .store (.int 64) (.reg "%1") (.reg "%21")]
      term := .br "245" }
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
private def env32Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : UInt8 → Env → Env :=
fun b env0 =>
    cells [("%35", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-69)))),
           ("%34", .int 8 (BitVec.ofNat 8 b.toNat)),
           ("%33", .ptr (fr.data + 1))] env0
private def env36Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : UInt8 → Env → Env :=
fun b env0 =>
    cells [("%39", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) (BitVec.ofInt 8 (-65)))),
           ("%38", .int 8 (BitVec.ofNat 8 b.toNat)),
           ("%37", .ptr (fr.data + 2))] env0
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
private def s26Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ (s1Of fr mem) with pc := "26", pre := some "entry" }
private def M1Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Mem :=
writeBytes (writeBytes (s26Of fr mem).mem fr.out (wordBytes 8 2)) (fr.out + 32)
    (wordBytes 8 bs.length)
private def s26'Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ (s26Of fr mem) with mem := (M1Of fr mem) }
private def s245Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ (s26'Of fr mem) with pc := "245", pre := some "26" }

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
private theorem hfind26 : tapeStagingFunction.findBlock "26" = some blk26 := by decide
private theorem hfind27 : tapeStagingFunction.findBlock "27" = some blk27 := by decide
private theorem hfind29 : tapeStagingFunction.findBlock "29" = some blk29 := by decide
private theorem hfind32 : tapeStagingFunction.findBlock "32" = some blk32 := by decide
private theorem hfind36 : tapeStagingFunction.findBlock "36" = some blk36 := by decide
private theorem hfind40 : tapeStagingFunction.findBlock "40" = some blk40 := by decide
private theorem hfind41 : tapeStagingFunction.findBlock "41" = some blk41 := by decide
private theorem hfind55 : tapeStagingFunction.findBlock "55" = some blk55 := by decide
private theorem hfind245 : tapeStagingFunction.findBlock "245" = some blk245 := by decide
private theorem arm1_hwordN {bs : List UInt8} (hbslt : bs.length < 2 ^ 64) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbslt]
private theorem arm1_hmaxNat {l : Limits} (hmaxlt : l.maxInput < 2 ^ 64) :
    (BitVec.ofNat 64 l.maxInput).toNat = l.maxInput := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmaxlt]
private theorem arm1_hEntryState {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    EntryState tapeStagingFunction fr.args mem fr.alloc = stateAt (envInOf fr) (s0Of fr mem) := by
  simp only [EntryState, tapeStagingFunction, StageFrame.args, envInOf, s0Of, stateAt,
    Function.entry?]
  rfl
private theorem arm1_entryRun {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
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
  -- side goals first; no unguarded `rfl` here.  The lookup closer's final
  -- `rfl` is only reachable after `lookupName_cons_self` has matched, so the
  -- endpoint never reaches it while it still carries metavariables.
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
  -- the endpoint is concrete: normalise the named state, then compare
  all_goals (try (simp only [s1Of, memEntryOf, memAllocOf, nextAOf, envEndOf, cells,
    v23Of, v24Of, v25Of, wordBytes, denoteCode_nil,
    hszInt, hszTW, hszLim, hszErr, hszCar, hszMsk, hszArr, hszSnk,
    htoNat0, hgep8, hgep16, hgep24, hgep32, hgep40]))
  all_goals (try (dsimp only [s0Of, s1Of, memEntryOf, memAllocOf, nextAOf, envEndOf, envInOf, v23Of, v24Of, v25Of]))
  all_goals (try decide)
  all_goals (try rfl)
  all_goals (try (first | exact LeanLLVM.Refinement.BlockEval.evalOperand_lit_of _ _ _ | rfl))
private theorem arm1_h26run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State),
      lookupName env0 "%7" = some (.ptr fr.out) →
      lookupName env0 "%21" = some (.ptr (fr.out + 32)) →
      lookupName env0 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) →
      denoteCode calls blk26.instrs (stateAt env0 st) = some (stateAt env0
        { st with mem :=
          (writeBytes (writeBytes st.mem fr.out (wordBytes 8 2)) (fr.out + 32)
            (wordBytes 8 bs.length)) }) := by
  have hwordN : (BitVec.ofNat 64 bs.length).toNat = bs.length := arm1_hwordN hbslt
  intro calls env0 st h7 h21 h1
  dsimp only [blk26]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 2) (a := fr.out) _ _ _ _ h7 _]
  rw [denoteCode_store64 (x := BitVec.ofNat 64 bs.length) (a := fr.out + 32)
    _ _ _ _ _ h1 h21 _]
  simp only [State.bindAll, denoteCode, hstore2, hwordN]
  rfl
private theorem arm1_h27run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State),
      lookupName env0 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) →
      denoteCode calls blk27.instrs (stateAt env0 st) = some (stateAt ((env27Of l bs) env0) st) := by
  intro calls env0 st h1
  dsimp only [blk27]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_icmp_ugt_imm (x := BitVec.ofNat 64 bs.length) (c := BitVec.ofInt 64 2)
    _ _ _ _ _ h1 _]
  simp only [env27Of, cells, State.bindAll, denoteCode]
  rfl
private theorem arm1_h29run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State) (b : UInt8),
      lookupName env0 "%0" = some (.ptr fr.data) →
      readBytes st.mem fr.data 1 = some [b] →
      denoteCode calls blk29.instrs (stateAt env0 st) = some (stateAt ((env29Of) b env0) st) := by
  intro calls env0 st b h0 hr
  dsimp only [blk29]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_load8 (a := fr.data) (b := b) _ _ _ _ _ h0 hr _]
  rw [denoteCode_icmp_eq_imm_w (w := 8) (x := BitVec.ofNat 8 b.toNat)
    (c := BitVec.ofInt 8 (-17)) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) _]
  simp only [env29Of, cells, State.bindAll, denoteCode]
  rfl
private theorem arm1_h32run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State) (b : UInt8),
      lookupName env0 "%0" = some (.ptr fr.data) →
      readBytes st.mem (fr.data + 1) 1 = some [b] →
      denoteCode calls blk32.instrs (stateAt env0 st) = some (stateAt ((env32Of fr) b env0) st) := by
  intro calls env0 st b h0 hr
  dsimp only [blk32]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_gep8_imm (a := fr.data) (c := BitVec.ofInt 64 1)
    _ _ _ _ _ h0 (by rw [hgep1]; decide) _]
  simp only [hgep1]
  rw [denoteCode_load8 (a := fr.data + 1) (b := b) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) hr _]
  rw [denoteCode_icmp_eq_imm_w (w := 8) (x := BitVec.ofNat 8 b.toNat)
    (c := BitVec.ofInt 8 (-69)) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) _]
  simp only [env32Of, cells, State.bindAll, denoteCode, hgep1]
  rfl
private theorem arm1_h36run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State) (b : UInt8),
      lookupName env0 "%0" = some (.ptr fr.data) →
      readBytes st.mem (fr.data + 2) 1 = some [b] →
      denoteCode calls blk36.instrs (stateAt env0 st) = some (stateAt ((env36Of fr) b env0) st) := by
  intro calls env0 st b h0 hr
  dsimp only [blk36]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_gep8_imm (a := fr.data) (c := BitVec.ofInt 64 2)
    _ _ _ _ _ h0 (by rw [hgep2]; decide) _]
  simp only [hgep2]
  rw [denoteCode_load8 (a := fr.data + 2) (b := b) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) hr _]
  rw [denoteCode_icmp_eq_imm_w (w := 8) (x := BitVec.ofNat 8 b.toNat)
    (c := BitVec.ofInt 8 (-65)) _ _ _ _ _
    (by exact lookupName_cons_self _ _ _) _]
  simp only [env36Of, cells, State.bindAll, denoteCode, hgep2]
  rfl
private theorem arm1_h40run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State),
      lookupName env0 "%7" = some (.ptr fr.out) →
      lookupName env0 "%18" = some (.ptr (fr.out + 8)) →
      denoteCode calls blk40.instrs (stateAt env0 st) = some (stateAt env0
        { st with mem :=
          (writeBytes (writeBytes st.mem fr.out (wordBytes 8 1)) (fr.out + 8)
            (wordBytes 8 16)) }) := by
  intro calls env0 st h7 h18
  dsimp only [blk40]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 1) (a := fr.out) _ _ _ _ h7 _]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 16) (a := fr.out + 8) _ _ _ _ h18 _]
  simp only [State.bindAll, denoteCode, hstore1, hstore16]
  rfl
private theorem arm1_h55run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State),
      lookupName env0 "%7" = some (.ptr fr.out) →
      denoteCode calls blk55.instrs (stateAt env0 st) = some (stateAt env0
        { st with mem := writeBytes st.mem fr.out (wordBytes 8 5) }) := by
  intro calls env0 st h7
  dsimp only [blk55]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 5) (a := fr.out) _ _ _ _ h7 _]
  simp only [State.bindAll, denoteCode, hstore5]
  rfl
private theorem arm1_h41run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State),
      lookupName env0 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) →
      (∀ (n : BitVec 64) (m : Mem) (nx : Nat),
        calls "malloc" [.int 64 n] m nx = some { ret := .ptr 0, mem := m, next := nx }) →
      denoteCode calls blk41.instrs (stateAt env0 st) = some (stateAt ((env41FnOf bs) env0) st) := by
  intro calls env0 st h1 hmalloc
  dsimp only [blk41, env41FnOf, w42Of, w43Of, w44Of, w45Of, w46Of, w47Of, w48Of, w49Of, w50Of, w51Of, w52Of,
    x0Of, c63, c6, c2147483584, c8, c72, c64, c2, c163]
  simp only [lit, JsonPipelineIR.lit]
  repeat block_step
  rw [denoteCode_call1 _ _ _ _ _ _ _
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of _ _ _ _ (by exact lookupName_cons_self _ _ _))
    (hmalloc _ _ _) _]
  rw [denoteCode_icmpPtr_eq_null _ _ _ _ _ (by exact lookupName_cons_self _ _ _) _]
  block_close
private theorem arm1_h245run {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls) (env0 : Env) (st : State) (p : String)
      (v : BitVec 64) (op : Operand),
      st.pre = some p →
      phiIncoming p [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)] = some op →
      evalOperand (stateAt env0 st) op = some (.int 64 v) →
      denoteCode calls blk245.instrs (stateAt env0 st) = some (stateAt ((env246Of) v env0) st) := by
  intro calls env0 st p v op hpre hinc hop
  dsimp only [blk245]
  rw [denoteCode_phi (calls := calls) (env := env0) (s := st) (d := "%246")
    (ty := .int 64)
    (inc := [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)])
    (p := p) (op := op) (v := .int 64 v) hpre hinc hop [] (by rfl)]
  simp only [denoteCode_nil, State.bindAll, env246Of, cells]
private theorem arm1_entryStepTrue {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (calls : Calls)
      (hlife : ∀ (a : List Value) (m : Mem) (nx : Nat),
        calls "llvm.lifetime.start.p0" a m nx = some { ret := voidRet, mem := m, next := nx })
      (hset : ∀ (m : Mem) (nx : Nat),
        calls "llvm.memset.p0.i64"
          [.ptr fr.out, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 48),
            .int 1 (BitVec.ofInt 1 0)] m nx =
          some { ret := voidRet, mem := writeBytes m fr.out (List.replicate 48 0),
                 next := nx }),
      lookupName (envEndOf fr) "%25" = some (.int 1 1) →
      LeanLLVM.step calls tapeStagingFunction (stateAt (envInOf fr) (s0Of fr mem)) = Ctrl.jump (stateAt (envEndOf fr)
        { (s1Of fr mem) with pc := "26", pre := some "entry" }) := by
  intro calls hlife hset hlk
  have hfind : tapeStagingFunction.findBlock (stateAt (envInOf fr) (s0Of fr mem)).pc = some entryBlk := by
    show tapeStagingFunction.findBlock "entry" = some entryBlk
    exact hfindEntry
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind ((arm1_entryRun fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) calls hlife hset)]
  rw [show entryBlk.term = .condbr (.reg "%25") "26" "27" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_true (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (envEndOf fr) (s1Of fr mem) "%25" (.int 1 1) hlk) rfl]
  simp only [stateAt]
  rfl
private theorem arm1_entryStepFalse {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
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
      LeanLLVM.step calls tapeStagingFunction (stateAt (envInOf fr) (s0Of fr mem)) = Ctrl.jump (stateAt (envEndOf fr)
        { (s1Of fr mem) with pc := "27", pre := some "entry" }) := by
  intro calls hlife hset hlk
  have hfind : tapeStagingFunction.findBlock (stateAt (envInOf fr) (s0Of fr mem)).pc = some entryBlk := by
    show tapeStagingFunction.findBlock "entry" = some entryBlk
    exact hfindEntry
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind ((arm1_entryRun fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) calls hlife hset)]
  rw [show entryBlk.term = .condbr (.reg "%25") "26" "27" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (envEndOf fr) (s1Of fr mem) "%25" (.int 1 0) hlk) rfl]
  simp only [stateAt]
  rfl
private theorem arm1_hmemEntry_data {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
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
private theorem arm1_hlife {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (a : List Value) (m : Mem) (nx : Nat),
      stageCalls fr.base fr.arena.win "llvm.lifetime.start.p0" a m nx =
        some { ret := voidRet, mem := m, next := nx } := by
  intro a m nx; simp only [stageCalls]; rfl
private theorem arm1_hset {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    ∀ (m : Mem) (nx : Nat),
      stageCalls fr.base fr.arena.win "llvm.memset.p0.i64"
        [.ptr fr.out, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 48),
          .int 1 (BitVec.ofInt 1 0)] m nx =
        some { ret := voidRet, mem := writeBytes m fr.out (List.replicate 48 0),
               next := nx } := by
  intro m nx
  simp only [stageCalls, h48nat, h8nat0, show UInt8.ofNat 0 = (0 : UInt8) from by decide]
  rfl
private theorem arm1_hv25 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    (v25Of l bs) = 1 := by
  have hwordN : (BitVec.ofNat 64 bs.length).toNat = bs.length := arm1_hwordN hbslt
  have hmaxNat : (BitVec.ofNat 64 l.maxInput).toNat = l.maxInput := arm1_hmaxNat hmaxlt
  simp only [v25Of, v23Of, v24Of]
  cases hlong with
  | inl h => exact or1_eq_one_r (evalICmp_ugt_eq_one (by rw [hwordN, hmaxNat]; omega))
  | inr h => exact or1_eq_one_l (evalICmp_ugt_eq_one (by
      rw [hpow] at h
      rw [hwordN, show (BitVec.ofInt 64 1073741823).toNat = 1073741823 from by decide]
      omega))
private theorem arm1_h25one {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    lookupName (envEndOf fr) "%25" = some (.int 1 1) := by
  have hraw : lookupName (envEndOf fr) "%25" = some (.int 1 (v25Of l bs)) := by
    simp only [envEndOf, cells]; exact lookupName_cons_self _ _ _
  rw [hraw, (arm1_hv25 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)]
private theorem arm1_h7 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    lookupName (envEndOf fr) "%7" = some (.ptr fr.out) := by
  simp only [envEndOf, cells]; block_lk
private theorem arm1_h21 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    lookupName (envEndOf fr) "%21" = some (.ptr (fr.out + 32)) := by
  simp only [envEndOf, cells]; block_lk
private theorem arm1_h1 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    lookupName (envEndOf fr) "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
  simp only [envEndOf, cells]; block_lk
private theorem arm1_h26body {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    denoteCode (stageCalls fr.base fr.arena.win) blk26.instrs
      (stateAt (envEndOf fr) (s26Of fr mem)) = some (stateAt (envEndOf fr) (s26'Of fr mem)) := by
  exact (arm1_h26run fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) _ (envEndOf fr) (s26Of fr mem) (arm1_h7 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) (arm1_h21 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) (arm1_h1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
private theorem arm1_hstep26 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt (envEndOf fr) (s26Of fr mem)) = Ctrl.jump (stateAt (envEndOf fr) (s245Of fr mem)) := by
  have hfind : tapeStagingFunction.findBlock (stateAt (envEndOf fr) (s26Of fr mem)).pc = some blk26 := by
    show tapeStagingFunction.findBlock "26" = some blk26
    exact hfind26
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (arm1_h26body fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)]
  rw [show blk26.term = .br "245" from rfl, LeanLLVM.Refinement.JsonEntrySteps.execTerm_br]
  simp only [stateAt, s245Of, s26'Of]
  rfl
private theorem arm1_h245body {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    denoteCode (stageCalls fr.base fr.arena.win) blk245.instrs
      (stateAt (envEndOf fr) (s245Of fr mem)) = some (stateAt ((env246Of) (BitVec.ofNat 64 2) (envEndOf fr)) (s245Of fr mem)) := by
  exact (arm1_h245run fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) _ (envEndOf fr) (s245Of fr mem) "26" (BitVec.ofNat 64 2) (lit 64 2) (by rfl) (by decide) (by
      have h := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt (envEndOf fr) (s245Of fr mem)) 64 (BitVec.ofInt 64 2)
      simpa [JsonPipelineIR.lit, show (BitVec.ofInt 64 2) = (BitVec.ofNat 64 2) from by decide] using h)
private theorem arm1_hstep245 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt (envEndOf fr) (s245Of fr mem)) =
      .ret (some (.int 64 (BitVec.ofNat 64 2))) (stateAt ((env246Of) (BitVec.ofNat 64 2) (envEndOf fr)) (s245Of fr mem)) := by
  have hfind : tapeStagingFunction.findBlock (stateAt (envEndOf fr) (s245Of fr mem)).pc = some blk245 := by
    show tapeStagingFunction.findBlock "245" = some blk245
    exact hfind245
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind (arm1_h245body fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)]
  rw [show blk245.term = .ret (.int 64) (some (.reg "%246")) from rfl]
  rw [execTerm_ret_int (v := .int 64 (BitVec.ofNat 64 2))
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of ((env246Of) (BitVec.ofNat 64 2) (envEndOf fr)) (s245Of fr mem) "%246"
      (.int 64 (BitVec.ofNat 64 2)) (by
        simp only [env246Of, envEndOf, cells]; exact lookupName_cons_self _ _ _))]
private theorem arm1_s245_mem {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    (stateAt (env246Of (BitVec.ofNat 64 2) (envEndOf fr)) (s245Of fr mem)).mem = M1Of fr mem := by
  simp only [stateAt, s245Of, s26'Of]
private theorem arm1_hrun245 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    runFuel (stageCalls fr.base fr.arena.win) 1 tapeStagingFunction
      (stateAt (envEndOf fr) (s245Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 2))) (M1Of fr mem)) := by
  have h := runFuel_ret_succ (n := 0) (arm1_hstep245 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
  rw [arm1_s245_mem] at h
  exact h
private theorem arm1_hrun2 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    runFuel (stageCalls fr.base fr.arena.win) 2 tapeStagingFunction
      (stateAt (envEndOf fr) (s26Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 2))) (M1Of fr mem)) := by
  exact runFuel_jump_succ (n := 1) (arm1_hstep26 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) (arm1_hrun245 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
private theorem arm1_hrun3 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length)
    (hEntryStep : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt (envInOf fr) (s0Of fr mem)) =
      Ctrl.jump (stateAt (envEndOf fr) (s26Of fr mem))) :
    runFuel (stageCalls fr.base fr.arena.win) 3 tapeStagingFunction
      (stateAt (envInOf fr) (s0Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 2))) (M1Of fr mem)) := by
  exact runFuel_jump_succ (n := 2) hEntryStep (arm1_hrun2 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
private theorem arm1_hM1 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    (M1Of fr mem) = writeBytes (writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 2)) (fr.out + 32)
      (wordBytes 8 bs.length) := by
  simp only [M1Of, s26Of, s1Of]
private theorem arm1_h0 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    readBytes (M1Of fr mem) fr.out 8 = some (wordBytes 8 2) := by
  rw [(arm1_hM1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData), readBytes_writeBytes_below _ (wordBytes 8 bs.length) 8 fr.out (fr.out + 32) (by omega)]
  simpa [wordBytes, natToBytes_length] using
    readBytes_writeBytes_same (memEntryOf fr mem) (wordBytes 8 2) (addr := fr.out)
private theorem arm1_h1r {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    readBytes (M1Of fr mem) (fr.out + 8) 8 = some (wordBytes 8 0) := by
  rw [(arm1_hM1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData), readBytes_writeBytes_below _ (wordBytes 8 bs.length) 8 (fr.out + 8) (fr.out + 32) (by omega)]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 2) 8 (fr.out + 8) fr.out (by
    simp only [wordBytes, natToBytes_length]; omega)]
  simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero fr.out 48 8 (by omega)
private theorem arm1_h2r {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    readBytes (M1Of fr mem) (fr.out + 16) 8 = some (wordBytes 8 0) := by
  rw [(arm1_hM1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData), readBytes_writeBytes_below _ (wordBytes 8 bs.length) 8 (fr.out + 16) (fr.out + 32) (by omega)]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 2) 8 (fr.out + 16) fr.out (by
    simp only [wordBytes, natToBytes_length]; omega)]
  simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero fr.out 48 16 (by omega)
private theorem arm1_h3r {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    readBytes (M1Of fr mem) (fr.out + 24) 8 = some (wordBytes 8 0) := by
  rw [(arm1_hM1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData), readBytes_writeBytes_below _ (wordBytes 8 bs.length) 8 (fr.out + 24) (fr.out + 32) (by omega)]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 2) 8 (fr.out + 24) fr.out (by
    simp only [wordBytes, natToBytes_length]; omega)]
  simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero fr.out 48 24 (by omega)
private theorem arm1_h4r {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    readBytes (M1Of fr mem) (fr.out + 32) 8 = some (wordBytes 8 bs.length) := by
  rw [(arm1_hM1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)]
  simpa [wordBytes, natToBytes_length] using
    readBytes_writeBytes_same (writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 2))
      (wordBytes 8 bs.length) (addr := fr.out + 32)
private theorem arm1_h5r {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    readBytes (M1Of fr mem) (fr.out + 40) 8 = some (wordBytes 8 0) := by
  rw [(arm1_hM1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData), LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 bs.length) 8 (fr.out + 40) (fr.out + 32) (by
    simp only [wordBytes, natToBytes_length]; omega)]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 2) 8 (fr.out + 40) fr.out (by
    simp only [wordBytes, natToBytes_length]; omega)]
  simpa [wordBytes_zero, memEntryOf] using readBytes_replicate_zero fr.out 48 40 (by omega)
private theorem arm1_h48 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    readBytes (M1Of fr mem) fr.out 48 = some (headerBytes 2 0 0 0 bs.length 0) := by
  have r16 : readBytes (M1Of fr mem) fr.out 16 = some (wordBytes 8 2 ++ wordBytes 8 0) :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 8 fr.out (wordBytes 8 2) 8 (wordBytes 8 0) (arm1_h0 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData) (arm1_h1r fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
  have r24 : readBytes (M1Of fr mem) fr.out 24 =
      some (wordBytes 8 2 ++ (wordBytes 8 0 ++ wordBytes 8 0)) := by
    exact LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 16 fr.out (wordBytes 8 2 ++ wordBytes 8 0) 8 (wordBytes 8 0) r16 (arm1_h2r fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
  have r32 : readBytes (M1Of fr mem) fr.out 32 =
      some (wordBytes 8 2 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++ wordBytes 8 0))) := by
    exact LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 24 fr.out (wordBytes 8 2 ++ (wordBytes 8 0 ++ wordBytes 8 0)) 8 (wordBytes 8 0) r24 (arm1_h3r fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
  have r40 : readBytes (M1Of fr mem) fr.out 40 =
      some (wordBytes 8 2 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++
        (wordBytes 8 0 ++ wordBytes 8 bs.length)))) := by
    exact LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 32 fr.out (wordBytes 8 2 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++ wordBytes 8 0))) 8 (wordBytes 8 bs.length) r32 (arm1_h4r fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
  have r48 : readBytes (M1Of fr mem) fr.out 48 =
      some (wordBytes 8 2 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++
        (wordBytes 8 0 ++ (wordBytes 8 bs.length ++ wordBytes 8 0))))) := by
    exact LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 40 fr.out (wordBytes 8 2 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++ (wordBytes 8 0 ++ wordBytes 8 bs.length)))) 8 (wordBytes 8 0) r40 (arm1_h5r fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)
  simpa only [headerBytes, List.append_assoc] using r48
private theorem arm1_hframe {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    UnchangedOutside mem (M1Of fr mem) [(fr.out, 48)] := by
  rw [arm1_hM1 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData]
  intro a ha
  have hout : a < fr.out ∨ fr.out + 48 ≤ a := by
    by_contra h
    push_neg at h
    exact ha (fr.out, 48) (by simp) h
  rw [readByte_writeBytes_outside _ (wordBytes 8 bs.length) (by
        rcases hout with h | h
        · left; omega
        · right; simp only [wordBytes, natToBytes_length]; omega)]
  rw [readByte_writeBytes_outside _ (wordBytes 8 2) (by
        rcases hout with h | h
        · left; omega
        · right; simp only [wordBytes, natToBytes_length]; omega)]
  rw [show memEntryOf fr mem = writeBytes (writeBytes mem fr.alloc (wordBytes 8 0)) fr.out (List.replicate 48 0) from by
        simp only [memEntryOf, memAllocOf]]
  rw [readByte_writeBytes_outside _ (List.replicate 48 0) (by
        rcases hout with h | h
        · left; omega
        · right; simp only [List.length_replicate]; omega)]
  rw [show fr.xcount = fr.alloc from rfl] at hxc0
  exact (unchangedOutside_writeBytes_same hxc0 (by simp only [wordBytes, natToBytes_length]) [(fr.out, 48)]) a ha
private theorem arm1_fuel {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0))
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length) :
    runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 2))) (M1Of fr mem)) := by
  have hEntryState := arm1_hEntryState fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData
  have hlife := arm1_hlife fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData
  have hset := arm1_hset fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData
  have h25one := arm1_h25one fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData
  have hEntryStep := arm1_entryStepTrue fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData (stageCalls fr.base fr.arena.win) hlife hset h25one
  rw [show stageGateBudget = 8 from rfl, hEntryState]
  exact runFuel_mono_le (by decide) (arm1_hrun3 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData hEntryStep)

/-- **The input-bound refusal.**  Under `StagePre fr mem`, `l.maxInput < 2 ^ 64`
and `bs.length < 2 ^ 64`, a document longer than `l.maxInput`, or longer than
`2 ^ 30 - 1`, is refused with status 2, offset `bs.length`, and
`headerBytes 2 0 0 0 bs.length 0` at `fr.out`; nothing outside that
forty-eight-byte header changes.  This is the first conjunct of
`staging_gate_refusalsStatement`. -/
theorem staging_gate_refusals_arm1 (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64) (hbslt : bs.length < 2 ^ 64) :
    ((bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
      ∃ M' : Mem,
        runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 2))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 2 0 0 0 bs.length 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)])
  := by
  obtain ⟨hdata, -, hxc0, -, -, hsepDataOut, -, -, hsepAllocData, -, -, -⟩ := hpre
  intro hlong
  exact ⟨M1Of fr mem,
    (arm1_fuel fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData),
    (arm1_h48 fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData),
    (arm1_hframe fr mem hbslt hmaxlt hlong hxc0 hsepDataOut hsepAllocData)⟩

example : ∃ (l : Limits) (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem),
    StagePre fr mem ∧ l.maxInput < 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
      (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) := by
  let l : Limits := { maxInput := 3, maxDepth := 128, maxTokens := 1048576 }
  let bs : List UInt8 := [0xEF, 0xBB, 0xBF, 0xFF]
  let fr : StageFrame l bs :=
    { data := 0, recv := 4000, cap := 0, out := 1024, base := 2048, alloc := 4096,
      arena :=
        { ep := 2048, xp := 2336, scratch := 2880, window := 2948, win := 2951,
          hEp := by decide, hXp := by decide, hScratch := by decide,
          hWindow := by decide, hWin := by decide } }
  let mem0 : Mem := writeBytes [] 0 (List.replicate 4304 0)
  let mem : Mem := writeBytes mem0 0 [0xEF, 0xBB, 0xBF, 0xFF]
  have hword : wordBytes 8 0 = List.replicate 8 0 := by decide
  have har : arenaBytes bs = 1067 := by decide
  have hz : ∀ (a n : Nat), a + n ≤ 4304 →
      readBytes mem0 a n = some (List.replicate n 0) := by
    intro a n h
    show readBytes (writeBytes [] 0 (List.replicate 4304 0)) a n =
      some (List.replicate n 0)
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_seg []
      (List.replicate 4304 0) 0 a n (by omega) (by simp only [List.length_replicate]; omega)]
    congr 1
    rw [show a - 0 = a from by omega, List.drop_replicate, List.take_replicate]
    congr 1
    omega
  have hdata : readBytes mem fr.data bs.length = some bs := by
    show readBytes (writeBytes mem0 0 [0xEF, 0xBB, 0xBF, 0xFF]) 0 4 =
      some [0xEF, 0xBB, 0xBF, 0xFF]
    simpa using
      readBytes_writeBytes_same mem0 [0xEF, 0xBB, 0xBF, 0xFF] (addr := 0)
  have hout : readBytes mem fr.out 48 = some (List.replicate 48 0) := by
    show readBytes (writeBytes mem0 0 [0xEF, 0xBB, 0xBF, 0xFF]) 1024 48 =
      some (List.replicate 48 0)
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above mem0
      [0xEF, 0xBB, 0xBF, 0xFF] 48 1024 0 (by decide)]
    exact hz 1024 48 (by decide)
  have hcount : readBytes mem fr.xcount 8 = some (wordBytes 8 0) := by
    show readBytes (writeBytes mem0 0 [0xEF, 0xBB, 0xBF, 0xFF]) 4096 8 =
      some (wordBytes 8 0)
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above mem0
      [0xEF, 0xBB, 0xBF, 0xFF] 8 4096 0 (by decide)]
    rw [hword]
    exact hz 4096 8 (by decide)
  have hxcarry : readBytes mem fr.xcarry 16 = some (List.replicate 16 0) := by
    show readBytes (writeBytes mem0 0 [0xEF, 0xBB, 0xBF, 0xFF]) 4288 16 =
      some (List.replicate 16 0)
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above mem0
      [0xEF, 0xBB, 0xBF, 0xFF] 16 4288 0 (by decide)]
    exact hz 4288 16 (by decide)
  have hcarry : readBytes mem fr.carry 24 = some (List.replicate 24 0) := by
    show readBytes (writeBytes mem0 0 [0xEF, 0xBB, 0xBF, 0xFF]) 4216 24 =
      some (List.replicate 24 0)
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above mem0
      [0xEF, 0xBB, 0xBF, 0xFF] 24 4216 0 (by decide)]
    exact hz 4216 24 (by decide)
  have hbytes : HasBytes mem fr.base (arenaBytes bs) := by
    rw [har]
    have hb : HasBytes (writeBytes mem0 0 [0xEF, 0xBB, 0xBF, 0xFF]) 2048 1067 :=
      hasBytes_writeBytes (start := 0) (bs := [0xEF, 0xBB, 0xBF, 0xFF])
        ⟨_, hz 2048 1067 (by decide)⟩
    exact hb
  have hpre : StagePre fr mem := by
    simp only [StagePre]
    refine ⟨hdata, hout, hcount, hxcarry, hcarry, ?_, ?_, ?_, ?_, ?_, ?_, hbytes⟩
    · show RegionsApart 0 4 1024 48
      unfold RegionsApart
      decide
    · rw [har]
      show RegionsApart 0 4 2048 1067
      unfold RegionsApart
      decide
    · rw [har]
      show RegionsApart 1024 48 2048 1067
      unfold RegionsApart
      decide
    · show RegionsApart 4096 296 0 4
      unfold RegionsApart
      decide
    · show RegionsApart 4096 296 1024 48
      unfold RegionsApart
      decide
    · rw [har]
      show RegionsApart 4096 296 2048 1067
      unfold RegionsApart
      decide
  exact ⟨l, bs, fr, mem, hpre, by decide, by decide, by decide⟩

#print axioms staging_gate_refusals_arm1
end LeanLLVM.Refinement.JsonTapeStaging

