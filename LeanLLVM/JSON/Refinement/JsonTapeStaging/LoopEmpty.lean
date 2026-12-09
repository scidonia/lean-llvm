/-
The staging gate's empty document: block 56's zero-length exit takes the true
edge to block 117 with the empty streams and the zero escape count.

It is one module because the arm is a single four-step path over the frozen
base: its block transcriptions and arithmetic have no consumer outside that
path, so splitting them out would only restate the same step vocabulary.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace LeanLLVM.Refinement.JsonTapeStaging

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.JsonS1MasksSteps
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonB8Steps
open LeanLLVM.Refinement.JsonEscapeIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockEvalVector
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

private theorem denoteCode_callVoid4p (calls : Calls) (env : Env) (s : State) (callee : String)
    (o1 o2 o3 o4 : Operand) {v1 v2 v3 v4 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (h3 : evalOperand (stateAt env s) o3 = some v3)
    (h4 : evalOperand (stateAt env s) o4 = some v4)
    (hc : calls callee [v1, v2, v3, v4] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.callVoid callee [(Ty.ptr, o1), (Ty.ptr, o2),
        (Ty.int 64, o3), (Ty.int 1, o4)] :: is) (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env s) [(Ty.ptr, o1), (Ty.ptr, o2),
      (Ty.int 64, o3), (Ty.int 1, o4)] = some [v1, v2, v3, v4] := by
    simp only [evalOperands, h1, h2, h3, h4]
  have hstep : evalInstr calls (stateAt env s)
      (.callVoid callee [(Ty.ptr, o1), (Ty.ptr, o2),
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

private theorem denoteCode_ptrtoint (calls : Calls) (env : Env) (s : State) (d v : String)
    {a : Nat} (hv : lookupName env v = some (.ptr a)) (ha : a < 2 ^ 64) (is : List Instr) :
    denoteCode calls (.ptrtoint d (.reg v) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ofAddr a) :: env) s) := by
  have hstep : evalInstr calls (stateAt env s) (.ptrtoint d (.reg v)) =
      some (stateAt ((d, .ofAddr a) :: env) s) := by
    rw [evalInstr_ptrtoint
      (hv := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s v (.ptr a) hv) ha]
    simp only [stateAt, State.bind]
  exact denoteCode_cons_of calls _ is _ _ hstep (by rfl)

private theorem denoteCode_inttoptr (calls : Calls) (env : Env) (s : State) (d v : String)
    {x : BitVec 64} (hv : lookupName env v = some (.int 64 x)) (is : List Instr) :
    denoteCode calls (.inttoptr d (.reg v) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr x.toNat) :: env) s) := by
  have hstep : evalInstr calls (stateAt env s) (.inttoptr d (.reg v)) =
      some (stateAt ((d, .ptr x.toNat) :: env) s) := by
    rw [evalInstr_inttoptr
      (hv := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s v (.int 64 x) hv)]
    simp only [stateAt, State.bind]
  exact denoteCode_cons_of calls _ is _ _ hstep (by rfl)

private theorem denoteCode_gep8_reg_zero (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 (BitVec.ofNat 64 0)))
    (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .ptr (a + ((BitVec.ofNat 64 0).signExtend 64).toNat)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_gep8_reg
    (hb := hb) (ho := ho) (hpos := by decide)]

/-! ### Bit facts and normalisation -/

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

private theorem or1_eq_zero {x y : BitVec 1} (hx : x = 0) (hy : y = 0) : (x ||| y) = 0 := by
  rw [hx, hy]; decide

private theorem ofBool_eq_zero_of_not {p : Prop} [Decidable p] (h : ¬ p) :
    BitVec.ofBool p = 0 := by
  unfold BitVec.ofBool
  rw [show decide p = false from decide_eq_false_iff_not.mpr h]
  rfl

private theorem htoNat0 : (BitVec.ofInt 64 0).toNat = 0 := by decide

private theorem hstore16 : (BitVec.ofInt 64 16).toNat = 16 := by decide

private theorem h48nat : (BitVec.ofInt 64 48).toNat = 48 := by decide

private theorem h8nat0 : (BitVec.ofInt 8 0).toNat = 0 := by decide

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

/-! ### The gate's blocks, transcribed from the fixture -/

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

private def blk56 : Block :=
    { name := "56"
      instrs :=
        [.ptrtoint "%57" (.reg "%53"),
         .binop "%58" .add 64 (.reg "%57") (lit 64 15),
         .binop "%59" .and 64 (.reg "%58") (lit 64 (-16)),
         .inttoptr "%60" (.reg "%59"),
         .binop "%61" .shl 64 (.reg "%45") (lit 64 2),
         .binop "%62" .add 64 (.reg "%58") (.reg "%61"),
         .binop "%63" .and 64 (.reg "%62") (lit 64 (-16)),
         .inttoptr "%64" (.reg "%63"),
         .binop "%65" .shl 64 (.reg "%46") (lit 64 2),
         .binop "%66" .add 64 (.reg "%63") (.reg "%65"),
         .inttoptr "%67" (.reg "%66"),
         .binop "%68" .add 64 (.reg "%66") (.reg "%47"),
         .inttoptr "%69" (.reg "%68"),
         .gep "%70" (.int 8) (.reg "%69") (lit 64 3),
         .callVoid "llvm.memset.p0.i64"
           [(.ptr, .reg "%69"), (.int 8, lit 8 0), (.int 64, lit 64 3), (.int 1, lit 1 0)],
         .gep "%71" (.int 8) (.reg "%70") (.reg "%1"),
         .callVoid "llvm.memset.p0.i64"
           [(.ptr, .reg "%71"), (.int 8, lit 8 0), (.int 64, lit 64 128), (.int 1, lit 1 0)],
         .callVoid "llvm.memcpy.p0.p0.i64"
           [(.ptr, .reg "%70"), (.ptr, .reg "%0"), (.int 64, .reg "%1"), (.int 1, lit 1 0)],
         .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%13")],
         .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 48), (.ptr, .reg "%14")],
         .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%15")],
         .callVoid "llvm.memset.p0.i64"
           [(.ptr, .reg "%15"), (.int 8, lit 8 0), (.int 64, lit 64 16), (.int 1, lit 1 0)],
         .callVoid "llvm.memset.p0.i64"
           [(.ptr, .reg "%13"), (.int 8, lit 8 0), (.int 64, lit 64 24), (.int 1, lit 1 0)],
         .icmp "%72" .eq 64 (.reg "%1") (lit 64 0)]
      term := .condbr (.reg "%72") "117" "73" }

private theorem hfindEntry : tapeStagingFunction.findBlock "entry" = some entryBlk := by decide

private theorem hfind27 : tapeStagingFunction.findBlock "27" = some blk27 := by decide

private theorem hfind41 : tapeStagingFunction.findBlock "41" = some blk41 := by decide

private theorem hfind56 : tapeStagingFunction.findBlock "56" = some blk56 := by decide

/-! ### The entry environment and its state -/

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

private def env27Of (l : Limits) (bs : List UInt8) : Env → Env :=
    fun env0 =>
      cells [("%28", .int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2)))] env0

private def s27Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
    { env := [], mem := memEntryOf fr mem, next := nextAOf fr, pc := "27", pre := some "entry" }

private def s41Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
    { s27Of fr mem with pc := "41", pre := some "27" }

private def s56Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
    { s41Of fr mem with pc := "56", pre := some "41" }

/-! ### Block 41's arithmetic and environment -/

private def c63 : BitVec 64 := BitVec.ofInt 64 63
private def c6 : BitVec 64 := BitVec.ofInt 64 6
private def c2147483584 : BitVec 64 := BitVec.ofInt 64 2147483584
private def c8 : BitVec 64 := BitVec.ofInt 64 8
private def c72 : BitVec 64 := BitVec.ofInt 64 72
private def c64 : BitVec 64 := BitVec.ofInt 64 64
private def c2 : BitVec 64 := BitVec.ofInt 64 2
private def c163 : BitVec 64 := BitVec.ofInt 64 163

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

private def env41OkOf {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Env → Env :=
    fun env0 =>
      cells [("%54", .int 1 (BitVec.ofBool (fr.base = 0))),
             ("%53", .ptr fr.base),
             ("%52", .int 64 (w52Of bs)), ("%51", .int 64 (w51Of bs)), ("%50", .int 64 (w50Of bs)),
             ("%49", .int 64 (w49Of bs)), ("%48", .int 64 (w48Of bs)), ("%47", .int 64 (w47Of bs)),
             ("%46", .int 64 (w46Of bs)), ("%45", .int 64 (w45Of bs)), ("%44", .int 64 (w44Of bs)),
             ("%43", .int 64 (w43Of bs)), ("%42", .int 64 (w42Of bs))] env0

/-! ### Block 56's arithmetic, environment and memory -/

private def b57 (base : Nat) : BitVec 64 := BitVec.ofNat 64 base
private def b58 (base : Nat) : BitVec 64 := b57 base + BitVec.ofInt 64 15
private def b59 (base : Nat) : BitVec 64 := b58 base &&& BitVec.ofInt 64 (-16)
private def b61 : BitVec 64 := (BitVec.ofInt 64 8) <<< 2
private def b62 (base : Nat) : BitVec 64 := b58 base + b61
private def b63 (base : Nat) : BitVec 64 := b62 base &&& BitVec.ofInt 64 (-16)
private def b65 : BitVec 64 := (BitVec.ofInt 64 72) <<< 2
private def b66 (base : Nat) : BitVec 64 := b63 base + b65
private def b68 (base : Nat) (bs : List UInt8) : BitVec 64 :=
    b66 base + (BitVec.ofNat 64 bs.length + BitVec.ofInt 64 64)

private def env56Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Env → Env :=
    fun e =>
      cells [("%72", .int 1 1),
             ("%71", .ptr ((b68 fr.base bs).toNat + 3)),
             ("%70", .ptr ((b68 fr.base bs).toNat + 3)),
             ("%69", .ptr (b68 fr.base bs).toNat),
             ("%68", .int 64 (b68 fr.base bs)),
             ("%67", .ptr (b66 fr.base).toNat),
             ("%66", .int 64 (b66 fr.base)),
             ("%65", .int 64 b65),
             ("%64", .ptr (b63 fr.base).toNat),
             ("%63", .int 64 (b63 fr.base)),
             ("%62", .int 64 (b62 fr.base)),
             ("%61", .int 64 b61),
             ("%60", .ptr (b59 fr.base).toNat),
             ("%59", .int 64 (b59 fr.base)),
             ("%58", .int 64 (b58 fr.base)),
             ("%57", .int 64 (b57 fr.base))] e

private def M117Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Mem :=
    writeBytes (writeBytes (writeBytes (writeBytes mem
        (b68 fr.base bs).toNat (List.replicate 3 0))
        ((b68 fr.base bs).toNat + 3) (List.replicate 128 0))
        (fr.alloc + 192) (List.replicate 16 0))
        (fr.alloc + 120) (List.replicate 24 0)

private def s117Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
    { s56Of fr mem with mem := M117Of fr (memEntryOf fr mem), pc := "117", pre := some "56" }

/-! ### The call environment's facts -/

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

private theorem hmallocStage (arena win : Nat) :
    ∀ (n : BitVec 64) (m : Mem) (nx : Nat),
      stageCalls arena win "malloc" [.int 64 n] m nx =
        some { ret := .ptr arena, mem := m, next := nx } := by
  intro n m nx; simp only [stageCalls]; rfl

private theorem hmemsetStage3 (arena win a : Nat) (m : Mem) (nx : Nat) :
    stageCalls arena win "llvm.memset.p0.i64"
        [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 3),
          .int 1 (BitVec.ofInt 1 0)] m nx =
      some { ret := voidRet, mem := writeBytes m a (List.replicate 3 0), next := nx } := by
  simp only [stageCalls, show (BitVec.ofInt 64 3).toNat = 3 from by decide, h8nat0,
    show UInt8.ofNat 0 = (0 : UInt8) from by decide]
  rfl

private theorem hmemsetStage128 (arena win a : Nat) (m : Mem) (nx : Nat) :
    stageCalls arena win "llvm.memset.p0.i64"
        [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 128),
          .int 1 (BitVec.ofInt 1 0)] m nx =
      some { ret := voidRet, mem := writeBytes m a (List.replicate 128 0), next := nx } := by
  simp only [stageCalls, show (BitVec.ofInt 64 128).toNat = 128 from by decide, h8nat0,
    show UInt8.ofNat 0 = (0 : UInt8) from by decide]
  rfl

private theorem hmemsetStage16 (arena win a : Nat) (m : Mem) (nx : Nat) :
    stageCalls arena win "llvm.memset.p0.i64"
        [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 16),
          .int 1 (BitVec.ofInt 1 0)] m nx =
      some { ret := voidRet, mem := writeBytes m a (List.replicate 16 0), next := nx } := by
  simp only [stageCalls, hstore16, h8nat0,
    show UInt8.ofNat 0 = (0 : UInt8) from by decide]
  rfl

private theorem hmemsetStage24 (arena win a : Nat) (m : Mem) (nx : Nat) :
    stageCalls arena win "llvm.memset.p0.i64"
        [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 24),
          .int 1 (BitVec.ofInt 1 0)] m nx =
      some { ret := voidRet, mem := writeBytes m a (List.replicate 24 0), next := nx } := by
  simp only [stageCalls, show (BitVec.ofInt 64 24).toNat = 24 from by decide, h8nat0,
    show UInt8.ofNat 0 = (0 : UInt8) from by decide]
  rfl

private theorem hmemcpyStageZero (arena win d s : Nat) (m : Mem) (nx : Nat) :
    stageCalls arena win "llvm.memcpy.p0.p0.i64"
        [.ptr d, .ptr s, .int 64 (BitVec.ofNat 64 0), .int 1 (BitVec.ofInt 1 0)] m nx =
      some { ret := voidRet, mem := m, next := nx } := by
  simp only [stageCalls, show (BitVec.ofNat 64 0).toNat = 0 from by decide, readBytes,
    writeBytes]
  rfl

/-! ### The alignment bound -/

private theorem nat_and_neg16 (a : Nat) (ha : a < 2 ^ 64) :
    a &&& ((2 : Nat) ^ 64 - 16) = 16 * (a / 16) := by
  have h16 : (16 : Nat) = 2 ^ 4 := by decide
  have hm4 : (((2 : Nat) ^ 64 - 2 ^ 4) % 2 ^ 4) = 0 := by decide
  have hm16 : (((2 : Nat) ^ 64 - 2 ^ 4) / 2 ^ 4) = 2 ^ 60 - 1 := by decide
  have hmod : (a &&& ((2 ^ 64 - 16))) % 16 = 0 := by
    rw [h16, Nat.and_mod_two_pow, hm4, Nat.and_zero]
  have hdiv : (a &&& ((2 ^ 64 - 16))) / 16 = a / 16 := by
    rw [h16, Nat.and_div_two_pow, hm16, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hdec : a &&& ((2 ^ 64 - 16)) =
      16 * ((a &&& ((2 ^ 64 - 16))) / 16) + (a &&& ((2 ^ 64 - 16))) % 16 := by
    have := Nat.div_add_mod (a &&& ((2 ^ 64 - 16))) 16
    omega
  rw [hdec, hmod, hdiv, Nat.add_zero]

private theorem bv_neg16 (a : Nat) :
    (BitVec.ofNat 64 a &&& BitVec.ofInt 64 (-16)).toNat
      = (a % 2 ^ 64) &&& ((2 : Nat) ^ 64 - 16) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (BitVec.ofInt 64 (-16)).toNat = 2 ^ 64 - 16 from by decide]

private theorem align16_toNat (a : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a &&& BitVec.ofInt 64 (-16)).toNat = 16 * (a / 16) := by
  rw [bv_neg16, Nat.mod_eq_of_lt ha]
  exact nat_and_neg16 a ha

private theorem stageEmpty_align16_nat (x : Nat) (hx : x < 2 ^ 64) :
    x - 15 ≤ (BitVec.ofNat 64 x &&& BitVec.ofInt 64 (-16)).toNat ∧
    (BitVec.ofNat 64 x &&& BitVec.ofInt 64 (-16)).toNat ≤ x := by
  have h := align16_toNat x hx
  have hdm := Nat.div_add_mod x 16
  have hlt : x % 16 < 16 := Nat.mod_lt x (by decide : 0 < 16)
  constructor <;> omega

/-! ### The entry block's run -/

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
      denoteCode calls entryBlk.instrs (stateAt (envInOf fr) (s0Of fr mem)) =
        some (stateAt (envEndOf fr) (s1Of fr mem)) := by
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
  rw [denoteCode_gep8_imm (d := "%18") (base := "%7") (c := BitVec.ofInt 64 8)
    (hb := ?_) (hpos := hpos8)]
  rw [denoteCode_gep8_imm (d := "%19") (base := "%7") (c := BitVec.ofInt 64 16)
    (hb := ?_) (hpos := hpos16)]
  rw [denoteCode_gep8_imm (d := "%20") (base := "%7") (c := BitVec.ofInt 64 24)
    (hb := ?_) (hpos := hpos24)]
  rw [denoteCode_gep8_imm (d := "%21") (base := "%7") (c := BitVec.ofInt 64 32)
    (hb := ?_) (hpos := hpos32)]
  rw [denoteCode_gep8_imm (d := "%22") (base := "%7") (c := BitVec.ofInt 64 40)
    (hb := ?_) (hpos := hpos40)]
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

/-! ### The decision steps -/

private theorem h1At {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    lookupName (envEndOf fr) "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
  simp only [envEndOf, cells]; block_lk

private theorem h27run (l : Limits) (bs : List UInt8) (calls : Calls) (env0 : Env) (st : State)
    (h1 : lookupName env0 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))) :
    denoteCode calls blk27.instrs (stateAt env0 st) = some (stateAt (env27Of l bs env0) st) := by
  dsimp only [blk27]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_icmp_ugt_imm (x := BitVec.ofNat 64 bs.length) (c := BitVec.ofInt 64 2)
    _ _ _ _ _ h1 _]
  simp only [env27Of, cells, State.bindAll, denoteCode]
  rfl

private theorem v25Of_eq_zero {l : Limits} {bs : List UInt8} (hzero : bs.length = 0) :
    v25Of l bs = 0 := by
  have h0 : (BitVec.ofNat 64 bs.length) = (0 : BitVec 64) := by rw [hzero]; rfl
  simp only [v25Of, v23Of, v24Of]
  rw [h0]
  apply or1_eq_zero
  · exact evalICmp_ugt_eq_zero (by decide)
  · exact evalICmp_ugt_eq_zero (by simp)

private theorem stageEmpty_entryStep {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (hzero : bs.length = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt (envInOf fr) (s0Of fr mem)) =
    Ctrl.jump (stateAt (envEndOf fr) (s27Of fr mem)) := by
  have hlk : lookupName (envEndOf fr) "%25" = some (.int 1 0) := by
    have hraw : lookupName (envEndOf fr) "%25" = some (.int 1 (v25Of l bs)) := by
      simp only [envEndOf, cells]; exact lookupName_cons_self _ _ _
    rw [hraw, v25Of_eq_zero hzero]
  have hfind : tapeStagingFunction.findBlock (stateAt (envInOf fr) (s0Of fr mem)).pc
      = some entryBlk := by
    show tapeStagingFunction.findBlock "entry" = some entryBlk
    exact hfindEntry
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    ((entryRun fr mem) (stageCalls fr.base fr.arena.win) (hlifeStage fr) (hsetStage fr))]
  rw [show entryBlk.term = .condbr (.reg "%25") "26" "27" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (envEndOf fr) (s1Of fr mem) "%25"
      (.int 1 0) hlk) rfl]
  simp only [stateAt, s1Of, s27Of]

private theorem stageEmpty_step27 {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (hzero : bs.length = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt (envEndOf fr) (s27Of fr mem)) =
    Ctrl.jump (stateAt (env27Of l bs (envEndOf fr)) (s41Of fr mem)) := by
  have hv : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 0 :=
    evalICmp_ugt_eq_zero (by rw [hzero]; decide)
  have hfind : tapeStagingFunction.findBlock (stateAt (envEndOf fr) (s27Of fr mem)).pc
      = some blk27 := by
    show tapeStagingFunction.findBlock "27" = some blk27
    exact hfind27
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (h27run l bs (stageCalls fr.base fr.arena.win) (envEndOf fr) (s27Of fr mem) (h1At fr))]
  rw [show blk27.term = .condbr (.reg "%28") "29" "41" from rfl]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of (env27Of l bs (envEndOf fr))
      (s27Of fr mem) "%28"
      (.int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2)))
      (by simp only [env27Of, cells]; exact lookupName_cons_self _ _ _)) hv]
  simp only [stateAt, s41Of, s27Of]

private theorem stageEmpty_h41runOk {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) :
    ∀ (env0 : Env) (st : State),
      lookupName env0 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) →
      denoteCode (stageCalls fr.base fr.arena.win) blk41.instrs (stateAt env0 st) =
        some (stateAt (env41OkOf fr env0) st) := by
  intro env0 st h1
  dsimp only [blk41, env41OkOf, w42Of, w43Of, w44Of, w45Of, w46Of, w47Of, w48Of, w49Of,
    w50Of, w51Of, w52Of, x0Of, c63, c6, c2147483584, c8, c72, c64, c2, c163]
  simp only [lit, JsonPipelineIR.lit]
  repeat block_step
  rw [denoteCode_call1 _ _ _ _ _ _ _
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of _ _ _ _
      (by exact lookupName_cons_self _ _ _))
    (hmallocStage fr.base fr.arena.win _ _ _) _]
  rw [denoteCode_icmpPtr_eq_null _ _ _ _ _ (by exact lookupName_cons_self _ _ _) _]
  block_close

private theorem stageEmpty_step41 {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (hbase0 : 0 < fr.base) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt (env27Of l bs (envEndOf fr)) (s41Of fr mem)) =
    Ctrl.jump (stateAt (env41OkOf fr (env27Of l bs (envEndOf fr))) (s56Of fr mem)) := by
  have h1e : lookupName (env27Of l bs (envEndOf fr)) "%1" =
      some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [env27Of, cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h1At fr
  have hfind : tapeStagingFunction.findBlock
      (stateAt (env27Of l bs (envEndOf fr)) (s41Of fr mem)).pc = some blk41 := by
    show tapeStagingFunction.findBlock "41" = some blk41
    exact hfind41
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (stageEmpty_h41runOk fr (env27Of l bs (envEndOf fr)) (s41Of fr mem) h1e)]
  rw [show blk41.term = .condbr (.reg "%54") "55" "56" from rfl]
  have hb54 : BitVec.ofBool (fr.base = 0) = 0 :=
    ofBool_eq_zero_of_not (by omega)
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_false
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (env41OkOf fr (env27Of l bs (envEndOf fr))) (s41Of fr mem) "%54"
      (.int 1 (BitVec.ofBool (fr.base = 0)))
      (by simp only [env41OkOf, cells]; exact lookupName_cons_self _ _ _)) hb54]
  simp only [stateAt, s56Of, s41Of, s27Of]

/-! ### Block 56's run -/

private theorem stageEmpty_h56run {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (hzero : bs.length = 0)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∀ (e : Env) (st : State),
      lookupName e "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) →
      lookupName e "%45" = some (.int 64 (BitVec.ofInt 64 8)) →
      lookupName e "%46" = some (.int 64 (BitVec.ofInt 64 72)) →
      lookupName e "%47" = some (.int 64 (BitVec.ofNat 64 bs.length + BitVec.ofInt 64 64)) →
      lookupName e "%53" = some (.ptr fr.base) →
      lookupName e "%0" = some (.ptr fr.data) →
      lookupName e "%13" = some (.ptr (fr.alloc + 120)) →
      lookupName e "%14" = some (.ptr (fr.alloc + 144)) →
      lookupName e "%15" = some (.ptr (fr.alloc + 192)) →
      denoteCode (stageCalls fr.base fr.arena.win) blk56.instrs (stateAt e st) =
        some (stateAt (env56Of fr e) { st with mem := M117Of fr st.mem }) := by
  intro e st h1 h45 h46 h47 h53 h0 h13 h14 h15
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero hzero
  subst hbs
  have hbase64 : fr.base < 2 ^ 64 := by omega
  dsimp only [blk56]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_ptrtoint (d := "%57") (v := "%53") (hv := h53) (ha := hbase64)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_add_imm (d := "%58") (a := "%57")
    (c := BitVec.ofInt 64 15)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_and_imm (d := "%59") (a := "%58")
    (c := BitVec.ofInt 64 (-16))]
  rw [denoteCode_inttoptr (d := "%60") (v := "%59") (hv := ?_)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_shl_imm (d := "%61") (a := "%45")
    (c := BitVec.ofInt 64 2)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_add_reg (d := "%62") (a := "%58") (b := "%61")]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_and_imm (d := "%63") (a := "%62")
    (c := BitVec.ofInt 64 (-16))]
  rw [denoteCode_inttoptr (d := "%64") (v := "%63") (hv := ?_)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_shl_imm (d := "%65") (a := "%46")
    (c := BitVec.ofInt 64 2)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_add_reg (d := "%66") (a := "%63") (b := "%65")]
  rw [denoteCode_inttoptr (d := "%67") (v := "%66") (hv := ?_)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_add_reg (d := "%68") (a := "%66") (b := "%47")]
  rw [denoteCode_inttoptr (d := "%69") (v := "%68") (hv := ?_)]
  rw [LeanLLVM.Refinement.BlockEvalVector.denoteCode_gep8_imm (d := "%70") (base := "%69")
    (c := BitVec.ofInt 64 3) (hb := ?_) (hpos := by decide)]
  rw [denoteCode_callVoid4 (callee := "llvm.memset.p0.i64")
    (hc := hmemsetStage3 fr.base fr.arena.win _ _ _)]
  rw [denoteCode_gep8_reg_zero (d := "%71") (base := "%70") (off := "%1")
    (hb := ?_) (ho := ?_)]
  rw [denoteCode_callVoid4 (callee := "llvm.memset.p0.i64")
    (hc := hmemsetStage128 fr.base fr.arena.win _ _ _)]
  rw [denoteCode_callVoid4p (callee := "llvm.memcpy.p0.p0.i64")
    (hc := hmemcpyStageZero fr.base fr.arena.win _ _ _ _)]
  rw [denoteCode_callVoid2 (callee := "llvm.lifetime.start.p0")
    (hc := hlifeStage fr _ _ _)]
  rw [denoteCode_callVoid2 (callee := "llvm.lifetime.start.p0")
    (hc := hlifeStage fr _ _ _)]
  rw [denoteCode_callVoid2 (callee := "llvm.lifetime.start.p0")
    (hc := hlifeStage fr _ _ _)]
  rw [denoteCode_callVoid4 (callee := "llvm.memset.p0.i64")
    (hc := hmemsetStage16 fr.base fr.arena.win _ _ _)]
  rw [denoteCode_callVoid4 (callee := "llvm.memset.p0.i64")
    (hc := hmemsetStage24 fr.base fr.arena.win _ _ _)]
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_icmp_eq_imm (d := "%72") (a := "%1")
    (c := BitVec.ofInt 64 0)]
  block_close

private theorem stageEmpty_step56 {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (hzero : bs.length = 0)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt (env41OkOf fr (env27Of l bs (envEndOf fr))) (s56Of fr mem)) =
    Ctrl.jump (stateAt (env56Of fr (env41OkOf fr (env27Of l bs (envEndOf fr))))
      (s117Of fr mem)) := by
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero hzero
  subst hbs
  have h1e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%1" =
      some (.int 64 (BitVec.ofNat 64 ([] : List UInt8).length)) := by
    simp only [env41OkOf, env27Of, envEndOf, cells]
    block_lk
  have h45e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%45" =
      some (.int 64 (BitVec.ofInt 64 8)) := by
    have hraw : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%45" =
        some (.int 64 (w45Of ([] : List UInt8))) := by
      simp only [env41OkOf, env27Of, envEndOf, cells]
      block_lk
    rw [hraw]
    decide
  have h46e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%46" =
      some (.int 64 (BitVec.ofInt 64 72)) := by
    have hraw : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%46" =
        some (.int 64 (w46Of ([] : List UInt8))) := by
      simp only [env41OkOf, env27Of, envEndOf, cells]
      block_lk
    rw [hraw]
    decide
  have h47e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%47" =
      some (.int 64 (BitVec.ofNat 64 ([] : List UInt8).length + BitVec.ofInt 64 64)) := by
    have hraw : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%47" =
        some (.int 64 (w47Of ([] : List UInt8))) := by
      simp only [env41OkOf, env27Of, envEndOf, cells]
      block_lk
    rw [hraw]
    decide
  have h53e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%53" =
      some (.ptr fr.base) := by
    simp only [env41OkOf, env27Of, envEndOf, cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact lookupName_cons_self _ _ _
  have h0e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%0" =
      some (.ptr fr.data) := by
    simp only [env41OkOf, env27Of, envEndOf, cells]
    block_lk
  have h13e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%13" =
      some (.ptr (fr.alloc + 120)) := by
    simp only [env41OkOf, env27Of, envEndOf, cells]
    block_lk
  have h14e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%14" =
      some (.ptr (fr.alloc + 144)) := by
    simp only [env41OkOf, env27Of, envEndOf, cells]
    block_lk
  have h15e : lookupName (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) "%15" =
      some (.ptr (fr.alloc + 192)) := by
    simp only [env41OkOf, env27Of, envEndOf, cells]
    block_lk
  have hfind : tapeStagingFunction.findBlock
      (stateAt (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr)))
        (s56Of fr mem)).pc = some blk56 := by
    show tapeStagingFunction.findBlock "56" = some blk56
    exact hfind56
  rw [LeanLLVM.Refinement.JsonS1BlocksRefine.step_at hfind
    (stageEmpty_h56run (bs := ([] : List UInt8)) fr rfl hbase
      (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))) (s56Of fr mem)
      h1e h45e h46e h47e h53e h0e h13e h14e h15e)]
  rw [show blk56.term = .condbr (.reg "%72") "117" "73" from rfl]
  have hb72 : evalICmp .eq (BitVec.ofNat 64 ([] : List UInt8).length)
      (BitVec.ofInt 64 0) = 1 := by
    apply evalICmp_eq_eq_one
    decide
  simp only [s56Of, s41Of, s27Of]
  rw [LeanLLVM.Refinement.JsonEntrySteps.execTerm_condbr_true (t := "117") (f := "73")
    (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (env56Of fr (env41OkOf fr (env27Of l ([] : List UInt8) (envEndOf fr))))
      { env := [], mem := M117Of fr (memEntryOf fr mem), next := nextAOf fr,
        pc := "56", pre := some "41" } "%72"
      (.int 1 (evalICmp .eq (BitVec.ofNat 64 ([] : List UInt8).length) (BitVec.ofInt 64 0)))
      (by simp only [env56Of, cells]; exact lookupName_cons_self _ _ _)) hb72]
  simp only [stateAt, s117Of, s56Of, s41Of, s27Of, M117Of]

/-! ### The count slot and the staged streams -/

private theorem stageEmpty_xcount {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (hzero : bs.length = 0)
    (hpre : StagePre fr mem) (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    readBytes (M117Of fr (memEntryOf fr mem)) fr.xcount 8 = some (wordBytes 8 0) := by
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero hzero
  subst hbs
  obtain ⟨-, -, hxc, -, -, -, -, -, hsepAllocData, hsepAllocOut, hsepAllocBase, -⟩ := hpre
  have harena : arenaBytes ([] : List UInt8) = 547 := by decide
  rw [harena] at hbase hsepAllocBase
  have hbase64 : fr.base < 2 ^ 64 := by omega
  have h58 : b58 fr.base = BitVec.ofNat 64 (fr.base + 15) := by
    simp only [b58, b57]
    rw [show BitVec.ofInt 64 (15 : Int) = BitVec.ofNat 64 15 from by decide,
      BitVec.ofNat_add_ofNat]
  have h61 : b61 = BitVec.ofNat 64 32 := by
    simp only [b61]
    rw [show BitVec.ofInt 64 (8 : Int) = BitVec.ofNat 64 8 from by decide]
    decide
  have h62 : b62 fr.base = BitVec.ofNat 64 (fr.base + 47) := by
    simp only [b62]
    rw [h58, h61, BitVec.ofNat_add_ofNat]
  have h63 : b63 fr.base = BitVec.ofNat 64 (fr.base + 47) &&& BitVec.ofInt 64 (-16) := by
    simp only [b63]; rw [h62]
  have hmask := stageEmpty_align16_nat (fr.base + 47) (by omega)
  have h63lo : fr.base + 32 ≤ (b63 fr.base).toNat := by
    rw [h63]
    omega
  have h63hi : (b63 fr.base).toNat ≤ fr.base + 47 := by
    rw [h63]
    omega
  have h65 : b65 = BitVec.ofNat 64 288 := by
    simp only [b65]
    rw [show BitVec.ofInt 64 (72 : Int) = BitVec.ofNat 64 72 from by decide]
    decide
  have h66 : (b66 fr.base).toNat = (b63 fr.base).toNat + 288 := by
    rw [show b66 fr.base = b63 fr.base + BitVec.ofNat 64 288 from by
      simp only [b66]; rw [h65]]
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 288).toNat = 288 from by decide,
      Nat.mod_eq_of_lt (by omega)]
  have h68 : (b68 fr.base ([] : List UInt8)).toNat = (b66 fr.base).toNat + 64 := by
    have hb : b68 fr.base ([] : List UInt8) = b66 fr.base + BitVec.ofNat 64 64 := by
      simp only [b68, List.length_nil]
      rw [show BitVec.ofInt 64 (64 : Int) = BitVec.ofNat 64 64 from by decide]
      rw [show BitVec.ofNat 64 0 + BitVec.ofNat 64 64 = BitVec.ofNat 64 64 from by decide]
    rw [hb, BitVec.toNat_add, show (BitVec.ofNat 64 64).toNat = 64 from by decide,
      Nat.mod_eq_of_lt (by omega)]
  have h68lo : fr.base + 384 ≤ (b68 fr.base ([] : List UInt8)).toNat := by omega
  have h68hi : (b68 fr.base ([] : List UInt8)).toNat ≤ fr.base + 399 := by omega
  have hxce : fr.xcount = fr.alloc := rfl
  rw [hxce] at hxc ⊢
  dsimp only [M117Of]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ (List.replicate 24 0) (fr.alloc + 120) fr.alloc 8
    (Or.inl (by omega))]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ (List.replicate 16 0) (fr.alloc + 192) fr.alloc 8
    (Or.inl (by omega))]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ (List.replicate 128 0)
    ((b68 fr.base ([] : List UInt8)).toNat + 3) fr.alloc 8
    (by
      simp only [List.length_replicate]
      rcases hsepAllocBase with h | h
      · left; omega
      · right; omega)]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ (List.replicate 3 0)
    (b68 fr.base ([] : List UInt8)).toNat fr.alloc 8
    (by
      simp only [List.length_replicate]
      rcases hsepAllocBase with h | h
      · left; omega
      · right; omega)]
  simp only [memEntryOf, memAllocOf]
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ (List.replicate 48 0) fr.out fr.alloc 8
    (by
      simp only [List.length_replicate]
      rcases hsepAllocOut with h | h
      · left; omega
      · right; omega)]
  simpa only [wordBytes, natToBytes_length] using
    (readBytes_writeBytes_same mem (wordBytes 8 0) (addr := fr.alloc))

private theorem stageEmpty_staged {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (hzero : bs.length = 0)
    (hpre : StagePre fr mem) (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    StageStaged bs fr (M117Of fr (memEntryOf fr mem)) ∧
    readBytes (M117Of fr (memEntryOf fr mem)) fr.xcount 8 = some (wordBytes 8 0) := by
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero hzero
  subst hbs
  have hx := stageEmpty_xcount fr mem rfl hpre hbase
  have hkE : kEntryPositions ([] : List UInt8) = [] := by decide
  have hkX : kEscapePositions ([] : List UInt8) = [] := by decide
  refine ⟨⟨?_, ?_, ?_⟩, hx⟩
  · rw [hkE]; rfl
  · rw [hkX]; rfl
  · rw [hkX]; exact hx

/-! ### The path and the statement -/

private theorem stageEmpty_path {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (hzero : bs.length = 0)
    (hbase0 : 0 < fr.base) (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      st.pc = "117" ∧ st.mem = M117Of fr (memEntryOf fr mem) ∧ p.length = 4 := by
  refine ⟨stateAt (env56Of fr (env41OkOf fr (env27Of l bs (envEndOf fr)))) (s117Of fr mem),
    ?_, ?_, ?_, ?_⟩
  · rw [hEntryState fr mem]
    exact Path.step trivial (stageEmpty_entryStep fr mem hzero)
      (Path.step trivial (stageEmpty_step27 fr mem hzero)
        (Path.step trivial (stageEmpty_step41 fr mem hbase0)
          (Path.step trivial (stageEmpty_step56 fr mem hzero hbase) (Path.nil _))))
  · rfl
  · simp only [stateAt, s117Of]
  · rfl

/-- The gate's `n = 0` exit: block 117 is reached in four jumps, the staged
streams are empty and the escape count is zero. -/
theorem stageLoop_empty : stageLoop_emptyStatement := by
  intro l bs base ar fr mem hpre hzero hbase0 halloc hbase
  obtain ⟨st, p, hpc, hmem, hlen⟩ := stageEmpty_path fr mem hzero hbase0 hbase
  obtain ⟨hstaged, hcount⟩ := stageEmpty_staged fr mem hzero hpre hbase
  refine ⟨st, p, ?_, hpc, ?_, ?_⟩
  · rw [hlen]; simp only [stageGateBudget]; decide
  · rw [hmem]; exact hstaged
  · rw [hmem]; exact hcount

/-- The theorem has the frozen statement's type. -/
example : stageLoop_emptyStatement := stageLoop_empty

/-! ### The inhabited hypotheses -/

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

private theorem stageEmpty_witness :
    ∃ (l : Limits) (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem),
      StagePre fr mem ∧ bs.length = 0 ∧ 0 < fr.base ∧
      fr.alloc + 296 < 2 ^ 64 ∧ fr.base + arenaBytes bs < 2 ^ 64 := by
  refine ⟨witLimits, witBs, witFrame, witMem, ?_, rfl, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

#print axioms stageLoop_empty

end LeanLLVM.Refinement.JsonTapeStaging
