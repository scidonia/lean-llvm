/-
The staging gate's byte-order-mark refusal: the instruction-step lemmas the
gate's decision blocks need, and the model proof that a document inside both
length bounds whose first three bytes are `EF BB BF` is refused with status 1,
reason 16 and offset 0, the 48-byte header written and nothing outside it
changed.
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

private theorem or1_eq_zero {x y : BitVec 1} (hx : x = 0) (hy : y = 0) : (x ||| y) = 0 := by
  rw [hx, hy]; decide

private theorem unchangedOutside_writeBytes_same {mem : Mem} {a n : Nat} {bs : List UInt8}
    (h : readBytes mem a n = some bs) (hlen : bs.length = n) (R : List (Nat × Nat)) :
    UnchangedOutside mem (writeBytes mem a bs) R := by
  intro x _
  by_cases hx : a ≤ x ∧ x < a + bs.length
  · rw [show x = a + (x - a) from by omega]
    rw [readByte_writeBytes_at mem bs a (x - a) (by omega)]
    rw [readByte_of_readBytes h (k := x - a) (by omega)]
  · rw [readByte_writeBytes_outside mem bs (by omega)]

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

private def blk245 : Block :=
    { name := "245"
      instrs := [.phi "%246" (.int 64)
        [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)]]
      term := .ret (.int 64) (some (.reg "%246")) }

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

private theorem hpow : 2 ^ 30 - 1 = 1073741823 := by decide

private theorem htoNat0 : (BitVec.ofInt 64 0).toNat = 0 := by decide

private theorem hstore1 : (BitVec.ofInt 64 1).toNat = 1 := by decide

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

private def M2Of {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Mem :=
writeBytes (writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 1)) (fr.out + 8)
    (wordBytes 8 16)

private def s245aOf {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : State :=
{ env := [], mem := M2Of fr mem, next := nextAOf fr, pc := "245", pre := some "40" }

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
  simp only [stateAt, s1Of, s27Of, memEntryOf, memAllocOf, nextAOf, envEndOf]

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

private theorem step29T (bs : List UInt8) (calls : Calls) (e : Env) (st : State) {a : Nat}
    (hpc : st.pc = "29")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem a 1 = some [bs.getD 0 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 1) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env29Of (bs.getD 0 0) e)
        { st with pc := "32", pre := some st.pc }) := by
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

private theorem step32T (bs : List UInt8) (calls : Calls) (e : Env) (st : State) {a : Nat}
    (hpc : st.pc = "32")
    (h0 : lookupName e "%0" = some (.ptr a))
    (hr : readBytes st.mem (a + 1) 1 = some [bs.getD 1 0])
    (hv : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1) :
    LeanLLVM.step calls tapeStagingFunction (stateAt e st) =
      Ctrl.jump (stateAt (env32Of a (bs.getD 1 0) e)
        { st with pc := "36", pre := some st.pc }) := by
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

/-! ### Arm 2: the byte-order mark refusal -/

private theorem runFuel_ret_succ_at {calls : Calls} {f : Function} {s s' : State}
    {v : Option Value} {n : Nat} {m : Mem}
    (hs : LeanLLVM.step calls f s = .ret v s') (hm : s'.mem = m) :
    runFuel calls (n + 1) f s = some (.ret v m) := by
  have h := runFuel_ret_succ (n := n) hs
  simpa only [hm] using h

private theorem bom_r245 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) (e : Env) :
    runFuel (stageCalls fr.base fr.arena.win) 1 tapeStagingFunction
      (stateAt e (s245aOf fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hstep : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt e (s245aOf fr mem)) =
      .ret (some (.int 64 (BitVec.ofNat 64 1)))
        (stateAt (env246Of (BitVec.ofNat 64 1) e) (s245aOf fr mem)) :=
    step245 (stageCalls fr.base fr.arena.win) e (s245aOf fr mem) "40" (BitVec.ofNat 64 1)
      (lit 64 1) rfl rfl (by decide) (by
        have h := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of
          (stateAt e (s245aOf fr mem)) 64 (BitVec.ofInt 64 1)
        simpa [lit, JsonPipelineIR.lit, show (BitVec.ofInt 64 1) = (BitVec.ofNat 64 1) from by decide] using h)
  exact runFuel_ret_succ_at (n := 0) hstep (by simp only [stateAt, s245aOf])

private theorem bom_r2 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) (e : Env)
    (h7 : lookupName e "%7" = some (.ptr fr.out))
    (h18 : lookupName e "%18" = some (.ptr (fr.out + 8))) :
    runFuel (stageCalls fr.base fr.arena.win) 2 tapeStagingFunction
      (stateAt e (s40Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hstep : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt e (s40Of fr mem)) = Ctrl.jump (stateAt e (s245aOf fr mem)) := by
    simpa only [M2Of, s245aOf, s40Of, s36Of, s32Of, s29Of, s27Of, s1Of] using step40 (stageCalls fr.base fr.arena.win) e
      (s40Of fr mem) rfl h7 h18
  exact runFuel_jump_succ (n := 1) hstep (bom_r245 fr mem e)

private theorem bom_r3 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) (e : Env)
    (h0 : lookupName e "%0" = some (.ptr fr.data))
    (hread2 : readBytes (memEntryOf fr mem) (fr.data + 2) 1 = some [bs.getD 2 0])
    (hv39 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 1)
    (h7 : lookupName e "%7" = some (.ptr fr.out))
    (h18 : lookupName e "%18" = some (.ptr (fr.out + 8))) :
    runFuel (stageCalls fr.base fr.arena.win) 3 tapeStagingFunction
      (stateAt e (s36Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hstep : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt e (s36Of fr mem)) =
      Ctrl.jump (stateAt (env36Of fr.data (bs.getD 2 0) e) (s40Of fr mem)) := by
    have hmem : (s36Of fr mem).mem = memEntryOf fr mem := by simp only [s36Of]
    have hr : readBytes (s36Of fr mem).mem (fr.data + 2) 1 = some [bs.getD 2 0] := by
      rw [hmem]; exact hread2
    have h := step36T bs (stageCalls fr.base fr.arena.win) e (s36Of fr mem)
      rfl h0 hr hv39
    rw [h]
    simp only [s36Of, s40Of]
  have h7' : lookupName (env36Of fr.data (bs.getD 2 0) e) "%7" = some (.ptr fr.out) := by
    simp only [env36Of, cells]; block_lk
  have h18' : lookupName (env36Of fr.data (bs.getD 2 0) e) "%18" =
      some (.ptr (fr.out + 8)) := by
    simp only [env36Of, cells]; block_lk
  exact runFuel_jump_succ (n := 2) hstep (bom_r2 fr mem _ h7' h18')

private theorem bom_r4 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) (e : Env)
    (h0 : lookupName e "%0" = some (.ptr fr.data))
    (hread2 : readBytes (memEntryOf fr mem) (fr.data + 2) 1 = some [bs.getD 2 0])
    (hv39 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 1)
    (hread1 : readBytes (memEntryOf fr mem) (fr.data + 1) 1 = some [bs.getD 1 0])
    (hv35 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1)
    (h7 : lookupName e "%7" = some (.ptr fr.out))
    (h18 : lookupName e "%18" = some (.ptr (fr.out + 8))) :
    runFuel (stageCalls fr.base fr.arena.win) 4 tapeStagingFunction
      (stateAt e (s32Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hstep : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt e (s32Of fr mem)) =
      Ctrl.jump (stateAt (env32Of fr.data (bs.getD 1 0) e) (s36Of fr mem)) := by
    have hmem : (s32Of fr mem).mem = memEntryOf fr mem := by simp only [s32Of]
    have hr : readBytes (s32Of fr mem).mem (fr.data + 1) 1 = some [bs.getD 1 0] := by
      rw [hmem]; exact hread1
    have h := step32T bs (stageCalls fr.base fr.arena.win) e (s32Of fr mem)
      rfl h0 hr hv35
    rw [h]
    simp only [s32Of, s36Of]
  have h0' : lookupName (env32Of fr.data (bs.getD 1 0) e) "%0" = some (.ptr fr.data) := by
    simp only [env32Of, cells]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
      lookupName_cons_ne _ _ (by decide)]
    exact h0
  have h7' : lookupName (env32Of fr.data (bs.getD 1 0) e) "%7" = some (.ptr fr.out) := by
    simp only [env32Of, cells]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
      lookupName_cons_ne _ _ (by decide)]
    exact h7
  have h18' : lookupName (env32Of fr.data (bs.getD 1 0) e) "%18" =
      some (.ptr (fr.out + 8)) := by
    simp only [env32Of, cells]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
      lookupName_cons_ne _ _ (by decide)]
    exact h18
  exact runFuel_jump_succ (n := 3) hstep (bom_r3 fr mem _ h0' hread2 hv39 h7' h18')

private theorem bom_r5 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) (e : Env)
    (h0 : lookupName e "%0" = some (.ptr fr.data))
    (hread2 : readBytes (memEntryOf fr mem) (fr.data + 2) 1 = some [bs.getD 2 0])
    (hv39 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 1)
    (hread1 : readBytes (memEntryOf fr mem) (fr.data + 1) 1 = some [bs.getD 1 0])
    (hv35 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1)
    (hread0 : readBytes (memEntryOf fr mem) fr.data 1 = some [bs.getD 0 0])
    (hv31 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 1)
    (h7 : lookupName e "%7" = some (.ptr fr.out))
    (h18 : lookupName e "%18" = some (.ptr (fr.out + 8))) :
    runFuel (stageCalls fr.base fr.arena.win) 5 tapeStagingFunction
      (stateAt e (s29Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hstep : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt e (s29Of fr mem)) =
      Ctrl.jump (stateAt (env29Of (bs.getD 0 0) e) (s32Of fr mem)) := by
    have hmem : (s29Of fr mem).mem = memEntryOf fr mem := by simp only [s29Of]
    have hr : readBytes (s29Of fr mem).mem fr.data 1 = some [bs.getD 0 0] := by
      rw [hmem]; exact hread0
    have h := step29T bs (stageCalls fr.base fr.arena.win) e (s29Of fr mem)
      rfl h0 hr hv31
    rw [h]
    simp only [s29Of, s32Of]
  have h0' : lookupName (env29Of (bs.getD 0 0) e) "%0" = some (.ptr fr.data) := by
    simp only [env29Of, cells]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
    exact h0
  have h7' : lookupName (env29Of (bs.getD 0 0) e) "%7" = some (.ptr fr.out) := by
    simp only [env29Of, cells]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
    exact h7
  have h18' : lookupName (env29Of (bs.getD 0 0) e) "%18" = some (.ptr (fr.out + 8)) := by
    simp only [env29Of, cells]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
    exact h18
  exact runFuel_jump_succ (n := 4) hstep
    (bom_r4 fr mem _ h0' hread2 hv39 hread1 hv35 h7' h18')

private theorem bom_r6 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) (e : Env)
    (h1 : lookupName e "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hv28 : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1)
    (h0 : lookupName e "%0" = some (.ptr fr.data))
    (hread2 : readBytes (memEntryOf fr mem) (fr.data + 2) 1 = some [bs.getD 2 0])
    (hv39 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 1)
    (hread1 : readBytes (memEntryOf fr mem) (fr.data + 1) 1 = some [bs.getD 1 0])
    (hv35 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1)
    (hread0 : readBytes (memEntryOf fr mem) fr.data 1 = some [bs.getD 0 0])
    (hv31 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 1)
    (h7 : lookupName e "%7" = some (.ptr fr.out))
    (h18 : lookupName e "%18" = some (.ptr (fr.out + 8))) :
    runFuel (stageCalls fr.base fr.arena.win) 6 tapeStagingFunction
      (stateAt e (s27Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hstep : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (stateAt e (s27Of fr mem)) =
      Ctrl.jump (stateAt (env27Of l bs e) (s29Of fr mem)) := by
    have h := step27T l bs (stageCalls fr.base fr.arena.win) e (s27Of fr mem) rfl h1 hv28
    rw [h]
    simp only [s27Of, s29Of]
  have h0' : lookupName (env27Of l bs e) "%0" = some (.ptr fr.data) := by
    simp only [env27Of, cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h0
  have h7' : lookupName (env27Of l bs e) "%7" = some (.ptr fr.out) := by
    simp only [env27Of, cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h7
  have h18' : lookupName (env27Of l bs e) "%18" = some (.ptr (fr.out + 8)) := by
    simp only [env27Of, cells]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h18
  exact runFuel_jump_succ (n := 5) hstep
    (bom_r5 fr mem _ h0' hread2 hv39 hread1 hv35 hread0 hv31 h7' h18')

private theorem bom_r7 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hlong : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (hv28 : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1)
    (hread2 : readBytes (memEntryOf fr mem) (fr.data + 2) 1 = some [bs.getD 2 0])
    (hv39 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 1)
    (hread1 : readBytes (memEntryOf fr mem) (fr.data + 1) 1 = some [bs.getD 1 0])
    (hv35 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1)
    (hread0 : readBytes (memEntryOf fr mem) fr.data 1 = some [bs.getD 0 0])
    (hv31 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 1) :
    runFuel (stageCalls fr.base fr.arena.win) 7 tapeStagingFunction
      (stateAt (envInOf fr) (s0Of fr mem)) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hstep := entryStepFalse fr mem (stageCalls fr.base fr.arena.win)
    (hlifeStage fr) (hsetStage fr) (h25zero fr hbslt hmaxlt hlong)
  exact runFuel_jump_succ (n := 6) hstep
    (bom_r6 fr mem (envEndOf fr) (h1At fr) hv28 (h0At fr) hread2 hv39 hread1 hv35
      hread0 hv31 (h7At fr) (h18At fr))

private theorem bom_h48 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    readBytes (M2Of fr mem) fr.out 48 = some (headerBytes 1 16 0 0 0 0) := by
  have hM2 : M2Of fr mem = writeBytes (writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 1))
      (fr.out + 8) (wordBytes 8 16) := by
    simp only [M2Of]
  have h0r : readBytes (M2Of fr mem) fr.out 8 = some (wordBytes 8 1) := by
    rw [hM2, readBytes_writeBytes_below _ (wordBytes 8 16) 8 fr.out (fr.out + 8) (by omega)]
    simpa [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (memEntryOf fr mem) (wordBytes 8 1) (addr := fr.out)
  have h1r : readBytes (M2Of fr mem) (fr.out + 8) 8 = some (wordBytes 8 16) := by
    rw [hM2]
    simpa [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 1))
        (wordBytes 8 16) (addr := fr.out + 8)
  have h2r : readBytes (M2Of fr mem) (fr.out + 16) 8 = some (wordBytes 8 0) := by
    rw [hM2, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 16) 8
      (fr.out + 16) (fr.out + 8) (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 1) 8
      (fr.out + 16) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [memEntryOf]
    simpa only [wordBytes_zero] using
      readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 16 (by omega)
  have h3r : readBytes (M2Of fr mem) (fr.out + 24) 8 = some (wordBytes 8 0) := by
    rw [hM2, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 16) 8
      (fr.out + 24) (fr.out + 8) (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 1) 8
      (fr.out + 24) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [memEntryOf]
    simpa only [wordBytes_zero] using
      readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 24 (by omega)
  have h4r : readBytes (M2Of fr mem) (fr.out + 32) 8 = some (wordBytes 8 0) := by
    rw [hM2, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 16) 8
      (fr.out + 32) (fr.out + 8) (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 1) 8
      (fr.out + 32) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [memEntryOf]
    simpa only [wordBytes_zero] using
      readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 32 (by omega)
  have h5r : readBytes (M2Of fr mem) (fr.out + 40) 8 = some (wordBytes 8 0) := by
    rw [hM2, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 16) 8
      (fr.out + 40) (fr.out + 8) (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_above _ (wordBytes 8 1) 8
      (fr.out + 40) fr.out (by simp only [wordBytes, natToBytes_length]; omega)]
    rw [memEntryOf]
    simpa only [wordBytes_zero] using
      readBytes_replicate_zero (mem := memAllocOf fr mem) fr.out 48 40 (by omega)
  have q16 : readBytes (M2Of fr mem) fr.out 16 = some (wordBytes 8 1 ++ wordBytes 8 16) :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 8 fr.out _ 8 _ h0r h1r
  have q24 : readBytes (M2Of fr mem) fr.out 24 =
      some (wordBytes 8 1 ++ wordBytes 8 16 ++ wordBytes 8 0) :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 16 fr.out _ 8 _ q16 h2r
  have q32 : readBytes (M2Of fr mem) fr.out 32 =
      some (wordBytes 8 1 ++ wordBytes 8 16 ++ wordBytes 8 0 ++ wordBytes 8 0) :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 24 fr.out _ 8 _ q24 h3r
  have q40 : readBytes (M2Of fr mem) fr.out 40 =
      some (wordBytes 8 1 ++ wordBytes 8 16 ++ wordBytes 8 0 ++ wordBytes 8 0 ++
        wordBytes 8 0) :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 32 fr.out _ 8 _ q32 h4r
  have q48 : readBytes (M2Of fr mem) fr.out 48 =
      some (wordBytes 8 1 ++ wordBytes 8 16 ++ wordBytes 8 0 ++ wordBytes 8 0 ++
        wordBytes 8 0 ++ wordBytes 8 0) :=
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_append _ 40 fr.out _ 8 _ q40 h5r
  simpa only [headerBytes] using q48

private theorem bom_hframe {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hxc0 : readBytes mem fr.xcount 8 = some (wordBytes 8 0)) :
    UnchangedOutside mem (M2Of fr mem) [(fr.out, 48)] := by
  have hM2 : M2Of fr mem = writeBytes (writeBytes (memEntryOf fr mem) fr.out (wordBytes 8 1))
      (fr.out + 8) (wordBytes 8 16) := by
    simp only [M2Of]
  have hME : memEntryOf fr mem =
      writeBytes (writeBytes mem fr.alloc (wordBytes 8 0)) fr.out (List.replicate 48 0) := by
    simp only [memEntryOf, memAllocOf]
  rw [hM2]
  intro a ha
  have hout : a < fr.out ∨ fr.out + 48 ≤ a := by
    by_contra h
    push_neg at h
    exact ha (fr.out, 48) (by simp) h
  rw [readByte_writeBytes_outside _ (wordBytes 8 16) (by
    rcases hout with h | h
    · left; omega
    · right; simp only [wordBytes, natToBytes_length]; omega)]
  rw [readByte_writeBytes_outside _ (wordBytes 8 1) (by
    rcases hout with h | h
    · left; omega
    · right; simp only [wordBytes, natToBytes_length]; omega)]
  rw [hME]
  rw [readByte_writeBytes_outside _ (List.replicate 48 0) (by
    rcases hout with h | h
    · left; omega
    · right; simp only [List.length_replicate]; omega)]
  rw [show fr.xcount = fr.alloc from rfl] at hxc0
  exact (unchangedOutside_writeBytes_same hxc0 (by simp only [wordBytes, natToBytes_length])
    [(fr.out, 48)]) a ha

private theorem bom_fuel {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hbslt : bs.length < 2 ^ 64) (hmaxlt : l.maxInput < 2 ^ 64)
    (hnl : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (hdata : readBytes mem fr.data bs.length = some bs)
    (hsepDataOut : RegionsApart fr.data bs.length fr.out 48)
    (hsepAllocData : RegionsApart fr.alloc 296 fr.data bs.length)
    (h3 : bs.length ≥ 3) (hb0 : bs[0]? = some 0xEF) (hb1 : bs[1]? = some 0xBB)
    (hb2 : bs[2]? = some 0xBF) :
    runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 1))) (M2Of fr mem)) := by
  have hwN : (BitVec.ofNat 64 bs.length).toNat = bs.length := hwordN hbslt
  have hpos : 0 < bs.length := by omega
  have hread0 : readBytes (memEntryOf fr mem) fr.data 1 = some [bs.getD 0 0] := by
    rw [hmemEntry_data fr mem hsepDataOut hsepAllocData fr.data 1 (le_refl _) (by omega)]
    exact readBytes_one_of_readByte (by
      simpa using readByte_of_readBytes hdata (k := 0) hpos)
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
      rw [hwN, show (BitVec.ofInt 64 2).toNat = 2 from by decide]; omega)
  have hb0' : bs.getD 0 0 = 0xEF := getD_zero_of_getElem?_some hb0
  have hv31 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 0 0).toNat) (BitVec.ofInt 8 (-17)) = 1 := by
    apply evalICmp_eq_eq_one
    rw [hb0']; decide
  have hb1' : bs.getD 1 0 = 0xBB := by
    have h := getD_one_of_length (bs := bs) (by omega)
    rw [hb1] at h
    exact (Option.some.inj h).symm
  have hv35 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 1 0).toNat) (BitVec.ofInt 8 (-69)) = 1 := by
    apply evalICmp_eq_eq_one
    rw [hb1']; decide
  have hb2' : bs.getD 2 0 = 0xBF := by
    have h := getD_two_of_length (bs := bs) (by omega)
    rw [hb2] at h
    exact (Option.some.inj h).symm
  have hv39 : evalICmp .eq (BitVec.ofNat 8 (bs.getD 2 0).toNat) (BitVec.ofInt 8 (-65)) = 1 := by
    apply evalICmp_eq_eq_one
    rw [hb2']; decide
  have hrun := bom_r7 fr mem hbslt hmaxlt hnl hv28 hread2 hv39 hread1 hv35 hread0 hv31
  rw [hEntryState fr mem]
  simp only [stageGateBudget]
  exact runFuel_mono_le (by decide) hrun

/-- The staging gate's byte-order-mark refusal: a document within both length
bounds whose first three bytes are `EF BB BF` is refused with status 1, reason 16
and offset 0, the 48-byte header written and nothing outside it changed. -/
theorem staging_gate_refusals_arm2 (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64) (hbslt : bs.length < 2 ^ 64) :
    (¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
     bs.length ≥ 3 → bs[0]? = some 0xEF → bs[1]? = some 0xBB → bs[2]? = some 0xBF →
      ∃ M' : Mem,
        runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 1))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 1 16 0 0 0 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)]) := by
  obtain ⟨hdata, -, hxc0, -, -, hsepDataOut, -, -, hsepAllocData, -, -, -⟩ := hpre
  intro hnl h3 hb0 hb1 hb2
  exact ⟨M2Of fr mem,
    bom_fuel fr mem hbslt hmaxlt hnl hdata hsepDataOut hsepAllocData h3 hb0 hb1 hb2,
    bom_h48 fr mem, bom_hframe fr mem hxc0⟩

private def bomLimits : Limits :=
  { maxInput := 1048576, maxDepth := 128, maxTokens := 1048576 }

private def bomBytes : List UInt8 := [0xEF, 0xBB, 0xBF]

private def bomFrame : StageFrame bomLimits bomBytes :=
  { data := 1024, recv := 2048, cap := 0, out := 256, base := 4096, alloc := 3072,
    arena :=
      { ep := 4096, xp := 4384, scratch := 4928, window := 4995, win := 4998,
        hEp := by decide, hXp := by decide, hScratch := by decide,
        hWindow := by decide, hWin := by decide } }

private def bomMem : Mem :=
  writeBytes
    (writeBytes
      (writeBytes
        (writeBytes
          (writeBytes (writeBytes [] 4096 (List.replicate 1065 0)) 3072 (List.replicate 8 0))
          3264 (List.replicate 16 0))
        3192 (List.replicate 24 0))
      256 (List.replicate 48 0))
    1024 [0xEF, 0xBB, 0xBF]

private theorem bomWitness :
    ∃ (l : Limits) (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem),
      StagePre fr mem ∧ l.maxInput < 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
      ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) ∧
      bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧ bs[2]? = some 0xBF ∧
      readBytes (M2Of fr mem) fr.out 48 = some (headerBytes 1 16 0 0 0 0) := by
  refine ⟨bomLimits, bomBytes, bomFrame, bomMem, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, bom_h48 bomFrame bomMem⟩
  have hdata : readBytes bomMem 1024 3 = some [0xEF, 0xBB, 0xBF] := by
    simp only [bomMem]
    exact readBytes_writeBytes_same _ _
  have hbase : readBytes bomMem 4096 1065 = some (List.replicate 1065 0) := by
    simp only [bomMem]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := [0xEF, 0xBB, 0xBF]) (start := 1024)
      (p := 4096) (n := 1065) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 48 0) (start := 256)
      (p := 4096) (n := 1065) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 24 0) (start := 3192)
      (p := 4096) (n := 1065) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 16 0) (start := 3264)
      (p := 4096) (n := 1065) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 8 0) (start := 3072)
      (p := 4096) (n := 1065) (h := Or.inr (by decide))]
    have h := readBytes_writeBytes_same ([] : Mem) (List.replicate 1065 0) (addr := 4096)
    simpa only [List.length_replicate] using h
  have hout : readBytes bomMem 256 48 = some (List.replicate 48 0) := by
    simp only [bomMem]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := [0xEF, 0xBB, 0xBF]) (start := 1024)
      (p := 256) (n := 48) (h := Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  have hcount : readBytes bomMem 3072 8 = some (wordBytes 8 0) := by
    simp only [bomMem]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := [0xEF, 0xBB, 0xBF]) (start := 1024)
      (p := 3072) (n := 8) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 48 0) (start := 256)
      (p := 3072) (n := 8) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 24 0) (start := 3192)
      (p := 3072) (n := 8) (h := Or.inl (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 16 0) (start := 3264)
      (p := 3072) (n := 8) (h := Or.inl (by decide))]
    simpa only [wordBytes_zero, List.length_replicate] using
      readBytes_writeBytes_same _ (List.replicate 8 0)
  have hxcarry : readBytes bomMem 3264 16 = some (List.replicate 16 0) := by
    simp only [bomMem]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := [0xEF, 0xBB, 0xBF]) (start := 1024)
      (p := 3264) (n := 16) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 48 0) (start := 256)
      (p := 3264) (n := 16) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 24 0) (start := 3192)
      (p := 3264) (n := 16) (h := Or.inr (by decide))]
    exact readBytes_writeBytes_same _ _
  have hcarry : readBytes bomMem 3192 24 = some (List.replicate 24 0) := by
    simp only [bomMem]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := [0xEF, 0xBB, 0xBF]) (start := 1024)
      (p := 3192) (n := 24) (h := Or.inr (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame (bs := List.replicate 48 0) (start := 256)
      (p := 3192) (n := 24) (h := Or.inr (by decide))]
    exact readBytes_writeBytes_same _ _
  simp only [StagePre, bomFrame, bomBytes, RegionsApart, arenaBytes, blocksOf,
    HasBytes]
  exact ⟨hdata, hout, hcount, hxcarry, hcarry, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨List.replicate 1065 0, hbase⟩⟩

#print axioms bomWitness -- expected: [propext, Classical.choice, Quot.sound]
#print axioms staging_gate_refusals_arm2          -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
