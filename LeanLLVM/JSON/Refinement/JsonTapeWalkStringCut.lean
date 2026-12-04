/-
The first cutpoint slice of the optimized flat walk: the `.stringValue` path.

The AST is the shared one: `LeanLLVM.JSON.Refinement.JsonTapeWalkIR` carries
blocks 160, 167 and 198 of `@leanllvm_json_walk_flat_nopol` and the function
`walkCutFunction` they belong to, and its guard checks that parse against
`probes/install/ir/tape-flat-walk.ll`.  This module proves the three blocks'
runs and composes them into the cutpoint.  The three blocks read verbatim are
straight-line `add`, `getelementptr`, `load`, `zext`, `icmp`, `shl`, `xor`,
`or` and `store` instructions.

The specification is the model's own string step, `step_stringValue_cont`
(`JsonTapeStringPhase`): from `.stringValue` at cursor `p` with the next entry at
`close`, a body the walk accepts takes one step to `.afterValue` at `p`, emits
`recWord 10 p (close + 1)`, and advances the entry index.  The IR path proved
here is the shipped nopol lane's: the escape cursor `%19` is exhausted
(`%5 ≤ %19`), so the walk takes the no-escape branch at 167 and skips the body
validator, writes the record word at 198, and jumps to the `after_value` block
280 with the same `p`, the advanced index and the record in the buffer.

What is and is not in this slice:

* the switch that dispatches on the first byte (block 45) is the predecessor
  cutpoint, not part of this transition: the theorem states its start at block
  160, which that switch's `i8 34` case targets under `atB bs p = 0x22`;
* the body validator call and the escape-list scan are not executed: the
  theorem's precondition fixes the escape cursor at or past its end, the shape
  the C takes when a body holds no escape-list entry, and the model's
  `walkBody ... = .ok ()` premise is the specification's, as in
  `step_stringValue_cont`;
* the container stack is not touched by a string step, so the relation carries
  `sp`, `frame` and the stack array's bytes but no depth change.

The record-word arithmetic (`tag | start << 4 | stop << 34`) is proved in the
shared module for every cursor below `2 ^ 30`, and the memory obligation here
is the exact store: the eight bytes at `o + 8 * |out|` and nothing else.
-/
import LeanLLVM.JSON.Refinement.JsonTapeWalkIR

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement.JsonTapeWalkStringCut

open LeanLLVM
open LeanLLVM.Refinement
open LeanLLVM.JSON
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonTapeWalkIR

/-! ### The step vocabulary this slice needs, beyond `BlockEval` -/

/-- `%d = icmp ugt i64 %a, %b`. -/
theorem step_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y)) :
    evalInstr calls (stateAt env s) (.icmp d .ugt 64 (.reg a) (.reg b)) =
      some (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  simpa only [stateAt, State.bind]
    using evalInstr_icmp (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s b (.int 64 y) hb)

/-- `%d = getelementptr i32, ptr %base, i64 %off`. -/
theorem step_gep32_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) :
    evalInstr calls (stateAt env s) (.gep d (.int 32) (.reg base) (.reg off)) =
      some (stateAt ((d, .ptr (a + idx.toNat * 4)) :: env) s) := by
  have hse : idx.signExtend 64 = idx := by simp
  rw [evalInstr_gep (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
    (ho := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s off (.int 64 idx) ho)
    (hpos := by simpa [hse] using hpos)]
  simp only [stateAt, State.bind, hse, Ty.sizeBytes]

/-- `%d = getelementptr i64, ptr %base, i64 %off`. -/
theorem step_gep64_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) :
    evalInstr calls (stateAt env s) (.gep d (.int 64) (.reg base) (.reg off)) =
      some (stateAt ((d, .ptr (a + idx.toNat * 8)) :: env) s) := by
  have hse : idx.signExtend 64 = idx := by simp
  rw [evalInstr_gep (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
    (ho := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s off (.int 64 idx) ho)
    (hpos := by simpa [hse] using hpos)]
  simp only [stateAt, State.bind, hse, Ty.sizeBytes]

/-- A 32-bit load at a readable four-byte range. -/
theorem loadValue_i32_of_readBytes {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 4 = some bs) :
    loadValue m (.int 32) a = some (.int 32 (BitVec.ofNat 32 (bytesToNat bs))) := by
  simp only [loadValue, show (32 + 7) / 8 = 4 from rfl,
    show (32 = 0) = False from by decide, ite_false, hr]

/-- `%d = load i32, ptr %p`, at a four-byte word the statement names. -/
theorem step_load32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {v : BitVec 32}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some (natToBytes v.toNat 4)) :
    evalInstr calls (stateAt env s) (.load d (.int 32) (.reg p)) =
      some (stateAt ((d, .int 32 v) :: env) s) := by
  have hv' : loadValue s.mem (.int 32) a = some (.int 32 v) := by
    rw [loadValue_i32_of_readBytes hv, natToBytes_toNat,
      show (256 : Nat) ^ 4 = 2 ^ 32 from by decide, Nat.mod_eq_of_lt v.isLt]
    simp [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [evalInstr_load (hp := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (hv := by simpa only [stateAt] using hv')]
  simp [stateAt, State.bind]

/-! The `denoteCode` chain steps for those four wrappers. -/

theorem denoteCode_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y))
    (is : List Instr) :
    denoteCode calls (.icmp d .ugt 64 (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_ugt_reg calls env s d a b ha hb)]

theorem denoteCode_gep32_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 32) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + idx.toNat * 4)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_gep32_reg calls env s d base off hb ho hpos)]

theorem denoteCode_gep64_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 64) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + idx.toNat * 8)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_gep64_reg calls env s d base off hb ho hpos)]

theorem denoteCode_load32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {v : BitVec 32}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some (natToBytes v.toNat 4)) (is : List Instr) :
    denoteCode calls (.load d (.int 32) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 32 v) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_load32 calls env s d p hp hv)]

macro "block_step_s" : tactic => `(tactic|
  (first
   | rw [denoteCode_icmp_ugt_reg _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_gep32_reg _ _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [denoteCode_gep64_reg _ _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [denoteCode_load32 _ _ _ _ _ ?_ ?_ _]
   | block_step))

macro "block_eval_s" : tactic => `(tactic|
  (repeat block_step_s
   block_close))

/-! ### The three block runs -/

/-- Block 160's run, from the caller's environment. -/
theorem run160 (calls : Calls) (env : Env) (s : State)
    (k49 : BitVec 64) (epA : Nat) (k64 : BitVec 64) (n64 _close64 : BitVec 64)
    (close32 : BitVec 32)
    (h49 : lookupName env "%49" = some (.int 64 k49))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h48 : lookupName env "%48" = some (.int 64 k64))
    (h2 : lookupName env "%2" = some (.int 64 n64))
    (hkpos : k64.toNat < 2 ^ 63)
    (hload : readBytes s.mem (epA + k64.toNat * 4) 4 = some (natToBytes close32.toNat 4)) :
    denoteCode calls block160.instrs (stateAt env s) =
      some (stateAt
        (cells [("%165", .int 1 (evalICmp .ugt n64 (BitVec.ofNat 64 close32.toNat))),
                ("%164", .int 64 (BitVec.ofNat 64 close32.toNat)),
                ("%163", .int 32 close32),
                ("%162", .ptr (epA + k64.toNat * 4)),
                ("%161", .int 64 (k49 + 2))] env) s) := by
  unfold block160
  block_eval_s

/-- Block 167's run: the escape cursor is read and tested. -/
theorem run167 (calls : Calls) (env : Env) (s : State)
    (p64 close64 j64 nxp64 : BitVec 64) (xslot : Nat)
    (hp : lookupName env "%46" = some (.int 64 p64))
    (hc : lookupName env "%164" = some (.int 64 close64))
    (h19 : lookupName env "%19" = some (.ptr xslot))
    (h5 : lookupName env "%5" = some (.int 64 nxp64))
    (hload : readBytes s.mem xslot 8 = some (natToBytes j64.toNat 8)) :
    denoteCode calls block167.instrs (stateAt env s) =
      some (stateAt
        (cells [("%172", .int 1 (evalICmp .ult j64 nxp64)),
                ("%171", .int 64 j64),
                ("%170", .int 64 (p64 + 1)),
                ("%169", .int 64 (close64 + (p64 ^^^ BitVec.allOnes 64))),
                ("%168", .int 64 (p64 ^^^ BitVec.allOnes 64))] env) s) := by
  unfold block167
  block_eval_s

/-- Block 198's run: the record word is built and stored. -/
theorem run198 (calls : Calls) (env : Env) (s : State)
    (p64 close64 count64 : BitVec 64) (o : Nat)
    (hp1 : lookupName env "%170" = some (.int 64 p64))
    (hc : lookupName env "%164" = some (.int 64 close64))
    (h9 : lookupName env "%9" = some (.ptr o))
    (h52 : lookupName env "%52" = some (.int 64 count64))
    (hpos : count64.toNat < 2 ^ 63) :
    denoteCode calls block198.instrs (stateAt env s) =
      some (stateAt
        (cells [("%205", .int 64 (count64 + 1)),
                ("%204", .ptr (o + count64.toNat * 8)),
                ("%203", .int 64 (recBits close64 p64)),
                ("%202", .int 64 ((close64 <<< 34) + (BitVec.ofNat 64 (2 ^ 34)))),
                ("%201", .int 64 (close64 <<< 34)),
                ("%200", .int 64 ((p64 <<< 4) + (BitVec.ofNat 64 (2 ^ 64 - 6)))),
                ("%199", .int 64 (p64 <<< 4))] env)
        { s with mem :=
            writeBytes s.mem (o + count64.toNat * 8) (recFinal close64 p64) }) := by
  unfold block198 recBits recFinal
  block_eval_s

/-! ### Cutpoint arithmetic and control helpers -/

theorem toNat_ofNat64 {m : Nat} (h : m < 2 ^ 64) : (BitVec.ofNat 64 m).toNat = m := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The next record count, as the IR adds it. -/
theorem ofNat_add_one (m : Nat) (_hm : m + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 m : BitVec 64) + 1 = BitVec.ofNat 64 (m + 1) := by
  change BitVec.ofNat 64 m + BitVec.ofNat 64 1 = BitVec.ofNat 64 (m + 1)
  rw [← BitVec.ofNat_add]

theorem ofNat_add_two (a : Nat) :
    (BitVec.ofNat 64 a : BitVec 64) + 2 = BitVec.ofNat 64 (a + 2) := by
  change BitVec.ofNat 64 a + BitVec.ofNat 64 2 = BitVec.ofNat 64 (a + 2)
  exact (BitVec.ofNat_add a 2).symm

theorem k49_add_two (k : Nat) (hk : 1 ≤ k) :
    (BitVec.ofNat 64 (k - 1) : BitVec 64) + 2 = BitVec.ofNat 64 (k + 1) := by
  rw [ofNat_add_two]
  congr 1
  omega

/-- The state a jump lands in. -/
def jumpTo (s : State) (t : String) : State := { s with pc := t, pre := some s.pc }

theorem execTerm_condbr_true {s : State} {c : Operand} {bit : BitVec 1} {t f : String}
    (h : evalOperand s c = some (.int 1 bit)) (hb : bit = 1) :
    execTerm s (.condbr c t f) = .jump (jumpTo s t) := by
  simp [execTerm, h, hb, jumpTo]

theorem execTerm_condbr_false {s : State} {c : Operand} {bit : BitVec 1} {t f : String}
    (h : evalOperand s c = some (.int 1 bit)) (hb : bit = 0) :
    execTerm s (.condbr c t f) = .jump (jumpTo s f) := by
  simp [execTerm, h, hb, jumpTo]

theorem execTerm_br (s : State) (t : String) :
    execTerm s (.br t) = .jump (jumpTo s t) := rfl

theorem findBlock160 :
    walkCutFunction.findBlock "160" = some block160 := by
  decide

theorem findBlock167 :
    walkCutFunction.findBlock "167" = some block167 := by
  decide

theorem findBlock198 :
    walkCutFunction.findBlock "198" = some block198 := by
  decide

/-- **The `.stringValue` cutpoint.**  From block 160 at the string cutpoint,
the optimized walk reaches block 280 (`after_value`) with the record written and
the relation re-established at the model's next state. -/
theorem stringValue_cutpoint
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p close n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "160")
    (hp : lookupName env "%46" = some (.int 64 (BitVec.ofNat 64 p)))
    (hk : lookupName env "%48" = some (.int 64 (BitVec.ofNat 64 k)))
    (hsp : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (hframe : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hk1 : 1 ≤ k)
    (hklt : k < 2 ^ 63)
    (hnlt : n < 2 ^ 30)
    (hclose : epAt ep n k = close)
    (hkle : k ≤ ep.length)
    (hcloseLt : close < n)
    (hclose32 : close < 2 ^ 32)
    (hp30 : p + 1 < 2 ^ 30)
    (hcountlt : out.length < 2 ^ 63)
    (hxjlt : xj < 2 ^ 64)
    (hnxplt : nxp < 2 ^ 64)
    (hwalk : walkBody bs xp hi p close = .ok ())
    (hxjGe : nxp ≤ xj)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ xslot)
    (hdisjStk : stkA + sp ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ stkA)
    (h49 : lookupName env "%49" = some (.int 64 (BitVec.ofNat 64 (k - 1))))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%52" winA stkA) :
    ∃ s1 s2 s3,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      s3.pc = "280" ∧ s3.pre = some "198" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .stringValue
        ⟨k, sp, frame, stk, p, out⟩ =
        .cont .afterValue ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩ ∧
      WalkSim s3 n ep epA xslot xj nxp
        ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩
        o "%205" winA stkA ∧
      lookupName s3.env "%46" = some (.int 64 (BitVec.ofNat 64 p)) ∧
      lookupName s3.env "%161" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s3.env "%50" = some (.int 32 (BitVec.ofNat 32 sp)) ∧
      lookupName s3.env "%51" = some (.int 8 (BitVec.ofNat 8 frame)) ∧
      s3.mem = writeBytes (stateAt env s0).mem (o + 8 * out.length)
        (natToBytes (recWord 10 p (close + 1)).toNat 8) ∧
      (∀ a, (a < o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ a) →
        readByte s3.mem a = readByte (stateAt env s0).mem a) := by
  let calls := walkCalls sub
  have hn64 : n < 2 ^ 64 := by omega
  have hk64 : k < 2 ^ 64 := by omega
  have hp64 : p + 1 < 2 ^ 64 := by omega
  have hc64 : close < 2 ^ 64 := by omega
  have hktoNat : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat64 hk64
  have hstoNat : (BitVec.ofNat 64 close).toNat = close := toNat_ofNat64 hc64
  have hxtoNat : (BitVec.ofNat 64 xj).toNat = xj := toNat_ofNat64 hxjlt
  have hntoNat : (BitVec.ofNat 64 nxp).toNat = nxp := toNat_ofNat64 hnxplt
  have hp1Nat : (BitVec.ofNat 64 (p + 1)).toNat = p + 1 := toNat_ofNat64 hp64
  have hc32toNat : (BitVec.ofNat 32 close).toNat = close := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclose32]
  -- Step 1: block 160
  let env160 : Env :=
    cells [("%165", .int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))),
           ("%164", .int 64 (BitVec.ofNat 64 close)),
           ("%163", .int 32 (BitVec.ofNat 32 close)),
           ("%162", .ptr (epA + k * 4)),
           ("%161", .int 64 ((BitVec.ofNat 64 (k - 1)) + 2))] env
  have hload160 : readBytes (stateAt env s0).mem
      (epA + (BitVec.ofNat 64 k).toNat * 4) 4
      = some (natToBytes (BitVec.ofNat 32 close).toNat 4) := by
    have he := hsim.hepMem k hkle
    rw [hclose] at he
    simpa [hktoNat, hc32toNat, Nat.mul_comm] using he
  have hbody160 := run160 calls env s0 (BitVec.ofNat 64 (k - 1)) epA
    (BitVec.ofNat 64 k) (BitVec.ofNat 64 n) (BitVec.ofNat 64 close)
    (BitVec.ofNat 32 close) h49 hsim.hep hk hsim.hn
    (by simpa [hktoNat] using hklt) hload160
  have hbody160' : denoteCode calls block160.instrs (stateAt env s0) =
      some (stateAt env160 (stateAt env s0)) := by
    simpa [env160, hc32toNat, hktoNat, stateAt] using hbody160
  have hbit160 : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close) = 1 :=
    evalICmp_ugt_ofNat hn64 hc64 hcloseLt
  have hop160 : evalOperand (stateAt env160 (stateAt env s0)) (.reg "%165") =
      some (.int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))) := by
    simp [stateAt, evalOperand, env160, cells]
  have hterm160 : execTerm (stateAt env160 (stateAt env s0)) block160.term =
      .jump (jumpTo (stateAt env160 (stateAt env s0)) "167") := by
    have := execTerm_condbr_true (s := stateAt env160 (stateAt env s0)) (t := "167") (f := "166") hop160 hbit160
    simpa [block160] using this
  let s1 : State := jumpTo (stateAt env160 (stateAt env s0)) "167"
  have hstep160 : LeanLLVM.step calls walkCutFunction (stateAt env s0) = .jump s1 := by
    have h := step_at (calls := calls) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt env160 (stateAt env s0)) (b := block160)
      (by simpa [stateAt, block160] using hpc) (by simpa [block160] using findBlock160) hbody160'
    rw [h, hterm160]
  -- Step 2: block 167
  have h46_1 : lookupName env160 "%46" = some (.int 64 (BitVec.ofNat 64 p)) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simpa [stateAt] using hp
  have h164_1 : lookupName env160 "%164" = some (.int 64 (BitVec.ofNat 64 close)) := by
    simp [env160, cells, lookupName]
  have h19_1 : lookupName env160 "%19" = some (.ptr xslot) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have h5_1 : lookupName env160 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h5
  have hmem1 : s1.mem = (stateAt env s0).mem := rfl
  have hbody167raw := run167 calls env160 s1
    (BitVec.ofNat 64 p) (BitVec.ofNat 64 close) (BitVec.ofNat 64 xj)
    (BitVec.ofNat 64 nxp) xslot h46_1 h164_1 h19_1 h5_1
    (by simpa [stateAt, s1, jumpTo, hxtoNat] using hsim.hxjMem)
  have hxjge : nxp ≤ xj := hxjGe
  have hbit167 : evalICmp .ult (BitVec.ofNat 64 xj) (BitVec.ofNat 64 nxp) = 0 :=
    evalICmp_ult_ofNat_false hxjlt hnxplt (by omega)
  let env167 : Env :=
    cells [("%172", .int 1 (evalICmp .ult (BitVec.ofNat 64 xj) (BitVec.ofNat 64 nxp))),
           ("%171", .int 64 (BitVec.ofNat 64 xj)),
           ("%170", .int 64 ((BitVec.ofNat 64 p) + 1)),
           ("%169", .int 64 ((BitVec.ofNat 64 close) + ((BitVec.ofNat 64 p) ^^^ BitVec.allOnes 64))),
           ("%168", .int 64 ((BitVec.ofNat 64 p) ^^^ BitVec.allOnes 64))] env160
  have hbody167 : denoteCode calls block167.instrs s1 = some (stateAt env167 s1) := by
    simpa [stateAt, s1, jumpTo, env167] using hbody167raw
  have hop167 : evalOperand (stateAt env167 s1) (.reg "%172") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 64 xj) (BitVec.ofNat 64 nxp))) := by
    simp [stateAt, evalOperand, env167, cells]
  have hterm167 : execTerm (stateAt env167 s1) block167.term =
      .jump (jumpTo (stateAt env167 s1) "198") := by
    have := execTerm_condbr_false (s := stateAt env167 s1) (t := "173") (f := "198") hop167 hbit167
    simpa [block167] using this
  let s2 : State := jumpTo (stateAt env167 s1) "198"
  have hstep167 : LeanLLVM.step calls walkCutFunction s1 = .jump s2 := by
    have h := step_at (calls := calls) (f := walkCutFunction)
      (s := s1) (s' := stateAt env167 s1) (b := block167)
      (by rfl) (by simpa [block167] using findBlock167) hbody167
    rw [h, hterm167]
  -- Step 3: block 198
  have h170_2 : lookupName env167 "%170" = some (.int 64 (BitVec.ofNat 64 (p + 1))) := by
    have h : lookupName env167 "%170" = some (.int 64 ((BitVec.ofNat 64 p) + 1)) := by
      simp [env167, cells, lookupName]
    rw [h, ofNat_add_one p (by omega)]
  have h164_2 : lookupName env167 "%164" = some (.int 64 (BitVec.ofNat 64 close)) := by
    simp only [env167, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h164_1
  have h9_2 : lookupName env167 "%9" = some (.ptr o) := by
    simp only [env167, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at hsim ⊢
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h9
  have h52_2 : lookupName env167 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
    simp only [env167, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at hsim ⊢
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hcount
  have hcountToNat : (BitVec.ofNat 64 out.length).toNat = out.length := by
    rw [toNat_ofNat64]; omega
  have hbody198 := run198 calls env167 s2 (BitVec.ofNat 64 (p + 1))
    (BitVec.ofNat 64 close) (BitVec.ofNat 64 out.length) o h170_2 h164_2 h9_2 h52_2
    (by simpa [hcountToNat] using hcountlt)
  have hrecBytes : recFinal (BitVec.ofNat 64 close) (BitVec.ofNat 64 (p + 1))
      = natToBytes (recWord 10 p (close + 1)).toNat 8 := by
    unfold recFinal
    rw [word_eq p close (by omega) (by omega)]
  let env198 : Env :=
    cells [("%205", .int 64 ((BitVec.ofNat 64 out.length) + 1)),
           ("%204", .ptr (o + (BitVec.ofNat 64 out.length).toNat * 8)),
           ("%203", .int 64 (recBits (BitVec.ofNat 64 close) (BitVec.ofNat 64 (p + 1)))),
           ("%202", .int 64 ((BitVec.ofNat 64 close) <<< 34 + BitVec.ofNat 64 (2 ^ 34))),
           ("%201", .int 64 ((BitVec.ofNat 64 close) <<< 34)),
           ("%200", .int 64 ((BitVec.ofNat 64 (p + 1)) <<< 4 + BitVec.ofNat 64 (2 ^ 64 - 6))),
           ("%199", .int 64 ((BitVec.ofNat 64 (p + 1)) <<< 4))] env167
  let memFinal : Mem := writeBytes (stateAt env s0).mem (o + 8 * out.length)
    (natToBytes (recWord 10 p (close + 1)).toNat 8)
  let s3 : State := { stateAt env198 { s2 with mem := memFinal } with pc := "280", pre := some "198" }
  have hmemEq : writeBytes s2.mem (o + (BitVec.ofNat 64 out.length).toNat * 8)
      (recFinal (BitVec.ofNat 64 close) (BitVec.ofNat 64 (p + 1))) = memFinal := by
    rw [hcountToNat, hrecBytes]
    show writeBytes s2.mem (o + out.length * 8)
      (natToBytes (recWord 10 p (close + 1)).toNat 8) = memFinal
    simp only [memFinal]
    rw [show s2.mem = (stateAt env s0).mem from rfl,
      show o + out.length * 8 = o + 8 * out.length by omega]
  have hbody198' : denoteCode calls block198.instrs s2 =
      some (stateAt env198 { s2 with mem := memFinal }) := by
    have h := hbody198
    rw [hmemEq] at h
    simpa [stateAt, s2, jumpTo, env198] using h
  have hterm198 : execTerm (stateAt env198 { s2 with mem := memFinal }) block198.term =
      .jump s3 := by
    simp only [block198, execTerm_br]
    rfl
  have hstep198 : LeanLLVM.step calls walkCutFunction s2 = .jump s3 := by
    have h := step_at (calls := calls) (f := walkCutFunction)
      (s := s2) (s' := stateAt env198 { s2 with mem := memFinal }) (b := block198)
      (by rfl) (by simpa [block198] using findBlock198) hbody198'
    rw [h, hterm198]
  -- the relation at the next cutpoint
  have hmems3 : s3.mem = memFinal := rfl
  have hbuf3 : RecordsAt s3.mem o
      ((recWord 10 p (close + 1) :: out).reverse) := by
    have h := RecordsAt_append (stateAt env s0).mem o out.reverse
      (recWord 10 p (close + 1)) hsim.hbuf
    rw [hmems3]
    simpa [List.reverse_cons, List.length_reverse] using h
  have hmems3' : s3.mem = writeBytes (stateAt env s0).mem (o + 8 * out.length)
      (natToBytes (recWord 10 p (close + 1)).toNat 8) := rfl
  -- environment lookups after the three blocks
  have lk46 : lookupName s3.env "%46" = some (.int 64 (BitVec.ofNat 64 p)) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simpa [stateAt] using hp
  have lk161 : lookupName s3.env "%161" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self, k49_add_two k hk1]
  have lk50 : lookupName s3.env "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsp
  have lk51 : lookupName s3.env "%51" = some (.int 8 (BitVec.ofNat 8 frame)) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hframe
  have lk2 : lookupName s3.env "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  have lk3 : lookupName s3.env "%3" = some (.ptr epA) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  have lk19 : lookupName s3.env "%19" = some (.ptr xslot) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have lk5 : lookupName s3.env "%5" = some (.int 64 (BitVec.ofNat 64 nxp)) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h5
  have lk9 : lookupName s3.env "%9" = some (.ptr o) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h9
  have lk205 : lookupName s3.env "%205" = some (.int 64 (BitVec.ofNat 64 (out.length + 1))) := by
    have hcount : lookupName s3.env "%205" =
        some (.int 64 ((BitVec.ofNat 64 out.length) + 1)) := by
      simp [s3, stateAt, env198, cells]
    rw [hcount, ofNat_add_one out.length (by omega)]
  -- preserved memory facts
  have hlenBytes : (natToBytes (recWord 10 p (close + 1)).toNat 8).length = 8 :=
    natToBytes_length _ _
  have hepMem3 : ∀ j, j ≤ ep.length →
      readBytes s3.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4) := by
    intro j hj
    have h := hsim.hepMem j hj
    rw [hmems3']
    rcases hdisjEp with hb | ha
    · rw [readBytes_writeBytes_below _ _ _ _ _ (by omega)]
      exact h
    · rw [readBytes_writeBytes_above _ _ _ _ _ (by rw [hlenBytes]; omega)]
      exact h
  have hxjMem3 : readBytes s3.mem xslot 8 =
      some (natToBytes xj 8) := by
    have h := hsim.hxjMem
    rw [hmems3']
    rcases hdisjX with hb | ha
    · rw [readBytes_writeBytes_below _ _ _ _ _ (by omega)]
      exact h
    · rw [readBytes_writeBytes_above _ _ _ _ _ (by rw [hlenBytes]; omega)]
      exact h
  have hstk3 : ∀ j, j + 1 < sp →
      readBytes s3.mem (stkA + (sp - 2 - j)) 1 =
        some (natToBytes (stk.getD j 0) 1) := by
    intro j hj
    have h := hsim.hstk j hj
    rw [hmems3']
    rcases hdisjStk with hb | ha
    · rw [readBytes_writeBytes_below _ _ _ _ _ (by omega)]
      exact h
    · rw [readBytes_writeBytes_above _ _ _ _ _ (by rw [hlenBytes]; omega)]
      exact h
  refine ⟨s1, s2, s3, hstep160, hstep167, hstep198, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlt : epAt ep n k < n := by rwa [hclose]
    have hwalk' : walkBody bs xp hi p (epAt ep n k) = .ok () := by rwa [hclose]
    rw [← hclose]
    exact step_stringValue_cont l bs ep xp hi n k sp frame stk p out hlt hwalk'
  · refine ⟨hsim.hn, hsim.hep, hepMem3, lk19, lk5, hxjMem3, lk9, ?_, hbuf3,
      hsim.hwin, hsim.h20, hstk3⟩
    simpa [List.length_cons] using lk205
  · exact lk46
  · exact lk161
  · exact lk50
  · exact lk51
  · exact hmems3'
  · intro a ha
    rw [hmems3']
    exact readByte_writeBytes_outside (stateAt env s0).mem
      (natToBytes (recWord 10 p (close + 1)).toNat 8) (by simpa [hlenBytes] using ha)

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.stringValue_cutpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stringValue_cutpoint

/-- The cutpoint's registers on `witnessBytes`: the cursor `0`, the entry index
`1`, depth and frame zero, the document length `3`, the entry array's base `8`,
the escape cursor's slot `24`, the record buffer `32`, the window `0` and the
container stack `40`. -/
def witnessCutEnv : Env :=
  [("%2", .int 64 3#64), ("%3", .ptr 8), ("%19", .ptr 24), ("%5", .int 64 0#64),
   ("%9", .ptr 32), ("%1", .ptr 0), ("%20", .ptr 40),
   ("%46", .int 64 0#64), ("%48", .int 64 1#64), ("%49", .int 64 0#64),
   ("%50", .int 32 0#32), ("%51", .int 8 0#8), ("%52", .int 64 0#64)]

/-- The cutpoint's state at block 160 on `witnessBytes`'s memory. -/
def witnessCutState : State :=
  { env := witnessCutEnv, mem := witnessMem, next := 1, pc := "160", pre := some "45" }

/-- The theorem's hypotheses at the instance `bs = "\"a\""`, `ep = [0, 2]`,
`n = 3`, `k = 1`, `p = 0`, `close = 2`, `sp = 0`, `out = []`, and its conclusion
read at the concrete register values: the 160 → 167 → 198 run landing on block
280 with the model's `.stringValue` step and the record store. -/
example :
    ∃ s1 s2 s3,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt witnessCutEnv witnessCutState) = .jump s1 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s2 = .jump s3 ∧
      s3.pc = "280" ∧ s3.pre = some "198" ∧
      LeanLLVM.Refinement.step Limits.default witnessBytes [0, 2] [] false 3 .stringValue
        ⟨1, 0, 0, [], 0, []⟩ =
        .cont .afterValue ⟨2, 0, 0, [], 0, [LeanLLVM.Refinement.recWord 10 0 3]⟩ ∧
      s3.mem = writeBytes (stateAt witnessCutEnv witnessCutState).mem 32
        (natToBytes (LeanLLVM.Refinement.recWord 10 0 3).toNat 8) := by
  have hsim : WalkSim (stateAt witnessCutEnv witnessCutState) 3 [0, 2] 8 24 0 0
      ⟨1, 0, 0, [], 0, []⟩ 32 "%52" 0 40 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro j hj
      have hj2 : j ≤ 2 := by simpa using hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl | rfl | rfl <;> decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp [RecordsAt]
    · decide
    · decide
    · intro j hj
      simp at hj
  obtain ⟨s1, s2, s3, hstep1, hstep2, hstep3, hpc, hpre, hmodel, _,
    _, _, _, _, hmem, hfoot⟩ :=
    stringValue_cutpoint noCalls witnessCutEnv witnessCutState Limits.default
      witnessBytes [0, 2] [] false 1 0 0 [] 0 2 3 [] 8 24 0 0 32 0 40
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [walkBody, bodyEscapes])
      (by decide) (by decide) (by decide) (by decide) (by decide) hsim
  exact ⟨s1, s2, s3, hstep1, hstep2, hstep3, hpc, hpre, by simpa using hmodel,
    by simpa using hmem⟩

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.run160' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run160

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.run167' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run167

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.run198' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run198

end LeanLLVM.Refinement.JsonTapeWalkStringCut
