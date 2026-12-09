/-
The tail-completeness walk of `@leanllvm_json_tape`, from block `124` to the
refusal arm `167` or the writer entry `168`.

This module proves `staging_tail_branch`: at the padded window, the emitted
backward walk, the lead byte's class tests and the length test reach `168`
exactly when the model's `kTailComplete bs` holds, and `167` otherwise, with the
memory unchanged.  The row starts at block `124`, the non-empty document's exit
from the UTF-8 call; the gate's in-limit condition
`¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1)` is the only length
hypothesis, and the walk's `2 ^ 64`/`2 ^ 63` bounds are derived from it.

**Not in this module.**  The empty document's arm through block `117` is the
UTF-8 caller's, not the walk's; the writer and `any_hi` blocks `168`-`202` are
their own rows; the walk's continuation past `168`/`167` is not restated.

**Axiom expectations.**  Five declarations are pinned at the end of the module —
`staging_tail_branch`, `staging_tail_branch_to_prefilter`, `tail_class_path`,
`kTailComplete_eq` and `if_kTailComplete_eq_if_cond`; the observed lines are at
or below `[propext, Classical.choice, Quot.sound]`.

**Endpoint row.**  `staging_tail_branch` states the frozen F2 row;
`staging_tail_branch_to_prefilter` is the same row strengthened with the
endpoint the writer block reads — the state landed at `"168"` is entered from
`"163"` (`((st.pc = "168" ∧ st.pre = some "163") ∨ st.pc = "167")`), and the
quote accumulator `%121` and entry count `%111` are the ones the walk was given.
`tail_class_path` carries the same endpoint facts for each lead-class leaf.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Post

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.JsonUtf8Spec
open LeanLLVM.Refinement.JsonUtf8Steps
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics

/-- A literal's value. -/
abbrev tlitv (w : Nat) (v : Int) : BitVec w := BitVec.ofInt w v

/-- The tail walk's step bound: the backward walk's four probes, the lead class
tests, and the length test. -/
def tailBudgetB (_n : Nat) : Nat := 16

/-- A width-one word's `ofBool` reading is the proposition it decides. -/
theorem ofBoolOneB (p : Prop) [Decidable p] :
    (BitVec.ofBool (decide p) : BitVec 1) = 1 ↔ p := by
  by_cases hp : p <;> simp [hp, BitVec.ofBool]


/-! ### Byte classes

The tail walk tests a byte with four comparisons; these are their meanings, and
`kUtf8TailNeed`'s own case order at the same ranges.  `kUtf8TailNeed` is the
model's required byte count (`JsonTapeProducer`); the four tests below are the
emitted block's. -/

/-- `sgt` against `-1` is the byte's high bit, clear: the ASCII test. -/
theorem sgt_negone_one (t : BitVec 8) :
    evalICmp .sgt t (BitVec.ofInt 8 (-1)) = 1 ↔ t.toNat < 128 := by
  rw [show evalICmp .sgt t (BitVec.ofInt 8 (-1)) =
      BitVec.ofBool (decide ((BitVec.ofInt 8 (-1)).toInt < t.toInt)) from rfl]
  rw [ofBoolOneB]
  have hneg : (BitVec.ofInt 8 (-1)).toInt = (-1 : Int) := by decide
  rw [hneg]
  unfold BitVec.toInt
  split <;> (constructor <;> intro h <;> omega)

/-- `slt` against `-64` is the continuation-byte range `0x80`-`0xBF`. -/
theorem slt_neg64_one (t : BitVec 8) :
    evalICmp .slt t (BitVec.ofInt 8 (-64)) = 1 ↔ 128 ≤ t.toNat ∧ t.toNat < 192 := by
  rw [show evalICmp .slt t (BitVec.ofInt 8 (-64)) =
      BitVec.ofBool (decide (t.toInt < (BitVec.ofInt 8 (-64)).toInt)) from rfl]
  rw [ofBoolOneB]
  have hneg : (BitVec.ofInt 8 (-64)).toInt = (-64 : Int) := by decide
  rw [hneg]
  unfold BitVec.toInt
  split <;> (constructor <;> intro h <;> omega)

/-- Clearing a byte's low four bits is multiplying its quotient by sixteen. -/
theorem nat_and_240 (x : Nat) (hx : x < 256) : x &&& 240 = 16 * (x / 16) := by
  have hm : (240 : Nat) / 16 = 15 := by decide
  have hmmod : (240 : Nat) % 16 = 0 := by decide
  have hd : (x &&& 240) / 16 = x / 16 := by
    rw [show (16 : Nat) = 2 ^ 4 from by decide, Nat.and_div_two_pow, hm,
      show (15 : Nat) = 2 ^ 4 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hmod : (x &&& 240) % 16 = 0 := by
    rw [show (16 : Nat) = 2 ^ 4 from by decide, Nat.and_mod_two_pow, hmmod]
    simp
  have := Nat.div_add_mod (x &&& 240) 16
  omega

/-- The two-byte lead range `0xC2`-`0xDF`: the `+62` wrap lands in `0..29`. -/
theorem ult_add62_one (t : BitVec 8) :
    evalICmp .ult (t + BitVec.ofInt 8 62) (BitVec.ofInt 8 30) = 1 ↔
      194 ≤ t.toNat ∧ t.toNat ≤ 223 := by
  rw [show evalICmp .ult (t + BitVec.ofInt 8 62) (BitVec.ofInt 8 30) =
      BitVec.ofBool (decide (BitVec.ult (t + BitVec.ofInt 8 62) (BitVec.ofInt 8 30))) from rfl]
  rw [ofBoolOneB, BitVec.ult_eq_decide, decide_eq_true_eq]
  have h30 : (BitVec.ofInt 8 30).toNat = 30 := by decide
  have h62 : (BitVec.ofInt 8 62).toNat = 62 := by decide
  rw [h30, BitVec.toNat_add, h62]
  rw [show (2 : Nat) ^ 8 = 256 from by decide]
  have ht := t.isLt
  constructor
  · intro h
    by_cases hlt : t.toNat + 62 < 256
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hge : 256 ≤ t.toNat + 62 := by omega
      have hlt2 : t.toNat + 62 - 256 < 256 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h
      omega
  · intro ⟨h1, h2⟩
    have hge : 256 ≤ t.toNat + 62 := by omega
    have hlt2 : t.toNat + 62 - 256 < 256 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    omega

/-- The three-byte lead range `0xE0`-`0xEF`: clearing the low nibble gives `0xE0`. -/
theorem and_neg16_eq_neg32_one (t : BitVec 8) :
    evalICmp .eq (t &&& BitVec.ofInt 8 (-16)) (BitVec.ofInt 8 (-32)) = 1 ↔
      224 ≤ t.toNat ∧ t.toNat ≤ 239 := by
  rw [show evalICmp .eq (t &&& BitVec.ofInt 8 (-16)) (BitVec.ofInt 8 (-32)) =
      BitVec.ofBool (decide ((t &&& BitVec.ofInt 8 (-16)) = BitVec.ofInt 8 (-32))) from rfl]
  rw [ofBoolOneB]
  have h16 : (BitVec.ofInt 8 (-16) : BitVec 8) = BitVec.ofNat 8 240 := by decide
  have h32 : (BitVec.ofInt 8 (-32) : BitVec 8) = BitVec.ofNat 8 224 := by decide
  rw [h16, h32]
  constructor
  · intro h
    have h2 : (t &&& BitVec.ofNat 8 240).toNat = 224 := by rw [h]; decide
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, nat_and_240 t.toNat t.isLt] at h2
    omega
  · intro ⟨h1, h2⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      nat_and_240 t.toNat t.isLt]
    omega

/-- The four-byte lead range `0xF0`-`0xF4`: the `+16` wrap lands in `0..4`. -/
theorem ult_add16_one (t : BitVec 8) :
    evalICmp .ult (t + BitVec.ofInt 8 16) (BitVec.ofInt 8 5) = 1 ↔
      240 ≤ t.toNat ∧ t.toNat ≤ 244 := by
  rw [show evalICmp .ult (t + BitVec.ofInt 8 16) (BitVec.ofInt 8 5) =
      BitVec.ofBool (decide (BitVec.ult (t + BitVec.ofInt 8 16) (BitVec.ofInt 8 5))) from rfl]
  rw [ofBoolOneB, BitVec.ult_eq_decide, decide_eq_true_eq]
  have h5 : (BitVec.ofInt 8 5).toNat = 5 := by decide
  have h16 : (BitVec.ofInt 8 16).toNat = 16 := by decide
  rw [h5, BitVec.toNat_add, h16]
  rw [show (2 : Nat) ^ 8 = 256 from by decide]
  have ht := t.isLt
  constructor
  · intro h
    by_cases hlt : t.toNat + 16 < 256
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hge : 256 ≤ t.toNat + 16 := by omega
      have hlt2 : t.toNat + 16 - 256 < 256 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h
      omega
  · intro ⟨h1, h2⟩
    have hge : 256 ≤ t.toNat + 16 := by omega
    have hlt2 : t.toNat + 16 - 256 < 256 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    omega

/-- `kUtf8TailNeed` at a byte read as `BitVec 8`, in the emitted block's test
order and ranges. -/
theorem kUtf8TailNeed_ofNat (t : BitVec 8) :
    kUtf8TailNeed (UInt8.ofNat t.toNat) =
      (if t.toNat < 128 then 1
       else if 194 ≤ t.toNat ∧ t.toNat ≤ 223 then 2
       else if 224 ≤ t.toNat ∧ t.toNat ≤ 239 then 3
       else if 240 ≤ t.toNat ∧ t.toNat ≤ 244 then 4
       else 0) := by
  have htoNat : (UInt8.ofNat t.toNat).toNat = t.toNat := by
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
  by_cases h1 : t.toNat < 128
  · have c1 : UInt8.ofNat t.toNat < 0x80 := by
      rw [UInt8.lt_iff_toNat_lt, htoNat]; exact h1
    rw [if_pos h1]
    unfold kUtf8TailNeed
    rw [if_pos c1]
  · have c1 : ¬ (UInt8.ofNat t.toNat < 0x80) := by
      rw [UInt8.lt_iff_toNat_lt, htoNat]; exact h1
    rw [if_neg h1]
    by_cases h2 : 194 ≤ t.toNat ∧ t.toNat ≤ 223
    · have c2 : (decide (0xC2 ≤ UInt8.ofNat t.toNat) &&
          decide (UInt8.ofNat t.toNat ≤ 0xDF)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        rw [UInt8.le_iff_toNat_le, htoNat, UInt8.le_iff_toNat_le, htoNat]
        exact h2
      rw [if_pos h2]
      unfold kUtf8TailNeed
      rw [if_neg c1, if_pos c2]
    · have c2 : ¬ ((decide (0xC2 ≤ UInt8.ofNat t.toNat) &&
          decide (UInt8.ofNat t.toNat ≤ 0xDF)) = true) := by
        intro hh
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh
        rw [UInt8.le_iff_toNat_le, htoNat, UInt8.le_iff_toNat_le, htoNat] at hh
        exact h2 hh
      rw [if_neg h2]
      by_cases h3 : 224 ≤ t.toNat ∧ t.toNat ≤ 239
      · have c3 : (decide (0xE0 ≤ UInt8.ofNat t.toNat) &&
            decide (UInt8.ofNat t.toNat ≤ 0xEF)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          rw [UInt8.le_iff_toNat_le, htoNat, UInt8.le_iff_toNat_le, htoNat]
          exact h3
        rw [if_pos h3]
        unfold kUtf8TailNeed
        rw [if_neg c1, if_neg c2, if_pos c3]
      · have c3 : ¬ ((decide (0xE0 ≤ UInt8.ofNat t.toNat) &&
            decide (UInt8.ofNat t.toNat ≤ 0xEF)) = true) := by
          intro hh
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh
          rw [UInt8.le_iff_toNat_le, htoNat, UInt8.le_iff_toNat_le, htoNat] at hh
          exact h3 hh
        rw [if_neg h3]
        by_cases h4 : 240 ≤ t.toNat ∧ t.toNat ≤ 244
        · have c4 : (decide (0xF0 ≤ UInt8.ofNat t.toNat) &&
              decide (UInt8.ofNat t.toNat ≤ 0xF4)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            rw [UInt8.le_iff_toNat_le, htoNat, UInt8.le_iff_toNat_le, htoNat]
            exact h4
          rw [if_pos h4]
          unfold kUtf8TailNeed
          rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
        · have c4 : ¬ ((decide (0xF0 ≤ UInt8.ofNat t.toNat) &&
              decide (UInt8.ofNat t.toNat ≤ 0xF4)) = true) := by
            intro hh
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh
            rw [UInt8.le_iff_toNat_le, htoNat, UInt8.le_iff_toNat_le, htoNat] at hh
            exact h4 hh
          rw [if_neg h4]
          unfold kUtf8TailNeed
          rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
/-! ### The tail walk's blocks

Blocks `124`-`163` of the pinned fixture, each pinned back to it by `decide`. -/

theorem findBlock_124 :
    tapeStagingFunction.findBlock "124" = some
      { name := "124",
        instrs :=
          [Instr.binop "%125" .add 64 (Operand.reg "%1") (lit 64 (-1)),
           Instr.icmp "%126" .eq 64 (Operand.reg "%125") (lit 64 0)],
        term := Term.condbr (Operand.reg "%126") "149" "145" } := by decide

theorem findBlock_127 :
    tapeStagingFunction.findBlock "127" = some
      { name := "127",
        instrs :=
          [Instr.binop "%128" .add 64 (Operand.reg "%1") (lit 64 (-2)),
           Instr.icmp "%129" .eq 64 (Operand.reg "%128") (lit 64 0)],
        term := Term.condbr (Operand.reg "%129") "149" "130" } := by decide

theorem findBlock_130 :
    tapeStagingFunction.findBlock "130" = some
      { name := "130",
        instrs :=
          [Instr.gep "%131" (.int 8) (Operand.reg "%70") (Operand.reg "%128"),
           Instr.load "%132" (.int 8) (Operand.reg "%131"),
           Instr.icmp "%133" .slt 8 (Operand.reg "%132") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%133") "134" "149" } := by decide

theorem findBlock_134 :
    tapeStagingFunction.findBlock "134" = some
      { name := "134",
        instrs :=
          [Instr.binop "%135" .add 64 (Operand.reg "%1") (lit 64 (-3)),
           Instr.icmp "%136" .eq 64 (Operand.reg "%135") (lit 64 0)],
        term := Term.condbr (Operand.reg "%136") "149" "137" } := by decide

theorem findBlock_137 :
    tapeStagingFunction.findBlock "137" = some
      { name := "137",
        instrs :=
          [Instr.gep "%138" (.int 8) (Operand.reg "%69") (Operand.reg "%1"),
           Instr.load "%139" (.int 8) (Operand.reg "%138"),
           Instr.icmp "%140" .slt 8 (Operand.reg "%139") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%140") "141" "149" } := by decide

theorem findBlock_141 :
    tapeStagingFunction.findBlock "141" = some
      { name := "141",
        instrs :=
          [Instr.binop "%142" .add 64 (Operand.reg "%1") (lit 64 (-4)),
           Instr.icmp "%143" .eq 64 (Operand.reg "%142") (lit 64 0),
           Instr.select "%144" (.int 64) (Operand.reg "%143") (lit 64 0)
             (Operand.reg "%142")],
        term := Term.br "149" } := by decide

theorem findBlock_145 :
    tapeStagingFunction.findBlock "145" = some
      { name := "145",
        instrs :=
          [Instr.gep "%146" (.int 8) (Operand.reg "%70") (Operand.reg "%125"),
           Instr.load "%147" (.int 8) (Operand.reg "%146"),
           Instr.icmp "%148" .slt 8 (Operand.reg "%147") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%148") "127" "149" } := by decide

theorem findBlock_149 :
    tapeStagingFunction.findBlock "149" = some
      { name := "149",
        instrs :=
          [Instr.phi "%150" (.int 64)
             [("124", lit 64 0), ("127", lit 64 0), ("145", Operand.reg "%125"),
              ("130", Operand.reg "%128"), ("134", lit 64 0),
              ("137", Operand.reg "%135"), ("141", Operand.reg "%144")],
           Instr.gep "%151" (.int 8) (Operand.reg "%70") (Operand.reg "%150"),
           Instr.load "%152" (.int 8) (Operand.reg "%151"),
           Instr.icmp "%153" .sgt 8 (Operand.reg "%152") (lit 8 (-1))],
        term := Term.condbr (Operand.reg "%153") "163" "154" } := by decide

theorem findBlock_154 :
    tapeStagingFunction.findBlock "154" = some
      { name := "154",
        instrs :=
          [Instr.binop "%155" .add 8 (Operand.reg "%152") (lit 8 62),
           Instr.icmp "%156" .ult 8 (Operand.reg "%155") (lit 8 30)],
        term := Term.condbr (Operand.reg "%156") "163" "157" } := by decide

theorem findBlock_157 :
    tapeStagingFunction.findBlock "157" = some
      { name := "157",
        instrs :=
          [Instr.binop "%158" .and 8 (Operand.reg "%152") (lit 8 (-16)),
           Instr.icmp "%159" .eq 8 (Operand.reg "%158") (lit 8 (-32))],
        term := Term.condbr (Operand.reg "%159") "163" "160" } := by decide

theorem findBlock_160 :
    tapeStagingFunction.findBlock "160" = some
      { name := "160",
        instrs :=
          [Instr.binop "%161" .add 8 (Operand.reg "%152") (lit 8 16),
           Instr.icmp "%162" .ult 8 (Operand.reg "%161") (lit 8 5)],
        term := Term.condbr (Operand.reg "%162") "163" "167" } := by decide

theorem findBlock_163 :
    tapeStagingFunction.findBlock "163" = some
      { name := "163",
        instrs :=
          [Instr.phi "%164" (.int 64)
             [("149", lit 64 1), ("154", lit 64 2), ("157", lit 64 3),
              ("160", lit 64 4)],
           Instr.binop "%165" .sub 64 (Operand.reg "%1") (Operand.reg "%150"),
           Instr.icmp "%166" .eq 64 (Operand.reg "%165") (Operand.reg "%164")],
        term := Term.condbr (Operand.reg "%166") "168" "167" } := by decide
/-! ### Instruction steps for the tail's eight-bit operations

The block evaluator covers the sixty-four-bit shapes; the tail's byte tests and
its two byte adds need their own steps. -/

theorem step_add_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) :
    evalInstr calls (stateAt env s) (.binop d .add 8 (.reg a) (.imm (.int 8 c))) =
      some (stateAt ((d, .int 8 (x + c)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind, withEnv]
    using evalInstr_binop (r := (x + c).toNat)
      (ha := evalOperand_reg_of env s a (.int 8 x) ha)
      (hb := evalOperand_lit_of _ 8 c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

theorem step_and_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) :
    evalInstr calls (stateAt env s) (.binop d .and 8 (.reg a) (.imm (.int 8 c))) =
      some (stateAt ((d, .int 8 (x &&& c)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind, withEnv]
    using evalInstr_binop (r := (x &&& c).toNat)
      (ha := evalOperand_reg_of env s a (.int 8 x) ha)
      (hb := evalOperand_lit_of _ 8 c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

theorem step_icmp_eq_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) :
    evalInstr calls (stateAt env s) (.icmp d .eq 8 (.reg a) (.imm (.int 8 c))) =
      some (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  simpa only [stateAt, State.bind, withEnv]
    using evalInstr_icmp (ha := evalOperand_reg_of env s a (.int 8 x) ha)
      (hb := evalOperand_lit_of (stateAt env s) 8 c)

theorem step_icmp_slt_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) :
    evalInstr calls (stateAt env s) (.icmp d .slt 8 (.reg a) (.imm (.int 8 c))) =
      some (stateAt ((d, .int 1 (evalICmp .slt x c)) :: env) s) := by
  simpa only [stateAt, State.bind, withEnv]
    using evalInstr_icmp (ha := evalOperand_reg_of env s a (.int 8 x) ha)
      (hb := evalOperand_lit_of (stateAt env s) 8 c)

theorem step_icmp_sgt_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) :
    evalInstr calls (stateAt env s) (.icmp d .sgt 8 (.reg a) (.imm (.int 8 c))) =
      some (stateAt ((d, .int 1 (evalICmp .sgt x c)) :: env) s) := by
  simpa only [stateAt, State.bind, withEnv]
    using evalInstr_icmp (ha := evalOperand_reg_of env s a (.int 8 x) ha)
      (hb := evalOperand_lit_of (stateAt env s) 8 c)

theorem step_icmp_ult_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) :
    evalInstr calls (stateAt env s) (.icmp d .ult 8 (.reg a) (.imm (.int 8 c))) =
      some (stateAt ((d, .int 1 (evalICmp .ult x c)) :: env) s) := by
  simpa only [stateAt, State.bind, withEnv]
    using evalInstr_icmp (ha := evalOperand_reg_of env s a (.int 8 x) ha)
      (hb := evalOperand_lit_of (stateAt env s) 8 c)

/-- A width-one word that is not one is zero. -/
theorem bv1_zero_of_ne_one {v : BitVec 1} (h : v ≠ 1) : v = 0 := by
  have hv := v.isLt
  have h0 : v.toNat = 0 := by
    have h01 : v.toNat = 0 ∨ v.toNat = 1 := by omega
    rcases h01 with h' | h'
    · exact h'
    · exfalso
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [h', show (1 : BitVec 1).toNat = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [h0, show (0 : BitVec 1).toNat = 0 from rfl]

theorem loadValue_i8_of_readBytes {m : Mem} {a : Nat} {b : UInt8}
    (hr : readBytes m a 1 = some [b]) :
    loadValue m (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
  simp only [loadValue, show (8 + 7) / 8 = 1 from rfl,
    show (8 = 0) = False from by decide, ite_false, hr, bytesToNat, Nat.add_zero,
    Nat.mul_zero]

theorem step_load8b (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 1 = some [b]) :
    evalInstr calls (stateAt env s) (.load d (.int 8) (.reg p)) =
      some (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  have hv' : loadValue s.mem (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat)) :=
    loadValue_i8_of_readBytes hv
  have h := evalInstr_load (calls := calls) (s := stateAt env s) (d := d) (ty := Ty.int 8)
    (p := .reg p)
    (hp := evalOperand_reg_of env s p (.ptr a) hp) (hv := by simpa only [stateAt] using hv')
  simpa only [stateAt, State.bind, withEnv] using h

theorem step_select_imm_reg (calls : Calls) (env : Env) (s : State) (d c a : String)
    {bb : BitVec 1} {x y : BitVec 64}
    (hc : lookupName env c = some (.int 1 bb))
    (ha : lookupName env a = some (.int 64 y)) :
    evalInstr calls (stateAt env s)
        (.select d (.int 64) (.reg c) (.imm (.int 64 x)) (.reg a)) =
      some (stateAt ((d, .int 64 (if bb = 1 then x else y)) :: env) s) := by
  by_cases h : bb = 1
  · subst h
    rw [if_pos rfl]
    simpa only [stateAt, State.bind, withEnv]
      using evalInstr_select_true (s := stateAt env s) (ty := Ty.int 64)
        (hc := evalOperand_reg_of env s c (.int 1 1) hc)
        (ha := evalOperand_lit_of (stateAt env s) 64 x)
        (hb := evalOperand_reg_of env s a (.int 64 y) ha)
  · have h0 : bb = 0 := bv1_zero_of_ne_one h
    rw [if_neg h]
    rw [h0] at hc
    simpa only [stateAt, State.bind, withEnv]
      using evalInstr_select_false (s := stateAt env s) (ty := Ty.int 64)
        (hc := evalOperand_reg_of env s c (.int 1 0) hc)
        (ha := evalOperand_lit_of (stateAt env s) 64 x)
        (hb := evalOperand_reg_of env s a (.int 64 y) ha)

theorem denoteCode_add_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) (is : List Instr) :
    denoteCode calls (.binop d .add 8 (.reg a) (.imm (.int 8 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (x + c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_add_imm8 calls env s d a ha)]

theorem denoteCode_and_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) (is : List Instr) :
    denoteCode calls (.binop d .and 8 (.reg a) (.imm (.int 8 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (x &&& c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_and_imm8 calls env s d a ha)]

theorem denoteCode_icmp_slt_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) (is : List Instr) :
    denoteCode calls (.icmp d .slt 8 (.reg a) (.imm (.int 8 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .slt x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_slt_imm8 calls env s d a ha)]

theorem denoteCode_icmp_eq_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) (is : List Instr) :
    denoteCode calls (.icmp d .eq 8 (.reg a) (.imm (.int 8 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_eq_imm8 calls env s d a ha)]

theorem denoteCode_icmp_ult_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) (is : List Instr) :
    denoteCode calls (.icmp d .ult 8 (.reg a) (.imm (.int 8 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ult x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_ult_imm8 calls env s d a ha)]

theorem denoteCode_icmp_sgt_imm8 (calls : Calls) (env : Env) (s : State) (d a : String)
    {x c : BitVec 8} (ha : lookupName env a = some (.int 8 x)) (is : List Instr) :
    denoteCode calls (.icmp d .sgt 8 (.reg a) (.imm (.int 8 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .sgt x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_sgt_imm8 calls env s d a ha)]

theorem denoteCode_load8b (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 1 = some [b]) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_load8b calls env s d p hp hv)]

theorem denoteCode_select_imm_reg (calls : Calls) (env : Env) (s : State) (d c a : String)
    {bb : BitVec 1} {x y : BitVec 64}
    (hc : lookupName env c = some (.int 1 bb))
    (ha : lookupName env a = some (.int 64 y)) (is : List Instr) :
    denoteCode calls
        (.select d (.int 64) (.reg c) (.imm (.int 64 x)) (.reg a) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 64 (if bb = 1 then x else y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_select_imm_reg calls env s d c a hc ha)]


/-- One instruction of the tail walk: the chain step whose shape matches. -/
macro "tail2_step" : tactic => `(tactic|
  (first
   | rw [denoteCode_add_reg _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_sub_reg _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_add_imm _ _ _ _ _ ?_ _]
   | rw [denoteCode_and_imm _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_eq_imm _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_eq_reg _ _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_icmp_ult_imm _ _ _ _ _ ?_ _]
   | rw [denoteCode_add_imm8 _ _ _ _ _ ?_ _]
   | rw [denoteCode_and_imm8 _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_eq_imm8 _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_slt_imm8 _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_sgt_imm8 _ _ _ _ _ ?_ _]
   | rw [denoteCode_icmp_ult_imm8 _ _ _ _ _ ?_ _]
   | rw [denoteCode_load8b _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_select_imm_reg _ _ _ _ _ _ ?_ ?_ _]
   | block_phi_run
   | rw [denoteCode_gep8_reg _ _ _ _ _ _ ?_ ?_ ?_ _]))

/-- A whole straight-line tail block: every instruction's chain step, then
`block_close`. -/
macro "tail2_eval" : tactic => `(tactic|
  (repeat tail_step
   block_close))

/-! ### The tail walk's environments and instruction effects -/


/-- The step counter's word, `n - 1`. -/
abbrev nw1 (nw : BitVec 64) : BitVec 64 := nw + tlitv 64 (-1)
abbrev nw2 (nw : BitVec 64) : BitVec 64 := nw + tlitv 64 (-2)
abbrev nw3 (nw : BitVec 64) : BitVec 64 := nw + tlitv 64 (-3)
abbrev nw4 (nw : BitVec 64) : BitVec 64 := nw + tlitv 64 (-4)

def env124 (env : Env) (nw : BitVec 64) : Env :=
  cells [("%126", .int 1 (evalICmp .eq (nw1 nw) (tlitv 64 0))),
         ("%125", .int 64 (nw1 nw))] env

def env145 (env : Env) (nw : BitVec 64) (win : Nat) (b147 : BitVec 8) : Env :=
  cells [("%148", .int 1 (evalICmp .slt b147 (tlitv 8 (-64)))),
         ("%147", .int 8 b147),
         ("%146", .ptr (win + ((nw1 nw).signExtend 64).toNat))] (env124 env nw)

def env127 (env : Env) (nw : BitVec 64) (win : Nat) (b147 : BitVec 8) : Env :=
  cells [("%129", .int 1 (evalICmp .eq (nw2 nw) (tlitv 64 0))),
         ("%128", .int 64 (nw2 nw))] (env145 env nw win b147)

def env130 (env : Env) (nw : BitVec 64) (win : Nat) (b147 b132 : BitVec 8) : Env :=
  cells [("%133", .int 1 (evalICmp .slt b132 (tlitv 8 (-64)))),
         ("%132", .int 8 b132),
         ("%131", .ptr (win + ((nw2 nw).signExtend 64).toNat))] (env127 env nw win b147)

def env134 (env : Env) (nw : BitVec 64) (win : Nat) (b147 b132 : BitVec 8) : Env :=
  cells [("%136", .int 1 (evalICmp .eq (nw3 nw) (tlitv 64 0))),
         ("%135", .int 64 (nw3 nw))] (env130 env nw win b147 b132)

def env137 (env : Env) (nw : BitVec 64) (win window : Nat) (b147 b132 b139 : BitVec 8) : Env :=
  cells [("%140", .int 1 (evalICmp .slt b139 (tlitv 8 (-64)))),
         ("%139", .int 8 b139),
         ("%138", .ptr (window + (nw.signExtend 64).toNat))] (env134 env nw win b147 b132)

def env141 (env : Env) (nw : BitVec 64) (win window : Nat) (b147 b132 b139 : BitVec 8) : Env :=
  cells [("%144", .int 64 (if evalICmp .eq (nw4 nw) (tlitv 64 0) = 1 then tlitv 64 0 else nw4 nw)),
         ("%143", .int 1 (evalICmp .eq (nw4 nw) (tlitv 64 0))),
         ("%142", .int 64 (nw4 nw))] (env137 env nw win window b147 b132 b139)

/-- The tail walk's incoming list at `149`. -/
def i149 : List (String × Operand) :=
  [("124", lit 64 0), ("127", lit 64 0), ("145", Operand.reg "%125"),
   ("130", Operand.reg "%128"), ("134", lit 64 0),
   ("137", Operand.reg "%135"), ("141", Operand.reg "%144")]

def env149 (env : Env) (win : Nat) (k : BitVec 64) (lead : BitVec 8) : Env :=
  cells [("%153", .int 1 (evalICmp .sgt lead (tlitv 8 (-1)))),
         ("%152", .int 8 lead),
         ("%151", .ptr (win + (k.signExtend 64).toNat)),
         ("%150", .int 64 k)] env

theorem deny_124 (calls : Calls) (env : Env) (s : State) {nw : BitVec 64}
    (h1 : lookupName env "%1" = some (.int 64 nw)) :
    denoteCode calls
      [Instr.binop "%125" .add 64 (Operand.reg "%1") (.imm (.int 64 (tlitv 64 (-1)))),
       Instr.icmp "%126" .eq 64 (Operand.reg "%125") (.imm (.int 64 (tlitv 64 0)))]
      (stateAt env s) = some (stateAt (env124 env nw) s) := by
  tail2_eval

theorem deny_145 (calls : Calls) (env : Env) (s : State) {nw : BitVec 64} {win : Nat}
    {b147 : BitVec 8} {u : UInt8}
    (h70 : lookupName env "%70" = some (.ptr win))
    (h125 : lookupName (env124 env nw) "%125" = some (.int 64 (nw1 nw)))
    (hpos : ((nw1 nw).signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes s.mem (win + ((nw1 nw).signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = b147) :
    denoteCode calls
      [Instr.gep "%146" (.int 8) (Operand.reg "%70") (Operand.reg "%125"),
       Instr.load "%147" (.int 8) (Operand.reg "%146"),
       Instr.icmp "%148" .slt 8 (Operand.reg "%147") (.imm (.int 8 (tlitv 8 (-64))))]
      (stateAt (env124 env nw) s) = some (stateAt (env145 env nw win b147) s) := by
  subst hb
  simp only [env124, env145, cells]
  rw [denoteCode_gep8_reg (d := "%146") (base := "%70") (off := "%125")
    (hb := by block_lk) (ho := by block_lk) (hpos := hpos) (is := _)]
  rw [denoteCode_load8b (d := "%147") (p := "%146") (hp := by block_lk) (hv := hld) (is := _)]
  rw [denoteCode_icmp_slt_imm8 (d := "%148") (a := "%147") (ha := by block_lk) (is := [])]
  rfl

theorem deny_127 (calls : Calls) (env : Env) (s : State) {nw : BitVec 64} {win : Nat}
    {b147 : BitVec 8}
    (h1 : lookupName env "%1" = some (.int 64 nw)) :
    denoteCode calls
      [Instr.binop "%128" .add 64 (Operand.reg "%1") (.imm (.int 64 (tlitv 64 (-2)))),
       Instr.icmp "%129" .eq 64 (Operand.reg "%128") (.imm (.int 64 (tlitv 64 0)))]
      (stateAt (env145 env nw win b147) s) = some (stateAt (env127 env nw win b147) s) := by
  tail2_eval

theorem deny_130 (calls : Calls) (env : Env) (s : State) {nw : BitVec 64} {win : Nat}
    {b147 b132 : BitVec 8} {u : UInt8}
    (h70 : lookupName (env127 env nw win b147) "%70" = some (.ptr win))
    (h128 : lookupName (env127 env nw win b147) "%128" = some (.int 64 (nw2 nw)))
    (hpos : ((nw2 nw).signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes s.mem (win + ((nw2 nw).signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = b132) :
    denoteCode calls
      [Instr.gep "%131" (.int 8) (Operand.reg "%70") (Operand.reg "%128"),
       Instr.load "%132" (.int 8) (Operand.reg "%131"),
       Instr.icmp "%133" .slt 8 (Operand.reg "%132") (.imm (.int 8 (tlitv 8 (-64))))]
      (stateAt (env127 env nw win b147) s) = some (stateAt (env130 env nw win b147 b132) s) := by
  subst hb
  simp only [env124, env145, env127, env130, cells]
  rw [denoteCode_gep8_reg (d := "%131") (base := "%70") (off := "%128")
    (hb := by block_lk) (ho := by block_lk) (hpos := hpos) (is := _)]
  rw [denoteCode_load8b (d := "%132") (p := "%131") (hp := by block_lk) (hv := hld) (is := _)]
  rw [denoteCode_icmp_slt_imm8 (d := "%133") (a := "%132") (ha := by block_lk) (is := [])]
  rfl

theorem deny_134 (calls : Calls) (env : Env) (s : State) {nw : BitVec 64} {win : Nat}
    {b147 b132 : BitVec 8}
    (h1 : lookupName env "%1" = some (.int 64 nw)) :
    denoteCode calls
      [Instr.binop "%135" .add 64 (Operand.reg "%1") (.imm (.int 64 (tlitv 64 (-3)))),
       Instr.icmp "%136" .eq 64 (Operand.reg "%135") (.imm (.int 64 (tlitv 64 0)))]
      (stateAt (env130 env nw win b147 b132) s) =
      some (stateAt (env134 env nw win b147 b132) s) := by
  tail2_eval

theorem deny_137 (calls : Calls) (env : Env) (s : State) {nw : BitVec 64} {win window : Nat}
    {b147 b132 b139 : BitVec 8} {u : UInt8}
    (h69 : lookupName env "%69" = some (.ptr window))
    (h1 : lookupName env "%1" = some (.int 64 nw))
    (hpos : (nw.signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes s.mem (window + (nw.signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = b139) :
    denoteCode calls
      [Instr.gep "%138" (.int 8) (Operand.reg "%69") (Operand.reg "%1"),
       Instr.load "%139" (.int 8) (Operand.reg "%138"),
       Instr.icmp "%140" .slt 8 (Operand.reg "%139") (.imm (.int 8 (tlitv 8 (-64))))]
      (stateAt (env134 env nw win b147 b132) s) =
      some (stateAt (env137 env nw win window b147 b132 b139) s) := by
  subst hb
  simp only [env124, env145, env127, env130, env134, env137, cells]
  rw [denoteCode_gep8_reg (d := "%138") (base := "%69") (off := "%1")
    (hb := by block_lk) (ho := by block_lk) (hpos := hpos) (is := _)]
  rw [denoteCode_load8b (d := "%139") (p := "%138") (hp := by block_lk) (hv := hld) (is := _)]
  rw [denoteCode_icmp_slt_imm8 (d := "%140") (a := "%139") (ha := by block_lk) (is := [])]
  rfl

theorem deny_141 (calls : Calls) (env : Env) (s : State) {nw : BitVec 64} {win window : Nat}
    {b147 b132 b139 : BitVec 8}
    (h1 : lookupName env "%1" = some (.int 64 nw)) :
    denoteCode calls
      [Instr.binop "%142" .add 64 (Operand.reg "%1") (.imm (.int 64 (tlitv 64 (-4)))),
       Instr.icmp "%143" .eq 64 (Operand.reg "%142") (.imm (.int 64 (tlitv 64 0))),
       Instr.select "%144" (.int 64) (Operand.reg "%143") (.imm (.int 64 (tlitv 64 0)))
         (Operand.reg "%142")]
      (stateAt (env137 env nw win window b147 b132 b139) s) =
      some (stateAt (env141 env nw win window b147 b132 b139) s) := by
  simp (config := { failIfUnchanged := false }) only
    [env124, env145, env127, env130, env134, env137, env141, cells]
  rw [denoteCode_add_imm (d := "%142") (a := "%1") (ha := by block_lk) (is := _)]
  rw [denoteCode_icmp_eq_imm (d := "%143") (a := "%142") (ha := by block_lk) (is := _)]
  rw [denoteCode_select_imm_reg (d := "%144") (c := "%143") (a := "%142")
    (hc := by block_lk) (ha := by block_lk) (is := [])]
  rfl

/-- The tail walk's class-test blocks, at the lead byte. -/
def env154 (env : Env) (lead : BitVec 8) : Env :=
  cells [("%156", .int 1 (evalICmp .ult (lead + tlitv 8 62) (tlitv 8 30))),
         ("%155", .int 8 (lead + tlitv 8 62))] env

def env157 (env : Env) (lead : BitVec 8) : Env :=
  cells [("%159", .int 1 (evalICmp .eq (lead &&& tlitv 8 (-16)) (tlitv 8 (-32)))),
         ("%158", .int 8 (lead &&& tlitv 8 (-16)))] env

def env160 (env : Env) (lead : BitVec 8) : Env :=
  cells [("%162", .int 1 (evalICmp .ult (lead + tlitv 8 16) (tlitv 8 5))),
         ("%161", .int 8 (lead + tlitv 8 16))] env

/-- The tail walk's incoming list at `163`. -/
def i163 : List (String × Operand) :=
  [("149", lit 64 1), ("154", lit 64 2), ("157", lit 64 3), ("160", lit 64 4)]

def env163 (env : Env) (nw : BitVec 64) (k need : BitVec 64) : Env :=
  cells [("%166", .int 1 (evalICmp .eq (nw - k) need)),
         ("%165", .int 64 (nw - k)),
         ("%164", .int 64 need)] env

theorem deny_149 (calls : Calls) (env : Env) (s : State) {win : Nat} {k : BitVec 64}
    {lead : BitVec 8} {u : UInt8} {p : String} {op : Operand}
    (hpre : s.pre = some p)
    (hinc : phiIncoming p i149 = some op)
    (hop : evalOperand (stateAt env s) op = some (.int 64 k))
    (h70 : lookupName env "%70" = some (.ptr win))
    (hpos : (k.signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes s.mem (win + (k.signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = lead) :
    denoteCode calls
      [Instr.phi "%150" (.int 64) i149,
       Instr.gep "%151" (.int 8) (Operand.reg "%70") (Operand.reg "%150"),
       Instr.load "%152" (.int 8) (Operand.reg "%151"),
       Instr.icmp "%153" .sgt 8 (Operand.reg "%152") (.imm (.int 8 (tlitv 8 (-1))))]
      (stateAt env s) = some (stateAt (env149 env win k lead) s) := by
  subst hb
  rw [denoteCode_phi (calls := calls) (env := env) (s := s) (d := "%150") (ty := Ty.int 64)
    (inc := _) (p := p) (op := op) (v := .int 64 k) hpre hinc hop (is := _) (hst := by rfl)]
  rw [denoteCode_gep8_reg (d := "%151") (base := "%70") (off := "%150")
    (hb := by simp only [cells, lookupName]; exact h70) (ho := by simp only [cells, lookupName]; rfl)
    (hpos := hpos) (is := _)]
  rw [denoteCode_load8b (d := "%152") (p := "%151") (hp := by simp only [cells, lookupName]; rfl)
    (hv := by simpa only [BitVec.signExtend_eq] using hld) (is := _)]
  rw [denoteCode_icmp_sgt_imm8 (d := "%153") (a := "%152")
    (ha := by simp only [cells, lookupName]; rfl) (is := [])]
  rfl

theorem deny_154 (calls : Calls) (env : Env) (s : State) {win : Nat} {k : BitVec 64}
    {lead : BitVec 8} :
    denoteCode calls
      [Instr.binop "%155" .add 8 (Operand.reg "%152") (.imm (.int 8 (tlitv 8 62))),
       Instr.icmp "%156" .ult 8 (Operand.reg "%155") (.imm (.int 8 (tlitv 8 30)))]
      (stateAt (env149 env win k lead) s) =
      some (stateAt (env154 (env149 env win k lead) lead) s) := by
  tail2_eval

theorem deny_157 (calls : Calls) (env : Env) (s : State) {win : Nat} {k : BitVec 64}
    {lead : BitVec 8} :
    denoteCode calls
      [Instr.binop "%158" .and 8 (Operand.reg "%152") (.imm (.int 8 (tlitv 8 (-16)))),
       Instr.icmp "%159" .eq 8 (Operand.reg "%158") (.imm (.int 8 (tlitv 8 (-32))))]
      (stateAt (env154 (env149 env win k lead) lead) s) =
      some (stateAt (env157 (env154 (env149 env win k lead) lead) lead) s) := by
  tail2_eval

theorem deny_160 (calls : Calls) (env : Env) (s : State) {win : Nat} {k : BitVec 64}
    {lead : BitVec 8} :
    denoteCode calls
      [Instr.binop "%161" .add 8 (Operand.reg "%152") (.imm (.int 8 (tlitv 8 16))),
       Instr.icmp "%162" .ult 8 (Operand.reg "%161") (.imm (.int 8 (tlitv 8 5)))]
      (stateAt (env157 (env154 (env149 env win k lead) lead) lead) s) =
      some (stateAt (env160 (env157 (env154 (env149 env win k lead) lead) lead) lead) s) := by
  tail2_eval

theorem deny_163 (calls : Calls) (env : Env) (s : State) {nw k need : BitVec 64}
    {p : String} {op : Operand}
    (hpre : s.pre = some p)
    (hinc : phiIncoming p i163 = some op)
    (hop : evalOperand (stateAt env s) op = some (.int 64 need))
    (h1 : lookupName env "%1" = some (.int 64 nw))
    (h150 : lookupName env "%150" = some (.int 64 k)) :
    denoteCode calls
      [Instr.phi "%164" (.int 64) i163,
       Instr.binop "%165" .sub 64 (Operand.reg "%1") (Operand.reg "%150"),
       Instr.icmp "%166" .eq 64 (Operand.reg "%165") (Operand.reg "%164")]
      (stateAt env s) = some (stateAt (env163 env nw k need) s) := by
  simp only [i163]
  tail2_eval
def b124 : Block where
  name := "124"
  instrs := [Instr.binop "%125" .add 64 (Operand.reg "%1") (lit 64 (-1)), Instr.icmp "%126" .eq 64 (Operand.reg "%125") (lit 64 0)]
  term := Term.condbr (Operand.reg "%126") "149" "145"

def b127 : Block where
  name := "127"
  instrs := [Instr.binop "%128" .add 64 (Operand.reg "%1") (lit 64 (-2)), Instr.icmp "%129" .eq 64 (Operand.reg "%128") (lit 64 0)]
  term := Term.condbr (Operand.reg "%129") "149" "130"

def b130 : Block where
  name := "130"
  instrs := [Instr.gep "%131" (.int 8) (Operand.reg "%70") (Operand.reg "%128"), Instr.load "%132" (.int 8) (Operand.reg "%131"), Instr.icmp "%133" .slt 8 (Operand.reg "%132") (lit 8 (-64))]
  term := Term.condbr (Operand.reg "%133") "134" "149"

def b134 : Block where
  name := "134"
  instrs := [Instr.binop "%135" .add 64 (Operand.reg "%1") (lit 64 (-3)), Instr.icmp "%136" .eq 64 (Operand.reg "%135") (lit 64 0)]
  term := Term.condbr (Operand.reg "%136") "149" "137"

def b137 : Block where
  name := "137"
  instrs := [Instr.gep "%138" (.int 8) (Operand.reg "%69") (Operand.reg "%1"), Instr.load "%139" (.int 8) (Operand.reg "%138"), Instr.icmp "%140" .slt 8 (Operand.reg "%139") (lit 8 (-64))]
  term := Term.condbr (Operand.reg "%140") "141" "149"

def b141 : Block where
  name := "141"
  instrs := [Instr.binop "%142" .add 64 (Operand.reg "%1") (lit 64 (-4)), Instr.icmp "%143" .eq 64 (Operand.reg "%142") (lit 64 0), Instr.select "%144" (.int 64) (Operand.reg "%143") (lit 64 0) (Operand.reg "%142")]
  term := Term.br "149"

def b145 : Block where
  name := "145"
  instrs := [Instr.gep "%146" (.int 8) (Operand.reg "%70") (Operand.reg "%125"), Instr.load "%147" (.int 8) (Operand.reg "%146"), Instr.icmp "%148" .slt 8 (Operand.reg "%147") (lit 8 (-64))]
  term := Term.condbr (Operand.reg "%148") "127" "149"

def b149 : Block where
  name := "149"
  instrs := [Instr.phi "%150" (.int 64) [("124", lit 64 0), ("127", lit 64 0), ("145", Operand.reg "%125"), ("130", Operand.reg "%128"), ("134", lit 64 0), ("137", Operand.reg "%135"), ("141", Operand.reg "%144")], Instr.gep "%151" (.int 8) (Operand.reg "%70") (Operand.reg "%150"), Instr.load "%152" (.int 8) (Operand.reg "%151"), Instr.icmp "%153" .sgt 8 (Operand.reg "%152") (lit 8 (-1))]
  term := Term.condbr (Operand.reg "%153") "163" "154"

def b154 : Block where
  name := "154"
  instrs := [Instr.binop "%155" .add 8 (Operand.reg "%152") (lit 8 62), Instr.icmp "%156" .ult 8 (Operand.reg "%155") (lit 8 30)]
  term := Term.condbr (Operand.reg "%156") "163" "157"

def b157 : Block where
  name := "157"
  instrs := [Instr.binop "%158" .and 8 (Operand.reg "%152") (lit 8 (-16)), Instr.icmp "%159" .eq 8 (Operand.reg "%158") (lit 8 (-32))]
  term := Term.condbr (Operand.reg "%159") "163" "160"

def b160 : Block where
  name := "160"
  instrs := [Instr.binop "%161" .add 8 (Operand.reg "%152") (lit 8 16), Instr.icmp "%162" .ult 8 (Operand.reg "%161") (lit 8 5)]
  term := Term.condbr (Operand.reg "%162") "163" "167"

def b163 : Block where
  name := "163"
  instrs := [Instr.phi "%164" (.int 64) [("149", lit 64 1), ("154", lit 64 2), ("157", lit 64 3), ("160", lit 64 4)], Instr.binop "%165" .sub 64 (Operand.reg "%1") (Operand.reg "%150"), Instr.icmp "%166" .eq 64 (Operand.reg "%165") (Operand.reg "%164")]
  term := Term.condbr (Operand.reg "%166") "168" "167"

/-! ### The class-test blocks' control steps -/

theorem step149 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {win : Nat}
    {k : BitVec 64} {lead : BitVec 8} {p0 : String} {op : Operand} {u : UInt8}
    (hinc : phiIncoming p0 i149 = some op)
    (hop : evalOperand (stateAt env ⟨env, mem, nxt, "149", some p0⟩) op
      = some (.int 64 k))
    (h70 : lookupName env "%70" = some (.ptr win))
    (hpos : (k.signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes mem (win + (k.signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = lead) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "149", some p0⟩ =
      (if evalICmp .sgt lead (tlitv 8 (-1)) = 1
       then .jump ⟨env149 env win k lead, mem, nxt, "163", some "149"⟩
       else .jump ⟨env149 env win k lead, mem, nxt, "154", some "149"⟩) := by
  by_cases h : evalICmp .sgt lead (tlitv 8 (-1)) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env149 env win k lead)
        ⟨env, mem, nxt, "149", some p0⟩) (.reg "%153")
        = some (.int 1 (evalICmp .sgt lead (tlitv 8 (-1)))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env149, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := b149) findBlock_149
      (deny_149 calls env ⟨env, mem, nxt, "149", some p0⟩ rfl hinc hop h70 hpos hld hb)
      rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env149 env win k lead)
        ⟨env, mem, nxt, "149", some p0⟩) (.reg "%153")
        = some (.int 1 (evalICmp .sgt lead (tlitv 8 (-1)))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env149, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := b149) findBlock_149
      (deny_149 calls env ⟨env, mem, nxt, "149", some p0⟩ rfl hinc hop h70 hpos hld hb)
      rfl hbr (bv1_zero_of_ne_one h)

theorem step154 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {win : Nat}
    {k : BitVec 64} {lead : BitVec 8} :
    LeanLLVM.step calls tapeStagingFunction
        ⟨env149 env win k lead, mem, nxt, "154", some "149"⟩ =
      (if evalICmp .ult (lead + tlitv 8 62) (tlitv 8 30) = 1
       then .jump ⟨env154 (env149 env win k lead) lead, mem, nxt, "163", some "154"⟩
       else .jump ⟨env154 (env149 env win k lead) lead, mem, nxt, "157", some "154"⟩) := by
  by_cases h : evalICmp .ult (lead + tlitv 8 62) (tlitv 8 30) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env154 (env149 env win k lead) lead)
        ⟨env149 env win k lead, mem, nxt, "154", some "149"⟩) (.reg "%156")
        = some (.int 1 (evalICmp .ult (lead + tlitv 8 62) (tlitv 8 30))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env149, env154, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := b154) findBlock_154
      (deny_154 calls env ⟨env149 env win k lead, mem, nxt, "154", some "149"⟩)
      rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env154 (env149 env win k lead) lead)
        ⟨env149 env win k lead, mem, nxt, "154", some "149"⟩) (.reg "%156")
        = some (.int 1 (evalICmp .ult (lead + tlitv 8 62) (tlitv 8 30))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env149, env154, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := b154) findBlock_154
      (deny_154 calls env ⟨env149 env win k lead, mem, nxt, "154", some "149"⟩)
      rfl hbr (bv1_zero_of_ne_one h)

theorem step157 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {win : Nat}
    {k : BitVec 64} {lead : BitVec 8} :
    LeanLLVM.step calls tapeStagingFunction
        ⟨env154 (env149 env win k lead) lead, mem, nxt, "157", some "154"⟩ =
      (if evalICmp .eq (lead &&& tlitv 8 (-16)) (tlitv 8 (-32)) = 1
       then .jump ⟨env157 (env154 (env149 env win k lead) lead) lead, mem, nxt,
         "163", some "157"⟩
       else .jump ⟨env157 (env154 (env149 env win k lead) lead) lead, mem, nxt,
         "160", some "157"⟩) := by
  by_cases h : evalICmp .eq (lead &&& tlitv 8 (-16)) (tlitv 8 (-32)) = 1
  · rw [if_pos h]
    have hbr : evalOperand
        (stateAt (env157 (env154 (env149 env win k lead) lead) lead)
          ⟨env154 (env149 env win k lead) lead, mem, nxt, "157", some "154"⟩) (.reg "%159")
        = some (.int 1 (evalICmp .eq (lead &&& tlitv 8 (-16)) (tlitv 8 (-32)))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env149, env154, env157, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := b157) findBlock_157
      (deny_157 calls env ⟨env154 (env149 env win k lead) lead, mem, nxt, "157",
        some "154"⟩) rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand
        (stateAt (env157 (env154 (env149 env win k lead) lead) lead)
          ⟨env154 (env149 env win k lead) lead, mem, nxt, "157", some "154"⟩) (.reg "%159")
        = some (.int 1 (evalICmp .eq (lead &&& tlitv 8 (-16)) (tlitv 8 (-32)))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env149, env154, env157, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := b157) findBlock_157
      (deny_157 calls env ⟨env154 (env149 env win k lead) lead, mem, nxt, "157",
        some "154"⟩) rfl hbr (bv1_zero_of_ne_one h)

theorem step160 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {win : Nat}
    {k : BitVec 64} {lead : BitVec 8} :
    LeanLLVM.step calls tapeStagingFunction
        ⟨env157 (env154 (env149 env win k lead) lead) lead, mem, nxt, "160", some "157"⟩ =
      (if evalICmp .ult (lead + tlitv 8 16) (tlitv 8 5) = 1
       then .jump ⟨env160 (env157 (env154 (env149 env win k lead) lead) lead) lead,
         mem, nxt, "163", some "160"⟩
       else .jump ⟨env160 (env157 (env154 (env149 env win k lead) lead) lead) lead,
         mem, nxt, "167", some "160"⟩) := by
  by_cases h : evalICmp .ult (lead + tlitv 8 16) (tlitv 8 5) = 1
  · rw [if_pos h]
    have hbr : evalOperand
        (stateAt (env160 (env157 (env154 (env149 env win k lead) lead) lead) lead)
          ⟨env157 (env154 (env149 env win k lead) lead) lead, mem, nxt, "160",
            some "157"⟩) (.reg "%162")
        = some (.int 1 (evalICmp .ult (lead + tlitv 8 16) (tlitv 8 5))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env149, env154, env157, env160, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := b160) findBlock_160
      (deny_160 calls env ⟨env157 (env154 (env149 env win k lead) lead) lead, mem, nxt,
        "160", some "157"⟩) rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand
        (stateAt (env160 (env157 (env154 (env149 env win k lead) lead) lead) lead)
          ⟨env157 (env154 (env149 env win k lead) lead) lead, mem, nxt, "160",
            some "157"⟩) (.reg "%162")
        = some (.int 1 (evalICmp .ult (lead + tlitv 8 16) (tlitv 8 5))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env149, env154, env157, env160, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := b160) findBlock_160
      (deny_160 calls env ⟨env157 (env154 (env149 env win k lead) lead) lead, mem, nxt,
        "160", some "157"⟩) rfl hbr (bv1_zero_of_ne_one h)

theorem step163 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat)
    {nw k need : BitVec 64} {p0 : String} {op : Operand}
    (hinc : phiIncoming p0 i163 = some op)
    (hop : evalOperand (stateAt env ⟨env, mem, nxt, "163", some p0⟩) op
      = some (.int 64 need))
    (h1 : lookupName env "%1" = some (.int 64 nw))
    (h150 : lookupName env "%150" = some (.int 64 k)) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "163", some p0⟩ =
      (if evalICmp .eq (nw - k) need = 1
       then .jump ⟨env163 env nw k need, mem, nxt, "168", some "163"⟩
       else .jump ⟨env163 env nw k need, mem, nxt, "167", some "163"⟩) := by
  by_cases h : evalICmp .eq (nw - k) need = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env163 env nw k need)
        ⟨env, mem, nxt, "163", some p0⟩) (.reg "%166")
        = some (.int 1 (evalICmp .eq (nw - k) need)) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env163, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := b163) findBlock_163
      (deny_163 calls env ⟨env, mem, nxt, "163", some p0⟩ rfl hinc hop h1 h150)
      rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env163 env nw k need)
        ⟨env, mem, nxt, "163", some p0⟩) (.reg "%166")
        = some (.int 1 (evalICmp .eq (nw - k) need)) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env163, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := b163) findBlock_163
      (deny_163 calls env ⟨env, mem, nxt, "163", some p0⟩ rfl hinc hop h1 h150)
      rfl hbr (bv1_zero_of_ne_one h)
/-- The model's required byte count at the unit's byte and at the caller's
`BitVec 8` load are the same byte. -/
theorem kUtf8TailNeed_eq_of_bitvec {u : UInt8} {lead : BitVec 8}
    (hb : BitVec.ofNat 8 u.toNat = lead) :
    kUtf8TailNeed u = kUtf8TailNeed (UInt8.ofNat lead.toNat) := by
  have hlt : u.toNat < 256 := u.toNat_lt
  have : lead.toNat = u.toNat := by
    rw [← hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [this, UInt8.ofNat_toNat]

/-- **The class tests and the length test at the landing byte.**  From the
landing state at `149` with `%150 = k` and the lead byte's class, the emitted
blocks reach `168` exactly when the model's `kTailComplete` predicate holds for
that landing and lead. -/
theorem tail_class_path (bs : List UInt8) (calls : Calls) (env : Env) (mem : Mem)
    (nxt : Nat) (win : Nat) (kk : Nat) (kw : BitVec 64) (u : UInt8) (lead : BitVec 8)
    {p0 : String} {op : Operand}
    (hb : BitVec.ofNat 8 u.toNat = lead)
    (hinc : phiIncoming p0 i149 = some op)
    (hop : evalOperand (stateAt env ⟨env, mem, nxt, "149", some p0⟩) op
      = some (.int 64 kw))
    (h70 : lookupName env "%70" = some (.ptr win))
    (hpos : (kw.signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes mem (win + (kw.signExtend 64).toNat) 1 = some [u])
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hkn : kk < bs.length)
    (hsub : ((BitVec.ofNat 64 bs.length) - kw).toNat = bs.length - kk) :
    ∃ (st : State)
      (p : Path calls tapeStagingFunction (fun _ => True)
        ⟨env, mem, nxt, "149", some p0⟩ st),
      p.length ≤ 8 ∧
      st.pc = (if (kUtf8TailNeed u ≠ 0 ∧ bs.length - kk = kUtf8TailNeed u)
        then "168" else "167") ∧
      st.mem = mem ∧
      ((st.pc = "168" ∧ st.pre = some "163") ∨ st.pc = "167") ∧
      lookupName st.env "%121" = lookupName env "%121" ∧
      lookupName st.env "%111" = lookupName env "%111" := by
  let nw : BitVec 64 := BitVec.ofNat 64 bs.length
  let S0 : State := ⟨env, mem, nxt, "149", some p0⟩
  let E1 : Env := env149 env win kw lead
  let E2 : Env := env154 E1 lead
  let E3 : Env := env157 E2 lead
  let E4 : Env := env160 E3 lead
  have hleadNat : lead.toNat = u.toNat := by
    rw [← hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt u.toNat_lt]
  have hneed : kUtf8TailNeed u =
      (if lead.toNat < 128 then 1
       else if 194 ≤ lead.toNat ∧ lead.toNat ≤ 223 then 2
       else if 224 ≤ lead.toNat ∧ lead.toNat ≤ 239 then 3
       else if 240 ≤ lead.toNat ∧ lead.toNat ≤ 244 then 4 else 0) := by
    rw [kUtf8TailNeed_eq_of_bitvec hb, kUtf8TailNeed_ofNat lead]
  have htest : ∀ (m : Nat), m < 2 ^ 64 →
      (evalICmp .eq (nw - kw) (BitVec.ofNat 64 m) = 1 ↔ bs.length - kk = m) := by
    intro m hm
    rw [evalICmp_eq_one_iff]
    constructor
    · intro h
      have hh := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, hsub] at hh
      exact hh
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, hsub, h]
  by_cases hA : evalICmp .sgt lead (tlitv 8 (-1)) = 1
  · -- one-byte lead: `149` straight to `163`
    have hlt : lead.toNat < 128 := (sgt_negone_one lead).1 hA
    have hneed1 : kUtf8TailNeed u = 1 := by rw [hneed, if_pos hlt]
    have hs149 : LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "149", some p0⟩ =
        .jump ⟨E1, mem, nxt, "163", some "149"⟩ := by
      rw [step149 calls env mem nxt hinc hop h70 hpos hld hb, if_pos hA]
    have hinc163 : phiIncoming "149" i163 = some (lit 64 1) := by decide
    have hop163 : evalOperand (stateAt E1 ⟨E1, mem, nxt, "163", some "149"⟩) (lit 64 1)
        = some (.int 64 (tlitv 64 1)) := evalOperand_lit_of _ 64 _
    have hs163 := step163 calls E1 mem nxt (nw := nw) hinc163 hop163
      (by simp only [E1, env149, cells, lookupName, h1]; rfl)
      (by simp only [E1, env149, cells, lookupName]; rfl)
    by_cases hlen : bs.length - kk = 1
    · have hbit : evalICmp .eq (nw - kw) (tlitv 64 1) = 1 := by
        rw [evalICmp_eq_one_iff]
        apply BitVec.eq_of_toNat_eq
        show (nw - kw).toNat = (tlitv 64 1).toNat
        rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
          show (tlitv 64 1).toNat = 1 from by decide, hlen]
      have hs163' : LeanLLVM.step calls tapeStagingFunction
          ⟨E1, mem, nxt, "163", some "149"⟩ =
          .jump ⟨env163 E1 nw kw (tlitv 64 1), mem, nxt, "168", some "163"⟩ := by
        rw [hs163, if_pos hbit]
      refine ⟨_, Path.step trivial hs149 (Path.step trivial hs163' (Path.nil _)),
        by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
      rw [if_pos (show kUtf8TailNeed u ≠ 0 ∧ bs.length - kk = kUtf8TailNeed u from
        ⟨by rw [hneed1]; decide, by rw [hneed1]; exact hlen⟩)]
    · have hbit : evalICmp .eq (nw - kw) (tlitv 64 1) = 0 := by
        refine bv1_zero_of_ne_one (fun hh => ?_)
        have heq : nw - kw = tlitv 64 1 := (evalICmp_eq_one_iff _ _).1 hh
        have hto := congrArg BitVec.toNat heq
        rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
          show (tlitv 64 1).toNat = 1 from by decide] at hto
        exact hlen hto
      have hs163' : LeanLLVM.step calls tapeStagingFunction
          ⟨E1, mem, nxt, "163", some "149"⟩ =
          .jump ⟨env163 E1 nw kw (tlitv 64 1), mem, nxt, "167", some "163"⟩ := by
        rw [hs163, if_neg (by rw [hbit]; decide)]
      refine ⟨_, Path.step trivial hs149 (Path.step trivial hs163' (Path.nil _)),
        by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
      rw [if_neg]
      intro hc
      exact hlen (by rw [hneed1] at hc; exact hc.2)
  · -- not ASCII
    have hge : ¬ lead.toNat < 128 := fun hlt => hA ((sgt_negone_one lead).2 hlt)
    have hs149 : LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "149", some p0⟩ =
        .jump ⟨E1, mem, nxt, "154", some "149"⟩ := by
      rw [step149 calls env mem nxt hinc hop h70 hpos hld hb, if_neg hA]
    by_cases hB : evalICmp .ult (lead + tlitv 8 62) (tlitv 8 30) = 1
    · -- two-byte lead
      have h2 := (ult_add62_one lead).1 hB
      have hneed2 : kUtf8TailNeed u = 2 := by
        rw [hneed, if_neg hge, if_pos h2]
      have hs154 : LeanLLVM.step calls tapeStagingFunction
          ⟨E1, mem, nxt, "154", some "149"⟩ = .jump ⟨E2, mem, nxt, "163", some "154"⟩ := by
        rw [step154 calls env mem nxt, if_pos hB]
      have hinc163 : phiIncoming "154" i163 = some (lit 64 2) := by decide
      have hop163 : evalOperand (stateAt E2 ⟨E2, mem, nxt, "163", some "154"⟩) (lit 64 2)
          = some (.int 64 (tlitv 64 2)) := evalOperand_lit_of _ 64 _
      have hs163 := step163 calls E2 mem nxt (nw := nw) hinc163 hop163
        (by simp only [E2, E1, env149, env154, cells, lookupName, h1]; rfl)
        (by simp only [E2, E1, env149, env154, cells, lookupName]; rfl)
      by_cases hlen : bs.length - kk = 2
      · have hbit : evalICmp .eq (nw - kw) (tlitv 64 2) = 1 := by
          rw [evalICmp_eq_one_iff]
          apply BitVec.eq_of_toNat_eq
          show (nw - kw).toNat = (tlitv 64 2).toNat
          rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
            show (tlitv 64 2).toNat = 2 from by decide, hlen]
        have hs163' : LeanLLVM.step calls tapeStagingFunction
            ⟨E2, mem, nxt, "163", some "154"⟩ =
            .jump ⟨env163 E2 nw kw (tlitv 64 2), mem, nxt, "168", some "163"⟩ := by
          rw [hs163, if_pos hbit]
        refine ⟨_, Path.step trivial hs149 (Path.step trivial hs154
          (Path.step trivial hs163' (Path.nil _))), by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
        rw [if_pos (show kUtf8TailNeed u ≠ 0 ∧ bs.length - kk = kUtf8TailNeed u from
          ⟨by rw [hneed2]; decide, by rw [hneed2]; exact hlen⟩)]
      · have hbit : evalICmp .eq (nw - kw) (tlitv 64 2) = 0 := by
          refine bv1_zero_of_ne_one (fun hh => ?_)
          have heq : nw - kw = tlitv 64 2 := (evalICmp_eq_one_iff _ _).1 hh
          have hto := congrArg BitVec.toNat heq
          rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
            show (tlitv 64 2).toNat = 2 from by decide] at hto
          exact hlen hto
        have hs163' : LeanLLVM.step calls tapeStagingFunction
            ⟨E2, mem, nxt, "163", some "154"⟩ =
            .jump ⟨env163 E2 nw kw (tlitv 64 2), mem, nxt, "167", some "163"⟩ := by
          rw [hs163, if_neg (by rw [hbit]; decide)]
        refine ⟨_, Path.step trivial hs149 (Path.step trivial hs154
          (Path.step trivial hs163' (Path.nil _))), by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
        rw [if_neg]
        intro hc
        exact hlen (by rw [hneed2] at hc; exact hc.2)
    · -- three-byte and four-byte, and the invalid lead
      have h2 : ¬ (194 ≤ lead.toNat ∧ lead.toNat ≤ 223) := fun hh =>
        hB ((ult_add62_one lead).2 hh)
      have hs154 : LeanLLVM.step calls tapeStagingFunction
          ⟨E1, mem, nxt, "154", some "149"⟩ = .jump ⟨E2, mem, nxt, "157", some "154"⟩ := by
        rw [step154 calls env mem nxt, if_neg hB]
      by_cases hC : evalICmp .eq (lead &&& tlitv 8 (-16)) (tlitv 8 (-32)) = 1
      · -- three-byte lead
        have h3 := (and_neg16_eq_neg32_one lead).1 hC
        have hneed3 : kUtf8TailNeed u = 3 := by
          rw [hneed, if_neg hge, if_neg h2, if_pos h3]
        have hs157 : LeanLLVM.step calls tapeStagingFunction
            ⟨E2, mem, nxt, "157", some "154"⟩ = .jump ⟨E3, mem, nxt, "163", some "157"⟩ := by
          rw [step157 calls env mem nxt, if_pos hC]
        have hinc163 : phiIncoming "157" i163 = some (lit 64 3) := by decide
        have hop163 : evalOperand (stateAt E3 ⟨E3, mem, nxt, "163", some "157"⟩) (lit 64 3)
            = some (.int 64 (tlitv 64 3)) := evalOperand_lit_of _ 64 _
        have hs163 := step163 calls E3 mem nxt (nw := nw) hinc163 hop163
          (by simp only [E3, E2, E1, env149, env154, env157, cells, lookupName, h1]; rfl)
          (by simp only [E3, E2, E1, env149, env154, env157, cells, lookupName]; rfl)
        by_cases hlen : bs.length - kk = 3
        · have hbit : evalICmp .eq (nw - kw) (tlitv 64 3) = 1 := by
            rw [evalICmp_eq_one_iff]
            apply BitVec.eq_of_toNat_eq
            show (nw - kw).toNat = (tlitv 64 3).toNat
            rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
              show (tlitv 64 3).toNat = 3 from by decide, hlen]
          have hs163' : LeanLLVM.step calls tapeStagingFunction
              ⟨E3, mem, nxt, "163", some "157"⟩ =
              .jump ⟨env163 E3 nw kw (tlitv 64 3), mem, nxt, "168", some "163"⟩ := by
            rw [hs163, if_pos hbit]
          refine ⟨_, Path.step trivial hs149 (Path.step trivial hs154
            (Path.step trivial hs157 (Path.step trivial hs163' (Path.nil _)))),
            by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
          rw [if_pos (show kUtf8TailNeed u ≠ 0 ∧ bs.length - kk = kUtf8TailNeed u from
            ⟨by rw [hneed3]; decide, by rw [hneed3]; exact hlen⟩)]
        · have hbit : evalICmp .eq (nw - kw) (tlitv 64 3) = 0 := by
            refine bv1_zero_of_ne_one (fun hh => ?_)
            have heq : nw - kw = tlitv 64 3 := (evalICmp_eq_one_iff _ _).1 hh
            have hto := congrArg BitVec.toNat heq
            rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
              show (tlitv 64 3).toNat = 3 from by decide] at hto
            exact hlen hto
          have hs163' : LeanLLVM.step calls tapeStagingFunction
              ⟨E3, mem, nxt, "163", some "157"⟩ =
              .jump ⟨env163 E3 nw kw (tlitv 64 3), mem, nxt, "167", some "163"⟩ := by
            rw [hs163, if_neg (by rw [hbit]; decide)]
          refine ⟨_, Path.step trivial hs149 (Path.step trivial hs154
            (Path.step trivial hs157 (Path.step trivial hs163' (Path.nil _)))),
            by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
          rw [if_neg]
          intro hc
          exact hlen (by rw [hneed3] at hc; exact hc.2)
      · -- four-byte lead or an invalid lead
        have h3 : ¬ (224 ≤ lead.toNat ∧ lead.toNat ≤ 239) := fun hh =>
          hC ((and_neg16_eq_neg32_one lead).2 hh)
        have hs157 : LeanLLVM.step calls tapeStagingFunction
            ⟨E2, mem, nxt, "157", some "154"⟩ = .jump ⟨E3, mem, nxt, "160", some "157"⟩ := by
          rw [step157 calls env mem nxt, if_neg hC]
        by_cases hD : evalICmp .ult (lead + tlitv 8 16) (tlitv 8 5) = 1
        · -- four-byte lead
          have h4 := (ult_add16_one lead).1 hD
          have hneed4 : kUtf8TailNeed u = 4 := by
            rw [hneed, if_neg hge, if_neg h2, if_neg h3, if_pos h4]
          have hs160 : LeanLLVM.step calls tapeStagingFunction
              ⟨E3, mem, nxt, "160", some "157"⟩ =
              .jump ⟨E4, mem, nxt, "163", some "160"⟩ := by
            rw [step160 calls env mem nxt, if_pos hD]
          have hinc163 : phiIncoming "160" i163 = some (lit 64 4) := by decide
          have hop163 : evalOperand (stateAt E4 ⟨E4, mem, nxt, "163", some "160"⟩) (lit 64 4)
              = some (.int 64 (tlitv 64 4)) := evalOperand_lit_of _ 64 _
          have hs163 := step163 calls E4 mem nxt (nw := nw) hinc163 hop163
            (by simp only [E4, E3, E2, E1, env149, env154, env157, env160, cells, lookupName, h1]; rfl)
            (by simp only [E4, E3, E2, E1, env149, env154, env157, env160, cells, lookupName]; rfl)
          by_cases hlen : bs.length - kk = 4
          · have hbit : evalICmp .eq (nw - kw) (tlitv 64 4) = 1 := by
              rw [evalICmp_eq_one_iff]
              apply BitVec.eq_of_toNat_eq
              show (nw - kw).toNat = (tlitv 64 4).toNat
              rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
                show (tlitv 64 4).toNat = 4 from by decide, hlen]
            have hs163' : LeanLLVM.step calls tapeStagingFunction
                ⟨E4, mem, nxt, "163", some "160"⟩ =
                .jump ⟨env163 E4 nw kw (tlitv 64 4), mem, nxt, "168", some "163"⟩ := by
              rw [hs163, if_pos hbit]
            refine ⟨_, Path.step trivial hs149 (Path.step trivial hs154
              (Path.step trivial hs157 (Path.step trivial hs160
                (Path.step trivial hs163' (Path.nil _))))), by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
            rw [if_pos (show kUtf8TailNeed u ≠ 0 ∧ bs.length - kk = kUtf8TailNeed u from
              ⟨by rw [hneed4]; decide, by rw [hneed4]; exact hlen⟩)]
          · have hbit : evalICmp .eq (nw - kw) (tlitv 64 4) = 0 := by
              refine bv1_zero_of_ne_one (fun hh => ?_)
              have heq : nw - kw = tlitv 64 4 := (evalICmp_eq_one_iff _ _).1 hh
              have hto := congrArg BitVec.toNat heq
              rw [show nw = BitVec.ofNat 64 bs.length from rfl, hsub,
                show (tlitv 64 4).toNat = 4 from by decide] at hto
              exact hlen hto
            have hs163' : LeanLLVM.step calls tapeStagingFunction
                ⟨E4, mem, nxt, "163", some "160"⟩ =
                .jump ⟨env163 E4 nw kw (tlitv 64 4), mem, nxt, "167", some "163"⟩ := by
              rw [hs163, if_neg (by rw [hbit]; decide)]
            refine ⟨_, Path.step trivial hs149 (Path.step trivial hs154
              (Path.step trivial hs157 (Path.step trivial hs160
                (Path.step trivial hs163' (Path.nil _))))), by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
            rw [if_neg]
            intro hc
            exact hlen (by rw [hneed4] at hc; exact hc.2)
        · -- an invalid lead: `160` goes straight to the refusal
          have h4 : ¬ (240 ≤ lead.toNat ∧ lead.toNat ≤ 244) := fun hh =>
            hD ((ult_add16_one lead).2 hh)
          have hneed0 : kUtf8TailNeed u = 0 := by
            rw [hneed, if_neg hge, if_neg h2, if_neg h3, if_neg h4]
          have hs160 : LeanLLVM.step calls tapeStagingFunction
              ⟨E3, mem, nxt, "160", some "157"⟩ =
              .jump ⟨E4, mem, nxt, "167", some "160"⟩ := by
            rw [step160 calls env mem nxt, if_neg hD]
          refine ⟨_, Path.step trivial hs149 (Path.step trivial hs154
            (Path.step trivial hs157 (Path.step trivial hs160 (Path.nil _)))),
            by simp [Path.length], ?_, rfl, ?_, ?_, ?_⟩ <;> try (first | (exact Or.inl ⟨rfl, rfl⟩) | (exact Or.inr rfl) | (simp only [S0, E1, E2, E3, E4, env124, env145, env127, env130, env134, env137, env141, env149, env154, env157, env160, env163, cells, lookupName]; repeat' rw [if_neg (by decide)]; rfl))
          rw [if_neg]
          intro hc
          rw [hneed0] at hc
          exact absurd hc.1 (by decide)

/-! ### The landing blocks' control steps -/

theorem step_br {calls : Calls} {f : Function} {s s' : State} {b : Block} {t : String}
    (hfind : f.findBlock s.pc = some b)
    (hcode : denoteCode calls b.instrs s = some s')
    (hterm : b.term = .br t) :
    LeanLLVM.step calls f s = .jump { s' with pc := t, pre := some s'.pc } := by
  rw [step_of_block hfind hcode, hterm]
  rfl

theorem step124 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {nw : BitVec 64}
    (h1 : lookupName env "%1" = some (.int 64 nw)) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "124", some "120"⟩ =
      (if evalICmp .eq (nw1 nw) (tlitv 64 0) = 1
       then .jump ⟨env124 env nw, mem, nxt, "149",
         some "124"⟩
       else .jump ⟨env124 env nw, mem, nxt, "145", some "124"⟩) := by
  by_cases h : evalICmp .eq (nw1 nw) (tlitv 64 0) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env124 env nw) ⟨env, mem, nxt, "124", some "120"⟩)
        (.reg "%126") = some (.int 1 (evalICmp .eq (nw1 nw) (tlitv 64 0))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env124, cells, lookupName]; rfl)
    simpa only [stateAt, cells] using step_condbr_true (b := {
        name := "124",
        instrs :=
          [Instr.binop "%125" .add 64 (Operand.reg "%1") (lit 64 (-1)),
           Instr.icmp "%126" .eq 64 (Operand.reg "%125") (lit 64 0)],
        term := Term.condbr (Operand.reg "%126") "149" "145" })
      findBlock_124 (deny_124 calls env ⟨env, mem, nxt, "124", some "120"⟩ h1) rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env124 env nw) ⟨env, mem, nxt, "124", some "120"⟩)
        (.reg "%126") = some (.int 1 (evalICmp .eq (nw1 nw) (tlitv 64 0))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env124, cells, lookupName]; rfl)
    simpa only [stateAt, cells] using step_condbr_false (b := {
        name := "124",
        instrs :=
          [Instr.binop "%125" .add 64 (Operand.reg "%1") (lit 64 (-1)),
           Instr.icmp "%126" .eq 64 (Operand.reg "%125") (lit 64 0)],
        term := Term.condbr (Operand.reg "%126") "149" "145" })
      findBlock_124 (deny_124 calls env ⟨env, mem, nxt, "124", some "120"⟩ h1) rfl hbr
      (bv1_zero_of_ne_one h)

theorem step145 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {nw : BitVec 64}
    {win : Nat} {b147 : BitVec 8} {u : UInt8}
    (h70 : lookupName env "%70" = some (.ptr win))
    (hpos : ((nw1 nw).signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes mem (win + ((nw1 nw).signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = b147) :
    LeanLLVM.step calls tapeStagingFunction ⟨env124 env nw, mem, nxt, "145", some "124"⟩ =
      (if evalICmp .slt b147 (tlitv 8 (-64)) = 1
       then .jump ⟨env145 env nw win b147, mem, nxt, "127", some "145"⟩
       else .jump ⟨env145 env nw win b147, mem, nxt, "149", some "145"⟩) := by
  by_cases h : evalICmp .slt b147 (tlitv 8 (-64)) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env145 env nw win b147)
        ⟨env124 env nw, mem, nxt, "145", some "124"⟩) (.reg "%148")
        = some (.int 1 (evalICmp .slt b147 (tlitv 8 (-64)))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env124, env145, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := {
        name := "145",
        instrs :=
          [Instr.gep "%146" (.int 8) (Operand.reg "%70") (Operand.reg "%125"),
           Instr.load "%147" (.int 8) (Operand.reg "%146"),
           Instr.icmp "%148" .slt 8 (Operand.reg "%147") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%148") "127" "149" })
      findBlock_145
      (deny_145 calls env ⟨env124 env nw, mem, nxt, "145", some "124"⟩ h70
        (by simp only [env124, cells, lookupName]; rfl) hpos hld hb)
      rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env145 env nw win b147)
        ⟨env124 env nw, mem, nxt, "145", some "124"⟩) (.reg "%148")
        = some (.int 1 (evalICmp .slt b147 (tlitv 8 (-64)))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env124, env145, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := {
        name := "145",
        instrs :=
          [Instr.gep "%146" (.int 8) (Operand.reg "%70") (Operand.reg "%125"),
           Instr.load "%147" (.int 8) (Operand.reg "%146"),
           Instr.icmp "%148" .slt 8 (Operand.reg "%147") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%148") "127" "149" })
      findBlock_145
      (deny_145 calls env ⟨env124 env nw, mem, nxt, "145", some "124"⟩ h70
        (by simp only [env124, cells, lookupName]; rfl) hpos hld hb)
      rfl hbr (bv1_zero_of_ne_one h)

theorem step127 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {nw : BitVec 64}
    {win : Nat} {b147 : BitVec 8} (h1 : lookupName env "%1" = some (.int 64 nw)) :
    LeanLLVM.step calls tapeStagingFunction ⟨env145 env nw win b147, mem, nxt, "127", some "145"⟩ =
      (if evalICmp .eq (nw2 nw) (tlitv 64 0) = 1
       then .jump ⟨env127 env nw win b147, mem, nxt,
         "149", some "127"⟩
       else .jump ⟨env127 env nw win b147, mem, nxt, "130", some "127"⟩) := by
  by_cases h : evalICmp .eq (nw2 nw) (tlitv 64 0) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env127 env nw win b147)
        ⟨env145 env nw win b147, mem, nxt, "127", some "145"⟩) (.reg "%129")
        = some (.int 1 (evalICmp .eq (nw2 nw) (tlitv 64 0))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env124, env145, env127, cells, lookupName]; rfl)
    simpa only [stateAt, cells] using step_condbr_true (b := {
        name := "127",
        instrs :=
          [Instr.binop "%128" .add 64 (Operand.reg "%1") (lit 64 (-2)),
           Instr.icmp "%129" .eq 64 (Operand.reg "%128") (lit 64 0)],
        term := Term.condbr (Operand.reg "%129") "149" "130" })
      findBlock_127 (deny_127 calls env ⟨env145 env nw win b147, mem, nxt, "127",
        some "145"⟩ h1) rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env127 env nw win b147)
        ⟨env145 env nw win b147, mem, nxt, "127", some "145"⟩) (.reg "%129")
        = some (.int 1 (evalICmp .eq (nw2 nw) (tlitv 64 0))) :=
      evalOperand_reg_of _ _ _ _ (by simp only [env124, env145, env127, cells, lookupName]; rfl)
    simpa only [stateAt, cells] using step_condbr_false (b := {
        name := "127",
        instrs :=
          [Instr.binop "%128" .add 64 (Operand.reg "%1") (lit 64 (-2)),
           Instr.icmp "%129" .eq 64 (Operand.reg "%128") (lit 64 0)],
        term := Term.condbr (Operand.reg "%129") "149" "130" })
      findBlock_127 (deny_127 calls env ⟨env145 env nw win b147, mem, nxt, "127",
        some "145"⟩ h1) rfl hbr (bv1_zero_of_ne_one h)

theorem step130 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {nw : BitVec 64}
    {win : Nat} {b147 b132 : BitVec 8} {u : UInt8}
    (h70 : lookupName env "%70" = some (.ptr win))
    (hpos : ((nw2 nw).signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes mem (win + ((nw2 nw).signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = b132) :
    LeanLLVM.step calls tapeStagingFunction
        ⟨env127 env nw win b147, mem, nxt, "130", some "127"⟩ =
      (if evalICmp .slt b132 (tlitv 8 (-64)) = 1
       then .jump ⟨env130 env nw win b147 b132, mem, nxt, "134", some "130"⟩
       else .jump ⟨env130 env nw win b147 b132, mem, nxt, "149", some "130"⟩) := by
  by_cases h : evalICmp .slt b132 (tlitv 8 (-64)) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env130 env nw win b147 b132)
        ⟨env127 env nw win b147, mem, nxt, "130", some "127"⟩) (.reg "%133")
        = some (.int 1 (evalICmp .slt b132 (tlitv 8 (-64)))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env124, env145, env127, env130, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := {
        name := "130",
        instrs :=
          [Instr.gep "%131" (.int 8) (Operand.reg "%70") (Operand.reg "%128"),
           Instr.load "%132" (.int 8) (Operand.reg "%131"),
           Instr.icmp "%133" .slt 8 (Operand.reg "%132") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%133") "134" "149" })
      findBlock_130 (deny_130 calls env ⟨env127 env nw win b147, mem, nxt, "130",
        some "127"⟩ h70 (by simp only [env127, cells, lookupName]; rfl) hpos hld hb)
      rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env130 env nw win b147 b132)
        ⟨env127 env nw win b147, mem, nxt, "130", some "127"⟩) (.reg "%133")
        = some (.int 1 (evalICmp .slt b132 (tlitv 8 (-64)))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env124, env145, env127, env130, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := {
        name := "130",
        instrs :=
          [Instr.gep "%131" (.int 8) (Operand.reg "%70") (Operand.reg "%128"),
           Instr.load "%132" (.int 8) (Operand.reg "%131"),
           Instr.icmp "%133" .slt 8 (Operand.reg "%132") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%133") "134" "149" })
      findBlock_130 (deny_130 calls env ⟨env127 env nw win b147, mem, nxt, "130",
        some "127"⟩ h70 (by simp only [env127, cells, lookupName]; rfl) hpos hld hb)
      rfl hbr (bv1_zero_of_ne_one h)

theorem step134 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {nw : BitVec 64}
    {win : Nat} {b147 b132 : BitVec 8} (h1 : lookupName env "%1" = some (.int 64 nw)) :
    LeanLLVM.step calls tapeStagingFunction
        ⟨env130 env nw win b147 b132, mem, nxt, "134", some "130"⟩ =
      (if evalICmp .eq (nw3 nw) (tlitv 64 0) = 1
       then .jump ⟨env134 env nw win b147 b132, mem, nxt,
         "149", some "134"⟩
       else .jump ⟨env134 env nw win b147 b132, mem, nxt, "137", some "134"⟩) := by
  by_cases h : evalICmp .eq (nw3 nw) (tlitv 64 0) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env134 env nw win b147 b132)
        ⟨env130 env nw win b147 b132, mem, nxt, "134", some "130"⟩) (.reg "%136")
        = some (.int 1 (evalICmp .eq (nw3 nw) (tlitv 64 0))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env124, env145, env127, env130, env134, cells, lookupName]; rfl)
    simpa only [stateAt, cells] using step_condbr_true (b := {
        name := "134",
        instrs :=
          [Instr.binop "%135" .add 64 (Operand.reg "%1") (lit 64 (-3)),
           Instr.icmp "%136" .eq 64 (Operand.reg "%135") (lit 64 0)],
        term := Term.condbr (Operand.reg "%136") "149" "137" })
      findBlock_134 (deny_134 calls env ⟨env130 env nw win b147 b132, mem, nxt, "134",
        some "130"⟩ h1) rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env134 env nw win b147 b132)
        ⟨env130 env nw win b147 b132, mem, nxt, "134", some "130"⟩) (.reg "%136")
        = some (.int 1 (evalICmp .eq (nw3 nw) (tlitv 64 0))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env124, env145, env127, env130, env134, cells, lookupName]; rfl)
    simpa only [stateAt, cells] using step_condbr_false (b := {
        name := "134",
        instrs :=
          [Instr.binop "%135" .add 64 (Operand.reg "%1") (lit 64 (-3)),
           Instr.icmp "%136" .eq 64 (Operand.reg "%135") (lit 64 0)],
        term := Term.condbr (Operand.reg "%136") "149" "137" })
      findBlock_134 (deny_134 calls env ⟨env130 env nw win b147 b132, mem, nxt, "134",
        some "130"⟩ h1) rfl hbr (bv1_zero_of_ne_one h)

theorem step137 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {nw : BitVec 64}
    {win window : Nat} {b147 b132 b139 : BitVec 8} {u : UInt8}
    (h69 : lookupName env "%69" = some (.ptr window))
    (h1 : lookupName env "%1" = some (.int 64 nw))
    (hpos : (nw.signExtend 64).toNat < 2 ^ 63)
    (hld : readBytes mem (window + (nw.signExtend 64).toNat) 1 = some [u])
    (hb : BitVec.ofNat 8 u.toNat = b139) :
    LeanLLVM.step calls tapeStagingFunction
        ⟨env134 env nw win b147 b132, mem, nxt, "137", some "134"⟩ =
      (if evalICmp .slt b139 (tlitv 8 (-64)) = 1
       then .jump ⟨env137 env nw win window b147 b132 b139, mem, nxt, "141", some "137"⟩
       else .jump ⟨env137 env nw win window b147 b132 b139, mem, nxt, "149", some "137"⟩) := by
  by_cases h : evalICmp .slt b139 (tlitv 8 (-64)) = 1
  · rw [if_pos h]
    have hbr : evalOperand (stateAt (env137 env nw win window b147 b132 b139)
        ⟨env134 env nw win b147 b132, mem, nxt, "137", some "134"⟩) (.reg "%140")
        = some (.int 1 (evalICmp .slt b139 (tlitv 8 (-64)))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env124, env145, env127, env130, env134, env137, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_true (b := {
        name := "137",
        instrs :=
          [Instr.gep "%138" (.int 8) (Operand.reg "%69") (Operand.reg "%1"),
           Instr.load "%139" (.int 8) (Operand.reg "%138"),
           Instr.icmp "%140" .slt 8 (Operand.reg "%139") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%140") "141" "149" })
      findBlock_137 (deny_137 calls env ⟨env134 env nw win b147 b132, mem, nxt, "137",
        some "134"⟩ h69 h1 hpos hld hb) rfl hbr h
  · rw [if_neg h]
    have hbr : evalOperand (stateAt (env137 env nw win window b147 b132 b139)
        ⟨env134 env nw win b147 b132, mem, nxt, "137", some "134"⟩) (.reg "%140")
        = some (.int 1 (evalICmp .slt b139 (tlitv 8 (-64)))) :=
      evalOperand_reg_of _ _ _ _ (by
        simp only [env124, env145, env127, env130, env134, env137, cells, lookupName]; rfl)
    simpa only [stateAt] using step_condbr_false (b := {
        name := "137",
        instrs :=
          [Instr.gep "%138" (.int 8) (Operand.reg "%69") (Operand.reg "%1"),
           Instr.load "%139" (.int 8) (Operand.reg "%138"),
           Instr.icmp "%140" .slt 8 (Operand.reg "%139") (lit 8 (-64))],
        term := Term.condbr (Operand.reg "%140") "141" "149" })
      findBlock_137 (deny_137 calls env ⟨env134 env nw win b147 b132, mem, nxt, "137",
        some "134"⟩ h69 h1 hpos hld hb) rfl hbr (bv1_zero_of_ne_one h)

theorem step141 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {nw : BitVec 64}
    {win window : Nat} {b147 b132 b139 : BitVec 8}
    (h1 : lookupName env "%1" = some (.int 64 nw)) :
    LeanLLVM.step calls tapeStagingFunction
        ⟨env137 env nw win window b147 b132 b139, mem, nxt, "141", some "137"⟩ =
      .jump ⟨env141 env nw win window b147 b132 b139, mem, nxt, "149", some "141"⟩ := by
  simpa only [stateAt] using step_br (b := {
      name := "141",
      instrs :=
        [Instr.binop "%142" .add 64 (Operand.reg "%1") (lit 64 (-4)),
         Instr.icmp "%143" .eq 64 (Operand.reg "%142") (lit 64 0),
         Instr.select "%144" (.int 64) (Operand.reg "%143") (lit 64 0)
           (Operand.reg "%142")],
      term := Term.br "149" })
    findBlock_141 (deny_141 calls env ⟨env137 env nw win window b147 b132 b139, mem, nxt,
      "141", some "137"⟩ h1) rfl

/-! ### The walk's one-byte read and the padded-tail byte -/

theorem readBytes_one {m : Mem} {a : Nat} {b : UInt8} :
    readBytes m a 1 = some [b] ↔ readByte m a = some b := by
  simp only [readBytes, show (1 : Nat) = 0 + 1 from rfl, Option.bind]
  cases readByte m a <;> simp [readBytes]

theorem padded_getD_lt (bs : List UInt8) {k : Nat} (hk : k < bs.length) :
    (padded bs).getD k 0 = bs.getD k 0 := by
  unfold padded
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hk]

/-- One backward step of `kTailBack`, at a continuation byte. -/
theorem kTailBack_cont (bs : List UInt8) (f cont i : Nat)
    (h : 0 < i ∧ (bs.getD i 0 &&& 0xC0) = 0x80 ∧ cont < 3) :
    kTailBack bs (f + 1) cont i = kTailBack bs f (cont + 1) (i - 1) := by
  rw [kTailBack, if_pos h]

/-- One backward step of `kTailBack`, at a byte that stops the walk. -/
theorem kTailBack_stop (bs : List UInt8) (f cont i : Nat)
    (h : ¬ (0 < i ∧ (bs.getD i 0 &&& 0xC0) = 0x80 ∧ cont < 3)) :
    kTailBack bs (f + 1) cont i = i := by
  rw [kTailBack, if_neg h]

/-- **The model's tail verdict at a known landing and lead.**  The landing the
backward walk reaches and the lead byte there decide `kTailComplete` at the byte
classes the emitted tests use. -/
theorem kTailComplete_eq (bs : List UInt8) {k : Nat} {u : UInt8}
    (hpos : 0 < bs.length)
    (hk : kTailBack bs bs.length 0 (bs.length - 1) = k) (hu : bs.getD k 0 = u) :
    kTailComplete bs =
      (decide (kUtf8TailNeed u ≠ 0) && decide (bs.length - k = kUtf8TailNeed u)) := by
  unfold kTailComplete
  dsimp only
  rw [if_neg (by omega), hk, hu]

/-- The model's verdict as the class path's proposition. -/
theorem if_kTailComplete_eq_if_cond (bs : List UInt8) {k : Nat} {u : UInt8}
    (hpos : 0 < bs.length)
    (hk : kTailBack bs bs.length 0 (bs.length - 1) = k) (hu : bs.getD k 0 = u) :
    (if kTailComplete bs then "168" else "167") =
      (if (kUtf8TailNeed u ≠ 0 ∧ bs.length - k = kUtf8TailNeed u)
        then "168" else "167") := by
  rw [kTailComplete_eq bs hpos hk hu]
  by_cases h : (kUtf8TailNeed u ≠ 0 ∧ bs.length - k = kUtf8TailNeed u)
  · have hb : (decide (kUtf8TailNeed u ≠ 0) && decide (bs.length - k = kUtf8TailNeed u)) = true := by
      simp [h.1, h.2]
    rw [hb, if_pos h]; rfl
  · have hb : (decide (kUtf8TailNeed u ≠ 0) && decide (bs.length - k = kUtf8TailNeed u)) = false := by
      simp only [Bool.and_eq_false_iff]
      by_cases h1 : kUtf8TailNeed u ≠ 0
      · right
        simp only [decide_eq_false_iff_not]
        exact fun h2 => h ⟨h1, h2⟩
      · left
        simp only [decide_eq_false_iff_not]
        exact h1
    rw [hb, if_neg h]; rfl

/-- `n - 1` at the word level. -/
theorem toNat_add_neg1 {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) + BitVec.ofInt 64 (-1)).toNat = n - 1 := by
  have hlit : (BitVec.ofInt 64 (-1) : BitVec 64) = -(1 : BitVec 64) := by decide
  rw [hlit, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (1 : BitVec 64).toNat = 1 from by decide, Nat.mod_eq_of_lt hn]
  rw [show 2 ^ 64 - 1 + n = (n - 1) + 2 ^ 64 from by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem toNat_add_neg2 {n : Nat} (h2 : 2 ≤ n) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) + BitVec.ofInt 64 (-2)).toNat = n - 2 := by
  have hlit : (BitVec.ofInt 64 (-2) : BitVec 64) = -(2 : BitVec 64) := by decide
  rw [hlit, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (2 : BitVec 64).toNat = 2 from by decide, Nat.mod_eq_of_lt hn]
  rw [show 2 ^ 64 - 2 + n = (n - 2) + 2 ^ 64 from by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem toNat_add_neg3 {n : Nat} (h3 : 3 ≤ n) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) + BitVec.ofInt 64 (-3)).toNat = n - 3 := by
  have hlit : (BitVec.ofInt 64 (-3) : BitVec 64) = -(3 : BitVec 64) := by decide
  rw [hlit, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (3 : BitVec 64).toNat = 3 from by decide, Nat.mod_eq_of_lt hn]
  rw [show 2 ^ 64 - 3 + n = (n - 3) + 2 ^ 64 from by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem toNat_add_neg4 {n : Nat} (h4 : 4 ≤ n) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) + BitVec.ofInt 64 (-4)).toNat = n - 4 := by
  have hlit : (BitVec.ofInt 64 (-4) : BitVec 64) = -(4 : BitVec 64) := by decide
  rw [hlit, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from by decide, Nat.mod_eq_of_lt hn]
  rw [show 2 ^ 64 - 4 + n = (n - 4) + 2 ^ 64 from by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The landing word at `n - m` has toNat `n - m`. -/
theorem eq_ofNat_of_toNat {m : Nat} {x : BitVec 64} (h : x.toNat = m) (hm : m < 2 ^ 64) :
    x = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

/-- `n - (n - m)` at the word level. -/
theorem toNat_sub_nw_sub {n m : Nat} (hm : m ≤ n) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) - (BitVec.ofNat 64 (n - m))).toNat = m := by
  have hmle : n - m ≤ n := Nat.sub_le _ _
  have hnm : n - m < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hnm]
  rw [show 2 ^ 64 - (n - m) + n = m + 2 ^ 64 from by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
/-- Clearing a byte's high bits against `0xC0` is its two high bits. -/
theorem nat_and_192 (x : Nat) (hx : x < 256) :
    x &&& 192 = 128 ↔ 128 ≤ x ∧ x < 192 := by
  have hdiv : (x &&& 192) / 64 = x / 64 &&& 3 := by
    rw [show (64 : Nat) = 2 ^ 6 from by decide, Nat.and_div_two_pow]
  have hmod : (x &&& 192) % 64 = 0 := by
    rw [show (64 : Nat) = 2 ^ 6 from by decide, Nat.and_mod_two_pow]
    simp
  have h3 : x / 64 &&& 3 = (x / 64) % 4 := by
    rw [show (3 : Nat) = 2 ^ 2 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hdec : x &&& 192 = 64 * ((x &&& 192) / 64) + (x &&& 192) % 64 := by
    have := Nat.div_add_mod (x &&& 192) 64; omega
  have hxsplit : x = 64 * (x / 64) + x % 64 := by
    have := Nat.div_add_mod x 64; omega
  have hmodlt : x % 64 < 64 := Nat.mod_lt _ (by decide)
  have hm4 : (x / 64) % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [hdec, hmod, hdiv, h3, Nat.add_zero]
  constructor
  · intro h
    have h2 : (x / 64) % 4 = 2 := by omega
    omega
  · rintro ⟨h1, h2⟩
    have h2' : 2 ≤ x / 64 := by omega
    have h3' : x / 64 < 3 := by omega
    have : (x / 64) % 4 = 2 := by omega
    omega

/-- The continuation-byte mask at the caller's byte. -/
theorem uint8_and_c0 (u : UInt8) :
    (u &&& 0xC0 = 0x80) ↔ 128 ≤ u.toNat ∧ u.toNat < 192 := by
  have hC0 : (0xC0 : UInt8).toNat = 192 := by decide
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  constructor
  · intro h
    have h2 : (u &&& 0xC0).toNat = 128 := by rw [h]; exact h80
    rw [UInt8.toNat_and, hC0] at h2
    exact (nat_and_192 u.toNat (by have := u.toNat_lt; omega)).1 h2
  · rintro ⟨h1, h2⟩
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, hC0, h80]
    exact (nat_and_192 u.toNat (by have := u.toNat_lt; omega)).2 ⟨h1, h2⟩

theorem kTailBack_step1 (bs : List UInt8) (h2 : 2 ≤ bs.length)
    (hc : (bs.getD (bs.length - 1) 0 &&& 0xC0) = 0x80) :
    kTailBack bs bs.length 0 (bs.length - 1)
      = kTailBack bs (bs.length - 1) 1 (bs.length - 2) := by
  conv_lhs => arg 2; rw [show bs.length = (bs.length - 1) + 1 from by omega]
  rw [kTailBack_cont bs (bs.length - 1) 0 (bs.length - 1) ⟨by omega, hc, by omega⟩]
  rw [show (bs.length - 1) - 1 = bs.length - 2 from by omega]

theorem kTailBack_step2 (bs : List UInt8) (h3 : 3 ≤ bs.length)
    (hc : (bs.getD (bs.length - 2) 0 &&& 0xC0) = 0x80) :
    kTailBack bs (bs.length - 1) 1 (bs.length - 2)
      = kTailBack bs (bs.length - 2) 2 (bs.length - 3) := by
  conv_lhs => arg 2; rw [show bs.length - 1 = (bs.length - 2) + 1 from by omega]
  rw [kTailBack_cont bs (bs.length - 2) 1 (bs.length - 2) ⟨by omega, hc, by omega⟩]
  rw [show (bs.length - 2) - 1 = bs.length - 3 from by omega]

theorem kTailBack_step3 (bs : List UInt8) (h4 : 4 ≤ bs.length)
    (hc : (bs.getD (bs.length - 3) 0 &&& 0xC0) = 0x80) :
    kTailBack bs (bs.length - 2) 2 (bs.length - 3)
      = kTailBack bs (bs.length - 3) 3 (bs.length - 4) := by
  conv_lhs => arg 2; rw [show bs.length - 2 = (bs.length - 3) + 1 from by omega]
  rw [kTailBack_cont bs (bs.length - 3) 2 (bs.length - 3) ⟨by omega, hc, by omega⟩]
  rw [show (bs.length - 3) - 1 = bs.length - 4 from by omega]

theorem kTailBack_stop1 (bs : List UInt8)
    (hc : ¬ ((bs.getD (bs.length - 1) 0 &&& 0xC0) = 0x80)) (h1 : 1 ≤ bs.length) :
    kTailBack bs ((bs.length - 1) + 1) 0 (bs.length - 1) = bs.length - 1 := by
  rw [kTailBack_stop bs (bs.length - 1) 0 (bs.length - 1)
    (by rintro ⟨-, h, -⟩; exact hc h)]

theorem kTailBack_stop2 (bs : List UInt8) (h2 : 2 ≤ bs.length)
    (hc : ¬ ((bs.getD (bs.length - 2) 0 &&& 0xC0) = 0x80)) :
    kTailBack bs ((bs.length - 2) + 1) 1 (bs.length - 2) = bs.length - 2 := by
  rw [kTailBack_stop bs (bs.length - 2) 1 (bs.length - 2)
    (by rintro ⟨-, h, -⟩; exact hc h)]

theorem kTailBack_stop3 (bs : List UInt8) (h3 : 3 ≤ bs.length)
    (hc : ¬ ((bs.getD (bs.length - 3) 0 &&& 0xC0) = 0x80)) :
    kTailBack bs ((bs.length - 3) + 1) 2 (bs.length - 3) = bs.length - 3 := by
  rw [kTailBack_stop bs (bs.length - 3) 2 (bs.length - 3)
    (by rintro ⟨-, h, -⟩; exact hc h)]

theorem kTailBack_stop4 (bs : List UInt8) (h4 : 4 ≤ bs.length) :
    kTailBack bs ((bs.length - 4) + 1) 3 (bs.length - 4) = bs.length - 4 := by
  rw [kTailBack_stop bs (bs.length - 4) 3 (bs.length - 4)
    (by rintro ⟨-, -, h⟩; omega)]

theorem kTailBack_stop_zero (bs : List UInt8) (f cont : Nat) :
    kTailBack bs (f + 1) cont 0 = 0 := by
  rw [kTailBack_stop bs f cont 0 (by rintro ⟨h, -, -⟩; omega)]



/-- Subtracting zero from a length word keeps its reading. -/
theorem toNat_sub_zero {n : Nat} (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) - (0 : BitVec 64)).toNat = n := by
  have h : (BitVec.ofNat 64 n) - (0 : BitVec 64) = BitVec.ofNat 64 n :=
    BitVec.sub_zero _
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- The equality test at a known word: `x = m` reads as one. -/
theorem eq_one_of_toNat {x : BitVec 64} {m k : Nat} (hx : x.toNat = k) (hm : k = m)
    (hk : m < 2 ^ 64) : evalICmp .eq x (BitVec.ofNat 64 m) = 1 := by
  rw [evalICmp_eq_one_iff]
  apply BitVec.eq_of_toNat_eq
  rw [hx, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- The equality test at a known word: `x ≠ m` reads as zero. -/
theorem eq_zero_of_toNat {x : BitVec 64} {m k : Nat} (hx : x.toNat = k) (hne : k ≠ m)
    (hk : m < 2 ^ 64) : evalICmp .eq x (BitVec.ofNat 64 m) = 0 := by
  refine bv1_zero_of_ne_one (fun hh => ?_)
  have heq := (evalICmp_eq_one_iff x (BitVec.ofNat 64 m)).1 hh
  have hto := congrArg BitVec.toNat heq
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hto
  exact hne hto

/-- **F2: the tail-completeness walk.**  From block `124` at the padded window,
the backward walk, the lead byte's class tests and the length test reach `168`
exactly when `kTailComplete bs` holds, and `167` otherwise.  The landing index
is the model's `kTailBack`; the class word is `kUtf8TailNeed` at the lead. -/
theorem staging_tail_branch_to_prefilter (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem} (env : Env) (nxt : Nat)
    (hwin : readBytes mem fr.arena.win (64 * blocksOf bs.length) = some (padded bs))
    (hpos : 0 < bs.length)
    (hlimit : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h70 : lookupName env "%70" = some (.ptr fr.arena.win))
    (h69 : lookupName env "%69" = some (.ptr fr.arena.window)) :
    ∃ (b : Bool) (st : State)
      (p : Path (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        ⟨env, mem, nxt, "124", some "120"⟩ st),
      b = kTailComplete bs ∧ p.length ≤ tailBudgetB bs.length ∧
      st.pc = (if b then "168" else "167") ∧ st.mem = mem ∧
      ((st.pc = "168" ∧ st.pre = some "163") ∨ st.pc = "167") ∧
      lookupName st.env "%121" = lookupName env "%121" ∧
      lookupName st.env "%111" = lookupName env "%111" := by
  have hbslt : bs.length < 2 ^ 64 := by
    have := hlimit; omega
  have hwin3 : fr.arena.win = fr.arena.window + 3 := fr.arena.hWin
  let nw : BitVec 64 := BitVec.ofNat 64 bs.length
  let win : Nat := fr.arena.win
  let window : Nat := fr.arena.window
  let calls : Calls := stageCallsUtf8 fr.base fr.arena.win
  have hnwp : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbslt]
  have hleadNat : ∀ u : UInt8, (BitVec.ofNat 8 u.toNat).toNat = u.toNat := by
    intro u
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := u.toNat_lt; omega)]
  have hzero : (0 : BitVec 64).toNat = 0 := by decide
  have hbyteAt : ∀ (j : Nat), j < bs.length →
      readBytes mem (win + j) 1 = some [bs.getD j 0] := by
    intro j hj
    rw [readBytes_one, readByte_of_readBytes hwin (by have := blocksOf_le bs.length; omega),
      padded_getD_lt bs hj]
  by_cases hn1 : bs.length = 1
  · -- leaf A: the walk lands at `0` from `124`
    let u : UInt8 := bs.getD 0 0
    have hbyte : readBytes mem (win + 0) 1 = some [u] := hbyteAt 0 (by omega)
    let lead : BitVec 8 := BitVec.ofNat 8 u.toNat
    have hk : kTailBack bs bs.length 0 (bs.length - 1) = 0 := by
      rw [hn1]
      show kTailBack bs 1 0 0 = 0
      rw [kTailBack_stop_zero bs 0 0]
    have hsub : ((BitVec.ofNat 64 bs.length) - (0 : BitVec 64)).toNat = bs.length - 0 := by
      rw [toNat_sub_zero hbslt, Nat.sub_zero]
    have hbit : evalICmp .eq (nw1 nw) (tlitv 64 0) = 1 := by
      simpa using eq_one_of_toNat (x := nw1 nw) (m := 0) (k := 0)
        (by rw [toNat_add_neg1 (by omega) hbslt, hn1]) rfl (by decide)
    have hstep : LeanLLVM.step calls tapeStagingFunction
        ⟨env, mem, nxt, "124", some "120"⟩ =
        .jump ⟨env124 env nw, mem, nxt, "149", some "124"⟩ := by
      rw [step124 calls env mem nxt h1, if_pos hbit]
    have hinc : phiIncoming "124" i149 = some (lit 64 0) := by decide
    have hop : evalOperand (stateAt (env124 env nw)
        ⟨env124 env nw, mem, nxt, "149", some "124"⟩) (lit 64 0)
        = some (.int 64 (0 : BitVec 64)) := evalOperand_lit_of _ 64 _
    have h70' : lookupName (env124 env nw) "%70" = some (.ptr fr.arena.win) := by
      simp only [env124, cells, lookupName]; exact h70
    have h1' : lookupName (env124 env nw) "%1"
        = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
      simp only [env124, cells, lookupName]; exact h1
    have hld : readBytes mem (win + ((0 : BitVec 64).signExtend 64).toNat) 1
        = some [u] := by
      rw [BitVec.signExtend_eq, hzero, Nat.add_zero]; exact hbyte
    have hposk : ((0 : BitVec 64).signExtend 64).toNat < 2 ^ 63 := by
      rw [BitVec.signExtend_eq, hzero]; decide
    obtain ⟨st, q, hlen, hpc, hmem, hpreq, h121q, h111q⟩ :=
      tail_class_path bs calls (env124 env nw) mem nxt win 0 0 u lead rfl hinc hop
        h70' hposk hld h1' hpos hsub
    refine ⟨kTailComplete bs, st, Path.append (Path.step trivial hstep (Path.nil _)) q,
      rfl, ?_, ?_, ?_, hpreq, h121q, h111q⟩
    · rw [Path.length_append]
      simp only [Path.length, tailBudgetB]
      omega
    · rw [if_kTailComplete_eq_if_cond bs hpos (k := 0) (u := u) hk rfl]
      exact hpc
    · exact hmem
  · have hlen2 : 2 ≤ bs.length := by omega
    by_cases hc1 : (bs.getD (bs.length - 1) 0 &&& 0xC0) = 0x80
    · -- the last byte is a continuation
      let u1 : UInt8 := bs.getD (bs.length - 1) 0
      have hbyte1 : readBytes mem (win + (bs.length - 1)) 1 = some [u1] :=
        hbyteAt _ (by omega)
      let lead1 : BitVec 8 := BitVec.ofNat 8 u1.toNat
      have hc1' : (u1 &&& 0xC0) = 0x80 := hc1
      have hslt1 : evalICmp .slt lead1 (tlitv 8 (-64)) = 1 := by
        apply (slt_neg64_one lead1).2
        rw [hleadNat u1]
        exact (uint8_and_c0 u1).1 hc1'
      have hstep124 : LeanLLVM.step calls tapeStagingFunction
          ⟨env, mem, nxt, "124", some "120"⟩ =
          .jump ⟨env124 env nw, mem, nxt, "145", some "124"⟩ := by
        have hbit0 : evalICmp .eq (nw1 nw) (tlitv 64 0) = 0 := by
          simpa using eq_zero_of_toNat (x := nw1 nw) (m := 0) (k := bs.length - 1)
            (toNat_add_neg1 (by omega) hbslt) (by omega) (by decide)
        rw [step124 calls env mem nxt h1, if_neg]
        intro h
        rw [hbit0] at h
        exact absurd h (by decide)
      have hstep145 : LeanLLVM.step calls tapeStagingFunction
          ⟨env124 env nw, mem, nxt, "145", some "124"⟩ =
          .jump ⟨env145 env nw win lead1, mem, nxt, "127", some "145"⟩ := by
        rw [step145 calls env mem nxt h70
          (by rw [BitVec.signExtend_eq]; rw [toNat_add_neg1 (by omega) hbslt]; omega)
          (by rw [BitVec.signExtend_eq, toNat_add_neg1 (by omega) hbslt]; exact hbyte1)
          (by rfl)]
        rw [if_pos hslt1]
      by_cases hn2 : bs.length = 2
      · -- leaf C: the walk lands at `0` from `127`
        let u : UInt8 := bs.getD 0 0
        have hbyte : readBytes mem (win + 0) 1 = some [u] := hbyteAt 0 (by omega)
        let lead : BitVec 8 := BitVec.ofNat 8 u.toNat
        have hk : kTailBack bs bs.length 0 (bs.length - 1) = 0 := by
          rw [kTailBack_step1 bs hlen2 hc1]
          rw [show bs.length - 2 = 0 from by omega]
          conv_lhs => arg 2; rw [show bs.length - 1 = (bs.length - 2) + 1 from by omega]
          rw [kTailBack_stop_zero bs (bs.length - 2) 1]
        have hsub : ((BitVec.ofNat 64 bs.length) - (0 : BitVec 64)).toNat = bs.length - 0 := by
          rw [toNat_sub_zero hbslt, Nat.sub_zero]
        have hbit127 : evalICmp .eq (nw2 nw) (tlitv 64 0) = 1 := by
          simpa using eq_one_of_toNat (x := nw2 nw) (m := 0) (k := bs.length - 2)
            (toNat_add_neg2 (by omega) hbslt) (by omega) (by decide)
        have hstep127 : LeanLLVM.step calls tapeStagingFunction
            ⟨env145 env nw win lead1, mem, nxt, "127", some "145"⟩ =
            .jump ⟨env127 env nw win lead1, mem, nxt, "149", some "127"⟩ := by
          rw [step127 calls env mem nxt h1, if_pos hbit127]
        have hinc : phiIncoming "127" i149 = some (lit 64 0) := by decide
        have hop : evalOperand (stateAt (env127 env nw win lead1)
            ⟨env127 env nw win lead1, mem, nxt, "149", some "127"⟩) (lit 64 0)
            = some (.int 64 (0 : BitVec 64)) := evalOperand_lit_of _ 64 _
        have h70' : lookupName (env127 env nw win lead1) "%70"
            = some (.ptr fr.arena.win) := by
          simp only [env124, env145, env127, cells, lookupName]; exact h70
        have h1' : lookupName (env127 env nw win lead1) "%1"
            = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
          simp only [env124, env145, env127, cells, lookupName]; exact h1
        have hld : readBytes mem (win + ((0 : BitVec 64).signExtend 64).toNat) 1
            = some [u] := by
          rw [BitVec.signExtend_eq, hzero, Nat.add_zero]; exact hbyte
        have hposk : ((0 : BitVec 64).signExtend 64).toNat < 2 ^ 63 := by
          rw [BitVec.signExtend_eq, hzero]; decide
        obtain ⟨st, q, hlen, hpc, hmem, hpreq, h121q, h111q⟩ :=
          tail_class_path bs calls (env127 env nw win lead1) mem nxt win 0 0 u lead
            rfl hinc hop h70' hposk hld h1' hpos hsub
        refine ⟨kTailComplete bs, st, Path.append (Path.step trivial hstep124
          (Path.step trivial hstep145 (Path.step trivial hstep127 (Path.nil _)))) q,
          rfl, ?_, ?_, ?_, hpreq, h121q, h111q⟩
        · rw [Path.length_append]
          simp only [Path.length, tailBudgetB]
          omega
        · rw [if_kTailComplete_eq_if_cond bs hpos (k := 0) (u := u) hk rfl]
          exact hpc
        · exact hmem
      · have hlen3 : 3 ≤ bs.length := by omega
        by_cases hc2 : (bs.getD (bs.length - 2) 0 &&& 0xC0) = 0x80
        · -- the second byte is a continuation
          let u2 : UInt8 := bs.getD (bs.length - 2) 0
          have hbyte2 : readBytes mem (win + (bs.length - 2)) 1 = some [u2] :=
            hbyteAt _ (by omega)
          let lead2 : BitVec 8 := BitVec.ofNat 8 u2.toNat
          have hslt2 : evalICmp .slt lead2 (tlitv 8 (-64)) = 1 := by
            apply (slt_neg64_one lead2).2
            rw [hleadNat u2]
            exact (uint8_and_c0 u2).1 hc2
          have hstep127 : LeanLLVM.step calls tapeStagingFunction
              ⟨env145 env nw win lead1, mem, nxt, "127", some "145"⟩ =
              .jump ⟨env127 env nw win lead1, mem, nxt, "130", some "127"⟩ := by
            have hbit0 : evalICmp .eq (nw2 nw) (tlitv 64 0) = 0 := by
              simpa using eq_zero_of_toNat (x := nw2 nw) (m := 0) (k := bs.length - 2)
                (toNat_add_neg2 (by omega) hbslt) (by omega) (by decide)
            rw [step127 calls env mem nxt h1, if_neg]
            intro h
            rw [hbit0] at h
            exact absurd h (by decide)
          have hstep130 : LeanLLVM.step calls tapeStagingFunction
              ⟨env127 env nw win lead1, mem, nxt, "130", some "127"⟩ =
              .jump ⟨env130 env nw win lead1 lead2, mem, nxt, "134", some "130"⟩ := by
            rw [step130 calls env mem nxt h70
              (by rw [BitVec.signExtend_eq]; rw [toNat_add_neg2 (by omega) hbslt]; omega)
              (by rw [BitVec.signExtend_eq, toNat_add_neg2 (by omega) hbslt]; exact hbyte2)
              (by rfl)]
            rw [if_pos hslt2]
          by_cases hn3 : bs.length = 3
          · -- leaf E: the walk lands at `0` from `134`
            let u : UInt8 := bs.getD 0 0
            have hbyte : readBytes mem (win + 0) 1 = some [u] := hbyteAt 0 (by omega)
            let lead : BitVec 8 := BitVec.ofNat 8 u.toNat
            have hk : kTailBack bs bs.length 0 (bs.length - 1) = 0 := by
              rw [kTailBack_step1 bs hlen2 hc1, kTailBack_step2 bs hlen3 hc2]
              rw [show bs.length - 3 = 0 from by omega]
              conv_lhs => arg 2
              rw [show bs.length - 2 = (bs.length - 3) + 1 from by omega]
              rw [kTailBack_stop_zero bs (bs.length - 3) 2]
            have hsub : ((BitVec.ofNat 64 bs.length) - (0 : BitVec 64)).toNat = bs.length - 0 := by
              rw [toNat_sub_zero hbslt, Nat.sub_zero]
            have hbit134 : evalICmp .eq (nw3 nw) (tlitv 64 0) = 1 := by
              simpa using eq_one_of_toNat (x := nw3 nw) (m := 0) (k := bs.length - 3)
                (toNat_add_neg3 (by omega) hbslt) (by omega) (by decide)
            have hstep134 : LeanLLVM.step calls tapeStagingFunction
                ⟨env130 env nw win lead1 lead2, mem, nxt, "134", some "130"⟩ =
                .jump ⟨env134 env nw win lead1 lead2, mem, nxt, "149", some "134"⟩ := by
              rw [step134 calls env mem nxt h1, if_pos hbit134]
            have hinc : phiIncoming "134" i149 = some (lit 64 0) := by decide
            have hop : evalOperand (stateAt (env134 env nw win lead1 lead2)
                ⟨env134 env nw win lead1 lead2, mem, nxt, "149", some "134"⟩) (lit 64 0)
                = some (.int 64 (0 : BitVec 64)) := evalOperand_lit_of _ 64 _
            have h70' : lookupName (env134 env nw win lead1 lead2) "%70"
                = some (.ptr fr.arena.win) := by
              simp only [env124, env145, env127, env130, env134, cells, lookupName]
              exact h70
            have h1' : lookupName (env134 env nw win lead1 lead2) "%1"
                = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
              simp only [env124, env145, env127, env130, env134, cells, lookupName]
              exact h1
            have hld : readBytes mem (win + ((0 : BitVec 64).signExtend 64).toNat) 1
                = some [u] := by
              rw [BitVec.signExtend_eq, hzero, Nat.add_zero]; exact hbyte
            have hposk : ((0 : BitVec 64).signExtend 64).toNat < 2 ^ 63 := by
              rw [BitVec.signExtend_eq, hzero]; decide
            obtain ⟨st, q, hlen, hpc, hmem, hpreq, h121q, h111q⟩ :=
              tail_class_path bs calls (env134 env nw win lead1 lead2) mem nxt win 0 0 u lead
                rfl hinc hop h70' hposk hld h1' hpos hsub
            refine ⟨kTailComplete bs, st, Path.append (Path.step trivial hstep124
              (Path.step trivial hstep145 (Path.step trivial hstep127
                (Path.step trivial hstep130
                  (Path.step trivial hstep134 (Path.nil _)))))) q,
              rfl, ?_, ?_, ?_, hpreq, h121q, h111q⟩
            · rw [Path.length_append]
              simp only [Path.length, tailBudgetB]
              omega
            · rw [if_kTailComplete_eq_if_cond bs hpos (k := 0) (u := u) hk rfl]
              exact hpc
            · exact hmem
          · have hlen4 : 4 ≤ bs.length := by omega
            by_cases hc3 : (bs.getD (bs.length - 3) 0 &&& 0xC0) = 0x80
            · -- leaf G: three continuations, the landing at `n - 4` from `141`
              let u3 : UInt8 := bs.getD (bs.length - 3) 0
              have hbyte3 : readBytes mem (win + (bs.length - 3)) 1 = some [u3] :=
                hbyteAt _ (by omega)
              let lead3 : BitVec 8 := BitVec.ofNat 8 u3.toNat
              have hslt3 : evalICmp .slt lead3 (tlitv 8 (-64)) = 1 := by
                apply (slt_neg64_one lead3).2
                rw [hleadNat u3]
                exact (uint8_and_c0 u3).1 hc3
              have hstep134 : LeanLLVM.step calls tapeStagingFunction
                  ⟨env130 env nw win lead1 lead2, mem, nxt, "134", some "130"⟩ =
                  .jump ⟨env134 env nw win lead1 lead2, mem, nxt, "137", some "134"⟩ := by
                have hbit0 : evalICmp .eq (nw3 nw) (tlitv 64 0) = 0 := by
                  simpa using eq_zero_of_toNat (x := nw3 nw) (m := 0) (k := bs.length - 3)
                    (toNat_add_neg3 (by omega) hbslt) (by omega) (by decide)
                rw [step134 calls env mem nxt h1, if_neg]
                intro h
                rw [hbit0] at h
                exact absurd h (by decide)
              have hstep137 : LeanLLVM.step calls tapeStagingFunction
                  ⟨env134 env nw win lead1 lead2, mem, nxt, "137", some "134"⟩ =
                  .jump ⟨env137 env nw win window lead1 lead2 lead3, mem, nxt, "141",
                    some "137"⟩ := by
                rw [step137 calls env mem nxt h69 h1
                  (by rw [BitVec.signExtend_eq, hnwp]; omega)
                  (by
                    rw [BitVec.signExtend_eq, hnwp]
                    rw [show fr.arena.window + bs.length
                        = fr.arena.win + (bs.length - 3) from by omega]
                    exact hbyte3)
                  (by rfl)]
                rw [if_pos hslt3]
              have hstep141 : LeanLLVM.step calls tapeStagingFunction
                  ⟨env137 env nw win window lead1 lead2 lead3, mem, nxt, "141", some "137"⟩ =
                  .jump ⟨env141 env nw win window lead1 lead2 lead3, mem, nxt, "149",
                    some "141"⟩ :=
                step141 calls env mem nxt h1
              let u : UInt8 := bs.getD (bs.length - 4) 0
              have hbyte : readBytes mem (win + (bs.length - 4)) 1 = some [u] :=
                hbyteAt _ (by omega)
              let lead : BitVec 8 := BitVec.ofNat 8 u.toNat
              have hk : kTailBack bs bs.length 0 (bs.length - 1) = bs.length - 4 := by
                rw [kTailBack_step1 bs hlen2 hc1, kTailBack_step2 bs hlen3 hc2,
                  kTailBack_step3 bs hlen4 hc3]
                conv_lhs => arg 2
                rw [show bs.length - 3 = (bs.length - 4) + 1 from by omega]
                rw [kTailBack_stop4 bs hlen4]
              have hkw : (if evalICmp .eq (nw4 nw) (tlitv 64 0) = 1
                    then (0 : BitVec 64) else nw4 nw).toNat = bs.length - 4 := by
                by_cases h4 : bs.length = 4
                · have hz : (nw4 nw).toNat = 0 := by
                    rw [toNat_add_neg4 (by omega) hbslt, h4]
                  have hbit : evalICmp .eq (nw4 nw) (tlitv 64 0) = 1 :=
                    eq_one_of_toNat (x := nw4 nw) (m := 0) (k := 0) hz rfl (by decide)
                  rw [if_pos hbit]
                  rw [h4]
                  decide
                · have hz : (nw4 nw).toNat = bs.length - 4 :=
                    toNat_add_neg4 (by omega) hbslt
                  have hbit : evalICmp .eq (nw4 nw) (tlitv 64 0) = 0 :=
                    eq_zero_of_toNat (x := nw4 nw) (m := 0) (k := bs.length - 4)
                      hz (by omega) (by decide)
                  rw [if_neg (fun h => by rw [hbit] at h; exact absurd h (by decide))]
                  exact hz
              have hinc : phiIncoming "141" i149 = some (Operand.reg "%144") := by decide
              have hop : evalOperand (stateAt (env141 env nw win window lead1 lead2 lead3)
                  ⟨env141 env nw win window lead1 lead2 lead3, mem, nxt, "149", some "141"⟩)
                  (Operand.reg "%144")
                  = some (.int 64 (if evalICmp .eq (nw4 nw) (tlitv 64 0) = 1
                      then (0 : BitVec 64) else nw4 nw)) :=
                evalOperand_reg_of _ _ _ _ (by
                  simp only [env141, env137, env134, env130, env127, env145, env124,
                    cells, lookupName]; rfl)
              have h70' : lookupName (env141 env nw win window lead1 lead2 lead3) "%70"
                  = some (.ptr fr.arena.win) := by
                simp only [env141, env137, env134, env130, env127, env145, env124,
                  cells, lookupName]
                exact h70
              have h1' : lookupName (env141 env nw win window lead1 lead2 lead3) "%1"
                  = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
                simp only [env141, env137, env134, env130, env127, env145, env124,
                  cells, lookupName]
                exact h1
              have hposk : ((if evalICmp .eq (nw4 nw) (tlitv 64 0) = 1
                    then (0 : BitVec 64) else nw4 nw).signExtend 64).toNat < 2 ^ 63 := by
                rw [BitVec.signExtend_eq, hkw]; omega
              have hsub : ((BitVec.ofNat 64 bs.length) -
                    (if evalICmp .eq (nw4 nw) (tlitv 64 0) = 1
                      then (0 : BitVec 64) else nw4 nw)).toNat
                  = bs.length - (bs.length - 4) := by
                by_cases h4 : bs.length = 4
                · have hbit : evalICmp .eq (nw4 nw) (tlitv 64 0) = 1 := by
                    apply eq_one_of_toNat (x := nw4 nw) (m := 0) (k := 0)
                    · rw [toNat_add_neg4 (by omega) hbslt, h4]
                    · rfl
                    · decide
                  rw [if_pos hbit, toNat_sub_zero hbslt, h4]
                · have hbit : evalICmp .eq (nw4 nw) (tlitv 64 0) = 0 := by
                    apply eq_zero_of_toNat (x := nw4 nw) (m := 0) (k := bs.length - 4)
                    · rw [toNat_add_neg4 (by omega) hbslt]
                    · omega
                    · decide
                  rw [if_neg (fun h => by rw [hbit] at h; exact absurd h (by decide))]
                  have hnw4 : nw4 nw = BitVec.ofNat 64 (bs.length - 4) :=
                    eq_ofNat_of_toNat (toNat_add_neg4 (by omega) hbslt) (by omega)
                  rw [hnw4, toNat_sub_nw_sub (m := 4) (by omega) hbslt]
                  omega
              have hld : readBytes mem (win + ((if evalICmp .eq (nw4 nw) (tlitv 64 0) = 1
                    then (0 : BitVec 64) else nw4 nw).signExtend 64).toNat) 1
                  = some [u] := by
                rw [BitVec.signExtend_eq, hkw]
                exact hbyte
              obtain ⟨st, q, hlen, hpc, hmem, hpreq, h121q, h111q⟩ :=
                tail_class_path bs calls (env141 env nw win window lead1 lead2 lead3) mem nxt win
                  (bs.length - 4)
                  (if evalICmp .eq (nw4 nw) (tlitv 64 0) = 1
                    then (0 : BitVec 64) else nw4 nw)
                  u lead rfl hinc hop h70' hposk hld h1' (by omega) hsub
              refine ⟨kTailComplete bs, st, Path.append (Path.step trivial hstep124
                (Path.step trivial hstep145 (Path.step trivial hstep127
                  (Path.step trivial hstep130 (Path.step trivial hstep134
                    (Path.step trivial hstep137
                      (Path.step trivial hstep141 (Path.nil _)))))))) q,
                rfl, ?_, ?_, ?_, hpreq, h121q, h111q⟩
              · rw [Path.length_append]
                simp only [Path.length, tailBudgetB]
                omega
              · rw [if_kTailComplete_eq_if_cond bs hpos (k := bs.length - 4) (u := u)
                  hk rfl]
                exact hpc
              · exact hmem
            · -- leaf F: the walk stops at `n - 3` from `137`
              let u3 : UInt8 := bs.getD (bs.length - 3) 0
              have hbyte3 : readBytes mem (win + (bs.length - 3)) 1 = some [u3] :=
                hbyteAt _ (by omega)
              let lead3 : BitVec 8 := BitVec.ofNat 8 u3.toNat
              have hslt3 : evalICmp .slt lead3 (tlitv 8 (-64)) = 0 := by
                apply bv1_zero_of_ne_one
                intro h1'
                exact hc3 ((uint8_and_c0 u3).2 (by
                  rw [← hleadNat u3]
                  exact (slt_neg64_one lead3).1 h1'))
              have hstep134 : LeanLLVM.step calls tapeStagingFunction
                  ⟨env130 env nw win lead1 lead2, mem, nxt, "134", some "130"⟩ =
                  .jump ⟨env134 env nw win lead1 lead2, mem, nxt, "137", some "134"⟩ := by
                have hbit0 : evalICmp .eq (nw3 nw) (tlitv 64 0) = 0 := by
                  simpa using eq_zero_of_toNat (x := nw3 nw) (m := 0) (k := bs.length - 3)
                    (toNat_add_neg3 (by omega) hbslt) (by omega) (by decide)
                rw [step134 calls env mem nxt h1, if_neg]
                intro h
                rw [hbit0] at h
                exact absurd h (by decide)
              have hstep137 : LeanLLVM.step calls tapeStagingFunction
                  ⟨env134 env nw win lead1 lead2, mem, nxt, "137", some "134"⟩ =
                  .jump ⟨env137 env nw win window lead1 lead2 lead3, mem, nxt, "149",
                    some "137"⟩ := by
                rw [step137 calls env mem nxt h69 h1
                  (by rw [BitVec.signExtend_eq, hnwp]; omega)
                  (by
                    rw [BitVec.signExtend_eq, hnwp]
                    rw [show fr.arena.window + bs.length
                        = fr.arena.win + (bs.length - 3) from by omega]
                    exact hbyte3)
                  (by rfl)]
                rw [if_neg]
                intro h
                rw [hslt3] at h
                exact absurd h (by decide)
              have hk : kTailBack bs bs.length 0 (bs.length - 1) = bs.length - 3 := by
                rw [kTailBack_step1 bs hlen2 hc1, kTailBack_step2 bs hlen3 hc2]
                conv_lhs => arg 2
                rw [show bs.length - 2 = (bs.length - 3) + 1 from by omega]
                rw [kTailBack_stop3 bs hlen3 hc3]
              have hkw : (nw3 nw).toNat = bs.length - 3 := toNat_add_neg3 (by omega) hbslt
              have hinc : phiIncoming "137" i149 = some (Operand.reg "%135") := by decide
              have hop : evalOperand (stateAt (env137 env nw win window lead1 lead2 lead3)
                  ⟨env137 env nw win window lead1 lead2 lead3, mem, nxt, "149", some "137"⟩)
                  (Operand.reg "%135") = some (.int 64 (nw3 nw)) :=
                evalOperand_reg_of _ _ _ _ (by
                  simp only [env137, env134, env130, env127, env145, env124, cells,
                    lookupName]; rfl)
              have h70' : lookupName (env137 env nw win window lead1 lead2 lead3) "%70"
                  = some (.ptr fr.arena.win) := by
                simp only [env137, env134, env130, env127, env145, env124, cells,
                  lookupName]
                exact h70
              have h1' : lookupName (env137 env nw win window lead1 lead2 lead3) "%1"
                  = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
                simp only [env137, env134, env130, env127, env145, env124, cells,
                  lookupName]
                exact h1
              have hposk : ((nw3 nw).signExtend 64).toNat < 2 ^ 63 := by
                rw [BitVec.signExtend_eq, hkw]; omega
              have hsub : ((BitVec.ofNat 64 bs.length) - nw3 nw).toNat
                  = bs.length - (bs.length - 3) := by
                rw [eq_ofNat_of_toNat hkw (by omega)]
                rw [toNat_sub_nw_sub (m := 3) (by omega) hbslt]
                omega
              have hld : readBytes mem (win + ((nw3 nw).signExtend 64).toNat) 1
                  = some [u3] := by
                rw [BitVec.signExtend_eq, hkw]
                exact hbyte3
              obtain ⟨st, q, hlen, hpc, hmem, hpreq, h121q, h111q⟩ :=
                tail_class_path bs calls (env137 env nw win window lead1 lead2 lead3) mem nxt win
                  (bs.length - 3) (nw3 nw) u3 lead3 rfl hinc hop h70' hposk hld h1'
                  (by omega) hsub
              refine ⟨kTailComplete bs, st, Path.append (Path.step trivial hstep124
                (Path.step trivial hstep145 (Path.step trivial hstep127
                  (Path.step trivial hstep130 (Path.step trivial hstep134
                    (Path.step trivial hstep137 (Path.nil _))))))) q,
                rfl, ?_, ?_, ?_, hpreq, h121q, h111q⟩
              · rw [Path.length_append]
                simp only [Path.length, tailBudgetB]
                omega
              · rw [if_kTailComplete_eq_if_cond bs hpos (k := bs.length - 3) (u := u3)
                  hk rfl]
                exact hpc
              · exact hmem
        · -- leaf D: the walk stops at `n - 2` from `130`
          let u2 : UInt8 := bs.getD (bs.length - 2) 0
          have hbyte2 : readBytes mem (win + (bs.length - 2)) 1 = some [u2] :=
            hbyteAt _ (by omega)
          let lead2 : BitVec 8 := BitVec.ofNat 8 u2.toNat
          have hslt2 : evalICmp .slt lead2 (tlitv 8 (-64)) = 0 := by
            apply bv1_zero_of_ne_one
            intro h1'
            exact hc2 ((uint8_and_c0 u2).2 (by
              rw [← hleadNat u2]
              exact (slt_neg64_one lead2).1 h1'))
          have hstep127 : LeanLLVM.step calls tapeStagingFunction
              ⟨env145 env nw win lead1, mem, nxt, "127", some "145"⟩ =
              .jump ⟨env127 env nw win lead1, mem, nxt, "130", some "127"⟩ := by
            have hbit0 : evalICmp .eq (nw2 nw) (tlitv 64 0) = 0 := by
              simpa using eq_zero_of_toNat (x := nw2 nw) (m := 0) (k := bs.length - 2)
                (toNat_add_neg2 (by omega) hbslt) (by omega) (by decide)
            rw [step127 calls env mem nxt h1, if_neg]
            intro h
            rw [hbit0] at h
            exact absurd h (by decide)
          have hstep130 : LeanLLVM.step calls tapeStagingFunction
              ⟨env127 env nw win lead1, mem, nxt, "130", some "127"⟩ =
              .jump ⟨env130 env nw win lead1 lead2, mem, nxt, "149", some "130"⟩ := by
            rw [step130 calls env mem nxt h70
              (by rw [BitVec.signExtend_eq]; rw [toNat_add_neg2 (by omega) hbslt]; omega)
              (by rw [BitVec.signExtend_eq, toNat_add_neg2 (by omega) hbslt]; exact hbyte2)
              (by rfl)]
            rw [if_neg]
            intro h
            rw [hslt2] at h
            exact absurd h (by decide)
          have hk : kTailBack bs bs.length 0 (bs.length - 1) = bs.length - 2 := by
            rw [kTailBack_step1 bs hlen2 hc1]
            conv_lhs => arg 2
            rw [show bs.length - 1 = (bs.length - 2) + 1 from by omega]
            rw [kTailBack_stop2 bs hlen2 hc2]
          have hkw : (nw2 nw).toNat = bs.length - 2 := toNat_add_neg2 (by omega) hbslt
          have hinc : phiIncoming "130" i149 = some (Operand.reg "%128") := by decide
          have hop : evalOperand (stateAt (env130 env nw win lead1 lead2)
              ⟨env130 env nw win lead1 lead2, mem, nxt, "149", some "130"⟩)
              (Operand.reg "%128") = some (.int 64 (nw2 nw)) :=
            evalOperand_reg_of _ _ _ _ (by
              simp only [env130, env127, env145, env124, cells, lookupName]; rfl)
          have h70' : lookupName (env130 env nw win lead1 lead2) "%70"
              = some (.ptr fr.arena.win) := by
            simp only [env130, env127, env145, env124, cells, lookupName]
            exact h70
          have h1' : lookupName (env130 env nw win lead1 lead2) "%1"
              = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
            simp only [env130, env127, env145, env124, cells, lookupName]
            exact h1
          have hposk : ((nw2 nw).signExtend 64).toNat < 2 ^ 63 := by
            rw [BitVec.signExtend_eq, hkw]; omega
          have hsub : ((BitVec.ofNat 64 bs.length) - nw2 nw).toNat
              = bs.length - (bs.length - 2) := by
            rw [eq_ofNat_of_toNat hkw (by omega)]
            rw [toNat_sub_nw_sub (m := 2) (by omega) hbslt]
            omega
          have hld : readBytes mem (win + ((nw2 nw).signExtend 64).toNat) 1
              = some [u2] := by
            rw [BitVec.signExtend_eq, hkw]; exact hbyte2
          obtain ⟨st, q, hlen, hpc, hmem, hpreq, h121q, h111q⟩ :=
            tail_class_path bs calls (env130 env nw win lead1 lead2) mem nxt win
              (bs.length - 2) (nw2 nw) u2 lead2 rfl hinc hop h70' hposk hld h1'
              (by omega) hsub
          refine ⟨kTailComplete bs, st, Path.append (Path.step trivial hstep124
            (Path.step trivial hstep145 (Path.step trivial hstep127
              (Path.step trivial hstep130 (Path.nil _))))) q, rfl, ?_, ?_, ?_, hpreq, h121q, h111q⟩
          · rw [Path.length_append]
            simp only [Path.length, tailBudgetB]
            omega
          · rw [if_kTailComplete_eq_if_cond bs hpos (k := bs.length - 2) (u := u2)
              hk rfl]
            exact hpc
          · exact hmem
    · -- leaf B: the walk stops at `n - 1` from `145`
      let u1 : UInt8 := bs.getD (bs.length - 1) 0
      have hbyte1 : readBytes mem (win + (bs.length - 1)) 1 = some [u1] :=
        hbyteAt _ (by omega)
      let lead1 : BitVec 8 := BitVec.ofNat 8 u1.toNat
      have hslt0 : evalICmp .slt lead1 (tlitv 8 (-64)) = 0 := by
        apply bv1_zero_of_ne_one
        intro h1'
        exact hc1 ((uint8_and_c0 u1).2 (by
          rw [← hleadNat u1]
          exact (slt_neg64_one lead1).1 h1'))
      have hstep124 : LeanLLVM.step calls tapeStagingFunction
          ⟨env, mem, nxt, "124", some "120"⟩ =
          .jump ⟨env124 env nw, mem, nxt, "145", some "124"⟩ := by
        have hbit0 : evalICmp .eq (nw1 nw) (tlitv 64 0) = 0 := by
          simpa using eq_zero_of_toNat (x := nw1 nw) (m := 0) (k := bs.length - 1)
            (toNat_add_neg1 (by omega) hbslt) (by omega) (by decide)
        rw [step124 calls env mem nxt h1, if_neg]
        intro h
        rw [hbit0] at h
        exact absurd h (by decide)
      have hstep145 : LeanLLVM.step calls tapeStagingFunction
          ⟨env124 env nw, mem, nxt, "145", some "124"⟩ =
          .jump ⟨env145 env nw win lead1, mem, nxt, "149", some "145"⟩ := by
        rw [step145 calls env mem nxt h70
          (by rw [BitVec.signExtend_eq]; rw [toNat_add_neg1 (by omega) hbslt]; omega)
          (by rw [BitVec.signExtend_eq, toNat_add_neg1 (by omega) hbslt]; exact hbyte1)
          (by rfl)]
        rw [if_neg]
        intro h
        rw [hslt0] at h
        exact absurd h (by decide)
      have hk : kTailBack bs bs.length 0 (bs.length - 1) = bs.length - 1 := by
        rw [show bs.length = (bs.length - 1) + 1 from by omega]
        rw [show (bs.length - 1) + 1 - 1 = bs.length - 1 from by omega]
        rw [kTailBack_stop bs (bs.length - 1) 0 (bs.length - 1)
          (by rintro ⟨-, h, -⟩; exact hc1 h)]
      have hkw : (nw1 nw).toNat = bs.length - 1 := toNat_add_neg1 (by omega) hbslt
      have hinc : phiIncoming "145" i149 = some (Operand.reg "%125") := by decide
      have hop : evalOperand (stateAt (env145 env nw win lead1)
          ⟨env145 env nw win lead1, mem, nxt, "149", some "145"⟩)
          (Operand.reg "%125") = some (.int 64 (nw1 nw)) :=
        evalOperand_reg_of _ _ _ _ (by
          simp only [env145, env124, cells, lookupName]; rfl)
      have h70' : lookupName (env145 env nw win lead1) "%70"
          = some (.ptr fr.arena.win) := by
        simp only [env145, env124, cells, lookupName]; exact h70
      have h1' : lookupName (env145 env nw win lead1) "%1"
          = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
        simp only [env145, env124, cells, lookupName]; exact h1
      have hposk : ((nw1 nw).signExtend 64).toNat < 2 ^ 63 := by
        rw [BitVec.signExtend_eq, hkw]; omega
      have hsub : ((BitVec.ofNat 64 bs.length) - nw1 nw).toNat
          = bs.length - (bs.length - 1) := by
        rw [eq_ofNat_of_toNat hkw (by omega)]
        rw [toNat_sub_nw_sub (m := 1) (by omega) hbslt]
        omega
      have hld : readBytes mem (win + ((nw1 nw).signExtend 64).toNat) 1
          = some [u1] := by
        rw [BitVec.signExtend_eq, hkw]; exact hbyte1
      obtain ⟨st, q, hlen, hpc, hmem, hpreq, h121q, h111q⟩ :=
        tail_class_path bs calls (env145 env nw win lead1) mem nxt win
          (bs.length - 1) (nw1 nw) u1 lead1 rfl hinc hop h70' hposk hld h1'
          (by omega) hsub
      refine ⟨kTailComplete bs, st, Path.append (Path.step trivial hstep124
        (Path.step trivial hstep145 (Path.nil _))) q, rfl, ?_, ?_, ?_, hpreq, h121q, h111q⟩
      · rw [Path.length_append]
        simp only [Path.length, tailBudgetB]
        omega
      · rw [if_kTailComplete_eq_if_cond bs hpos (k := bs.length - 1) (u := u1) hk rfl]
        exact hpc
      · exact hmem

/-- **The tail row** (the frozen statement): the tail check reaches `168`/`167`
as `kTailComplete` says, memory unchanged. -/
theorem staging_tail_branch (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem} (env : Env) (nxt : Nat)
    (hwin : readBytes mem fr.arena.win (64 * blocksOf bs.length) = some (padded bs))
    (hpos : 0 < bs.length)
    (hlimit : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h70 : lookupName env "%70" = some (.ptr fr.arena.win))
    (h69 : lookupName env "%69" = some (.ptr fr.arena.window)) :
    ∃ (b : Bool) (st : State)
      (p : Path (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        ⟨env, mem, nxt, "124", some "120"⟩ st),
      b = kTailComplete bs ∧ p.length ≤ tailBudgetB bs.length ∧
      st.pc = (if b then "168" else "167") ∧ st.mem = mem := by
  obtain ⟨b, st, p, hb, hlen, hpc, hmem, -, -, -⟩ :=
    staging_tail_branch_to_prefilter l bs env nxt hwin hpos hlimit h1 h70 h69
  exact ⟨b, st, p, hb, hlen, hpc, hmem⟩

/-! ### The witnesses

The plan's two model facts are `[0xE2, 0x82]` and `"A"`'s three bytes.  The
first is a tail-incomplete document at block `124`'s input; under the gate's
zero padding after the truncated three-byte lead its accumulated stage is *not*
clean, so in the composed gate the UTF-8 call refuses at block `120` and `124`
is never reached — its `124` instance still exercises the walk's refusal, but
it is not the composed gate's non-vacuity control.  That control is
`wTailFalseFull := 62 × 0x41 then 0xE2, 0x82` (n = 64): the last block ends
exactly at the truncated lead with no padding after it, so the stage is clean
(`klStage … 64 true = 0`) and the tail check alone refuses
(`kTailComplete = false`).  `"A"`'s three bytes have a complete final character,
so the walk accepts.  All three instantiate `staging_tail_branch` at a concrete
frame. -/

private def bytesFrom (a : Nat) (vs : List UInt8) : Mem :=
  (List.range vs.length).map (fun j => (a + j, vs.getD j 0))

private def wTailFalse : List UInt8 := [0xE2, 0x82]

private def wTailTrue : List UInt8 := [0x22, 0x41, 0x22]

/-- The composed gate's non-vacuity control: a stage-clean document whose final
character is an incomplete three-byte sequence. -/
private def wTailFalseFull : List UInt8 := List.replicate 62 0x41 ++ [0xE2, 0x82]

private def arFalse : StageArena wTailFalse 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1922, win := 1925,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def frFalse : StageFrame Limits.default wTailFalse :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := arFalse }

private def mFalse : Mem := bytesFrom 1925 (padded wTailFalse)

private def eFalse : Env :=
  [("%1", Value.int 64 (BitVec.ofNat 64 wTailFalse.length)),
   ("%70", Value.ptr 1925), ("%69", Value.ptr 1922)]

private def arTrue : StageArena wTailTrue 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def frTrue : StageFrame Limits.default wTailTrue :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := arTrue }

private def mTrue : Mem := bytesFrom 1926 (padded wTailTrue)

private def eTrue : Env :=
  [("%1", Value.int 64 (BitVec.ofNat 64 wTailTrue.length)),
   ("%70", Value.ptr 1926), ("%69", Value.ptr 1923)]

private def arFalseFull : StageArena wTailFalseFull 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1984, win := 1987,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def frFalseFull : StageFrame Limits.default wTailFalseFull :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := arFalseFull }

private def mFalseFull : Mem := bytesFrom 1987 (padded wTailFalseFull)

private def eFalseFull : Env :=
  [("%1", Value.int 64 (BitVec.ofNat 64 wTailFalseFull.length)),
   ("%70", Value.ptr 1987), ("%69", Value.ptr 1984)]

/-- The model refuses `[0xE2, 0x82]` at `124`: the walk lands at the truncated
lead and the suffix is too short for it. -/
example : kTailComplete wTailFalse = false := by decide

/-- The model accepts `"A"`. -/
example : kTailComplete wTailTrue = true := by decide

/-- The whole-block control is clean at the gate's stage. -/
example : klStage wTailFalseFull 64 true = 0 := by decide

/-- The whole-block control is tail-incomplete. -/
example : kTailComplete wTailFalseFull = false := by decide

/-- The false arm: the run from `124` reaches the refusal `167`. -/
example :
    ∃ (st : State)
      (p : Path (stageCallsUtf8 frFalse.base frFalse.arena.win) tapeStagingFunction
        (fun _ => True) ⟨eFalse, mFalse, 0, "124", some "120"⟩ st),
      p.length ≤ tailBudgetB wTailFalse.length ∧ st.pc = "167" ∧ st.mem = mFalse := by
  obtain ⟨b, st, p, hb, hlen, hpc, hmem⟩ :=
    staging_tail_branch Limits.default wTailFalse (fr := frFalse) (mem := mFalse) eFalse 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf : kTailComplete wTailFalse = false := by decide
  rw [hb, hf] at hpc
  exact ⟨st, p, hlen, hpc, hmem⟩

/-- The whole-block control: the run from `124` reaches the refusal `167`. -/
example :
    ∃ (st : State)
      (p : Path (stageCallsUtf8 frFalseFull.base frFalseFull.arena.win)
        tapeStagingFunction (fun _ => True)
        ⟨eFalseFull, mFalseFull, 0, "124", some "120"⟩ st),
      p.length ≤ tailBudgetB wTailFalseFull.length ∧ st.pc = "167" ∧
        st.mem = mFalseFull := by
  obtain ⟨b, st, p, hb, hlen, hpc, hmem⟩ :=
    staging_tail_branch Limits.default wTailFalseFull (fr := frFalseFull) (mem := mFalseFull)
      eFalseFull 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf : kTailComplete wTailFalseFull = false := by decide
  rw [hb, hf] at hpc
  exact ⟨st, p, hlen, hpc, hmem⟩

/-- The true arm: the run from `124` reaches the writer entry `168`. -/
example :
    ∃ (st : State)
      (p : Path (stageCallsUtf8 frTrue.base frTrue.arena.win) tapeStagingFunction
        (fun _ => True) ⟨eTrue, mTrue, 0, "124", some "120"⟩ st),
      p.length ≤ tailBudgetB wTailTrue.length ∧ st.pc = "168" ∧ st.mem = mTrue := by
  obtain ⟨b, st, p, hb, hlen, hpc, hmem⟩ :=
    staging_tail_branch Limits.default wTailTrue (fr := frTrue) (mem := mTrue) eTrue 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht : kTailComplete wTailTrue = true := by decide
  rw [hb, ht] at hpc
  exact ⟨st, p, hlen, hpc, hmem⟩

/-! ### Axiom pins -/

#print axioms staging_tail_branch -- expected: [propext, Classical.choice, Quot.sound]
#print axioms staging_tail_branch_to_prefilter -- expected: [propext, Classical.choice, Quot.sound]
#print axioms tail_class_path -- expected: [propext, Classical.choice, Quot.sound]
#print axioms kTailComplete_eq
#print axioms if_kTailComplete_eq_if_cond

end LeanLLVM.Refinement.JsonTapeStaging
