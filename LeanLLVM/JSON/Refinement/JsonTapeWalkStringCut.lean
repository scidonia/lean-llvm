/-
The first cutpoint slice of the optimized flat walk: the `.stringValue` path.

`kernel/json/tape_flat_walk.c` was compiled at the pinned capture
(`20261203T123211Z-Np4kF3`) and its IR is `ir/tape_flat_walk_nopol.ll`.  The
whole function is outside the reader's fragment — it carries `switch`
terminators and call attribute-group references — but the path this module
proves is not: blocks 160, 167 and 198 of
`@leanllvm_json_walk_flat_nopol`, read verbatim, are straight-line `add`,
`getelementptr`, `load`, `zext`, `icmp`, `shl`, `xor`, `or` and `store`
instructions.  `probes/install/ir/tape-flat-walk-string-cut.ll` carries those three blocks
verbatim with the captured module header (the `define` line drops parameter
attributes and the function attribute group, which the reader refuses); the
`#guard` below checks that the tree's parser reads that text to the AST the
theorem is stated over.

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
  `sp` and `frame` and not the stack array's contents.

The record-word arithmetic (`tag | start << 4 | stop << 34`) is proved here for
every cursor below `2 ^ 30`, and the memory obligation is the exact store: the
eight bytes at `o + 8 * |out|` and nothing else.
-/
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonTapeValuePhase
import LeanLLVM.JSON.Refinement.JsonTapeStringPhase
import LeanLLVM.Refinement.BlockEval
import LeanLLVM.Refinement.BitLanes

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement.JsonTapeWalkStringCut

open LeanLLVM
open LeanLLVM.Refinement
open LeanLLVM.JSON
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.BlockEval

/-! ### The fixture and its AST -/

/-- The extracted slice text, pinned in the module by `include_str`. -/
def walkStringCutSrc : String :=
  include_str "../../../probes/install/ir/tape-flat-walk-string-cut.ll"

/-- A register operand. -/
abbrev rg (s : String) : Operand := .reg s

/-- An integer literal of width 64. -/
abbrev lit64 (n : Nat) : Operand := .imm (.int 64 (BitVec.ofNat 64 n))

/-- Block 160: the `value` switch's quote case.  Reads the next entry `ep[k]`,
tests it against `n`, and branches to the string arm. -/
def block160 : Block :=
  { name := "160",
    instrs := [
      .binop "%161" .add 64 (rg "%49") (lit64 2),
      .gep "%162" (.int 32) (rg "%3") (rg "%48"),
      .load "%163" (.int 32) (rg "%162"),
      .zext "%164" 32 64 (rg "%163"),
      .icmp "%165" .ugt 64 (rg "%2") (rg "%164")],
    term := .condbr (rg "%165") "167" "166" }

/-- Block 167: close is below the document, so the body span is
`[p + 1, close)`; the escape cursor `%19` is loaded and tested against the
escape-list length `%5`. -/
def block167 : Block :=
  { name := "167",
    instrs := [
      .binop "%168" .xor 64 (rg "%46") (.imm (.int 64 (BitVec.ofNat 64 (2 ^ 64 - 1)))),
      .binop "%169" .add 64 (rg "%164") (rg "%168"),
      .binop "%170" .add 64 (rg "%46") (lit64 1),
      .load "%171" (.int 64) (rg "%19"),
      .icmp "%172" .ult 64 (rg "%171") (rg "%5")],
    term := .condbr (rg "%172") "173" "198" }

/-- Block 198: write the string record `recWord 10 p (close + 1)` at the next
record slot and jump to the `after_value` block. -/
def block198 : Block :=
  { name := "198",
    instrs := [
      .binop "%199" .shl 64 (rg "%170") (lit64 4),
      .binop "%200" .add 64 (rg "%199") (.imm (.int 64 (BitVec.ofNat 64 (2 ^ 64 - 6)))),
      .binop "%201" .shl 64 (rg "%164") (lit64 34),
      .binop "%202" .add 64 (rg "%201") (lit64 17179869184),
      .binop "%203" .or 64 (rg "%202") (rg "%200"),
      .gep "%204" (.int 64) (rg "%9") (rg "%52"),
      .store (.int 64) (rg "%203") (rg "%204"),
      .binop "%205" .add 64 (rg "%52") (lit64 1)],
    term := .br "280" }

/-- The slice's function: the captured name, ABI and the three blocks reached
from a synthetic entry. -/
def walkStringCutFunction : Function :=
  { name := "leanllvm_json_walk_flat_nopol",
    retTy := .int 32,
    params := [("%0", .ptr), ("%1", .ptr), ("%2", .int 64), ("%3", .ptr),
               ("%4", .ptr), ("%5", .int 64), ("%6", .int 32), ("%7", .ptr),
               ("%8", .ptr), ("%9", .ptr), ("%10", .ptr), ("%11", .ptr),
               ("%12", .ptr), ("%13", .ptr)],
    blocks := [
      { name := "entry", instrs := [], term := .br "160" },
      block160, block167, block198] }

/- The fixture parses to exactly the AST above. -/
#guard
  match parseModule walkStringCutSrc with
  | .ok m => m.functions = [walkStringCutFunction]
  | .error _ => false

/-! ### Record-word arithmetic

The IR computes `((close << 34) + 2 ^ 34) | (((p + 1) << 4) + (2 ^ 64 - 6))`,
which is `recWord 10 p (close + 1)` read as `BitVec 64` when the fields fit. -/

/-- A value below `2 ^ k` and a multiple of `2 ^ k` are `&&&`-disjoint. -/
theorem and_eq_zero_lt (a m k : Nat) (ha : a < 2 ^ k) (hm : m % 2 ^ k = 0) :
    a &&& m = 0 := by
  have ha' : a &&& (2 ^ k - 1) = a := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
  calc a &&& m = (a &&& (2 ^ k - 1)) &&& m := by rw [ha']
    _ = a &&& ((2 ^ k - 1) &&& m) := Nat.and_assoc a (2 ^ k - 1) m
    _ = a &&& (m &&& (2 ^ k - 1)) := by rw [Nat.and_comm (2 ^ k - 1) m]
    _ = a &&& (m % 2 ^ k) := by rw [Nat.and_two_pow_sub_one_eq_mod]
    _ = 0 := by rw [hm, Nat.and_zero]

/-- The low field: `(p + 1) << 4 - 6` is `p * 16 + 10` for a cursor that fits. -/
theorem low_field (p : Nat) (hp : p + 1 < 2 ^ 30) :
    (((BitVec.ofNat 64 (p + 1)) <<< 4) + (BitVec.ofNat 64 (2 ^ 64 - 6)) : BitVec 64)
      = BitVec.ofNat 64 (p * 16 + 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  omega

/-- The high field: `close << 34 + 2 ^ 34` is `(close + 1) << 34`. -/
theorem high_field (c : Nat) (hc : c + 1 < 2 ^ 30) :
    (((BitVec.ofNat 64 c) <<< 34) + (BitVec.ofNat 64 (2 ^ 34)) : BitVec 64)
      = BitVec.ofNat 64 ((c + 1) * 2 ^ 34) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  omega

 /-- The three fields as block 198 assembles them. -/
def recBits (c p1 : BitVec 64) : BitVec 64 :=
  ((c <<< 34) + (BitVec.ofNat 64 (2 ^ 34)))
    ||| ((p1 <<< 4) + (BitVec.ofNat 64 (2 ^ 64 - 6)))

/-- The eight bytes the record store writes. -/
def recFinal (c p1 : BitVec 64) : List UInt8 := natToBytes (recBits c p1).toNat 8

/-- **The record word the IR builds is the model's `recWord`.** -/
theorem word_eq (p c : Nat) (hp : p + 1 < 2 ^ 30) (hc : c + 1 < 2 ^ 30) :
    (recBits (BitVec.ofNat 64 c) (BitVec.ofNat 64 (p + 1))).toNat
    = (LeanLLVM.Refinement.recWord 10 p (c + 1)).toNat := by
  unfold recBits
  rw [high_field c hc, low_field p hp, ← BitVec.ofNat_or, BitVec.toNat_ofNat]
  have hdisj : (p * 16 + 10) &&& ((c + 1) * 2 ^ 34) = 0 := by
    apply and_eq_zero_lt (k := 34)
    · have h34 : (2 : Nat) ^ 34 = 17179869184 := by decide
      omega
    · rw [Nat.mul_mod_left]
  rw [Nat.or_comm, Nat.lor_eq_add_of_and_eq_zero _ _ hdisj]
  have hrec := LeanLLVM.JSON.enc_toNat (tag := 10) (start := p) (stop := c + 1)
    (by decide) (by omega) (by omega)
  unfold LeanLLVM.Refinement.recWord
  rw [hrec]
  rw [show p * 16 + 10 + (c + 1) * 2 ^ 34 = 10 + p * 2 ^ 4 + (c + 1) * 2 ^ 34 by omega]
  exact Nat.mod_eq_of_lt (by
    have h34 : (2 : Nat) ^ 34 = 17179869184 := by decide
    have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
    omega)

 /- A concrete record: the model's `recWord 10 10 10` is the IR's three-field
word for cursor 10 and close 9.  This is a regression check on the arithmetic,
not the general lemma above. -/
#guard (recBits (BitVec.ofNat 64 9) (BitVec.ofNat 64 11)).toNat
  = (LeanLLVM.Refinement.recWord 10 10 10).toNat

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
    (k49 : BitVec 64) (epA : Nat) (k64 : BitVec 64) (n64 close64 : BitVec 64)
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


/-! ### Frame and value helpers -/

/-- A `readBytes` entirely above a write region is unchanged. -/
theorem readBytes_writeBytes_above (m : Mem) (bs : List UInt8) :
    ∀ (n addr start : Nat), start + bs.length ≤ addr →
      readBytes (writeBytes m start bs) addr n = readBytes m addr n
  | 0, _, _, _ => by simp only [readBytes]
  | n + 1, addr, start, h => by
      simp only [readBytes]
      rw [readByte_writeBytes_above m bs (by omega)]
      cases hr : readByte m addr with
      | none => rfl
      | some b =>
          rw [readBytes_writeBytes_above m bs n (addr + 1) start (by omega)]

/-- A `readBytes` outside a write region is unchanged, on either side. -/
theorem readBytes_writeBytes_outside (m : Mem) (bs : List UInt8) (n addr start : Nat)
    (h : addr + n ≤ start ∨ start + bs.length ≤ addr) :
    readBytes (writeBytes m start bs) addr n = readBytes m addr n := by
  rcases h with h | h
  · exact readBytes_writeBytes_below m bs n addr start h
  · exact readBytes_writeBytes_above m bs n addr start h

/-- `icmp ugt` on two `2 ^ 64`-bounded naturals is the expected one-bit value. -/
theorem evalICmp_ugt_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b < a) :
    evalICmp .ugt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 1 := by
  simp only [evalICmp, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, decide_eq_true h]
  rfl

/-- `icmp ult` on two `2 ^ 64`-bounded naturals is clear when the order fails. -/
theorem evalICmp_ult_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ¬ a < b) :
    evalICmp .ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 0 := by
  simp only [evalICmp, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, decide_eq_false h]
  rfl

/-- The next record count, as the IR adds it. -/
theorem ofNat_add_one (m : Nat) (hm : m + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 m : BitVec 64) + 1 = BitVec.ofNat 64 (m + 1) := by
  change BitVec.ofNat 64 m + BitVec.ofNat 64 1 = BitVec.ofNat 64 (m + 1)
  rw [← BitVec.ofNat_add]

/-- A `getD` past the end of an appended singleton is the appended value. -/
theorem getD_append_singleton (ws : List UInt64) (x : UInt64) :
    (ws ++ [x]).getD ws.length 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

/-- The record buffer, in emission order: slot `j` holds `ws[j]`. -/
def RecordsAt (m : Mem) (o : Nat) (ws : List UInt64) : Prop :=
  ∀ j, j < ws.length →
    readBytes m (o + 8 * j) 8 = some (natToBytes (ws.getD j 0).toNat 8)

/-- Appending one record at the next slot preserves the prefix and writes the
new slot. -/
theorem RecordsAt_append (m : Mem) (o : Nat) (ws : List UInt64) (x : UInt64)
    (h : RecordsAt m o ws) :
    RecordsAt (writeBytes m (o + 8 * ws.length) (natToBytes x.toNat 8)) o (ws ++ [x]) := by
  intro j hj
  by_cases hlt : j < ws.length
  · have hmem := h j hlt
    have hlen : (natToBytes x.toNat 8).length = 8 := natToBytes_length _ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    have hmem' : readBytes m (o + 8 * j) 8 =
        some (natToBytes ((ws[j]?).getD 0).toNat 8) := by
      simpa [List.getD_eq_getElem?_getD] using hmem
    rw [readBytes_writeBytes_below m (natToBytes x.toNat 8) 8 (o + 8 * j)
      (o + 8 * ws.length) (by omega)]
    exact hmem'
  · have hje : j = ws.length := by
      have := List.length_append .. ▸ hj
      simp at this
      omega
    subst hje
    rw [getD_append_singleton]
    rw [show (8 : Nat) = (natToBytes x.toNat 8).length from (natToBytes_length _ _).symm]
    exact readBytes_writeBytes_same m (natToBytes x.toNat 8)

/-! ### The local simulation relation -/

/-- The slice's relation, at either end.  `kReg` is the register holding the
entry index: `%48` at the string cutpoint, `%161` (block 160's `k - 1 + 2`) at
the `after_value` cutpoint; `countReg` is the register holding the record count:
`%52` there, `%205` (block 198's `%52 + 1`) here.  The entry array is related at
every index, and the escape cursor is fixed at or past its end.

The phase is not a field: each cutpoint is a block, and `stringValue_cutpoint`
states the model's `.stringValue → .afterValue` transition beside the IR's
block 160 → block 280 run.  The container stack array is not related either: a
string step reads and writes none of it, so only `sp` and `frame` are carried. -/
structure SimAt (s : State) (n : Nat) (ep : List Nat) (epA : Nat)
    (xslot : Nat) (xj nxp : Nat) (w : WSt) (o : Nat) (kReg countReg : String) : Prop where
  /-- The cursor. -/
  hp : lookupName s.env "%46" = some (.int 64 (BitVec.ofNat 64 w.p))
  /-- The entry index: `%48` at the string cutpoint, `%161` at `after_value`. -/
  hk : lookupName s.env kReg = some (.int 64 (BitVec.ofNat 64 w.k))
  /-- The depth. -/
  hsp : lookupName s.env "%50" = some (.int 32 (BitVec.ofNat 32 w.sp))
  /-- The frame kind. -/
  hframe : lookupName s.env "%51" = some (.int 8 (BitVec.ofNat 8 w.frame))
  /-- The document length. -/
  hn : lookupName s.env "%2" = some (.int 64 (BitVec.ofNat 64 n))
  /-- The entry array's base. -/
  hep : lookupName s.env "%3" = some (.ptr epA)
  /-- Every entry the staged stream can name is readable at its slot. -/
  hepMem : ∀ j, j ≤ ep.length →
    readBytes s.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4)
  /-- The escape cursor's slot. -/
  h19 : lookupName s.env "%19" = some (.ptr xslot)
  /-- The escape-list length. -/
  h5 : lookupName s.env "%5" = some (.int 64 (BitVec.ofNat 64 nxp))
  /-- The escape cursor is exhausted at or past the list's end. -/
  hxjMem : readBytes s.mem xslot 8 = some (natToBytes xj 8)
  hxjGe : nxp ≤ xj
  /-- The record buffer's base. -/
  h9 : lookupName s.env "%9" = some (.ptr o)
  /-- The record count register. -/
  hcount : lookupName s.env countReg = some (.int 64 (BitVec.ofNat 64 w.out.length))
  /-- The records already written, in emission order. -/
  hbuf : RecordsAt s.mem o w.out.reverse


/-! ### Helpers for the cutpoint statement -/

theorem toNat_ofNat64 {m : Nat} (h : m < 2 ^ 64) : (BitVec.ofNat 64 m).toNat = m := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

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

/-- One control step from a block's position, at the block's own definition. -/
theorem step_at {calls : Calls} {f : Function} {s s' : State} {b : Block}
    (hpc : s.pc = b.name) (hfind : f.findBlock b.name = some b)
    (hbody : denoteCode calls b.instrs s = some s') :
    LeanLLVM.step calls f s = execTerm s' b.term := by
  simp only [LeanLLVM.step]
  rw [hpc]
  simp [hfind, hbody]

theorem findBlock160 :
    walkStringCutFunction.findBlock "160" = some block160 := by
  decide

theorem findBlock167 :
    walkStringCutFunction.findBlock "167" = some block167 := by
  decide

theorem findBlock198 :
    walkStringCutFunction.findBlock "198" = some block198 := by
  decide

/-- **The `.stringValue` cutpoint.**  From block 160 at the string cutpoint,
the optimized walk reaches block 280 (`after_value`) with the record written and
the relation re-established at the model's next state. -/
theorem stringValue_cutpoint
    (calls : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p close n : Nat) (out : List UInt64)
    (epA xslot xj nxp o : Nat)
    (hpc : s0.pc = "160")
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
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ xslot)
    (h49 : lookupName env "%49" = some (.int 64 (BitVec.ofNat 64 (k - 1))))
    (hsim : SimAt (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%48" "%52") :
    ∃ s1 s2 s3,
      LeanLLVM.step calls walkStringCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step calls walkStringCutFunction s1 = .jump s2 ∧
      LeanLLVM.step calls walkStringCutFunction s2 = .jump s3 ∧
      s3.pc = "280" ∧ s3.pre = some "198" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .stringValue
        ⟨k, sp, frame, stk, p, out⟩ =
        .cont .afterValue ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩ ∧
      SimAt s3 n ep epA xslot xj nxp
        ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩ o "%161" "%205" ∧
      s3.mem = writeBytes (stateAt env s0).mem (o + 8 * out.length)
        (natToBytes (recWord 10 p (close + 1)).toNat 8) ∧
      (∀ a, (a < o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ a) →
        readByte s3.mem a = readByte (stateAt env s0).mem a) := by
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
    (BitVec.ofNat 32 close) h49 hsim.hep hsim.hk hsim.hn
    (by simpa [hktoNat] using hklt) hload160
  have hbody160' : denoteCode calls block160.instrs (stateAt env s0) =
      some (stateAt env160 (stateAt env s0)) := by
    simpa [env160, hc32toNat, hktoNat, stateAt] using hbody160
  have hbit160 : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close) = 1 :=
    evalICmp_ugt_ofNat hn64 hc64 hcloseLt
  have hop160 : evalOperand (stateAt env160 (stateAt env s0)) (.reg "%165") =
      some (.int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))) := by
    simp [stateAt, evalOperand, env160, cells, lookupName]
  have hterm160 : execTerm (stateAt env160 (stateAt env s0)) block160.term =
      .jump (jumpTo (stateAt env160 (stateAt env s0)) "167") := by
    have := execTerm_condbr_true (s := stateAt env160 (stateAt env s0)) (t := "167") (f := "166") hop160 hbit160
    simpa [block160] using this
  let s1 : State := jumpTo (stateAt env160 (stateAt env s0)) "167"
  have hstep160 : LeanLLVM.step calls walkStringCutFunction (stateAt env s0) = .jump s1 := by
    have h := step_at (calls := calls) (f := walkStringCutFunction)
      (s := stateAt env s0) (s' := stateAt env160 (stateAt env s0)) (b := block160)
      (by simpa [stateAt, block160] using hpc) (by simpa [block160] using findBlock160) hbody160'
    rw [h, hterm160]
  -- Step 2: block 167
  have h46_1 : lookupName env160 "%46" = some (.int 64 (BitVec.ofNat 64 p)) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simpa [stateAt] using hsim.hp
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
  have hxjge : nxp ≤ xj := hsim.hxjGe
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
    simp [stateAt, evalOperand, env167, cells, lookupName]
  have hterm167 : execTerm (stateAt env167 s1) block167.term =
      .jump (jumpTo (stateAt env167 s1) "198") := by
    have := execTerm_condbr_false (s := stateAt env167 s1) (t := "173") (f := "198") hop167 hbit167
    simpa [block167] using this
  let s2 : State := jumpTo (stateAt env167 s1) "198"
  have hstep167 : LeanLLVM.step calls walkStringCutFunction s1 = .jump s2 := by
    have h := step_at (calls := calls) (f := walkStringCutFunction)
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
  -- the syntax above: denoteCode result is `stateAt env198 {s2 with mem}`
  have hterm198 : execTerm (stateAt env198 { s2 with mem := memFinal }) block198.term =
      .jump s3 := by
    simp only [block198, execTerm_br]
    rfl
  have hstep198 : LeanLLVM.step calls walkStringCutFunction s2 = .jump s3 := by
    have h := step_at (calls := calls) (f := walkStringCutFunction)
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
    simpa [stateAt] using hsim.hp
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
    exact hsim.hsp
  have lk51 : lookupName s3.env "%51" = some (.int 8 (BitVec.ofNat 8 frame)) := by
    simp only [s3, stateAt, env198, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env167, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simp only [env160, cells] at *
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hframe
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
      simp [s3, stateAt, env198, cells, lookupName]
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
  refine ⟨s1, s2, s3, hstep160, hstep167, hstep198, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hlt : epAt ep n k < n := by rwa [hclose]
    have hwalk' : walkBody bs xp hi p (epAt ep n k) = .ok () := by rwa [hclose]
    rw [← hclose]
    exact step_stringValue_cont l bs ep xp hi n k sp frame stk p out hlt hwalk'
  · refine ⟨lk46, lk161, lk50, lk51, lk2, lk3, hepMem3, lk19, lk5, hxjMem3,
      hsim.hxjGe, lk9, ?_, hbuf3⟩
    simpa [List.length_cons] using lk205
  · exact hmems3'
  · intro a ha
    rw [hmems3']
    exact readByte_writeBytes_outside (stateAt env s0).mem
      (natToBytes (recWord 10 p (close + 1)).toNat 8) (by simpa [hlenBytes] using ha)

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.stringValue_cutpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stringValue_cutpoint

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms word_eq

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.run160' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run160

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.run167' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run167

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.run198' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run198

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkStringCut.RecordsAt_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RecordsAt_append

end LeanLLVM.Refinement.JsonTapeWalkStringCut
