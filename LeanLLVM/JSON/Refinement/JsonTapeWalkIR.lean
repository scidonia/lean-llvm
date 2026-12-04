/-
The optimized flat walk's cutpoint surface: the shared simulation relation, the
pinned fixture's AST, and the vocabulary the cutpoint theorems of the walk are
stated over.

`kernel/json/tape_flat_walk.c` was compiled at the pinned capture
(`20261203T123211Z-Np4kF3`) and its IR is `ir/tape_flat_walk_nopol.ll`.
`probes/install/ir/tape-flat-walk.ll` is that emission's whole function,
normalised for the reader and with every normalisation documented in its own
header.  The guard below parses that text and checks that every block the
cutpoints cite parses to the same `Block` this module names; the second guard
changes one record-word operator and checks the parse differs, so the equality
has teeth.

The relation `WalkSim` is the frame every model phase preserves: the staged
entry array, the escape cursor, the record buffer and the container stack's
bytes, beside the long-lived registers.  A phase's own cursor, index, depth and
frame registers are the cutpoint theorem's premises, because a container step
rebinds them into new registers, and its conclusion re-states the next
cutpoint's registers.  `loadsCode` is the walk's `loads_reason` word for the
producer's native refusal word (`kernel/json/tape_native.c:196-210`).
-/
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonTapeStringPhase
import LeanLLVM.JSON.Refinement.JsonTapeContainerPhase
import LeanLLVM.JSON.Refinement.JsonTapeValidateBodyIR
import LeanLLVM.Refinement.BlockEval
import LeanLLVM.Refinement.BitLanes
import LeanLLVM.Parser

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement.JsonTapeWalkIR

open LeanLLVM
open LeanLLVM.Refinement
open LeanLLVM.JSON
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.BlockEval

/-! ### The relation and the vocabulary -/

/-- The record buffer, in emission order: slot `j` holds `ws[j]`. -/
def RecordsAt (m : Mem) (o : Nat) (ws : List UInt64) : Prop :=
  ∀ j, j < ws.length →
    readBytes m (o + 8 * j) 8 = some (natToBytes (ws.getD j 0).toNat 8)

/-- The cutpoint frame: the model's staged arrays, record buffer, stack and the
long-lived registers, at either end. -/
structure WalkSim (s : State) (n : Nat) (ep : List Nat) (epA : Nat)
    (xslot : Nat) (xj nxp : Nat) (w : WSt) (o : Nat) (countReg : String)
    (winA stkA : Nat) : Prop where
  hn : lookupName s.env "%2" = some (.int 64 (BitVec.ofNat 64 n))
  hep : lookupName s.env "%3" = some (.ptr epA)
  hepMem : ∀ j, j ≤ ep.length →
    readBytes s.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4)
  h19 : lookupName s.env "%19" = some (.ptr xslot)
  h5 : lookupName s.env "%5" = some (.int 64 (BitVec.ofNat 64 nxp))
  hxjMem : readBytes s.mem xslot 8 = some (natToBytes xj 8)
  h9 : lookupName s.env "%9" = some (.ptr o)
  hcount : lookupName s.env countReg = some (.int 64 (BitVec.ofNat 64 w.out.length))
  hbuf : RecordsAt s.mem o w.out.reverse
  hwin : lookupName s.env "%1" = some (.ptr winA)
  h20 : lookupName s.env "%20" = some (.ptr stkA)
  hstk : ∀ j, j + 1 < w.sp →
    readBytes s.mem (stkA + (w.sp - 2 - j)) 1 =
      some (natToBytes (w.stk.getD j 0) 1)

/-! ### Proof-stage vocabulary

The record-word algebra and the frame facts the cutpoint proofs share.  These
are the shapes the pinned blocks use beyond `BlockEval`'s 64-bit vocabulary: the
tag-10 key-body record and the record buffer's extension.
-/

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

/-- A `getD` past the end of an appended singleton is the appended value. -/
theorem getD_append_singleton (ws : List UInt64) (x : UInt64) :
    (ws ++ [x]).getD ws.length 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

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

def loadsCode : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 16
  | 10 => 9
  | 11 => 10
  | 12 => 11
  | 13 => 12
  | 14 => 13
  | 15 => 14
  | 16 => 15
  | n => n

/-- A one-byte record's word, as the pinned blocks assemble it. -/
def recBitsOne (tag p : Nat) : BitVec 64 :=
  ((BitVec.ofNat 64 p) <<< 4) ||| ((BitVec.ofNat 64 (p + 1)) <<< 34) |||
    (BitVec.ofNat 64 tag)

/-- The pinned walk's call environment: the lifetime markers write nothing, the
memset writes its bytes, and every other callee is the supplied selection. -/
def walkCalls (sub : Calls) : Calls :=
  fun callee args mem next =>
    match callee with
    | "llvm.lifetime.start.p0" | "llvm.lifetime.end.p0" =>
        some { ret := .int 1 0, mem := mem, next := next }
    | "llvm.memset.p0.i64" =>
        match args with
        | [.ptr p, .int 8 _, .int 64 n, .int 1 _] =>
            some { ret := .int 1 0,
                   mem := writeBytes mem p (List.replicate n.toNat (0 : UInt8)),
                   next := next }
        | _ => none
    | _ => sub callee args mem next

/-- The normalized fixture's text. -/
def walkCutSrc : String :=
  include_str "../../../probes/install/ir/tape-flat-walk.ll"

/-- The same text with block 198's `or` replaced by `and`: the guard's control. -/
def walkCutSrcMutated : String :=
  (include_str "../../../probes/install/ir/tape-flat-walk.ll").replace
    "%203 = or i64 %202, %200" "%203 = and i64 %202, %200"

/-! ### The retained blocks -/

def block43 : Block :=
  { name := "43",
    instrs := [LeanLLVM.Instr.phi
                 "%44"
                 (LeanLLVM.Ty.int 64)
                 [("14", LeanLLVM.Operand.reg "%37"), ("233", LeanLLVM.Operand.reg "%241")],
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%44") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block45 : Block :=
  { name := "45",
    instrs := [LeanLLVM.Instr.phi
                 "%46"
                 (LeanLLVM.Ty.int 64)
                 [("39", LeanLLVM.Operand.reg "%37"), ("233", LeanLLVM.Operand.reg "%241")],
               LeanLLVM.Instr.phi
                 "%47"
                 (LeanLLVM.Ty.int 32)
                 [("39", LeanLLVM.Operand.reg "%36"), ("233", LeanLLVM.Operand.reg "%240")],
               LeanLLVM.Instr.phi
                 "%48"
                 (LeanLLVM.Ty.int 64)
                 [("39", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
                  ("233", LeanLLVM.Operand.reg "%238")],
               LeanLLVM.Instr.phi
                 "%49"
                 (LeanLLVM.Ty.int 64)
                 [("39", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                  ("233", LeanLLVM.Operand.reg "%237")],
               LeanLLVM.Instr.phi
                 "%50"
                 (LeanLLVM.Ty.int 32)
                 [("39", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32)),
                  ("233", LeanLLVM.Operand.reg "%236")],
               LeanLLVM.Instr.phi
                 "%51"
                 (LeanLLVM.Ty.int 8)
                 [("39", LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x00#8)), ("233", LeanLLVM.Operand.reg "%235")],
               LeanLLVM.Instr.phi
                 "%52"
                 (LeanLLVM.Ty.int 64)
                 [("39", LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64)),
                  ("233", LeanLLVM.Operand.reg "%234")],
               LeanLLVM.Instr.gep "%53" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1") (LeanLLVM.Operand.reg "%46"),
               LeanLLVM.Instr.load "%54" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%53")],
    term := LeanLLVM.Term.switch
              (LeanLLVM.Ty.int 8)
              (LeanLLVM.Operand.reg "%54")
              "343"
              [(LeanLLVM.Const.int 8 0x7b#8, "55"),
               (LeanLLVM.Const.int 8 0x5b#8, "77"),
               (LeanLLVM.Const.int 8 0x22#8, "160")] }

def block55 : Block :=
  { name := "55",
    instrs := [LeanLLVM.Instr.icmp
                 "%56"
                 (LeanLLVM.IPred.ult)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.reg "%42")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%56") "58" "57" }

def block57 : Block :=
  { name := "57",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000012#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%46") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block58 : Block :=
  { name := "58",
    instrs := [LeanLLVM.Instr.icmp
                 "%59"
                 (LeanLLVM.IPred.eq)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%59") "64" "60" }

def block60 : Block :=
  { name := "60",
    instrs := [LeanLLVM.Instr.binop
                 "%61"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32)),
               LeanLLVM.Instr.zext "%62" 32 64 (LeanLLVM.Operand.reg "%61"),
               LeanLLVM.Instr.gep "%63" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%20") (LeanLLVM.Operand.reg "%62"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%51") (LeanLLVM.Operand.reg "%63")],
    term := LeanLLVM.Term.br "64" }

def block64 : Block :=
  { name := "64",
    instrs := [LeanLLVM.Instr.binop
                 "%65"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
               LeanLLVM.Instr.binop
                 "%66"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%46")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%67"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%46")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%68"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%67")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%69"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%66")
                 (LeanLLVM.Operand.reg "%68"),
               LeanLLVM.Instr.binop
                 "%70"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%69")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64)),
               LeanLLVM.Instr.gep "%71" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%52"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%70") (LeanLLVM.Operand.reg "%71"),
               LeanLLVM.Instr.binop
                 "%72"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%52")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.gep "%73" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%48"),
               LeanLLVM.Instr.load "%74" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%73"),
               LeanLLVM.Instr.zext "%75" 32 64 (LeanLLVM.Operand.reg "%74"),
               LeanLLVM.Instr.icmp
                 "%76"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%75")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%76") "98" "97" }

def block77 : Block :=
  { name := "77",
    instrs := [LeanLLVM.Instr.icmp
                 "%78"
                 (LeanLLVM.IPred.ult)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.reg "%42")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%78") "80" "79" }

def block79 : Block :=
  { name := "79",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000012#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%46") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block80 : Block :=
  { name := "80",
    instrs := [LeanLLVM.Instr.icmp
                 "%81"
                 (LeanLLVM.IPred.eq)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%81") "86" "82" }

def block82 : Block :=
  { name := "82",
    instrs := [LeanLLVM.Instr.binop
                 "%83"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32)),
               LeanLLVM.Instr.zext "%84" 32 64 (LeanLLVM.Operand.reg "%83"),
               LeanLLVM.Instr.gep "%85" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%20") (LeanLLVM.Operand.reg "%84"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%51") (LeanLLVM.Operand.reg "%85")],
    term := LeanLLVM.Term.br "86" }

def block86 : Block :=
  { name := "86",
    instrs := [LeanLLVM.Instr.binop
                 "%87"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%46")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%88"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%46")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%89"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%88")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%90"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%89")
                 (LeanLLVM.Operand.reg "%87"),
               LeanLLVM.Instr.gep "%91" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%52"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%90") (LeanLLVM.Operand.reg "%91"),
               LeanLLVM.Instr.binop
                 "%92"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%52")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.gep "%93" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%48"),
               LeanLLVM.Instr.load "%94" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%93"),
               LeanLLVM.Instr.zext "%95" 32 64 (LeanLLVM.Operand.reg "%94"),
               LeanLLVM.Instr.icmp
                 "%96"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%95")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%96") "244" "243" }

def block97 : Block :=
  { name := "97",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%75") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block98 : Block :=
  { name := "98",
    instrs := [LeanLLVM.Instr.gep "%99" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1") (LeanLLVM.Operand.reg "%75"),
               LeanLLVM.Instr.load "%100" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%99")],
    term := LeanLLVM.Term.switch
              (LeanLLVM.Ty.int 8)
              (LeanLLVM.Operand.reg "%100")
              "110"
              [(LeanLLVM.Const.int 8 0x7d#8, "101"), (LeanLLVM.Const.int 8 0x22#8, "118")] }

def block101 : Block :=
  { name := "101",
    instrs := [LeanLLVM.Instr.binop
                 "%102"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%49")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64)),
               LeanLLVM.Instr.binop
                 "%103"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%75")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%104"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%75")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%105"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%104")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%106"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%103")
                 (LeanLLVM.Operand.reg "%105"),
               LeanLLVM.Instr.binop
                 "%107"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%106")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000003#64)),
               LeanLLVM.Instr.gep "%108" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%72"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%107") (LeanLLVM.Operand.reg "%108"),
               LeanLLVM.Instr.binop
                 "%109"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%52")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64))],
    term := LeanLLVM.Term.br "258" }

def block110 : Block :=
  { name := "110",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%75") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block111 : Block :=
  { name := "111",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%322") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block112 : Block :=
  { name := "112",
    instrs := [LeanLLVM.Instr.binop
                 "%113"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%281")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.gep "%114" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1") (LeanLLVM.Operand.reg "%322"),
               LeanLLVM.Instr.load "%115" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%114"),
               LeanLLVM.Instr.icmp
                 "%116"
                 (LeanLLVM.IPred.eq)
                 8
                 (LeanLLVM.Operand.reg "%115")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x22#8))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%116") "118" "117" }

def block117 : Block :=
  { name := "117",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%322") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block118 : Block :=
  { name := "118",
    instrs := [LeanLLVM.Instr.phi
                 "%119"
                 (LeanLLVM.Ty.int 64)
                 [("112", LeanLLVM.Operand.reg "%113"), ("98", LeanLLVM.Operand.reg "%72")],
               LeanLLVM.Instr.phi
                 "%120"
                 (LeanLLVM.Ty.int 32)
                 [("112", LeanLLVM.Operand.reg "%321"), ("98", LeanLLVM.Operand.reg "%74")],
               LeanLLVM.Instr.phi
                 "%121"
                 (LeanLLVM.Ty.int 32)
                 [("112", LeanLLVM.Operand.reg "%283"), ("98", LeanLLVM.Operand.reg "%65")],
               LeanLLVM.Instr.phi
                 "%122"
                 (LeanLLVM.Ty.int 64)
                 [("112", LeanLLVM.Operand.reg "%284"), ("98", LeanLLVM.Operand.reg "%49")],
               LeanLLVM.Instr.gep "%123" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%122"),
               LeanLLVM.Instr.gep
                 "%124"
                 (LeanLLVM.Ty.int 8)
                 (LeanLLVM.Operand.reg "%123")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
               LeanLLVM.Instr.load "%125" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%124"),
               LeanLLVM.Instr.zext "%126" 32 64 (LeanLLVM.Operand.reg "%125"),
               LeanLLVM.Instr.icmp
                 "%127"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%126"),
               LeanLLVM.Instr.zext "%128" 32 64 (LeanLLVM.Operand.reg "%120")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%127") "130" "129" }

def block129 : Block :=
  { name := "129",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%128") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block130 : Block :=
  { name := "130",
    instrs := [LeanLLVM.Instr.binop
                 "%131"
                 (LeanLLVM.BinOp.xor)
                 64
                 (LeanLLVM.Operand.reg "%128")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
               LeanLLVM.Instr.binop
                 "%132"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%126")
                 (LeanLLVM.Operand.reg "%131"),
               LeanLLVM.Instr.binop
                 "%133"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%128")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.load "%134" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%19"),
               LeanLLVM.Instr.icmp
                 "%135"
                 (LeanLLVM.IPred.ult)
                 64
                 (LeanLLVM.Operand.reg "%134")
                 (LeanLLVM.Operand.reg "%5")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%135") "136" "207" }

def block160 : Block :=
  { name := "160",
    instrs := [LeanLLVM.Instr.binop
                 "%161"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%49")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64)),
               LeanLLVM.Instr.gep "%162" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%48"),
               LeanLLVM.Instr.load "%163" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%162"),
               LeanLLVM.Instr.zext "%164" 32 64 (LeanLLVM.Operand.reg "%163"),
               LeanLLVM.Instr.icmp
                 "%165"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%164")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%165") "167" "166" }

def block166 : Block :=
  { name := "166",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%46") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block167 : Block :=
  { name := "167",
    instrs := [LeanLLVM.Instr.binop
                 "%168"
                 (LeanLLVM.BinOp.xor)
                 64
                 (LeanLLVM.Operand.reg "%46")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
               LeanLLVM.Instr.binop
                 "%169"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%164")
                 (LeanLLVM.Operand.reg "%168"),
               LeanLLVM.Instr.binop
                 "%170"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%46")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.load "%171" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%19"),
               LeanLLVM.Instr.icmp
                 "%172"
                 (LeanLLVM.IPred.ult)
                 64
                 (LeanLLVM.Operand.reg "%171")
                 (LeanLLVM.Operand.reg "%5")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%172") "173" "198" }

def block173 : Block :=
  { name := "173",
    instrs := [LeanLLVM.Instr.gep "%174" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%4") (LeanLLVM.Operand.reg "%171"),
               LeanLLVM.Instr.load "%175" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%174"),
               LeanLLVM.Instr.icmp
                 "%176"
                 (LeanLLVM.IPred.ult)
                 32
                 (LeanLLVM.Operand.reg "%47")
                 (LeanLLVM.Operand.reg "%175")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%176") "185" "181" }

def block177 : Block :=
  { name := "177",
    instrs := [LeanLLVM.Instr.gep "%178" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%4") (LeanLLVM.Operand.reg "%183"),
               LeanLLVM.Instr.load "%179" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%178"),
               LeanLLVM.Instr.icmp
                 "%180"
                 (LeanLLVM.IPred.ult)
                 32
                 (LeanLLVM.Operand.reg "%47")
                 (LeanLLVM.Operand.reg "%179")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%180") "185" "181" }

def block181 : Block :=
  { name := "181",
    instrs := [LeanLLVM.Instr.phi
                 "%182"
                 (LeanLLVM.Ty.int 64)
                 [("177", LeanLLVM.Operand.reg "%183"), ("173", LeanLLVM.Operand.reg "%171")],
               LeanLLVM.Instr.binop
                 "%183"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%182")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.icmp
                 "%184"
                 (LeanLLVM.IPred.eq)
                 64
                 (LeanLLVM.Operand.reg "%183")
                 (LeanLLVM.Operand.reg "%5")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%184") "197" "177" }

def block185 : Block :=
  { name := "185",
    instrs := [LeanLLVM.Instr.phi
                 "%186"
                 (LeanLLVM.Ty.int 64)
                 [("173", LeanLLVM.Operand.reg "%171"), ("177", LeanLLVM.Operand.reg "%183")],
               LeanLLVM.Instr.phi
                 "%187"
                 (LeanLLVM.Ty.int 32)
                 [("173", LeanLLVM.Operand.reg "%175"), ("177", LeanLLVM.Operand.reg "%179")],
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%186") (LeanLLVM.Operand.reg "%19"),
               LeanLLVM.Instr.icmp
                 "%188"
                 (LeanLLVM.IPred.ult)
                 32
                 (LeanLLVM.Operand.reg "%187")
                 (LeanLLVM.Operand.reg "%163")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%188") "189" "198" }

def block189 : Block :=
  { name := "189",
    instrs := [LeanLLVM.Instr.callVoid
                 "llvm.lifetime.start.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%15")],
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.start.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%16")],
               LeanLLVM.Instr.gep
                 "%190"
                 (LeanLLVM.Ty.int 8)
                 (LeanLLVM.Operand.reg "%53")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.call
                 "%191"
                 (LeanLLVM.Ty.int 32)
                 "flat_validate_body"
                 [(LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%190"),
                  (LeanLLVM.Ty.int 64, LeanLLVM.Operand.reg "%169"),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%4"),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%19"),
                  (LeanLLVM.Ty.int 64, LeanLLVM.Operand.reg "%5"),
                  (LeanLLVM.Ty.int 64, LeanLLVM.Operand.reg "%170"),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%15"),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%16")],
               LeanLLVM.Instr.icmp
                 "%192"
                 (LeanLLVM.IPred.eq)
                 32
                 (LeanLLVM.Operand.reg "%191")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%192") "193" "196" }

def block193 : Block :=
  { name := "193",
    instrs := [LeanLLVM.Instr.load "%194" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%15"),
               LeanLLVM.Instr.load "%195" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%16"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%194") (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%195") (LeanLLVM.Operand.reg "%24"),
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%16")],
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%15")]],
    term := LeanLLVM.Term.br "579" }

def block196 : Block :=
  { name := "196",
    instrs := [LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%16")],
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%15")]],
    term := LeanLLVM.Term.br "198" }

def block197 : Block :=
  { name := "197",
    instrs := [LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%5") (LeanLLVM.Operand.reg "%19")],
    term := LeanLLVM.Term.br "198" }

def block198 : Block :=
  { name := "198",
    instrs := [LeanLLVM.Instr.binop
                 "%199"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%170")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%200"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%199")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xfffffffffffffffa#64)),
               LeanLLVM.Instr.binop
                 "%201"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%164")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%202"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%201")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%203"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%202")
                 (LeanLLVM.Operand.reg "%200"),
               LeanLLVM.Instr.gep "%204" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%52"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%203") (LeanLLVM.Operand.reg "%204"),
               LeanLLVM.Instr.binop
                 "%205"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%52")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64))],
    term := LeanLLVM.Term.br "280" }

def block207 : Block :=
  { name := "207",
    instrs := [LeanLLVM.Instr.binop
                 "%208"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%133")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%209"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%208")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xfffffffffffffffa#64)),
               LeanLLVM.Instr.binop
                 "%210"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%126")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%211"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%210")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%212"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%211")
                 (LeanLLVM.Operand.reg "%209"),
               LeanLLVM.Instr.gep "%213" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%119"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%212") (LeanLLVM.Operand.reg "%213"),
               LeanLLVM.Instr.binop
                 "%214"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%122")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.gep
                 "%215"
                 (LeanLLVM.Ty.int 8)
                 (LeanLLVM.Operand.reg "%123")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000000c#64)),
               LeanLLVM.Instr.load "%216" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%215"),
               LeanLLVM.Instr.zext "%217" 32 64 (LeanLLVM.Operand.reg "%216"),
               LeanLLVM.Instr.icmp
                 "%218"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%217")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%218") "220" "219" }

def block219 : Block :=
  { name := "219",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x0000000a#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%217") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block220 : Block :=
  { name := "220",
    instrs := [LeanLLVM.Instr.gep "%221" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1") (LeanLLVM.Operand.reg "%217"),
               LeanLLVM.Instr.load "%222" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%221"),
               LeanLLVM.Instr.icmp
                 "%223"
                 (LeanLLVM.IPred.eq)
                 8
                 (LeanLLVM.Operand.reg "%222")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x3a#8))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%223") "225" "224" }

def block224 : Block :=
  { name := "224",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x0000000a#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%217") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block225 : Block :=
  { name := "225",
    instrs := [LeanLLVM.Instr.binop
                 "%226"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%217")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%227"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%217")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%228"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%227")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%229"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%226")
                 (LeanLLVM.Operand.reg "%228"),
               LeanLLVM.Instr.binop
                 "%230"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%229")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000005#64)),
               LeanLLVM.Instr.gep "%231" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%35") (LeanLLVM.Operand.reg "%119"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%230") (LeanLLVM.Operand.reg "%231"),
               LeanLLVM.Instr.binop
                 "%232"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%119")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64))],
    term := LeanLLVM.Term.br "233" }

def block233 : Block :=
  { name := "233",
    instrs := [LeanLLVM.Instr.phi
                 "%234"
                 (LeanLLVM.Ty.int 64)
                 [("225", LeanLLVM.Operand.reg "%232"),
                  ("335", LeanLLVM.Operand.reg "%342"),
                  ("244", LeanLLVM.Operand.reg "%92")],
               LeanLLVM.Instr.phi
                 "%235"
                 (LeanLLVM.Ty.int 8)
                 [("225", LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x00#8)),
                  ("335", LeanLLVM.Operand.reg "%282"),
                  ("244", LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x01#8))],
               LeanLLVM.Instr.phi
                 "%236"
                 (LeanLLVM.Ty.int 32)
                 [("225", LeanLLVM.Operand.reg "%121"),
                  ("335", LeanLLVM.Operand.reg "%283"),
                  ("244", LeanLLVM.Operand.reg "%245")],
               LeanLLVM.Instr.phi
                 "%237"
                 (LeanLLVM.Ty.int 64)
                 [("225", LeanLLVM.Operand.reg "%214"),
                  ("335", LeanLLVM.Operand.reg "%293"),
                  ("244", LeanLLVM.Operand.reg "%48")],
               LeanLLVM.Instr.binop
                 "%238"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%237")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.gep "%239" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%237"),
               LeanLLVM.Instr.load "%240" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%239"),
               LeanLLVM.Instr.zext "%241" 32 64 (LeanLLVM.Operand.reg "%240"),
               LeanLLVM.Instr.icmp
                 "%242"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%241")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%242") "45" "43" }

def block243 : Block :=
  { name := "243",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%95") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block244 : Block :=
  { name := "244",
    instrs := [LeanLLVM.Instr.binop
                 "%245"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%50")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
               LeanLLVM.Instr.gep "%246" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1") (LeanLLVM.Operand.reg "%95"),
               LeanLLVM.Instr.load "%247" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%246"),
               LeanLLVM.Instr.icmp
                 "%248"
                 (LeanLLVM.IPred.eq)
                 8
                 (LeanLLVM.Operand.reg "%247")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x5d#8))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%248") "249" "233" }

def block249 : Block :=
  { name := "249",
    instrs := [LeanLLVM.Instr.binop
                 "%250"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%49")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64)),
               LeanLLVM.Instr.binop
                 "%251"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%95")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%252"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%95")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%253"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%252")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%254"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%251")
                 (LeanLLVM.Operand.reg "%253"),
               LeanLLVM.Instr.binop
                 "%255"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%254")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.gep "%256" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%92"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%255") (LeanLLVM.Operand.reg "%256"),
               LeanLLVM.Instr.binop
                 "%257"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%52")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64))],
    term := LeanLLVM.Term.br "269" }

def block258 : Block :=
  { name := "258",
    instrs := [LeanLLVM.Instr.phi
                 "%259"
                 (LeanLLVM.Ty.int 64)
                 [("304", LeanLLVM.Operand.reg "%311"), ("101", LeanLLVM.Operand.reg "%109")],
               LeanLLVM.Instr.phi
                 "%260"
                 (LeanLLVM.Ty.int 32)
                 [("304", LeanLLVM.Operand.reg "%283"), ("101", LeanLLVM.Operand.reg "%65")],
               LeanLLVM.Instr.phi
                 "%261"
                 (LeanLLVM.Ty.int 64)
                 [("304", LeanLLVM.Operand.reg "%293"), ("101", LeanLLVM.Operand.reg "%102")],
               LeanLLVM.Instr.binop
                 "%262"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%260")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32)),
               LeanLLVM.Instr.icmp
                 "%263"
                 (LeanLLVM.IPred.eq)
                 32
                 (LeanLLVM.Operand.reg "%262")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%263") "280" "264" }

def block264 : Block :=
  { name := "264",
    instrs := [LeanLLVM.Instr.binop
                 "%265"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%260")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xfffffffe#32)),
               LeanLLVM.Instr.zext "%266" 32 64 (LeanLLVM.Operand.reg "%265"),
               LeanLLVM.Instr.gep "%267" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%20") (LeanLLVM.Operand.reg "%266"),
               LeanLLVM.Instr.load "%268" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%267")],
    term := LeanLLVM.Term.br "280" }

def block269 : Block :=
  { name := "269",
    instrs := [LeanLLVM.Instr.phi
                 "%270"
                 (LeanLLVM.Ty.int 64)
                 [("325", LeanLLVM.Operand.reg "%332"), ("249", LeanLLVM.Operand.reg "%257")],
               LeanLLVM.Instr.phi
                 "%271"
                 (LeanLLVM.Ty.int 8)
                 [("325", LeanLLVM.Operand.reg "%282"), ("249", LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x01#8))],
               LeanLLVM.Instr.phi
                 "%272"
                 (LeanLLVM.Ty.int 32)
                 [("325", LeanLLVM.Operand.reg "%333"), ("249", LeanLLVM.Operand.reg "%50")],
               LeanLLVM.Instr.phi
                 "%273"
                 (LeanLLVM.Ty.int 64)
                 [("325", LeanLLVM.Operand.reg "%293"), ("249", LeanLLVM.Operand.reg "%250")],
               LeanLLVM.Instr.icmp
                 "%274"
                 (LeanLLVM.IPred.eq)
                 32
                 (LeanLLVM.Operand.reg "%272")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%274") "280" "275" }

def block275 : Block :=
  { name := "275",
    instrs := [LeanLLVM.Instr.binop
                 "%276"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%272")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32)),
               LeanLLVM.Instr.zext "%277" 32 64 (LeanLLVM.Operand.reg "%276"),
               LeanLLVM.Instr.gep "%278" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%20") (LeanLLVM.Operand.reg "%277"),
               LeanLLVM.Instr.load "%279" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%278")],
    term := LeanLLVM.Term.br "280" }

def block280 : Block :=
  { name := "280",
    instrs := [LeanLLVM.Instr.phi
                 "%281"
                 (LeanLLVM.Ty.int 64)
                 [("198", LeanLLVM.Operand.reg "%205"),
                  ("565", LeanLLVM.Operand.reg "%568"),
                  ("264", LeanLLVM.Operand.reg "%259"),
                  ("258", LeanLLVM.Operand.reg "%259"),
                  ("275", LeanLLVM.Operand.reg "%270"),
                  ("269", LeanLLVM.Operand.reg "%270"),
                  ("574", LeanLLVM.Operand.reg "%568")],
               LeanLLVM.Instr.phi
                 "%282"
                 (LeanLLVM.Ty.int 8)
                 [("198", LeanLLVM.Operand.reg "%51"),
                  ("565", LeanLLVM.Operand.reg "%51"),
                  ("264", LeanLLVM.Operand.reg "%268"),
                  ("258", LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x00#8)),
                  ("275", LeanLLVM.Operand.reg "%279"),
                  ("269", LeanLLVM.Operand.reg "%271"),
                  ("574", LeanLLVM.Operand.reg "%51")],
               LeanLLVM.Instr.phi
                 "%283"
                 (LeanLLVM.Ty.int 32)
                 [("198", LeanLLVM.Operand.reg "%50"),
                  ("565", LeanLLVM.Operand.reg "%50"),
                  ("264", LeanLLVM.Operand.reg "%262"),
                  ("258", LeanLLVM.Operand.reg "%262"),
                  ("275", LeanLLVM.Operand.reg "%272"),
                  ("269", LeanLLVM.Operand.reg "%272"),
                  ("574", LeanLLVM.Operand.reg "%50")],
               LeanLLVM.Instr.phi
                 "%284"
                 (LeanLLVM.Ty.int 64)
                 [("198", LeanLLVM.Operand.reg "%161"),
                  ("565", LeanLLVM.Operand.reg "%48"),
                  ("264", LeanLLVM.Operand.reg "%261"),
                  ("258", LeanLLVM.Operand.reg "%261"),
                  ("275", LeanLLVM.Operand.reg "%273"),
                  ("269", LeanLLVM.Operand.reg "%273"),
                  ("574", LeanLLVM.Operand.reg "%48")],
               LeanLLVM.Instr.icmp
                 "%285"
                 (LeanLLVM.IPred.eq)
                 32
                 (LeanLLVM.Operand.reg "%283")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%285") "286" "292" }

def block286 : Block :=
  { name := "286",
    instrs := [LeanLLVM.Instr.gep "%287" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%284"),
               LeanLLVM.Instr.load "%288" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%287"),
               LeanLLVM.Instr.zext "%289" 32 64 (LeanLLVM.Operand.reg "%288"),
               LeanLLVM.Instr.icmp
                 "%290"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%289")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%290") "291" "578" }

def block291 : Block :=
  { name := "291",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x0000000e#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%289") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block292 : Block :=
  { name := "292",
    instrs := [LeanLLVM.Instr.binop
                 "%293"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%284")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.gep "%294" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%284"),
               LeanLLVM.Instr.load "%295" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%294"),
               LeanLLVM.Instr.zext "%296" 32 64 (LeanLLVM.Operand.reg "%295"),
               LeanLLVM.Instr.icmp
                 "%297"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%296")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%297") "299" "298" }

def block298 : Block :=
  { name := "298",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x0000000b#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%296") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block299 : Block :=
  { name := "299",
    instrs := [LeanLLVM.Instr.icmp
                 "%300"
                 (LeanLLVM.IPred.eq)
                 8
                 (LeanLLVM.Operand.reg "%282")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x00#8)),
               LeanLLVM.Instr.gep "%301" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1") (LeanLLVM.Operand.reg "%296"),
               LeanLLVM.Instr.load "%302" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%301")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%300") "303" "324" }

def block303 : Block :=
  { name := "303",
    instrs := [],
    term := LeanLLVM.Term.switch
              (LeanLLVM.Ty.int 8)
              (LeanLLVM.Operand.reg "%302")
              "312"
              [(LeanLLVM.Const.int 8 0x7d#8, "304"), (LeanLLVM.Const.int 8 0x2c#8, "313")] }

def block304 : Block :=
  { name := "304",
    instrs := [LeanLLVM.Instr.binop
                 "%305"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%306"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%307"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%306")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%308"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%305")
                 (LeanLLVM.Operand.reg "%307"),
               LeanLLVM.Instr.binop
                 "%309"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%308")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000003#64)),
               LeanLLVM.Instr.gep "%310" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%281"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%309") (LeanLLVM.Operand.reg "%310"),
               LeanLLVM.Instr.binop
                 "%311"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%281")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64))],
    term := LeanLLVM.Term.br "258" }

def block312 : Block :=
  { name := "312",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x0000000b#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%296") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block313 : Block :=
  { name := "313",
    instrs := [LeanLLVM.Instr.binop
                 "%314"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%315"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%316"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%315")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%317"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%314")
                 (LeanLLVM.Operand.reg "%316"),
               LeanLLVM.Instr.binop
                 "%318"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%317")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.gep "%319" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%281"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%318") (LeanLLVM.Operand.reg "%319"),
               LeanLLVM.Instr.gep "%320" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%293"),
               LeanLLVM.Instr.load "%321" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%320"),
               LeanLLVM.Instr.zext "%322" 32 64 (LeanLLVM.Operand.reg "%321"),
               LeanLLVM.Instr.icmp
                 "%323"
                 (LeanLLVM.IPred.ugt)
                 64
                 (LeanLLVM.Operand.reg "%2")
                 (LeanLLVM.Operand.reg "%322")],
    term := LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%323") "112" "111" }

def block324 : Block :=
  { name := "324",
    instrs := [],
    term := LeanLLVM.Term.switch
              (LeanLLVM.Ty.int 8)
              (LeanLLVM.Operand.reg "%302")
              "334"
              [(LeanLLVM.Const.int 8 0x5d#8, "325"), (LeanLLVM.Const.int 8 0x2c#8, "335")] }

def block325 : Block :=
  { name := "325",
    instrs := [LeanLLVM.Instr.binop
                 "%326"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%327"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%328"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%327")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%329"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%326")
                 (LeanLLVM.Operand.reg "%328"),
               LeanLLVM.Instr.binop
                 "%330"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%329")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.gep "%331" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%281"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%330") (LeanLLVM.Operand.reg "%331"),
               LeanLLVM.Instr.binop
                 "%332"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%281")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
               LeanLLVM.Instr.binop
                 "%333"
                 (LeanLLVM.BinOp.add)
                 32
                 (LeanLLVM.Operand.reg "%283")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0xffffffff#32))],
    term := LeanLLVM.Term.br "269" }

def block334 : Block :=
  { name := "334",
    instrs := [LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))
                 (LeanLLVM.Operand.reg "%13"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 32)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x0000000b#32))
                 (LeanLLVM.Operand.reg "%23"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%296") (LeanLLVM.Operand.reg "%24")],
    term := LeanLLVM.Term.br "579" }

def block335 : Block :=
  { name := "335",
    instrs := [LeanLLVM.Instr.binop
                 "%336"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.binop
                 "%337"
                 (LeanLLVM.BinOp.shl)
                 64
                 (LeanLLVM.Operand.reg "%296")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
               LeanLLVM.Instr.binop
                 "%338"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%337")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
               LeanLLVM.Instr.binop
                 "%339"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%336")
                 (LeanLLVM.Operand.reg "%338"),
               LeanLLVM.Instr.binop
                 "%340"
                 (LeanLLVM.BinOp.or)
                 64
                 (LeanLLVM.Operand.reg "%339")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
               LeanLLVM.Instr.gep "%341" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9") (LeanLLVM.Operand.reg "%281"),
               LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%340") (LeanLLVM.Operand.reg "%341"),
               LeanLLVM.Instr.binop
                 "%342"
                 (LeanLLVM.BinOp.add)
                 64
                 (LeanLLVM.Operand.reg "%281")
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64))],
    term := LeanLLVM.Term.br "233" }

def block578 : Block :=
  { name := "578",
    instrs := [LeanLLVM.Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%281") (LeanLLVM.Operand.reg "%10"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 64)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64))
                 (LeanLLVM.Operand.reg "%11"),
               LeanLLVM.Instr.store
                 (LeanLLVM.Ty.int 64)
                 (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000000#64))
                 (LeanLLVM.Operand.reg "%12"),
               LeanLLVM.Instr.callVoid
                 "llvm.memset.p0.i64"
                 [(LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%13"),
                  (LeanLLVM.Ty.int 8, LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x00#8)),
                  (LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000010#64)),
                  (LeanLLVM.Ty.int 1, LeanLLVM.Operand.imm (LeanLLVM.Const.int 1 0x0#1))]],
    term := LeanLLVM.Term.br "579" }

def block579 : Block :=
  { name := "579",
    instrs := [LeanLLVM.Instr.phi
                 "%580"
                 (LeanLLVM.Ty.int 32)
                 [("43", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("57", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32)),
                  ("97", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("291", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("578", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32)),
                  ("298", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("312", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("111", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("117", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("219", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("224", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("157", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("334", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("110", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("79", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000002#32)),
                  ("243", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("129", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("166", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("193", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("483", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("546", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("471", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
                  ("577", LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32))],
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000018#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%22")],
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x00000000000004a8#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%21")],
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000208#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%20")],
               LeanLLVM.Instr.callVoid
                 "llvm.lifetime.end.p0"
                 [(LeanLLVM.Ty.int 64, LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
                  (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%19")]],
    term := LeanLLVM.Term.ret (LeanLLVM.Ty.int 32) (some (LeanLLVM.Operand.reg "%580")) }
/-- The retained blocks, in the emission's order. -/
def walkCutBlocks : List Block :=
  [block43, block45, block55, block57, block58, block60, block64, block77, block79, block80, block82, block86, block97, block98, block101, block110, block111, block112, block117, block118, block129, block130, block160, block166, block167, block173, block177, block181, block185, block189, block193, block196, block197, block198, block207, block219, block220, block224, block225, block233, block243, block244, block249, block258, block264, block269, block275, block280, block286, block291, block292, block298, block299, block303, block304, block312, block313, block324, block325, block334, block335, block578, block579]

/-- The AST the cutpoints are stated over: the retained blocks behind the
synthetic entry that branches to the value dispatch. -/
def walkCutFunction : Function :=
  { name := "leanllvm_json_walk_flat_nopol",
    retTy := .int 32,
    params := [("%0", .ptr), ("%1", .ptr), ("%2", .int 64), ("%3", .ptr),
               ("%4", .ptr), ("%5", .int 64), ("%6", .int 32), ("%7", .ptr),
               ("%8", .ptr), ("%9", .ptr), ("%10", .ptr), ("%11", .ptr),
               ("%12", .ptr), ("%13", .ptr)],
    blocks := { name := "entry", instrs := [], term := .br "45" } :: walkCutBlocks }

/-- The model outcome's refusal word. -/
def refusedWord (o : POut) : PRefusal := producerHead o

/- The fixture parses to exactly the AST the cutpoints cite. -/
#guard
  match parseModule walkCutSrc with
  | .ok m =>
      match m.functions with
      | [f] => decide (f.name = "leanllvm_json_walk_flat_nopol") &&
          walkCutBlocks.all (fun b => decide (f.findBlock b.name = some b))
      | _ => false
  | .error _ => false

/- Control: the guard's equality has teeth. -/
#guard
  match parseModule walkCutSrcMutated with
  | .ok m =>
      match m.functions with
      | [f] => decide (f.findBlock "198" ≠ some block198)
      | _ => false
  | .error _ => false

/- The code table and the record-word arithmetic, at the rows the closed
statements use. -/
#guard decide (loadsCode rTrailingData = 14)
#guard decide (loadsCode rExpectedColon = 10)
#guard decide (loadsCode rExpectedComma = 11)
#guard decide (loadsCode rExpectedCloseBrace = 13)
#guard decide (loadsCode rExpectedCloseBracket = 12)
#guard decide (loadsCode rUnexpectedEnd = 1)
#guard decide (loadsCode rUnexpectedByte = 2)
#guard decide ((recBitsOne 2 3).toNat = (LeanLLVM.Refinement.recWord 2 3 4).toNat)

/-! ### The block-step vocabulary this slice needs, beyond `BlockEval` -/

/-- One control step from a block's position, at the block's own definition. -/
theorem step_at {calls : Calls} {f : Function} {s s' : State} {b : Block}
    (hpc : s.pc = b.name) (hfind : f.findBlock b.name = some b)
    (hbody : denoteCode calls b.instrs s = some s') :
    LeanLLVM.step calls f s = execTerm s' b.term := by
  simp only [LeanLLVM.step]
  rw [hpc]
  simp [hfind, hbody]

/-- `%d = load i8, ptr %p`: the dispatch byte, as the switch reads it. -/
theorem denoteCode_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8} (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 1 = some [b]) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  have hread : loadValue s.mem (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    simp only [loadValue]
    rw [show (8 + 7) / 8 = 1 from rfl, hr]
    simp [bytesToNat]
  have hstep : evalInstr calls (stateAt env s) (.load d (.int 8) (.reg p)) =
      some (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
    simpa only [stateAt, State.bind] using
      (evalInstr_load (calls := calls) (s := stateAt env s) (d := d)
        (ty := .int 8) (p := .reg p) (a := a)
        (v := .int 8 (BitVec.ofNat 8 b.toNat))
        (evalOperand_reg_of env s p (.ptr a) hp) hread)
  rw [denoteCode_cons_of _ _ _ _ _ hstep]

/-! ### A 32-bit element `getelementptr` chain step

`BlockEval` carries the `i8` element register form; the entry-array read on the
return edge indexes the staged array at an `i32` element, so the same step at
`sizeof(i32) = 4`. -/

theorem firstCuts_denoteCode_gep32_reg (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 32) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .ptr (a + (idx.signExtend 64).toNat * 4)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.gep d (.int 32) (.reg base) (.reg off)) =
        some (stateAt ((d, .ptr (a + (idx.signExtend 64).toNat * 4)) :: env) s) from by
      simpa only [stateAt, State.bind, Ty.sizeBytes] using
        (evalInstr_gep (calls := calls) (s := stateAt env s) (d := d)
          (elemTy := LeanLLVM.Ty.int 32) (base := LeanLLVM.Operand.reg base)
          (off := LeanLLVM.Operand.reg off)
          (hb := evalOperand_reg_of env s base (.ptr a) hb)
          (ho := evalOperand_reg_of env s off (.int 64 idx) ho) (hpos := hpos)))]

/-- A document byte distinct from `0x5D`, as a bit-vector the `icmp` reads. -/
theorem firstCuts_ofNat8_ne_5d {b : UInt8} (hb : b ≠ 0x5D) :
    (BitVec.ofNat 8 b.toNat : BitVec 8) ≠ 0x5d#8 := by
  intro h
  apply hb
  have h2 : (BitVec.ofNat 8 b.toNat : BitVec 8).toNat = (0x5d#8 : BitVec 8).toNat := by
    rw [h]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt b)] at h2
  exact UInt8.toNat_inj.mp (by simpa using h2)

/-- Two distinct one-byte values give distinct eight-bit words. -/
theorem w1_lane2_bv8_ne {b c : UInt8} (h : b ≠ c) :
    (BitVec.ofNat 8 c.toNat : BitVec 8) ≠ b.toBitVec := by
  intro he
  have h2 : c.toNat = b.toNat := by
    have := congrArg BitVec.toNat he
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt c)] using this
  exact h (UInt8.toNat_inj.mp h2).symm
/-! ### The concrete scalar instance -/
/-- The witness memory: the byte `0x31` at `0`; the entry positions `0` and `1`
at `8`; and the escape cursor's zero at `24`. -/
def w1_lane2_mem : Mem :=
  [(0, 0x31),
   (8, 0x00), (9, 0x00), (10, 0x00), (11, 0x00),
   (12, 0x01), (13, 0x00), (14, 0x00), (15, 0x00),
   (24, 0x00), (25, 0x00), (26, 0x00), (27, 0x00),
   (28, 0x00), (29, 0x00), (30, 0x00), (31, 0x00)]
/-- The dispatch registers at the one-byte document `[0x31]`. -/
def w1_lane2_env : Env :=
  [("%2", .int 64 1#64), ("%3", .ptr 8), ("%19", .ptr 24), ("%5", .int 64 0#64),
   ("%9", .ptr 32), ("%1", .ptr 0), ("%20", .ptr 40),
   ("%241", .int 64 0#64), ("%240", .int 32 0#32), ("%238", .int 64 1#64),
   ("%237", .int 64 0#64), ("%236", .int 32 0#32), ("%235", .int 8 0#8),
   ("%234", .int 64 0#64)]
/-- Block 45's state at `233`, on the scalar witness memory. -/
def w1_lane2_state : State :=
  { env := w1_lane2_env, mem := w1_lane2_mem, next := 1, pc := "45", pre := some "233" }

/-! ### Arithmetic, control and the block-step vocabulary -/
theorem w1_lane7_toNat_ofNat64 {m : Nat} (h : m < 2 ^ 64) :
    (BitVec.ofNat 64 m).toNat = m := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem w1_lane7_toNat32_ofNat {m : Nat} (h : m < 2 ^ 32) :
    (BitVec.ofNat 32 m).toNat = m := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem w1_lane7_evalICmp_ugt_ofNat_zero {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : ¬ b < a) :
    evalICmp .ugt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 0 := by
  simp only [evalICmp, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, decide_eq_false h]
  rfl
/-- The state a jump lands in. -/
def w1_lane7_jumpTo (s : State) (t : String) : State := { s with pc := t, pre := some s.pc }
theorem w1_lane7_execTerm_condbr_false {s : State} {c : Operand} {bit : BitVec 1}
    {t f : String} (h : evalOperand s c = some (.int 1 bit)) (hb : bit = 0) :
    execTerm s (.condbr c t f) = .jump (w1_lane7_jumpTo s f) := by
  simp [execTerm, h, hb, w1_lane7_jumpTo]
theorem w1_lane7_execTerm_br (s : State) (t : String) :
    execTerm s (.br t) = .jump (w1_lane7_jumpTo s t) := rfl
theorem w1_lane7_execTerm_ret32 {s : State} {v : Operand} {x : Value}
    (h : evalOperand s v = some x) :
    execTerm s (.ret (.int 32) (some v)) = .ret (some x) s := by
  simp [execTerm, h]
/-- `store i32 <x>, ptr %p`. -/
theorem w1_lane7_step_store32_imm (calls : Calls) (env : Env) (s : State) (p : String)
    {a : Nat} {x : BitVec 32}
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.store (.int 32) (.imm (.int 32 x)) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) }) := by
  rw [evalInstr_store (vv := .int 32 x) (a := a)
    (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) })
    (hv := BlockEval.evalOperand_lit_of (stateAt env s) 32 x)
    (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp)]
  simp [storeValue, stateAt]
theorem w1_lane7_denoteCode_store32_imm (calls : Calls) (env : Env) (s : State)
    (p : String) {a : Nat} {x : BitVec 32}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 32) (.imm (.int 32 x)) (.reg p) :: is)
        (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) }) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (w1_lane7_step_store32_imm calls env s p hp)]
/-- A two-argument void call of the lifetime markers, which writes nothing. -/
theorem w1_lane7_step_callVoid_end (sub : Calls) (env : Env) (s : State)
    {p : String} {a : Nat} {c : BitVec 64}
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr (walkCalls sub) (stateAt env s)
      (.callVoid "llvm.lifetime.end.p0"
        [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, .reg p)]) =
      some (stateAt env s) := by
  have hargs : evalOperands (stateAt env s)
      [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, .reg p)] =
      some [(.int 64 c), (.ptr a)] := by
    simp only [evalOperands, evalOperand_lit_of, BlockEval.evalOperand_reg_of env s p (.ptr a) hp]
  have hc : walkCalls sub "llvm.lifetime.end.p0" [.int 64 c, .ptr a]
      (stateAt env s).mem (stateAt env s).next =
      some ⟨(.int 1 0), (stateAt env s).mem, (stateAt env s).next⟩ := by
    simp [walkCalls]
  simp only [evalInstr, hargs, hc]
theorem w1_lane7_denoteCode_callVoid_end (sub : Calls) (env : Env) (s : State)
    {p : String} {a : Nat} {c : BitVec 64}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode (walkCalls sub)
        (.callVoid "llvm.lifetime.end.p0"
          [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, .reg p)] :: is)
        (stateAt env s) =
      denoteCode (walkCalls sub) is (stateAt env s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (w1_lane7_step_callVoid_end sub env s hp)]
/-! The `i32` element `getelementptr`, the `i32` load and the unsigned-greater
comparison, at the shapes block 160 reads. -/
theorem w1_lane7_step_gep32_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) :
    evalInstr calls (stateAt env s) (.gep d (.int 32) (.reg base) (.reg off)) =
      some (stateAt ((d, .ptr (a + idx.toNat * 4)) :: env) s) := by
  have hse : idx.signExtend 64 = idx := by simp
  rw [evalInstr_gep (hb := BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
    (ho := BlockEval.evalOperand_reg_of env s off (.int 64 idx) ho)
    (hpos := by simpa [hse] using hpos)]
  simp only [stateAt, State.bind, hse, Ty.sizeBytes]
theorem w1_lane7_denoteCode_gep32_reg (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 32) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + idx.toNat * 4)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (w1_lane7_step_gep32_reg calls env s d base off hb ho hpos)]
theorem w1_lane7_loadValue_i32_of_readBytes {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 4 = some bs) :
    loadValue m (.int 32) a = some (.int 32 (BitVec.ofNat 32 (bytesToNat bs))) := by
  simp only [loadValue, show (32 + 7) / 8 = 4 from rfl,
    show (32 = 0) = False from by decide, ite_false, hr]
theorem w1_lane7_step_load32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {v : BitVec 32}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some (natToBytes v.toNat 4)) :
    evalInstr calls (stateAt env s) (.load d (.int 32) (.reg p)) =
      some (stateAt ((d, .int 32 v) :: env) s) := by
  have hv' : loadValue s.mem (.int 32) a = some (.int 32 v) := by
    rw [w1_lane7_loadValue_i32_of_readBytes hv, natToBytes_toNat,
      show (256 : Nat) ^ 4 = 2 ^ 32 from by decide, Nat.mod_eq_of_lt v.isLt]
    simp [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [evalInstr_load (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (hv := by simpa only [stateAt] using hv')]
  simp [stateAt, State.bind]
theorem w1_lane7_denoteCode_load32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {v : BitVec 32}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some (natToBytes v.toNat 4)) (is : List Instr) :
    denoteCode calls (.load d (.int 32) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 32 v) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (w1_lane7_step_load32 calls env s d p hp hv)]
theorem w1_lane7_step_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y)) :
    evalInstr calls (stateAt env s) (.icmp d .ugt 64 (.reg a) (.reg b)) =
      some (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  simpa only [stateAt, State.bind]
    using evalInstr_icmp (ha := BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := BlockEval.evalOperand_reg_of env s b (.int 64 y) hb)
theorem w1_lane7_denoteCode_icmp_ugt_reg (calls : Calls) (env : Env) (s : State)
    (d a b : String) {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y))
    (is : List Instr) :
    denoteCode calls (.icmp d .ugt 64 (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (w1_lane7_step_icmp_ugt_reg calls env s d a b ha hb)]
/-! ### The three block runs -/
macro "w1_lane7_step" : tactic => `(tactic|
  (first
   | rw [w1_lane7_denoteCode_store32_imm _ _ _ _ ?_ _]
   | rw [w1_lane7_denoteCode_callVoid_end _ _ _ ?_ _]
   | rw [w1_lane7_denoteCode_load32 _ _ _ _ _ ?_ ?_ _]
   | rw [w1_lane7_denoteCode_icmp_ugt_reg _ _ _ _ _ _ ?_ ?_ _]
   | rw [w1_lane7_denoteCode_gep32_reg _ _ _ _ _ _ ?_ ?_ ?_ _]
   | block_step))
macro "w1_lane7_block_eval" : tactic => `(tactic|
  (repeat w1_lane7_step
   block_close
   all_goals (try decide)))
/-- Block 160's run: the index's `i64` `add`, the entry load, its zero extension
and the test. -/
theorem w1_lane7_run160 (calls : Calls) (env : Env) (s : State)
    (k49 : BitVec 64) (epA : Nat) (k64 : BitVec 64) (n64 close64 : BitVec 64)
    (close32 : BitVec 32)
    (h49 : lookupName env "%49" = some (.int 64 k49))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h48 : lookupName env "%48" = some (.int 64 k64))
    (h2 : lookupName env "%2" = some (.int 64 n64))
    (hkpos : k64.toNat < 2 ^ 63)
    (hload : readBytes s.mem (epA + k64.toNat * 4) 4 =
      some (natToBytes close32.toNat 4)) :
    denoteCode calls block160.instrs (stateAt env s) =
      some (stateAt
        (cells [("%165", .int 1 (evalICmp .ugt n64 (BitVec.ofNat 64 close32.toNat))),
                ("%164", .int 64 (BitVec.ofNat 64 close32.toNat)),
                ("%163", .int 32 close32),
                ("%162", .ptr (epA + k64.toNat * 4)),
                ("%161", .int 64 (k49 + 2))] env) s) := by
  unfold block160
  w1_lane7_block_eval
/-- Block 166's run: the three error words, then the branch to the tail. -/
theorem w1_lane7_run166 (calls : Calls) (env : Env) (s : State) (errA : Nat)
    (p64 : BitVec 64)
    (h13 : lookupName env "%13" = some (.ptr errA))
    (h23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h46 : lookupName env "%46" = some (.int 64 p64)) :
    denoteCode calls block166.instrs (stateAt env s) =
      some (stateAt env
        { s with mem := (writeBytes
              (writeBytes
                (writeBytes s.mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
                (errA + 4) (natToBytes ((1 : BitVec 32)).toNat 4))
              (errA + 8) (natToBytes p64.toNat 8)) }) := by
  unfold block166
  w1_lane7_block_eval
/-- Block 43's run: the dispatch word, the two status words and the branch. -/
theorem w1_lane7_run43 (calls : Calls) (env : Env) (s : State) (errA : Nat)
    (p44 : BitVec 64)
    (hpre : (stateAt env s).pre = some "233")
    (h13 : lookupName env "%13" = some (.ptr errA))
    (h23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h241 : lookupName env "%241" = some (.int 64 p44)) :
    denoteCode calls block43.instrs (stateAt env s) =
      some (stateAt (cells [("%44", .int 64 p44)] env)
        { s with mem := (writeBytes
              (writeBytes
                (writeBytes s.mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
                (errA + 4) (natToBytes ((2 : BitVec 32)).toNat 4))
              (errA + 8) (natToBytes p44.toNat 8)) }) := by
  unfold block43
  w1_lane7_block_eval
/-- Block 579's run on the string refusal's edge, whose `phi` carries `1`. -/
theorem w1_lane7_run579_166 (sub : Calls) (env : Env) (s : State)
    {xslot stkA a21 a22 : Nat}
    (hpre : (stateAt env s).pre = some "166")
    (h19 : lookupName env "%19" = some (.ptr xslot))
    (h20 : lookupName env "%20" = some (.ptr stkA))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22)) :
    denoteCode (walkCalls sub) block579.instrs (stateAt env s) =
      some (stateAt (cells [("%580", .int 32 (BitVec.ofNat 32 1))] env) s) := by
  have h19' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%19" =
      some (.ptr xslot) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h19
  have h20' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%20" =
      some (.ptr stkA) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h20
  have h21' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%21" =
      some (.ptr a21) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h21
  have h22' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%22" =
      some (.ptr a22) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h22
  unfold block579
  rw [denoteCode_phi (calls := walkCalls sub) (env := env) (s := s) (hpre := hpre)]
  all_goals (try (simp only [phiIncoming]; rfl))
  all_goals (try (exact BlockEval.evalOperand_lit_of _ 32 _))
  all_goals (try rfl)
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%22") (a := a22) h22']
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%21") (a := a21) h21']
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%20") (a := stkA) h20']
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%19") (a := xslot) h19']
  simp only [denoteCode_nil, cells]
/-- Block 579's run on the unexpected-byte refusal's edge, whose `phi` carries
`1` as well. -/
theorem w1_lane7_run579_43 (sub : Calls) (env : Env) (s : State)
    {xslot stkA a21 a22 : Nat}
    (hpre : (stateAt env s).pre = some "43")
    (h19 : lookupName env "%19" = some (.ptr xslot))
    (h20 : lookupName env "%20" = some (.ptr stkA))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22)) :
    denoteCode (walkCalls sub) block579.instrs (stateAt env s) =
      some (stateAt (cells [("%580", .int 32 (BitVec.ofNat 32 1))] env) s) := by
  have h19' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%19" =
      some (.ptr xslot) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h19
  have h20' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%20" =
      some (.ptr stkA) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h20
  have h21' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%21" =
      some (.ptr a21) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h21
  have h22' : lookupName (("%580", .int 32 (BitVec.ofNat 32 1)) :: env) "%22" =
      some (.ptr a22) := by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h22
  unfold block579
  rw [denoteCode_phi (calls := walkCalls sub) (env := env) (s := s) (hpre := hpre)]
  all_goals (try (simp only [phiIncoming]; rfl))
  all_goals (try (exact BlockEval.evalOperand_lit_of _ 32 _))
  all_goals (try rfl)
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%22") (a := a22) h22']
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%21") (a := a21) h21']
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%20") (a := stkA) h20']
  rw [w1_lane7_denoteCode_callVoid_end (sub := sub)
    (env := ("%580", .int 32 (BitVec.ofNat 32 1)) :: env) (s := s)
    (p := "%19") (a := xslot) h19']
  simp only [denoteCode_nil, cells]
/-! ### The two refusal cutpoints -/
/-! ### The witnesses -/
/-- The string refusal's environment: the error slots at `40/44/48`, the entry
array's base at `8`, the escape cursor at `32`, and the relation's long-lived
registers. -/
def w1_lane7_strEnv : Env :=
  [("%48", .int 64 1#64), ("%49", .int 64 0#64), ("%46", .int 64 0#64),
   ("%13", .ptr 40), ("%23", .ptr 44), ("%24", .ptr 48),
   ("%21", .ptr 210), ("%22", .ptr 220),
   ("%2", .int 64 4#64), ("%3", .ptr 8), ("%19", .ptr 32),
   ("%5", .int 64 0#64), ("%9", .ptr 0), ("%52", .int 64 0#64),
   ("%1", .ptr 128), ("%20", .ptr 200)]
/-- The string refusal's memory: the entry `0` at `8`, the past-the-end entry
`4` at `12`, and the escape cursor's zero word at `32`. -/
def w1_lane7_strMem : Mem :=
  [(8, 0), (9, 0), (10, 0), (11, 0),
   (12, 4), (13, 0), (14, 0), (15, 0),
   (32, 0), (33, 0), (34, 0), (35, 0),
   (36, 0), (37, 0), (38, 0), (39, 0)]
/-- The unexpected-byte refusal's environment: the error slots at `40/44/48`,
the entry array's base at `8`, and the relation's long-lived registers. -/
def w1_lane7_byteEnv : Env :=
  [("%241", .int 64 4#64), ("%13", .ptr 40), ("%23", .ptr 44),
   ("%24", .ptr 48), ("%21", .ptr 210), ("%22", .ptr 220),
   ("%2", .int 64 4#64), ("%3", .ptr 8), ("%19", .ptr 32),
   ("%5", .int 64 0#64), ("%9", .ptr 0), ("%234", .int 64 0#64),
   ("%1", .ptr 128), ("%20", .ptr 200)]
/-- The unexpected-byte refusal's memory: the staged entry `4` at `8`, its
past-the-end repeat at `12`, and the escape cursor's zero word at `32`. -/
def w1_lane7_byteMem : Mem :=
  [(8, 4), (9, 0), (10, 0), (11, 0),
   (12, 4), (13, 0), (14, 0), (15, 0),
   (32, 0), (33, 0), (34, 0), (35, 0),
   (36, 0), (37, 0), (38, 0), (39, 0)]

/-- Peel one environment down to the register a lookup names. -/
macro "w1_peel" : tactic => `(tactic|
  (repeat rw [lookupName_cons_ne _ _ (by decide)]
   first
    | rw [lookupName_cons_self]
    | assumption))
/-- A `2 ^ 64`-bounded natural reads back out of its word. -/
theorem w1_lane3_toNat_ofNat64 {m : Nat} (h : m < 2 ^ 64) :
    (BitVec.ofNat 64 m).toNat = m := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
/-- Two `ofNat` words add as their naturals. -/
theorem w1_lane3_ofNat_add (a b : Nat) :
    ((BitVec.ofNat 64 a) + (BitVec.ofNat 64 b) : BitVec 64) = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add_ofNat]
/-- `%d = getelementptr i64, ptr %base, i64 %off`. -/
theorem w1_lane3_step_gep64_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) :
    evalInstr calls (stateAt env s) (.gep d (.int 64) (.reg base) (.reg off)) =
      some (stateAt ((d, .ptr (a + idx.toNat * 8)) :: env) s) := by
  have hpos' : (idx.signExtend 64).toNat < 2 ^ 63 := by simpa using hpos
  simpa only [stateAt, State.bind, BitVec.signExtend_eq, Ty.sizeBytes] using
    (evalInstr_gep (calls := calls) (s := stateAt env s) (d := d)
      (elemTy := LeanLLVM.Ty.int 64) (base := LeanLLVM.Operand.reg base)
      (off := LeanLLVM.Operand.reg off) (a := a) (w := 64) (n := idx)
      (hb := evalOperand_reg_of env s base (.ptr a) hb)
      (ho := evalOperand_reg_of env s off (.int 64 idx) ho) hpos')
theorem w1_lane3_denoteCode_gep64_reg (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 64) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + idx.toNat * 8)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (w1_lane3_step_gep64_reg calls env s d base off hb ho hpos)]
/-- The low field, without the tag-ten constant: `p << 4` is `p * 16`. -/
theorem w1_lane3_low_field (p : Nat) (hp : p + 1 < 2 ^ 30) :
    ((BitVec.ofNat 64 p) <<< 4 : BitVec 64) = BitVec.ofNat 64 (p * 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  omega
/-- **The tag-five record word the IR builds is the model's `recWord`.** -/
theorem w1_lane3_recWord5 (start : Nat) (hstart : start + 1 < 2 ^ 30) :
    ((((BitVec.ofNat 64 start) <<< 4) |||
      (((BitVec.ofNat 64 start) <<< 34) + (BitVec.ofNat 64 (2 ^ 34)))) |||
      (BitVec.ofNat 64 5)).toNat =
      (LeanLLVM.Refinement.recWord 5 start (start + 1)).toNat := by
  have hs : start < 2 ^ 30 := by omega
  have h4 : (2 : Nat) ^ 4 = 16 := by decide
  have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
  have h34 : (2 : Nat) ^ 34 = 17179869184 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hlow : ((BitVec.ofNat 64 start) <<< 4 : BitVec 64) =
      BitVec.ofNat 64 (start * 16) := w1_lane3_low_field start hstart
  have hhigh : (((BitVec.ofNat 64 start) <<< 34) + (BitVec.ofNat 64 (2 ^ 34)) : BitVec 64) =
      BitVec.ofNat 64 ((start + 1) * 2 ^ 34) := high_field start hstart
  have hAB : (start * 16) &&& ((start + 1) * 2 ^ 34) = 0 := by
    apply and_eq_zero_lt (k := 34)
    · omega
    · rw [Nat.mul_mod_left]
  have hA16 : (start * 16) % 2 ^ 4 = 0 := by
    rw [show (16 : Nat) = 2 ^ 4 from by decide, Nat.mul_mod_left]
  have hB16 : ((start + 1) * 2 ^ 34) % 2 ^ 4 = 0 := by
    rw [show (2 : Nat) ^ 34 = 2 ^ 30 * 2 ^ 4 from by decide, ← Nat.mul_assoc,
      Nat.mul_mod_left]
  have hAB16 : ((start * 16) + (start + 1) * 2 ^ 34) % 2 ^ 4 = 0 := by
    rw [Nat.add_mod, hA16, hB16, Nat.zero_add]
    simp
  have hAorB : start * 16 ||| (start + 1) * 2 ^ 34 =
      start * 16 + (start + 1) * 2 ^ 34 :=
    Nat.lor_eq_add_of_and_eq_zero _ _ hAB
  have h5and : ((start * 16) + (start + 1) * 2 ^ 34) &&& 5 = 0 := by
    rw [Nat.and_comm]
    exact and_eq_zero_lt (a := 5) (m := start * 16 + (start + 1) * 2 ^ 34) (k := 4) (by decide) hAB16
  have h5 : (start * 16 + (start + 1) * 2 ^ 34) ||| 5 =
      start * 16 + (start + 1) * 2 ^ 34 + 5 :=
    Nat.lor_eq_add_of_and_eq_zero _ _ h5and
  rw [hlow, hhigh, ← BitVec.ofNat_or, ← BitVec.ofNat_or, BitVec.toNat_ofNat]
  change ((start * 16 ||| (start + 1) * 2 ^ 34) ||| 5) % 2 ^ 64 = _
  rw [hAorB, h5, Nat.mod_eq_of_lt (by omega)]
  unfold LeanLLVM.Refinement.recWord
  rw [LeanLLVM.JSON.enc_toNat (tag := 5) (start := start) (stop := start + 1)
    (by decide) hs hstart]
  omega
/-- The document: its key body `"a"` closes at `8`, the colon is at `10`, and
the member's first value byte is at `11`. -/
def w1_lane3_witnessKBytes : List UInt8 :=
  [0x5B, 0x00, 0x00, 0x00, 0x00, 0x00, 0x22, 0x61, 0x22, 0x00, 0x3A, 0x31]
/-- The window at `0`, the entry array at `200` (`4, 6, 8, 10, 11, 12`), and the
escape cursor's zero at `300`. -/
def w1_lane3_witnessKMem : List (Nat × UInt8) :=
  [(0, 0x5B), (1, 0x00), (2, 0x00), (3, 0x00), (4, 0x00), (5, 0x00),
   (6, 0x22), (7, 0x61), (8, 0x22), (9, 0x00), (10, 0x3A), (11, 0x31),
   (200, 4), (201, 0), (202, 0), (203, 0),
   (204, 6), (205, 0), (206, 0), (207, 0),
   (208, 8), (209, 0), (210, 0), (211, 0),
   (212, 10), (213, 0), (214, 0), (215, 0),
   (216, 11), (217, 0), (218, 0), (219, 0),
   (220, 12), (221, 0), (222, 0), (223, 0),
   (300, 0), (301, 0), (302, 0), (303, 0),
   (304, 0), (305, 0), (306, 0), (307, 0)]
/-- The registers the key-body cutpoint reads: the document length, the entry
array's base, the escape cursor, the record buffer's base, the count, the window
and the container stack, beside the `118` edge's phi operands and `%35`. -/
def w1_lane3_witnessKEnv : Env :=
  [("%2", .int 64 12#64), ("%3", .ptr 200), ("%19", .ptr 300), ("%5", .int 64 0#64),
   ("%9", .ptr 100), ("%72", .int 64 0#64), ("%1", .ptr 0), ("%20", .ptr 400),
   ("%49", .int 64 0#64), ("%74", .int 32 6#32), ("%65", .int 32 1#32),
   ("%35", .ptr 108)]
def w1_lane3_witnessKState : State :=
  { env := w1_lane3_witnessKEnv, mem := w1_lane3_witnessKMem, next := 1,
    pc := "118", pre := some "98" }

/-! ### The step vocabulary this slice needs, beyond `BlockEval` and `JsonScanLane` -/
/-- `%d = getelementptr i32, ptr %base, %k` at a natural index below `2 ^ 63`,
addressed as `a + k * 4`.  `firstCuts_denoteCode_gep32_reg` carries the index at
its sign-extended `BitVec` reading; here the index is the `ofNat` the phi
selected and the two readings agree. -/
theorem w1_lane6_denoteCode_gep32_ofNat (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a k : Nat}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 (BitVec.ofNat 64 k)))
    (hk : k < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 32) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + k * 4)) :: env) s) := by
  have hse : (BitVec.ofNat 64 k).signExtend 64 = BitVec.ofNat 64 k := by simp
  rw [firstCuts_denoteCode_gep32_reg (calls := calls) (env := env) (s := s) (d := d)
    (base := base) (off := off) (a := a) (idx := BitVec.ofNat 64 k) hb ho ?_ is]
  · rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  · rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    exact hk
/-- The `Nat` reading of a 32-bit `ofNat` below `2 ^ 32`. -/
theorem w1_lane6_toNat32_of_lt {c : Nat} (h : c < 2 ^ 32) :
    (BitVec.ofNat 32 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
/-- `store i32 <c>, ptr %p`, at the word the statement names: the value is the
immediate and the write is four bytes. -/
theorem w1_lane6_step_store32_imm (calls : Calls) (env : Env) (s : State)
    (p : String) {a c : Nat}
    (hp : lookupName env p = some (.ptr a))
    (hc : (BitVec.ofNat 32 c).toNat = c) :
    evalInstr calls (stateAt env s)
        (.store (.int 32) (.imm (.int 32 (BitVec.ofNat 32 c))) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes c 4) }) := by
  rw [evalInstr_store (vv := .int 32 (BitVec.ofNat 32 c)) (a := a)
    (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes c 4) })
    (hv := evalOperand_lit_of _ 32 _)
    (hp := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)]
  simp [storeValue, hc, stateAt]
theorem w1_lane6_denoteCode_store32_imm (calls : Calls) (env : Env) (s : State)
    (p : String) {a c : Nat}
    (hp : lookupName env p = some (.ptr a))
    (hc : (BitVec.ofNat 32 c).toNat = c) (is : List Instr) :
    denoteCode calls
        (.store (.int 32) (.imm (.int 32 (BitVec.ofNat 32 c))) (.reg p) :: is)
        (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes c 4) }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (w1_lane6_step_store32_imm calls env s p hp hc)]
/-- A lifetime marker's two-argument shape: it leaves the state it is called on. -/
theorem w1_lane6_step_callVoid2 (calls : Calls) (env : Env) (s : State)
    (callee : String) (c : BitVec 64) (o2 : Operand) {v2 : Value} {r : CallOutcome}
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (hc : calls callee [.int 64 c, v2] s.mem s.next = some r) :
    evalInstr calls (stateAt env s)
        (.callVoid callee [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, o2)]) =
      some (stateAt env { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env s)
      [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, o2)] = some [.int 64 c, v2] := by
    simp only [evalOperands, evalOperand_lit_of, h2]
  have hc' : calls callee [.int 64 c, v2] (stateAt env s).mem (stateAt env s).next
      = some r := hc
  simp only [evalInstr, hargs, hc']
  rfl
theorem w1_lane6_denoteCode_callVoid2 (calls : Calls) (env : Env) (s : State)
    (callee : String) (c : BitVec 64) (o2 : Operand) {v2 : Value} {r : CallOutcome}
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (hc : calls callee [.int 64 c, v2] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls
        (.callVoid callee [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, o2)] :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := r.mem, next := r.next }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (w1_lane6_step_callVoid2 calls env s callee c o2 h2 hc)]
/-- A 32-bit return of a register: the exit block's last instruction. -/
theorem w1_lane6_execTerm_ret32 (s : State) (d : String) {v : Value}
    (h : evalOperand s (.reg d) = some v) :
    execTerm s (.ret (.int 32) (some (.reg d))) = .ret (some v) s := by
  simp [execTerm, h]
/-- The three consecutive error stores read back: state, reason, cursor. -/
theorem w1_lane6_errReads (m : Mem) (errA E : Nat) :
    readBytes (writeBytes (writeBytes (writeBytes m errA (natToBytes 1 4))
      (errA + 4) (natToBytes 14 4)) (errA + 8) (natToBytes E 8)) errA 4 =
        some (natToBytes 1 4) ∧
    readBytes (writeBytes (writeBytes (writeBytes m errA (natToBytes 1 4))
      (errA + 4) (natToBytes 14 4)) (errA + 8) (natToBytes E 8)) (errA + 4) 4 =
        some (natToBytes 14 4) ∧
    readBytes (writeBytes (writeBytes (writeBytes m errA (natToBytes 1 4))
      (errA + 4) (natToBytes 14 4)) (errA + 8) (natToBytes E 8)) (errA + 8) 8 =
        some (natToBytes E 8) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [readBytes_writeBytes_below _ (natToBytes E 8) 4 errA (errA + 8) (by omega)]
    rw [readBytes_writeBytes_below _ (natToBytes 14 4) 4 errA (errA + 4) (by omega)]
    simpa [natToBytes_length] using readBytes_writeBytes_same m (natToBytes 1 4)
  · rw [readBytes_writeBytes_below _ (natToBytes E 8) 4 (errA + 4) (errA + 8) (by omega)]
    simpa [natToBytes_length] using
      readBytes_writeBytes_same (writeBytes m errA (natToBytes 1 4)) (natToBytes 14 4)
  · simpa [natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes m errA (natToBytes 1 4)) (errA + 4) (natToBytes 14 4))
        (natToBytes E 8)
/-- The shared tail from block 286: the entry-array read and the trailing-data
test, the three error stores, the exit block's `phi` and lifetime markers, and
the return of 1. -/
theorem w1_lane6_run286
    (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n k : Nat) (epA errA a19 a20 a21 a22 : Nat)
    (hpc : s0.pc = "286")
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h284 : lookupName env "%284" = some (.int 64 (BitVec.ofNat 64 k)))
    (hklt : k < 2 ^ 63) (hnlt : n < 2 ^ 30)
    (hread : readBytes s0.mem (epA + k * 4) 4 = some (natToBytes (epAt ep n k) 4))
    (htrail : epAt ep n k < n)
    (htrail32 : epAt ep n k < 2 ^ 32)
    (he : lookupName env "%13" = some (.ptr errA))
    (h23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h20 : lookupName env "%20" = some (.ptr a20))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22)) :
    ∃ t1 t2 t3,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump t1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction t1 = .jump t2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction t2 =
        .ret (some (.int 32 (BitVec.ofNat 32 1))) t3 ∧
      t1.pc = "291" ∧ t2.pc = "579" ∧
      readBytes t3.mem errA 4 = some (natToBytes 1 4) ∧
      readBytes t3.mem (errA + 4) 4 = some (natToBytes 14 4) ∧
      readBytes t3.mem (errA + 8) 8 = some (natToBytes (epAt ep n k) 8) := by
  have hE32 : epAt ep n k < 2 ^ 32 := htrail32
  have hE64 : epAt ep n k < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have htoNat32 : (BitVec.ofNat 32 (epAt ep n k)).toNat = epAt ep n k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hE32]
  have htoNat64 : (BitVec.ofNat 64 (epAt ep n k)).toNat = epAt ep n k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hE64]
  have hugt : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 (epAt ep n k)) = 1#1 := by
    refine (evalICmp_ugt_one_iff_toNat _ _).mpr ?_
    rw [htoNat64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    exact htrail
  -- the three blocks' environments
  let e287 : Env := ("%287", .ptr (epA + k * 4)) :: env
  let e288 : Env := ("%288", .int 32 (BitVec.ofNat 32 (epAt ep n k))) :: e287
  let e289 : Env := ("%289", .int 64 (BitVec.ofNat 64 (epAt ep n k))) :: e288
  let e290 : Env := ("%290", .int 1 1#1) :: e289
  let e580 : Env := ("%580", .int 32 1#32) :: e290
  have h289e : lookupName e289 "%289" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    simp only [e289]
    rw [lookupName_cons_self]
  -- block 286: the entry-array read at `%284`, the compare with `%2`
  have hbody286 : denoteCode (walkCalls sub) block286.instrs (stateAt env s0) =
      some (stateAt e290 s0) := by
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.gep "%287" (LeanLLVM.Ty.int 32)
         (LeanLLVM.Operand.reg "%3") (LeanLLVM.Operand.reg "%284"),
       LeanLLVM.Instr.load "%288" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%287"),
       LeanLLVM.Instr.zext "%289" 32 64 (LeanLLVM.Operand.reg "%288"),
       LeanLLVM.Instr.icmp "%290" (LeanLLVM.IPred.ugt) 64
         (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%289")]
      (stateAt env s0) = some (stateAt e290 s0)
    rw [w1_lane6_denoteCode_gep32_ofNat (calls := (walkCalls sub)) (env := env) (s := s0)
      (d := "%287") (base := "%3") (off := "%284") (a := epA) h3 h284 hklt]
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.load "%288" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%287"),
       LeanLLVM.Instr.zext "%289" 32 64 (LeanLLVM.Operand.reg "%288"),
       LeanLLVM.Instr.icmp "%290" (LeanLLVM.IPred.ugt) 64
         (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%289")]
      (stateAt e287 s0) = some (stateAt e290 s0)
    have h287 : lookupName e287 "%287" = some (.ptr (epA + k * 4)) := by
      simp only [e287]
      rw [lookupName_cons_self]
    have hvload : readBytes s0.mem (epA + k * 4) 4 =
        some (natToBytes ((BitVec.ofNat 32 (epAt ep n k)).toNat) 4) := by
      rw [htoNat32]
      exact hread
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := (walkCalls sub))
      (env := e287) (s := s0) (d := "%288") (p := "%287") (a := epA + k * 4)
      (v := BitVec.ofNat 32 (epAt ep n k)) h287 hvload]
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.zext "%289" 32 64 (LeanLLVM.Operand.reg "%288"),
       LeanLLVM.Instr.icmp "%290" (LeanLLVM.IPred.ugt) 64
         (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%289")]
      (stateAt e288 s0) = some (stateAt e290 s0)
    have h288 : lookupName e288 "%288" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n k))) := by
      simp only [e288]
      rw [lookupName_cons_self]
    rw [denoteCode_zext (calls := (walkCalls sub)) (env := e288) (s := s0) (d := "%289")
      (v := "%288") (wIn := 32) (wOut := 64)
      (x := BitVec.ofNat 32 (epAt ep n k)) h288]
    rw [htoNat32]
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.icmp "%290" (LeanLLVM.IPred.ugt) 64
         (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%289")]
      (stateAt e289 s0) = some (stateAt e290 s0)
    have h2e : lookupName e289 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
      simp only [e289, e288, e287]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact h2
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := (walkCalls sub))
      (env := e289) (s := s0) (d := "%290") (a := "%2") (b := "%289")
      (pred := LeanLLVM.IPred.ugt) (w := 64)
      (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 (epAt ep n k)) h2e h289e]
    rw [hugt]
    simp only [denoteCode_nil]
    rfl
  let sB : State := stateAt e290 s0
  let t1 : State := { env := sB.env, mem := sB.mem, next := sB.next, pc := "291", pre := some sB.pc }
  have hstep1 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump t1 := by
    have hfind : walkCutFunction.findBlock "286" = some block286 := by decide
    have h := step_at (calls := (walkCalls sub)) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e290 s0) (b := block286)
      (by simpa [stateAt, block286] using hpc) hfind hbody286
    rw [h]
    have h290op : evalOperand (stateAt e290 s0) (.reg "%290") = some (.int 1 1#1) := by
      have hl : lookupName e290 "%290" = some (.int 1 1#1) := by
        simp only [e290]
        rw [lookupName_cons_self]
      simp [evalOperand, stateAt, hl]
    exact execTerm_condbr_one (stateAt e290 s0) (.reg "%290") "291" "578" (1#1)
      h290op rfl
  -- block 291: the three consecutive error stores
  let sD : State := stateAt e290 ({ env := t1.env, next := t1.next, pc := t1.pc, pre := t1.pre, mem := writeBytes (writeBytes (writeBytes t1.mem errA (natToBytes 1 4)) (errA + 4) (natToBytes 14 4)) (errA + 8) (natToBytes (epAt ep n k) 8) })
  have h289e290 : lookupName e290 "%289" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    simp only [e290]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h289e
  have hbody291 : denoteCode (walkCalls sub) block291.instrs t1 = some sD := by
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.store (LeanLLVM.Ty.int 32)
         (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 (BitVec.ofNat 32 1)))
         (LeanLLVM.Operand.reg "%13"),
       LeanLLVM.Instr.store (LeanLLVM.Ty.int 32)
         (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 (BitVec.ofNat 32 14)))
         (LeanLLVM.Operand.reg "%23"),
       LeanLLVM.Instr.store (LeanLLVM.Ty.int 64)
         (LeanLLVM.Operand.reg "%289") (LeanLLVM.Operand.reg "%24")]
      (stateAt e290 t1) = some sD
    rw [w1_lane6_denoteCode_store32_imm (calls := (walkCalls sub)) (env := e290) (s := t1)
      (p := "%13") (a := errA) (c := 1) he (w1_lane6_toNat32_of_lt (by decide))]
    rw [w1_lane6_denoteCode_store32_imm (calls := (walkCalls sub)) (env := e290)
      (s := { t1 with mem := writeBytes t1.mem errA (natToBytes 1 4) })
      (p := "%23") (a := errA + 4) (c := 14) h23 (w1_lane6_toNat32_of_lt (by decide))]
    rw [denoteCode_store64 (calls := (walkCalls sub)) (env := e290)
      (s := { t1 with mem := writeBytes (writeBytes t1.mem errA (natToBytes 1 4)) (errA + 4) (natToBytes 14 4) })
      (v := "%289") (p := "%24") (x := BitVec.ofNat 64 (epAt ep n k))
      (a := errA + 8) h289e290 h24]
    rw [htoNat64]
    simp only [denoteCode_nil]
    rfl
  let t2 : State := { env := sD.env, mem := sD.mem, next := sD.next, pc := "579", pre := some sD.pc }
  have hstep2 : LeanLLVM.step (walkCalls sub) walkCutFunction t1 = .jump t2 := by
    have hfind : walkCutFunction.findBlock "291" = some block291 := by decide
    have h := step_at (calls := (walkCalls sub)) (f := walkCutFunction)
      (s := t1) (s' := sD) (b := block291)
      (by simpa [block291] using (show t1.pc = "291" from rfl)) hfind hbody291
    rw [h]
    show execTerm sD (.br "579") = .jump t2
    rfl
  -- block 579: the exit word, four lifetime markers, the return
  let spec580 : PhiSpec :=
    { dst := "%580", ty := LeanLLVM.Ty.int 32,
      incoming :=
        [("43", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("57", .imm (.int 32 (BitVec.ofNat 32 2))),
         ("97", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("291", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("578", .imm (.int 32 (BitVec.ofNat 32 0))),
         ("298", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("312", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("111", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("117", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("219", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("224", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("157", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("334", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("110", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("79", .imm (.int 32 (BitVec.ofNat 32 2))),
         ("243", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("129", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("166", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("193", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("483", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("546", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("471", .imm (.int 32 (BitVec.ofNat 32 1))),
         ("577", .imm (.int 32 (BitVec.ofNat 32 1)))] }
  let rest579 : List Instr :=
    [LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
       [(LeanLLVM.Ty.int 64,
         LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000018#64)),
        (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%22")],
     LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
       [(LeanLLVM.Ty.int 64,
         LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x00000000000004a8#64)),
        (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%21")],
     LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
       [(LeanLLVM.Ty.int 64,
         LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000208#64)),
        (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%20")],
     LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
       [(LeanLLVM.Ty.int 64,
         LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
        (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%19")]]
  have hbody579 : denoteCode (walkCalls sub) block579.instrs t2 = some (stateAt e580 t2) := by
    show denoteCode (walkCalls sub) ([spec580].map PhiSpec.instr ++ rest579) (stateAt e290 t2) =
      some (stateAt e580 t2)
    have hpre0 : (stateAt e290 t2).pre = some "291" := rfl
    have hsel : PhiSelects (stateAt e290 t2) "291" [spec580]
        [("%580", .int 32 (BitVec.ofNat 32 1))] := by
      refine PhiSelects.cons (op := .imm (.int 32 (BitVec.ofNat 32 1)))
        (by decide) (evalOperand_lit_of _ 32 _) PhiSelects.nil
    have hrest : startsWithPhi rest579 = false := by decide
    rw [denoteCode_phiRun hpre0 hsel hrest]
    rw [stateAt_bindAll_runCells]
    have h22e : evalOperand (stateAt e580 t2) (.reg "%22") = some (.ptr a22) := by
      have hl : lookupName e580 "%22" = some (.ptr a22) := by
        simp only [e580]
        rw [lookupName_cons_ne _ _ (by decide)]
        exact h22
      simp [evalOperand, stateAt, hl]
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000018#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%22")],
       LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x00000000000004a8#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%21")],
       LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000208#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%20")],
       LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%19")]]
      (stateAt e580 t2) = some (stateAt e580 t2)
    rw [w1_lane6_denoteCode_callVoid2 (calls := (walkCalls sub)) (env := e580) (s := t2)
      (callee := "llvm.lifetime.end.p0") (c := 0x0000000000000018#64)
      (o2 := .reg "%22") (v2 := .ptr a22) (r := ⟨.int 1 0, t2.mem, t2.next⟩)
      h22e (by rfl)]
    have h21e : evalOperand (stateAt e580 t2) (.reg "%21") = some (.ptr a21) := by
      have hl : lookupName e580 "%21" = some (.ptr a21) := by
        simp only [e580]
        rw [lookupName_cons_ne _ _ (by decide)]
        exact h21
      simp [evalOperand, stateAt, hl]
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x00000000000004a8#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%21")],
       LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000208#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%20")],
       LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%19")]]
      (stateAt e580 t2) = some (stateAt e580 t2)
    rw [w1_lane6_denoteCode_callVoid2 (calls := (walkCalls sub)) (env := e580) (s := t2)
      (callee := "llvm.lifetime.end.p0") (c := 0x00000000000004a8#64)
      (o2 := .reg "%21") (v2 := .ptr a21) (r := ⟨.int 1 0, t2.mem, t2.next⟩)
      h21e (by rfl)]
    have h20e : evalOperand (stateAt e580 t2) (.reg "%20") = some (.ptr a20) := by
      have hl : lookupName e580 "%20" = some (.ptr a20) := by
        simp only [e580]
        rw [lookupName_cons_ne _ _ (by decide)]
        exact h20
      simp [evalOperand, stateAt, hl]
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000208#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%20")],
       LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%19")]]
      (stateAt e580 t2) = some (stateAt e580 t2)
    rw [w1_lane6_denoteCode_callVoid2 (calls := (walkCalls sub)) (env := e580) (s := t2)
      (callee := "llvm.lifetime.end.p0") (c := 0x0000000000000208#64)
      (o2 := .reg "%20") (v2 := .ptr a20) (r := ⟨.int 1 0, t2.mem, t2.next⟩)
      h20e (by rfl)]
    have h19e : evalOperand (stateAt e580 t2) (.reg "%19") = some (.ptr a19) := by
      have hl : lookupName e580 "%19" = some (.ptr a19) := by
        simp only [e580]
        rw [lookupName_cons_ne _ _ (by decide)]
        exact h19
      simp [evalOperand, stateAt, hl]
    show denoteCode (walkCalls sub)
      [LeanLLVM.Instr.callVoid "llvm.lifetime.end.p0"
         [(LeanLLVM.Ty.int 64,
           LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
          (LeanLLVM.Ty.ptr, LeanLLVM.Operand.reg "%19")]]
      (stateAt e580 t2) = some (stateAt e580 t2)
    rw [w1_lane6_denoteCode_callVoid2 (calls := (walkCalls sub)) (env := e580) (s := t2)
      (callee := "llvm.lifetime.end.p0") (c := 0x0000000000000008#64)
      (o2 := .reg "%19") (v2 := .ptr a19) (r := ⟨.int 1 0, t2.mem, t2.next⟩)
      h19e (by rfl)]
    rw [denoteCode_nil]
  have h580op : evalOperand (stateAt e580 t2) (.reg "%580") = some (.int 32 1#32) := by
    have hl : lookupName e580 "%580" = some (.int 32 1#32) := by
      simp only [e580]
      rw [lookupName_cons_self]
    simp [evalOperand, stateAt, hl]
  have hterm579 : execTerm (stateAt e580 t2) block579.term =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) (stateAt e580 t2) := by
    rw [show block579.term = LeanLLVM.Term.ret (LeanLLVM.Ty.int 32)
      (some (LeanLLVM.Operand.reg "%580")) from rfl]
    exact w1_lane6_execTerm_ret32 (stateAt e580 t2) "%580" h580op
  have hstep3 : LeanLLVM.step (walkCalls sub) walkCutFunction t2 =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) (stateAt e580 t2) := by
    have hfind : walkCutFunction.findBlock "579" = some block579 := by decide
    have h := step_at (calls := (walkCalls sub)) (f := walkCutFunction)
      (s := t2) (s' := stateAt e580 t2) (b := block579)
      (by simpa [block579] using (show t2.pc = "579" from rfl)) hfind hbody579
    rw [h]
    exact hterm579
  refine ⟨t1, t2, stateAt e580 t2, hstep1, hstep2, hstep3, rfl, rfl, ?_, ?_, ?_⟩
  · show readBytes (writeBytes (writeBytes (writeBytes t1.mem errA (natToBytes 1 4))
      (errA + 4) (natToBytes 14 4)) (errA + 8) (natToBytes (epAt ep n k) 8)) errA 4 =
        some (natToBytes 1 4)
    exact (w1_lane6_errReads t1.mem errA (epAt ep n k)).1
  · show readBytes (writeBytes (writeBytes (writeBytes t1.mem errA (natToBytes 1 4))
      (errA + 4) (natToBytes 14 4)) (errA + 8) (natToBytes (epAt ep n k) 8)) (errA + 4) 4 =
        some (natToBytes 14 4)
    exact (w1_lane6_errReads t1.mem errA (epAt ep n k)).2.1
  · show readBytes (writeBytes (writeBytes (writeBytes t1.mem errA (natToBytes 1 4))
      (errA + 4) (natToBytes 14 4)) (errA + 8) (natToBytes (epAt ep n k) 8)) (errA + 8) 8 =
        some (natToBytes (epAt ep n k) 8)
    exact (w1_lane6_errReads t1.mem errA (epAt ep n k)).2.2

/-! ### Cutpoint statements -/

/-- **The value dispatch, string arm.**  At block 45 a `"` at the entry index
advances the cursor and enters the string path; the state keeps the dispatch
index as its opening quote. -/
theorem value_cutpoint_string
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "45")
    (hpre : s0.pre = some "233")
    (h241 : lookupName env "%241" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h240 : lookupName env "%240" = some (.int 32 (BitVec.ofNat 32 (epAt ep n k))))
    (h238 : lookupName env "%238" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h237 : lookupName env "%237" = some (.int 64 (BitVec.ofNat 64 k)))
    (h236 : lookupName env "%236" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h235 : lookupName env "%235" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x22])
    (hatB : atB bs (epAt ep n k) = 0x22)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA) :
    ∃ s1,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      s1.pc = "160" ∧ s1.pre = some "45" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .value
        ⟨k, sp, frame, stk, p, out⟩ =
        .cont .stringValue ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ ∧
      WalkSim s1 n ep epA xslot xj nxp
        ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ o "%52" winA stkA ∧
      lookupName s1.env "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) ∧
      lookupName s1.env "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s1.env "%49" = some (.int 64 (BitVec.ofNat 64 k)) ∧
      lookupName s1.env "%50" = some (.int 32 (BitVec.ofNat 32 sp)) ∧
      lookupName s1.env "%51" = some (.int 8 (BitVec.ofNat 8 frame)) := by
  -- the seven bindings the `233` edge's `phi` run selects, in block order
  let vs : List (String × Value) :=
    [("%46", .int 64 (BitVec.ofNat 64 (epAt ep n k))),
     ("%47", .int 32 (BitVec.ofNat 32 (epAt ep n k))),
     ("%48", .int 64 (BitVec.ofNat 64 (k + 1))),
     ("%49", .int 64 (BitVec.ofNat 64 k)),
     ("%50", .int 32 (BitVec.ofNat 32 sp)),
     ("%51", .int 8 (BitVec.ofNat 8 frame)),
     ("%52", .int 64 (BitVec.ofNat 64 out.length))]
  -- the entry array's cursor, the dispatch address, and the final environment
  let envPhi : Env := runCells vs env
  let env53 : Env :=
    ("%53", .ptr (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) :: envPhi
  let env45 : Env :=
    ("%54", .int 8 (BitVec.ofNat 8 (0x22 : UInt8).toNat)) :: env53
  have hpre0 : (stateAt env s0).pre = some "233" := by simpa [stateAt] using hpre
  have hsel : PhiSelects (stateAt env s0) "233"
      [{ dst := "%46", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
       { dst := "%47", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
       { dst := "%48", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000001#64)), ("233", .reg "%238")] },
       { dst := "%49", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%237")] },
       { dst := "%50", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
       { dst := "%51", ty := LeanLLVM.Ty.int 8,
         incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
       { dst := "%52", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%234")] }]
      vs := by
    refine PhiSelects.cons (op := .reg "%241") (by decide)
      (evalOperand_reg_of env s0 "%241" _ h241) ?_
    refine PhiSelects.cons (op := .reg "%240") (by decide)
      (evalOperand_reg_of env s0 "%240" _ h240) ?_
    refine PhiSelects.cons (op := .reg "%238") (by decide)
      (evalOperand_reg_of env s0 "%238" _ h238) ?_
    refine PhiSelects.cons (op := .reg "%237") (by decide)
      (evalOperand_reg_of env s0 "%237" _ h237) ?_
    refine PhiSelects.cons (op := .reg "%236") (by decide)
      (evalOperand_reg_of env s0 "%236" _ h236) ?_
    refine PhiSelects.cons (op := .reg "%235") (by decide)
      (evalOperand_reg_of env s0 "%235" _ h235) ?_
    refine PhiSelects.cons (op := .reg "%234") (by decide)
      (evalOperand_reg_of env s0 "%234" _ hsim.hcount) ?_
    exact PhiSelects.nil
  have hpos : ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat < 2 ^ 63 := by
    have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
        BitVec.ofNat 64 (epAt ep n k) := by simp
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  -- one step: the `phi` run, the dispatch address, and the byte
  have hbody : denoteCode (walkCalls sub) block45.instrs (stateAt env s0) =
      some (stateAt env45 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        ([{ dst := "%46", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
          { dst := "%47", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
          { dst := "%48", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000001#64)),
              ("233", .reg "%238")] },
          { dst := "%49", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%237")] },
          { dst := "%50", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
          { dst := "%51", ty := LeanLLVM.Ty.int 8,
            incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
          { dst := "%52", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%234")] }].map PhiSpec.instr ++
          [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
           Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]) (stateAt env s0) =
        some (stateAt env45 (stateAt env s0))
    have hrest : startsWithPhi
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] = false := by decide
    rw [denoteCode_phiRun hpre0 hsel hrest]
    rw [stateAt_bindAll_runCells]
    have h1 : lookupName envPhi "%1" = some (.ptr winA) := by
      simp only [envPhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hwin
    have h46 : lookupName envPhi "%46" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
      simp only [envPhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    show denoteCode (walkCalls sub)
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] (stateAt envPhi s0) =
        some (stateAt env45 (stateAt env s0))
    rw [denoteCode_gep8_reg (calls := walkCalls sub) (env := envPhi) (s := s0) (d := "%53")
      (base := "%1") (off := "%46") (a := winA)
      (idx := BitVec.ofNat 64 (epAt ep n k)) h1 h46 hpos
      (is := [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")])]
    have hbyte' : readBytes s0.mem
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat) 1 =
        some [0x22] := by
      have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
          BitVec.ofNat 64 (epAt ep n k) := by simp
      rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa [stateAt] using hbyte
    show denoteCode (walkCalls sub) [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]
        (stateAt env53 s0) = some (stateAt env45 (stateAt env s0))
    have h53 : lookupName env53 "%53" = some (.ptr
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) := by
      simp [env53]
    rw [denoteCode_load8 (calls := walkCalls sub) (env := env53) (s := s0) (d := "%54") (p := "%53")
      (b := 0x22) h53 hbyte' (is := [])]
    rw [denoteCode_nil]
    simp only [stateAt, env45]
  -- the jump's destination state, its predecessor, and the dispatch's successors
  let s1 : State := { stateAt env45 (stateAt env s0) with
    pc := "160", pre := some (stateAt env45 (stateAt env s0)).pc }
  have hs1pc : s1.pc = "160" := rfl
  have hs1pre : s1.pre = some "45" := by
    change some (stateAt env45 (stateAt env s0)).pc = some "45"
    rw [show (stateAt env45 (stateAt env s0)).pc = s0.pc from rfl, hpc]
  have hterm : execTerm (stateAt env45 (stateAt env s0)) block45.term = .jump s1 := by
    have h54 : evalOperand (stateAt env45 (stateAt env s0)) (.reg "%54") =
        some (.int 8 0x22#8) := by
      simp [stateAt, evalOperand, env45, env53, envPhi, vs, runCells, cells,
        lookupName]
    have hfind : ([(LeanLLVM.Const.int 8 0x7b#8, "55"),
                   (LeanLLVM.Const.int 8 0x5b#8, "77"),
                   (LeanLLVM.Const.int 8 0x22#8, "160")].find?
        (fun c => c.1.toValue = some (Value.int 8 0x22#8))).map (·.2) =
        some "160" := by decide
    simp [block45, execTerm, h54, hfind]
    rfl
  have hstep : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 := by
    have hfind45 : walkCutFunction.findBlock "45" = some block45 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt env45 (stateAt env s0)) (b := block45)
      (by simpa [stateAt, block45] using hpc) hfind45 hbody
    rw [h, hterm]
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .value
      ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .stringValue ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ :=
    step_value_string l bs ep xp hi n k sp frame stk out (epAt ep n k) rfl hatB
  have lk46 : lookupName s1.env "%46" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk48 : lookupName s1.env "%48" =
      some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk49 : lookupName s1.env "%49" =
      some (.int 64 (BitVec.ofNat 64 k)) := by
    simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk50 : lookupName s1.env "%50" =
      some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk51 : lookupName s1.env "%51" =
      some (.int 8 (BitVec.ofNat 8 frame)) := by
    simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  refine ⟨s1, hstep, hs1pc, hs1pre, hmodel, ?_, lk46, lk48, lk49, lk50, lk51⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  · intro j hj
    exact hsim.hepMem j hj
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h5
  · exact hsim.hxjMem
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h9
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · exact hsim.hbuf
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hwin
  · simp only [s1, stateAt, env45, env53, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  · exact hsim.hstk

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.value_cutpoint_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_cutpoint_string

/-! ### The concrete dispatch instance -/

/-- The three-byte document `"a"`. -/
def witnessBytes : List UInt8 := [0x22, 0x61, 0x22]

/-- The instance's memory: the opening quote at `0`, the entry positions `0`
and `2` (and the past-the-end entry `3`) at `8`, and the escape cursor's zero
at `24`. -/
def witnessMem : List (Nat × UInt8) :=
  [(0, 0x22),
   (8, 0x00), (9, 0x00), (10, 0x00), (11, 0x00),
   (12, 0x02), (13, 0x00), (14, 0x00), (15, 0x00),
   (16, 0x03), (17, 0x00), (18, 0x00), (19, 0x00),
   (24, 0x00), (25, 0x00), (26, 0x00), (27, 0x00),
   (28, 0x00), (29, 0x00), (30, 0x00), (31, 0x00)]

/-- The registers the dispatch reads: the document length, the entry array's
base and the entry index's slot, the escape cursor, the record buffer, the
window and the container stack, beside the `233` edge's dispatch registers. -/
def witnessEnv : Env :=
  [("%2", .int 64 3#64), ("%3", .ptr 8), ("%19", .ptr 24), ("%5", .int 64 0#64),
   ("%9", .ptr 32), ("%1", .ptr 0), ("%20", .ptr 40),
   ("%241", .int 64 0#64), ("%240", .int 32 0#32), ("%238", .int 64 1#64),
   ("%237", .int 64 0#64), ("%236", .int 32 0#32), ("%235", .int 8 0#8),
   ("%234", .int 64 0#64)]

/-- Block 45's state at `233`, on `witnessBytes`'s memory. -/
def witnessState : State :=
  { env := witnessEnv, mem := witnessMem, next := 1, pc := "45", pre := some "233" }

/-- The theorem's hypotheses at that instance, and its conclusion read at the
concrete register values: the 45 → 160 dispatch on the document `"a"`, with the
model entering the string path at cursor `0` and index `1`. -/
example :
    ∃ s1,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt witnessEnv witnessState) = .jump s1 ∧
      s1.pc = "160" ∧ s1.pre = some "45" ∧
      LeanLLVM.Refinement.step Limits.default witnessBytes [0, 2] [] false 3 .value
        ⟨0, 0, 0, [], 0, []⟩ =
        .cont .stringValue ⟨1, 0, 0, [], 0, []⟩ ∧
      lookupName s1.env "%46" = some (.int 64 0#64) ∧
      lookupName s1.env "%48" = some (.int 64 1#64) ∧
      lookupName s1.env "%49" = some (.int 64 0#64) ∧
      lookupName s1.env "%50" = some (.int 32 0#32) ∧
      lookupName s1.env "%51" = some (.int 8 0#8) := by
  have hsim : WalkSim (stateAt witnessEnv witnessState) 3 [0, 2] 8 24 0 0
      ⟨0, 0, 0, [], 0, []⟩ 32 "%234" 0 40 := by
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
      have hj0 : j + 1 < 0 := by simpa using hj
      exact absurd hj0 (by omega)
  obtain ⟨s1, hstep, hpc, hpre, hmodel, _, h46, h48, h49, h50, h51⟩ :=
    value_cutpoint_string noCalls witnessEnv witnessState Limits.default
      witnessBytes [0, 2] [] false 0 0 0 [] 0 3 [] 8 24 0 0 32 0 40
      rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hsim
  exact ⟨s1, hstep, hpc, hpre, hmodel, h46, h48, h49, h50, h51⟩


/-! ### The value dispatch's proof vocabulary -/

/-! ### The value dispatch's bit and step vocabulary -/

/-- The depth bound is far below `2 ^ 32`. -/
theorem valueDispatch_depthLimit_lt (l : Limits) : depthLimit l < 2 ^ 32 := by
  unfold depthLimit
  have h := Nat.min_le_right l.maxDepth 520
  omega

/-- `evalICmp ult` on two small naturals. -/
theorem valueDispatch_evalICmp_ult32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : a < b) :
    evalICmp .ult (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = 1 := by
  simp only [evalICmp, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, decide_eq_true h]
  rfl

/-- `evalICmp eq` against zero is clear off zero. -/
theorem valueDispatch_evalICmp_eq32_false {m : Nat} (hm32 : m < 2 ^ 32) (hm : m ≠ 0) :
    evalICmp .eq (BitVec.ofNat 32 m : BitVec 32) (BitVec.ofNat 32 0) = 0 := by
  have h : (BitVec.ofNat 32 m : BitVec 32) ≠ BitVec.ofNat 32 0 := by
    intro he
    apply hm
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm32,
      Nat.zero_mod] at this
    exact this
  simp [evalICmp, h]

/-- Storing the low byte of a natural is storing that natural's low byte. -/
theorem valueDispatch_natToBytes_ofNat8 (f : Nat) :
    natToBytes ((BitVec.ofNat 8 f).toNat) 1 = natToBytes f 1 := by
  rw [BitVec.toNat_ofNat]
  simp [natToBytes, Nat.mod_mod]

/-- `store i8 %v, ptr %p`, as a `denoteCode` chain step. -/
theorem valueDispatch_denoteCode_store8 (calls : Calls) (env : Env) (s : State)
    (v p : String) {x : BitVec 8} {a : Nat}
    (hv : lookupName env v = some (.int 8 x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 8) (.reg v) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := (writeBytes s.mem a (natToBytes x.toNat 1))}) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s) (.store (.int 8) (.reg v) (.reg p)) =
        some (stateAt env
          { s with mem := (writeBytes s.mem a (natToBytes x.toNat 1))}) from by
      have hs : storeValue (stateAt env s) (.int 8) (.int 8 x) a =
          some (stateAt env
            { s with mem := (writeBytes s.mem a (natToBytes x.toNat 1))}) := by
        simp [storeValue, show (8 + 7) / 8 = 1 from rfl, stateAt]
      rw [evalInstr_store (s := stateAt env s) (vv := .int 8 x) (a := a) (hs := hs)
        (hv := evalOperand_reg_of env s v (.int 8 x) hv)
        (hp := evalOperand_reg_of env s p (.ptr a) hp)])]

/-- `%d = getelementptr i64, ptr %base, i64 %off`. -/
theorem valueDispatch_denoteCode_gep64_reg (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 64) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + idx.toNat * 8)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (show evalInstr calls (stateAt env s)
        (.gep d (.int 64) (.reg base) (.reg off)) =
        some (stateAt ((d, .ptr (a + idx.toNat * 8)) :: env) s) from by
      have hse : idx.signExtend 64 = idx := by simp
      rw [evalInstr_gep (calls := calls) (s := stateAt env s) (d := d)
        (elemTy := LeanLLVM.Ty.int 64) (base := LeanLLVM.Operand.reg base)
        (off := LeanLLVM.Operand.reg off) (a := a) (w := 64) (n := idx)
        (hb := evalOperand_reg_of env s base (.ptr a) hb)
        (ho := evalOperand_reg_of env s off (.int 64 idx) ho)
        (hpos := by simpa [hse] using hpos)]
      simp only [stateAt, State.bind, hse, Ty.sizeBytes])]

/-! ### The record word block 64 (and block 86) builds -/

/-- The object arm's word: `tag 2`, start `pk`, stop `pk + 1`, in the emitted
`shl`/`add`/`or` form. -/
abbrev valueDispatch_w70 (pk : Nat) : BitVec 64 :=
  (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) |||
      (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))
    ||| (0x0000000000000002#64 : BitVec 64)

/-- The array arm's word: `tag 0`, start `pk`, stop `pk + 1`, in the emitted
form. -/
abbrev valueDispatch_w90 (pk : Nat) : BitVec 64 :=
  (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))
    ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))

private theorem valueDispatch_shift4 (pk : Nat) (hp : pk < 2 ^ 30) :
    ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)).toNat = pk * 16 := by
  rw [BitVec.toNat_shiftLeft,
    show ((0x0000000000000004#64 : BitVec 64)).toNat = 4 from by decide,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : pk < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : pk * 2 ^ 4 < 2 ^ 64)]
  omega

private theorem valueDispatch_shift34 (pk : Nat) (hp : pk < 2 ^ 30) :
    ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)).toNat = pk * 2 ^ 34 := by
  rw [BitVec.toNat_shiftLeft,
    show ((0x0000000000000022#64 : BitVec 64)).toNat = 34 from by decide,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : pk < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : pk * 2 ^ 34 < 2 ^ 64)]

private theorem valueDispatch_shift34_add (pk : Nat) (hp : pk + 1 < 2 ^ 30) :
    (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) +
        (0x0000000400000000#64 : BitVec 64)).toNat = (pk + 1) * 2 ^ 34 := by
  rw [BitVec.toNat_add, valueDispatch_shift34 pk (by omega),
    show (0x0000000400000000#64 : BitVec 64).toNat = 2 ^ 34 from by decide]
  rw [show pk * 2 ^ 34 + 2 ^ 34 = (pk + 1) * 2 ^ 34 by omega]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The object arm's word identity.** -/
theorem valueDispatch_word_obj (pk : Nat) (hp : pk + 1 < 2 ^ 30) :
    (valueDispatch_w70 pk).toNat = (LeanLLVM.Refinement.recWord 2 pk (pk + 1)).toNat := by
  have h34 := valueDispatch_shift34_add pk hp
  have h4 := valueDispatch_shift4 pk (by omega)
  have hd1 : pk * 16 &&& ((pk + 1) * 2 ^ 34) = 0 := by
    apply and_eq_zero_lt (k := 34)
    · omega
    · rw [Nat.mul_mod_left]
  have hm2 : (pk * 16 + (pk + 1) * 2 ^ 34) % 2 ^ 4 = 0 := by
    have h16 : (2 : Nat) ^ 4 = 16 := by decide
    rw [h16]
    have hfac : pk * 16 + (pk + 1) * 2 ^ 34 = (pk + (pk + 1) * 2 ^ 30) * 16 := by
      rw [show (pk + 1) * 2 ^ 34 = ((pk + 1) * 2 ^ 30) * 16 by
        rw [Nat.mul_assoc, show 2 ^ 30 * 16 = 2 ^ 34 by decide]]
      rw [← Nat.add_mul]
    rw [hfac, Nat.mul_mod_left]
  have hd2 : (pk * 16 + (pk + 1) * 2 ^ 34) &&& 2 = 0 := by
    rw [Nat.and_comm]
    apply and_eq_zero_lt (k := 4)
    · decide
    · exact hm2
  unfold valueDispatch_w70
  rw [BitVec.toNat_or, BitVec.toNat_or, h34, h4]
  rw [show ((0x0000000000000002#64 : BitVec 64)).toNat = 2 from by decide]
  rw [Nat.lor_eq_add_of_and_eq_zero _ _ hd1,
    Nat.lor_eq_add_of_and_eq_zero _ _ hd2]
  unfold LeanLLVM.Refinement.recWord
  rw [LeanLLVM.JSON.enc_toNat (tag := 2) (start := pk) (stop := pk + 1)
    (by decide) (by omega) (by omega)]
  omega

/-- **The array arm's word identity.** -/
theorem valueDispatch_word_arr (pk : Nat) (hp : pk + 1 < 2 ^ 30) :
    (valueDispatch_w90 pk).toNat = (LeanLLVM.Refinement.recWord 0 pk (pk + 1)).toNat := by
  have h34 := valueDispatch_shift34_add pk hp
  have h4 := valueDispatch_shift4 pk (by omega)
  have hd1 : pk * 16 &&& ((pk + 1) * 2 ^ 34) = 0 := by
    apply and_eq_zero_lt (k := 34)
    · omega
    · rw [Nat.mul_mod_left]
  unfold valueDispatch_w90
  rw [BitVec.toNat_or, h34, h4,
    Nat.lor_eq_add_of_and_eq_zero _ _
      (by rw [Nat.and_comm]; exact hd1)]
  unfold LeanLLVM.Refinement.recWord
  rw [LeanLLVM.JSON.enc_toNat (tag := 0) (start := pk) (stop := pk + 1)
    (by decide) (by omega) (by omega)]
  omega


/-- Reads in the record region see through a lower stack write. -/
theorem valueDispatch_readBytes_double_write_below (m : Mem) (bs1 bs2 : List UInt8)
    (a c o i : Nat) (hi : o + 8 * i + 8 ≤ c)
    (hdisj : a + bs1.length ≤ o + 8 * i ∨ o + 8 * i + 8 ≤ a) :
    readBytes (writeBytes (writeBytes m a bs1) c bs2) (o + 8 * i) 8 =
      readBytes (writeBytes m c bs2) (o + 8 * i) 8 := by
  rw [readBytes_writeBytes_below (writeBytes m a bs1) bs2 8 (o + 8 * i) c (by omega)]
  have hc : o + 8 * i + 8 ≤ c := hi
  rcases hdisj with h | h
  · rw [readBytes_writeBytes_above m bs1 8 (o + 8 * i) a h,
      readBytes_writeBytes_below m bs2 8 (o + 8 * i) c hc]
  · rw [readBytes_writeBytes_below m bs1 8 (o + 8 * i) a h,
      readBytes_writeBytes_below m bs2 8 (o + 8 * i) c hc]

/-! ### Block 64's run: the object arm's record store -/

/-- Block 64's binder environment, newest first. -/
def valueDispatch_e64 (pk pk1 k sp L epA o : Nat) (e : Env) : Env :=
  ("%76", .int 1 1) :: ("%75", .int 64 (BitVec.ofNat 64 pk1)) :: ("%74", .int 32 (BitVec.ofNat 32 pk1)) :: ("%73", .ptr (epA + (k + 1) * 4)) :: ("%72", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%71", .ptr (o + 8 * L)) :: ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e

/-- **Block 64's instruction run.** -/
theorem valueDispatch_run64_obj (calls : Calls) (e : Env) (st : State)
    (pk pk1 k sp L n epA o : Nat)
    (h50 : lookupName e "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h46 : lookupName e "%46" = some (.int 64 (BitVec.ofNat 64 pk)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h52 : lookupName e "%52" = some (.int 64 (BitVec.ofNat 64 L)))
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h48 : lookupName e "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hk1 : k + 1 < 2 ^ 63) (hL : L < 2 ^ 63) (hpk1 : pk1 < 2 ^ 32)
    (hload : readBytes st.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4))
    (hdisjRec : epA + (k + 1) * 4 + 4 ≤ o + 8 * L ∨
      o + 8 * L + 8 ≤ epA + (k + 1) * 4)
    (hnext : pk1 < n) (hn : n < 2 ^ 64) :
    denoteCode calls block64.instrs (stateAt e st) =
      some (stateAt (valueDispatch_e64 pk pk1 k sp L epA o e)
        { st with mem :=
            (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8))}) := by
  have h65sum : (BitVec.ofNat 32 sp : BitVec 32) + (0x00000001#32 : BitVec 32) =
      BitVec.ofNat 32 (sp + 1) := by
    rw [BitVec.ofNat_add_ofNat]
  have h72sum : (BitVec.ofNat 64 L : BitVec 64) +
      (0x0000000000000001#64 : BitVec 64) = BitVec.ofNat 64 (L + 1) := by
    rw [BitVec.ofNat_add_ofNat]
  have h75v : (BitVec.ofNat 64 ((BitVec.ofNat 32 pk1).toNat) : BitVec 64) =
      BitVec.ofNat 64 pk1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpk1]
  have h73addr : ((BitVec.ofNat 64 (k + 1)).signExtend 64).toNat = k + 1 := by
    rw [show (BitVec.ofNat 64 (k + 1)).signExtend 64 = BitVec.ofNat 64 (k + 1)
      from by simp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
  have h71addr : ((BitVec.ofNat 64 L).toNat : Nat) = L := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : L < 2 ^ 64)]
  have h76v : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 pk1) = 1 :=
    evalICmp_ugt_ofNat (a := n) (b := pk1) (by omega) (by omega) hnext
  unfold block64
  rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_add_imm_w (calls := calls)
    (env := e) (s := st) (d := "%65") (a := "%50") (w := 32)
    (x := BitVec.ofNat 32 sp) (c := 0x00000001#32) (ha := h50)]
  rw [h65sum]
  rw [denoteCode_shl_imm (calls := calls)
    (env := ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e) (s := st)
    (d := "%66") (a := "%46") (x := BitVec.ofNat 64 pk)
    (c := 0x0000000000000004#64) (ha := by block_lk)]
  rw [denoteCode_shl_imm (calls := calls)
    (env := ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e) (s := st)
    (d := "%67") (a := "%46") (x := BitVec.ofNat 64 pk)
    (c := 0x0000000000000022#64) (ha := by block_lk)]
  rw [denoteCode_add_imm (calls := calls)
    (env := ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e) (s := st)
    (d := "%68") (a := "%67") (x := (BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))
    (c := 0x0000000400000000#64) (ha := by block_lk)]
  rw [denoteCode_or_reg (calls := calls)
    (env := ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e) (s := st)
    (d := "%69") (a := "%66") (b := "%68")
    (x := (BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))
    (y := ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))
    (ha := by block_lk) (hb := by block_lk)]
  rw [denoteCode_or_imm (calls := calls)
    (env := ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e) (s := st)
    (d := "%70") (a := "%69")
    (x := ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) |||
      (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))
    (c := 0x0000000000000002#64) (ha := by block_lk)]
  rw [valueDispatch_denoteCode_gep64_reg (calls := calls)
    (env := ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e) (s := st)
    (d := "%71") (base := "%9") (off := "%52") (a := o) (idx := BitVec.ofNat 64 L)
    (hb := by block_lk) (ho := by block_lk)
    (hpos := by rw [h71addr]; omega)]
  rw [h71addr, Nat.mul_comm L 8]
  rw [denoteCode_store64 (calls := calls)
    (env := ("%71", .ptr (o + 8 * L)) :: ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e) (s := st)
    (v := "%70") (p := "%71") (x := valueDispatch_w70 pk) (a := o + 8 * L)
    (hv := by block_lk) (hp := by block_lk)]
  have hload' : readBytes (writeBytes st.mem (o + 8 * L)
      (natToBytes (valueDispatch_w70 pk).toNat 8)) (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4) := by
    rw [readBytes_writeBytes_outside st.mem _ 4 (epA + (k + 1) * 4) (o + 8 * L)
      (by rcases hdisjRec with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    exact hload
  rw [denoteCode_add_imm (calls := calls)
    (env := ("%71", .ptr (o + 8 * L)) :: ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8)) })
    (d := "%72") (a := "%52") (x := BitVec.ofNat 64 L)
    (c := 0x0000000000000001#64) (ha := by block_lk)]
  rw [h72sum]
  rw [firstCuts_denoteCode_gep32_reg (calls := calls)
    (env := ("%72", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%71", .ptr (o + 8 * L)) :: ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8)) })
    (d := "%73") (base := "%3") (off := "%48") (a := epA)
    (idx := BitVec.ofNat 64 (k + 1))
    (hb := by block_lk) (ho := by block_lk)
    (hpos := by rw [h73addr]; omega)]
  rw [h73addr]
  rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := calls)
    (env := ("%73", .ptr (epA + (k + 1) * 4)) :: ("%72", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%71", .ptr (o + 8 * L)) :: ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L)
      (natToBytes (valueDispatch_w70 pk).toNat 8)) })
    (d := "%74") (p := "%73") (a := epA + (k + 1) * 4)
    (v := BitVec.ofNat 32 pk1)
    (hp := by block_lk) (hv := hload')]
  rw [denoteCode_zext (calls := calls)
    (env := ("%74", .int 32 (BitVec.ofNat 32 pk1)) :: ("%73", .ptr (epA + (k + 1) * 4)) :: ("%72", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%71", .ptr (o + 8 * L)) :: ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8)) })
    (d := "%75") (v := "%74") (wIn := 32) (wOut := 64)
    (x := BitVec.ofNat 32 pk1) (hv := by block_lk)]
  rw [h75v]
  rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := calls)
    (env := ("%75", .int 64 (BitVec.ofNat 64 pk1)) :: ("%74", .int 32 (BitVec.ofNat 32 pk1)) :: ("%73", .ptr (epA + (k + 1) * 4)) :: ("%72", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%71", .ptr (o + 8 * L)) :: ("%70", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) ||| (0x0000000000000002#64 : BitVec 64))) :: ("%69", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) ||| (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)))) :: ("%68", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%67", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%66", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: ("%65", .int 32 (BitVec.ofNat 32 (sp + 1))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8)) })
    (d := "%76") (a := "%2") (b := "%75") (pred := .ugt) (w := 64)
    (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 pk1)
    (ha := by block_lk) (hb := by block_lk)]
  rw [h76v]
  simp only [denoteCode_nil, valueDispatch_e64, cells]

/-! ### The object cutpoint -/

/-- The object arm's environment after block 64: the cells the block installs
and the caller's environment, as one set of lookups stated on an abstract
environment.  A consumer reads them once instead of unfolding the block's
whole chain per fact. -/
theorem valueDispatch_e64_lookups (pk pk1 k sp L epA o n nxp xslot winA stkA : Nat)
    (e : Env)
    (h49 : lookupName e "%49" = some (.int 64 (BitVec.ofNat 64 k)))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h19 : lookupName e "%19" = some (.ptr xslot))
    (h5 : lookupName e "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h1 : lookupName e "%1" = some (.ptr winA))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%75" =
      some (.int 64 (BitVec.ofNat 64 pk1))) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%74" =
      some (.int 32 (BitVec.ofNat 32 pk1))) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%65" =
      some (.int 32 (BitVec.ofNat 32 (sp + 1)))) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%49" =
      some (.int 64 (BitVec.ofNat 64 k))) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%2" =
      some (.int 64 (BitVec.ofNat 64 n))) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%3" = some (.ptr epA)) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%19" = some (.ptr xslot)) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%5" =
      some (.int 64 (BitVec.ofNat 64 nxp))) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%9" = some (.ptr o)) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%72" =
      some (.int 64 (BitVec.ofNat 64 (L + 1)))) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%1" = some (.ptr winA)) ∧
    (lookupName (valueDispatch_e64 pk pk1 k sp L epA o e) "%20" = some (.ptr stkA)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h49
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h2
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h19
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h5
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h9
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h1
  · simp only [valueDispatch_e64]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h20

/-! ### Shared transports -/

/-- A state seen at an environment projects that environment. -/
theorem valueDispatch_stateAt_env (e : Env) (s : State) : (stateAt e s).env = e := rfl

/-- The lookups block 64 installs, stated on a named environment. -/
theorem valueDispatch_e64_lookups'
    (pk pk1 k sp L epA o n nxp xslot winA stkA : Nat) (e e' : Env)
    (he : e' = valueDispatch_e64 pk pk1 k sp L epA o e)
    (h49 : lookupName e "%49" = some (.int 64 (BitVec.ofNat 64 k)))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h19 : lookupName e "%19" = some (.ptr xslot))
    (h5 : lookupName e "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h1 : lookupName e "%1" = some (.ptr winA))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    (lookupName e' "%75" = some (.int 64 (BitVec.ofNat 64 pk1))) ∧
    (lookupName e' "%74" = some (.int 32 (BitVec.ofNat 32 pk1))) ∧
    (lookupName e' "%65" = some (.int 32 (BitVec.ofNat 32 (sp + 1)))) ∧
    (lookupName e' "%49" = some (.int 64 (BitVec.ofNat 64 k))) ∧
    (lookupName e' "%2" = some (.int 64 (BitVec.ofNat 64 n))) ∧
    (lookupName e' "%3" = some (.ptr epA)) ∧
    (lookupName e' "%19" = some (.ptr xslot)) ∧
    (lookupName e' "%5" = some (.int 64 (BitVec.ofNat 64 nxp))) ∧
    (lookupName e' "%9" = some (.ptr o)) ∧
    (lookupName e' "%72" = some (.int 64 (BitVec.ofNat 64 (L + 1)))) ∧
    (lookupName e' "%1" = some (.ptr winA)) ∧
    (lookupName e' "%20" = some (.ptr stkA)) := by
  subst he
  exact valueDispatch_e64_lookups pk pk1 k sp L epA o n nxp xslot winA stkA e
    h49 h2 h3 h19 h5 h9 h1 h20

/-! ### The object cutpoint, depth zero -/

/-- The block fields the object depth-zero store leaves at `98`: the record
store sets the block to `98` and the predecessor to the block it left. -/
theorem valueDispatch_obj_zero_markers (s3b s4b0 s4b s4 : State) (e64 : Env) (m : Mem)
    (hp3b : s3b.pc = "64")
    (hs4b0 : s4b0 = { s3b with pc := "98", pre := some s3b.pc })
    (hs4b : s4b = { s4b0 with mem := m })
    (hs4 : s4 = stateAt e64 s4b) :
    s4.pc = "98" ∧ s4.pre = some "64" := by
  subst hs4b0
  subst hs4b
  subst hs4
  refine ⟨?_, ?_⟩
  · simp only [stateAt]
  · simp only [stateAt, hp3b]

/-- Block 64's terminator dispatch at its exit state. -/
theorem valueDispatch_term64 (env : Env) (s : State) (bs : Mem)
    (h76 : evalOperand (stateAt env { s with mem := bs }) (.reg "%76") =
      some (.int 1 1)) :
    execTerm (stateAt env { s with mem := bs }) block64.term =
      .jump (stateAt env { s with pc := "98", pre := some s.pc, mem := bs }) := by
  simp only [block64, execTerm, h76]
  rfl

/-- Block 64's run on the depth-zero arm: the record store and its jump to `98`. -/
theorem valueDispatch_obj_zero_step64
    (sub : Calls) (e58 : Env) (s3b : State)
    (pk pk1 k sp L n epA o : Nat)
    (hp3b : s3b.pc = "64")
    (h50 : lookupName e58 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h46 : lookupName e58 "%46" = some (.int 64 (BitVec.ofNat 64 pk)))
    (h9 : lookupName e58 "%9" = some (.ptr o))
    (h52 : lookupName e58 "%52" = some (.int 64 (BitVec.ofNat 64 L)))
    (h3 : lookupName e58 "%3" = some (.ptr epA))
    (h48 : lookupName e58 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2 : lookupName e58 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hk1 : k + 1 < 2 ^ 63) (hL : L < 2 ^ 63) (hpk1 : pk1 < 2 ^ 32)
    (hload : readBytes s3b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4))
    (hdisjRec : epA + (k + 1) * 4 + 4 ≤ o + 8 * L ∨
      o + 8 * L + 8 ≤ epA + (k + 1) * 4)
    (hnext : pk1 < n) (hn : n < 2 ^ 64) :
    LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt e58 s3b) =
      .jump (stateAt (valueDispatch_e64 pk pk1 k sp L epA o e58)
        { s3b with pc := "98", pre := some s3b.pc, mem := writeBytes s3b.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8) }) := by
  have hbody64 := valueDispatch_run64_obj (walkCalls sub) e58 s3b pk pk1 k sp L n epA o
    h50 h46 h9 h52 h3 h48 h2 hk1 hL hpk1 hload hdisjRec hnext hn
  have hl : lookupName (valueDispatch_e64 pk pk1 k sp L epA o e58) "%76" =
      some (.int 1 1) := by
    simp only [valueDispatch_e64, cells]
    rw [lookupName_cons_self]
  have h76 : evalOperand (stateAt (valueDispatch_e64 pk pk1 k sp L epA o e58)
      { s3b with mem := writeBytes s3b.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8) }) (.reg "%76") =
      some (.int 1 1) := by
    exact evalOperand_reg_of _ _ _ _ hl
  have hterm := valueDispatch_term64
    (env := valueDispatch_e64 pk pk1 k sp L epA o e58) (s := s3b)
    (bs := writeBytes s3b.mem (o + 8 * L)
      (natToBytes (valueDispatch_w70 pk).toNat 8)) h76
  have hfind64 : walkCutFunction.findBlock "64" = some block64 := by decide
  have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
    (s := stateAt e58 s3b) (s' := stateAt (valueDispatch_e64 pk pk1 k sp L epA o e58)
      { s3b with mem := writeBytes s3b.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8) }) (b := block64)
    (by rw [show block64.name = "64" from rfl]; simpa only [stateAt] using hp3b)
    hfind64 hbody64
  exact h.trans hterm
/-- The simulation relation after the depth-zero record store: the lookups are
carried by the store's environment, the memory by the store's write. -/
theorem valueDispatch_obj_zero_sim
    (env : Env) (s0 s3b s4b s4 : State) (e64 : Env)
    (pk n k sp frame p : Nat) (stk : List Nat) (out : List UInt64)
    (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp = 0)
    (hmem3 : s3b.mem = s0.mem)
    (hs4b : s4b = { s3b with pc := "98", pre := some s3b.pc, mem := writeBytes s3b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w70 pk).toNat 8) })
    (hs4 : s4 = stateAt e64 s4b)
    (h2 : lookupName e64 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e64 "%3" = some (.ptr epA))
    (h19 : lookupName e64 "%19" = some (.ptr xslot))
    (h5 : lookupName e64 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e64 "%9" = some (.ptr o))
    (h72 : lookupName e64 "%72" = some (.int 64 (BitVec.ofNat 64 (out.length + 1))))
    (h1 : lookupName e64 "%1" = some (.ptr winA))
    (h20 : lookupName e64 "%20" = some (.ptr stkA))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (hbuf : RecordsAt (writeBytes s0.mem (o + 8 * out.length)
        (natToBytes (valueDispatch_w70 pk).toNat 8)) o
        (recWord 2 pk (pk + 1) :: out).reverse)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot) :
    WalkSim s4 n ep epA xslot xj nxp
      ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
        pk, recWord 2 pk (pk + 1) :: out⟩ o "%72" winA stkA := by
  have hmem : s4.mem = writeBytes s0.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w70 pk).toNat 8) := by
    simp only [hs4, hs4b, stateAt, hmem3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hs4, valueDispatch_stateAt_env] using h2
  · simpa only [hs4, valueDispatch_stateAt_env] using h3
  · intro j hj
    rw [hmem]
    rw [readBytes_writeBytes_outside s0.mem _ 4 (epA + j * 4) (o + 8 * out.length)
      (by rcases hdisjEp with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    exact hsim.hepMem j hj
  · simpa only [hs4, valueDispatch_stateAt_env] using h19
  · simpa only [hs4, valueDispatch_stateAt_env] using h5
  · rw [hmem]
    rw [readBytes_writeBytes_outside s0.mem _ 8 xslot (o + 8 * out.length)
      (by rcases hdisjX with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    exact hsim.hxjMem
  · simpa only [hs4, valueDispatch_stateAt_env] using h9
  · simpa only [hs4, valueDispatch_stateAt_env, List.length_cons] using h72
  · simpa only [hmem] using hbuf
  · simpa only [hs4, valueDispatch_stateAt_env] using h1
  · simpa only [hs4, valueDispatch_stateAt_env] using h20
  · intro j hj
    have hj' : j + 1 < sp + 1 := by simpa using hj
    rw [hsp0] at hj'
    exact absurd hj' (by omega)

/-- The depth-zero arm of the object cutpoint: block 58 sends the run to 64,
whose record store lands at 98.  The block 45/55/58 prefix and the lookups on
its final environment arrive from `value_cutpoint_object`. -/
theorem valueDispatch_obj_zero
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp = 0)
    (hpk1_32 : epAt ep n (k + 1) < 2 ^ 32)
    (hk1le : k + 1 ≤ ep.length)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n (k + 1) < n)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hatB : atB bs (epAt ep n k) = 0x7B)
    (hspd : sp < depthLimit l)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (s1 s2 : State)
    (h45 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1)
    (h55 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (hp1 : s1.pc = "55") (hp2 : s2.pc = "58")
    (e58 : Env) (s3b : State)
    (h58 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump (stateAt e58 s3b))
    (hp3b : s3b.pc = "64") (hmem3 : s3b.mem = s0.mem)
    (h50e58 : lookupName e58 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h46e58 : lookupName e58 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h9e58 : lookupName e58 "%9" = some (.ptr o))
    (h52e58 : lookupName e58 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)))
    (h3e58 : lookupName e58 "%3" = some (.ptr epA))
    (h48e58 : lookupName e58 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2e58 : lookupName e58 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h49e58 : lookupName e58 "%49" = some (.int 64 (BitVec.ofNat 64 k)))
    (h19e58 : lookupName e58 "%19" = some (.ptr xslot))
    (h5e58 : lookupName e58 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h1e58 : lookupName e58 "%1" = some (.ptr winA))
    (h20e58 : lookupName e58 "%20" = some (.ptr stkA))
    (e64 : Env) (s4b0 s4b s4 : State)
    (he64 : e64 = valueDispatch_e64 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length epA o e58)
    (hs4b0 : s4b0 = { s3b with pc := "98", pre := some s3b.pc })
    (hs4b : s4b = { s4b0 with mem := writeBytes s3b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8) })
    (hs4 : s4 = stateAt e64 s4b) :
    sp = 0 ∧ ∃ s1 s2 s3 s4,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        s1.pc = "55" ∧ s2.pc = "58" ∧ s3.pc = "64" ∧ s4.pc = "98" ∧
        s4.pre = some "64" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .objFirst
          ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
        WalkSim s4 n ep epA xslot xj nxp
          ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩
          o "%72" winA stkA ∧
        lookupName s4.env "%75" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s4.env "%74" =
          some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 1)))) ∧
        lookupName s4.env "%65" = some (.int 32 (BitVec.ofNat 32 (sp + 1))) ∧
        lookupName s4.env "%49" = some (.int 64 (BitVec.ofNat 64 k)) := by
  have hload0 : readBytes s3b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 (epAt ep n (k + 1))).toNat) 4) := by
    rw [hmem3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpk1_32]
    simpa only [stateAt] using hsim.hepMem (k + 1) hk1le
  have hs4b' : s4b = { s3b with pc := "98", pre := some s3b.pc, mem := writeBytes s3b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8) } := by
    rw [hs4b, hs4b0]
  have hstep64 := valueDispatch_obj_zero_step64 (sub := sub) (e58 := e58) (s3b := s3b)
    (pk := epAt ep n k) (pk1 := epAt ep n (k + 1)) (k := k) (sp := sp)
    (L := out.length) (n := n) (epA := epA) (o := o)
    hp3b
    h50e58 h46e58 h9e58 h52e58 h3e58 h48e58 h2e58
    hklt hcountlt hpk1_32 hload0
    (by rcases hdisjEp with h | h
        · left; omega
        · right; omega) hnext (by omega)
  have hmk := valueDispatch_obj_zero_markers (s3b := s3b) (s4b0 := s4b0) (s4b := s4b)
    (s4 := s4) (e64 := e64)
    (m := writeBytes s3b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8))
    hp3b hs4b0 hs4b hs4
  obtain ⟨lk75, lk74, lk65, lk49, lk2, lk3, lk19, lk5, lk9, lk72, lk1, lk20⟩ :=
    valueDispatch_e64_lookups' (pk := epAt ep n k) (pk1 := epAt ep n (k + 1))
      (k := k) (sp := sp) (L := out.length) (epA := epA) (o := o) (n := n)
      (nxp := nxp) (xslot := xslot) (winA := winA) (stkA := stkA)
      (e := e58) (e' := e64) he64
      h49e58 h2e58 h3e58 h19e58 h5e58 h9e58 h1e58 h20e58
  have hbuf : RecordsAt (writeBytes s0.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8)) o
      (recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out).reverse := by
    rw [List.reverse_cons]
    rw [valueDispatch_word_obj (epAt ep n k) hpos30]
    simpa [List.length_reverse] using
      (RecordsAt_append s0.mem o out.reverse
        (LeanLLVM.Refinement.recWord 2 (epAt ep n k) (epAt ep n k + 1)) hsim.hbuf)
  have hsimw := valueDispatch_obj_zero_sim (env := env) (s0 := s0) (s3b := s3b)
    (s4b := s4b) (s4 := s4) (e64 := e64)
    (pk := epAt ep n k) (n := n) (k := k) (sp := sp) (frame := frame) (p := p)
    (stk := stk) (out := out) (ep := ep) (epA := epA) (xslot := xslot) (xj := xj)
    (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
    hsp0 hmem3 hs4b' hs4 lk2 lk3 lk19 lk5 lk9 lk72 lk1 lk20 hsim hbuf
    hdisjEp hdisjX
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .value
      ⟨k, sp, frame, stk, p, out⟩ = .cont .objFirst
      ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
        epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_value_open_brace l bs ep xp hi n k sp frame stk out (epAt ep n k)
      rfl hatB hspd
  refine ⟨hsp0, s1, s2, stateAt e58 s3b, s4, h45, h55, h58,
    (by simpa only [hs4, hs4b', he64] using hstep64),
    hp1, hp2, ?_, hmk.1, hmk.2, hmodel, hsimw, ?_, ?_, ?_, ?_⟩
  · simpa only [stateAt] using hp3b
  · simpa only [hs4, valueDispatch_stateAt_env] using lk75
  · simpa only [hs4, valueDispatch_stateAt_env] using lk74
  · simpa only [hs4, valueDispatch_stateAt_env] using lk65
  · simpa only [hs4, valueDispatch_stateAt_env] using lk49

/-! ### The object cutpoint, depth above zero -/

/-- The block fields the object successor store leaves at `98`. -/
theorem valueDispatch_obj_pos_markers (s4b s5b0 s5b s5 : State) (e64 : Env) (m : Mem)
    (hp4 : s4b.pc = "64")
    (hs5b0 : s5b0 = { s4b with pc := "98", pre := some s4b.pc })
    (hs5b : s5b = { s5b0 with mem := m })
    (hs5 : s5 = stateAt e64 s5b) :
    s5.pc = "98" ∧ s5.pre = some "64" := by
  subst hs5b0
  subst hs5b
  subst hs5
  refine ⟨?_, ?_⟩
  · simp only [stateAt]
  · simp only [stateAt, hp4]

/-- Block 60's run on the successor arm: the enclosing frame byte's store and
its jump to `64`. -/
theorem valueDispatch_obj_pos_step60
    (sub : Calls) (e58 : Env) (s3bn : State) (e60 : Env) (s4b0 s4b s4 : State)
    (sp frame : Nat) (stkA : Nat)
    (hsp0 : sp ≠ 0) (hsp32 : sp < 2 ^ 32)
    (hp3b : s3bn.pc = "60")
    (he60 : e60 = ("%63", .ptr (stkA + (sp - 1))) ::
      ("%62", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
      ("%61", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e58)
    (hs4b0 : s4b0 = { s3bn with pc := "64", pre := some s3bn.pc })
    (hs4b : s4b = { s4b0 with mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) })
    (hs4 : s4 = stateAt e60 s4b)
    (h50 : lookupName e58 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h51 : lookupName e58 "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h20 : lookupName e58 "%20" = some (.ptr stkA)) :
    LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt e58 s3bn) = .jump s4 := by
  have hspos : 1 ≤ sp := by omega
  have hu32 : (BitVec.ofNat 32 sp : BitVec 32) + (0xffffffff#32 : BitVec 32) =
      BitVec.ofNat 32 (sp - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have hm : (BitVec.ofNat 32 sp).toNat = sp := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsp32]
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    have hr : (BitVec.ofNat 32 (sp - 1)).toNat = sp - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hm, hff, hr]
    rw [show sp + (2 ^ 32 - 1) = (sp - 1) + 1 * 2 ^ 32 by omega,
      Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have h62toNat : (BitVec.ofNat 64 ((BitVec.ofNat 32 (sp - 1)).toNat) : BitVec 64) =
      BitVec.ofNat 64 (sp - 1) := by
    have hinner : (BitVec.ofNat 32 (sp - 1)).toNat = sp - 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega : sp - 1 < 2 ^ 32)
    rw [hinner]
  have h63addr : ((BitVec.ofNat 64 (sp - 1)).signExtend 64).toNat = sp - 1 := by
    rw [show (BitVec.ofNat 64 (sp - 1)).signExtend 64 = BitVec.ofNat 64 (sp - 1)
      from by simp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sp - 1 < 2 ^ 64)]
  have hbody60 : denoteCode (walkCalls sub) block60.instrs (stateAt e58 s3bn) =
      some (stateAt e60 { s3bn with mem := (writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))}) := by
    unfold block60
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_add_imm_w (calls := walkCalls sub)
      (env := e58) (s := s3bn) (d := "%61") (a := "%50") (w := 32)
      (x := BitVec.ofNat 32 sp) (c := 0xffffffff#32) (ha := h50)]
    rw [hu32]
    rw [denoteCode_zext (calls := walkCalls sub)
      (env := ("%61", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e58) (s := s3bn)
      (d := "%62") (v := "%61") (wIn := 32) (wOut := 64)
      (x := BitVec.ofNat 32 (sp - 1)) (hv := by block_lk)]
    rw [h62toNat]
    rw [denoteCode_gep8_reg (calls := walkCalls sub)
      (env := ("%62", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
        ("%61", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e58) (s := s3bn)
      (d := "%63") (base := "%20") (off := "%62") (a := stkA)
      (idx := BitVec.ofNat 64 (sp - 1))
      (hb := by block_lk) (ho := by block_lk) (hpos := by rw [h63addr]; omega)]
    rw [h63addr]
    rw [valueDispatch_denoteCode_store8 (calls := walkCalls sub)
      (env := ("%63", .ptr (stkA + (sp - 1))) ::
        ("%62", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
        ("%61", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e58) (s := s3bn)
      (v := "%51") (p := "%63") (x := BitVec.ofNat 8 frame) (a := stkA + (sp - 1))
      (hv := by block_lk) (hp := by block_lk)]
    simp only [denoteCode_nil, cells]
    rw [he60]
  have hterm60 : execTerm (stateAt e60
      { s3bn with mem := (writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))}) block60.term = .jump s4 := by
    rw [hs4, hs4b, hs4b0]
    simp only [block60, execTerm]
    rfl
  have hfind60 : walkCutFunction.findBlock "60" = some block60 := by decide
  have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
    (s := stateAt e58 s3bn) (s' := stateAt e60
      { s3bn with mem := (writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))}) (b := block60)
    (by rw [show block60.name = "60" from rfl]; simpa only [stateAt] using hp3b)
    hfind60 hbody60
  rw [h, hterm60]

/-- Block 64's run on the successor arm: the record store after block 60's
stack write and its jump to `98`. -/
theorem valueDispatch_obj_pos_step64
    (sub : Calls) (e60 : Env) (s4b : State)
    (pk pk1 k sp L n epA o : Nat)
    (hp4 : s4b.pc = "64")
    (h50 : lookupName e60 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h46 : lookupName e60 "%46" = some (.int 64 (BitVec.ofNat 64 pk)))
    (h9 : lookupName e60 "%9" = some (.ptr o))
    (h52 : lookupName e60 "%52" = some (.int 64 (BitVec.ofNat 64 L)))
    (h3 : lookupName e60 "%3" = some (.ptr epA))
    (h48 : lookupName e60 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2 : lookupName e60 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hk1 : k + 1 < 2 ^ 63) (hL : L < 2 ^ 63) (hpk1 : pk1 < 2 ^ 32)
    (hload : readBytes s4b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4))
    (hdisjRec : epA + (k + 1) * 4 + 4 ≤ o + 8 * L ∨
      o + 8 * L + 8 ≤ epA + (k + 1) * 4)
    (hnext : pk1 < n) (hn : n < 2 ^ 64) :
    LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt e60 s4b) =
      .jump (stateAt (valueDispatch_e64 pk pk1 k sp L epA o e60)
        { s4b with pc := "98", pre := some s4b.pc, mem := writeBytes s4b.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8) }) := by
  have hbody64 := valueDispatch_run64_obj (walkCalls sub) e60 s4b pk pk1 k sp L n epA o
    h50 h46 h9 h52 h3 h48 h2 hk1 hL hpk1 hload hdisjRec hnext hn
  have hl : lookupName (valueDispatch_e64 pk pk1 k sp L epA o e60) "%76" =
      some (.int 1 1) := by
    simp only [valueDispatch_e64, cells]
    rw [lookupName_cons_self]
  have h76 : evalOperand (stateAt (valueDispatch_e64 pk pk1 k sp L epA o e60)
      { s4b with mem := writeBytes s4b.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8) }) (.reg "%76") =
      some (.int 1 1) := by
    exact evalOperand_reg_of _ _ _ _ hl
  have hterm := valueDispatch_term64
    (env := valueDispatch_e64 pk pk1 k sp L epA o e60) (s := s4b)
    (bs := writeBytes s4b.mem (o + 8 * L)
      (natToBytes (valueDispatch_w70 pk).toNat 8)) h76
  have hfind64 : walkCutFunction.findBlock "64" = some block64 := by decide
  have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
    (s := stateAt e60 s4b) (s' := stateAt (valueDispatch_e64 pk pk1 k sp L epA o e60)
      { s4b with mem := writeBytes s4b.mem (o + 8 * L) (natToBytes (valueDispatch_w70 pk).toNat 8) }) (b := block64)
    (by rw [show block64.name = "64" from rfl]; simpa only [stateAt] using hp4)
    hfind64 hbody64
  exact h.trans hterm
/-- The simulation relation after the successor arm's two stores. -/
theorem valueDispatch_obj_pos_sim
    (env : Env) (s0 s3bn s4b s5b s5 : State) (e64 : Env)
    (pk n k sp frame p : Nat) (stk : List Nat) (out : List UInt64)
    (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp ≠ 0)
    (hmem3 : s3bn.mem = s0.mem)
    (hs4b : s4b = { s3bn with pc := "64", pre := some s3bn.pc, mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) })
    (hs5b : s5b = { s4b with pc := "98", pre := some s4b.pc, mem := writeBytes s4b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w70 pk).toNat 8) })
    (hs5 : s5 = stateAt e64 s5b)
    (h2 : lookupName e64 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e64 "%3" = some (.ptr epA))
    (h19 : lookupName e64 "%19" = some (.ptr xslot))
    (h5 : lookupName e64 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e64 "%9" = some (.ptr o))
    (h72 : lookupName e64 "%72" = some (.int 64 (BitVec.ofNat 64 (out.length + 1))))
    (h1 : lookupName e64 "%1" = some (.ptr winA))
    (h20 : lookupName e64 "%20" = some (.ptr stkA))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (hbuf : RecordsAt (writeBytes (writeBytes s0.mem (stkA + (sp - 1))
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
      (o + 8 * out.length) (natToBytes (valueDispatch_w70 pk).toNat 8)) o
      (recWord 2 pk (pk + 1) :: out).reverse)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA) :
    WalkSim s5 n ep epA xslot xj nxp
      ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
        pk, recWord 2 pk (pk + 1) :: out⟩ o "%72" winA stkA := by
  have hspos : 1 ≤ sp := by omega
  have hmem : s5.mem = writeBytes (writeBytes s0.mem (stkA + (sp - 1))
      (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
      (o + 8 * out.length) (natToBytes (valueDispatch_w70 pk).toNat 8) := by
    simp only [hs5, hs5b, hs4b, stateAt, hmem3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hs5, valueDispatch_stateAt_env] using h2
  · simpa only [hs5, valueDispatch_stateAt_env] using h3
  · intro j hj
    rw [hmem]
    rw [readBytes_writeBytes_outside _ _ 4 (epA + j * 4) (o + 8 * out.length)
      (by rcases hdisjEp with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    rw [readBytes_writeBytes_outside s0.mem _ 4 (epA + j * 4) (stkA + (sp - 1))
      (by rcases hdisjStkEp with h | h
          · right; simp only [natToBytes_length]; omega
          · left; omega)]
    exact hsim.hepMem j hj
  · simpa only [hs5, valueDispatch_stateAt_env] using h19
  · simpa only [hs5, valueDispatch_stateAt_env] using h5
  · rw [hmem]
    rw [readBytes_writeBytes_outside _ _ 8 xslot (o + 8 * out.length)
      (by rcases hdisjX with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    rw [readBytes_writeBytes_outside s0.mem _ 8 xslot (stkA + (sp - 1))
      (by rcases hdisjStkX with h | h
          · right; simp only [natToBytes_length]; omega
          · left; omega)]
    exact hsim.hxjMem
  · simpa only [hs5, valueDispatch_stateAt_env] using h9
  · simpa only [hs5, valueDispatch_stateAt_env, List.length_cons] using h72
  · simpa only [hmem] using hbuf
  · simpa only [hs5, valueDispatch_stateAt_env] using h1
  · simpa only [hs5, valueDispatch_stateAt_env] using h20
  · intro j hj
    rw [if_neg hsp0]
    have hjsp : j < sp := by
      have hj' : j + 1 < sp + 1 := by simpa using hj
      omega
    by_cases hj0 : j = 0
    · subst hj0
      rw [hmem]
      rw [readBytes_writeBytes_outside _ _ 1 (stkA + (sp + 1 - 2 - 0))
        (o + 8 * out.length)
        (by rcases hdisjStkO with h | h
            · left; omega
            · right; simp only [natToBytes_length]; omega)]
      rw [show stkA + (sp + 1 - 2 - 0) = stkA + (sp - 1) by omega]
      have hsame := readBytes_writeBytes_same s0.mem
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) (addr := stkA + (sp - 1))
      rw [show (natToBytes ((BitVec.ofNat 8 frame).toNat) 1).length = 1
        from natToBytes_length _ _] at hsame
      rw [hsame]
      rw [valueDispatch_natToBytes_ofNat8]
      rfl
    · rw [hmem]
      rw [readBytes_writeBytes_outside _ _ 1 (stkA + (sp + 1 - 2 - j))
        (o + 8 * out.length)
        (by rcases hdisjStkO with h | h
            · left; omega
            · right; simp only [natToBytes_length]; omega)]
      rw [readBytes_writeBytes_outside s0.mem _ 1 (stkA + (sp + 1 - 2 - j))
        (stkA + (sp - 1))
        (by left; omega)]
      rw [show (frame :: stk).getD j 0 = stk.getD (j - 1) 0 by
        cases j with
        | zero => exact absurd rfl hj0
        | succ j => rfl]
      rw [show stkA + (sp + 1 - 2 - j) = stkA + (sp - 2 - (j - 1)) by omega]
      exact hsim.hstk (j - 1) (by show (j - 1) + 1 < sp; omega)

/-- The record buffer after the successor arm's two stores. -/
theorem valueDispatch_obj_pos_buf
    (env : Env) (s0 : State) (pk n k sp frame p : Nat) (stk : List Nat)
    (out : List UInt64) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (hpos30 : pk + 1 < 2 ^ 30)
    (hspos : 1 ≤ sp)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA) :
    RecordsAt (writeBytes (writeBytes s0.mem (stkA + (sp - 1))
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
      (o + 8 * out.length) (natToBytes (valueDispatch_w70 pk).toNat 8)) o
      (recWord 2 pk (pk + 1) :: out).reverse := by
  have hrec := RecordsAt_append s0.mem o out.reverse
    (LeanLLVM.Refinement.recWord 2 pk (pk + 1)) hsim.hbuf
  rw [valueDispatch_word_obj pk hpos30]
  intro i hi
  rw [List.reverse_cons]
  have hiL : i ≤ out.length := by
    have := hi
    simp only [List.length_cons, List.length_reverse] at this
    omega
  by_cases hlt : i < out.length
  · have hget : (out.reverse ++ [LeanLLVM.Refinement.recWord 2 pk (pk + 1)]).getD i 0
        = out.reverse.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_reverse]; omega)]
    rw [hget]
    rw [valueDispatch_readBytes_double_write_below s0.mem
      (natToBytes ((BitVec.ofNat 8 frame).toNat) 1)
      (natToBytes (LeanLLVM.Refinement.recWord 2 pk (pk + 1)).toNat 8)
      (stkA + (sp - 1)) (o + 8 * out.length) o i (by omega)
      (by rcases hdisjStkO with h | h
          · left; simp only [natToBytes_length]; omega
          · right; omega)]
    have hmem := hrec i (by
      simp only [List.length_append, List.length_reverse, List.length_cons,
        List.length_nil]
      omega)
    rw [hget] at hmem
    simpa only [List.length_reverse] using hmem
  · have hie : i = out.length := by omega
    subst hie
    have hsame : readBytes (writeBytes (writeBytes s0.mem (stkA + (sp - 1))
          (natToBytes ((BitVec.ofNat 8 frame).toNat) 1)) (o + 8 * out.length)
          (natToBytes (LeanLLVM.Refinement.recWord 2 pk (pk + 1)).toNat 8))
        (o + 8 * out.length) 8 =
        some (natToBytes (LeanLLVM.Refinement.recWord 2 pk (pk + 1)).toNat 8) := by
      simpa only [natToBytes_length] using
        (readBytes_writeBytes_same
          (writeBytes s0.mem (stkA + (sp - 1))
            (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
          (natToBytes (LeanLLVM.Refinement.recWord 2 pk (pk + 1)).toNat 8)
          (addr := o + 8 * out.length))
    rw [hsame]
    rw [show out.length = out.reverse.length from (List.length_reverse).symm]
    rw [getD_append_singleton]

/-- The depth-above-zero arm of the object cutpoint: block 58 sends the run
through block 60's stack store and then block 64's record store, landing at
98. -/
theorem valueDispatch_obj_pos
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp ≠ 0)
    (hpk1_32 : epAt ep n (k + 1) < 2 ^ 32)
    (hk1le : k + 1 ≤ ep.length)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n (k + 1) < n)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hatB : atB bs (epAt ep n k) = 0x7B)
    (hspd : sp < depthLimit l)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (s1 s2 : State)
    (h45 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1)
    (h55 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (hp1 : s1.pc = "55") (hp2 : s2.pc = "58")
    (e58 : Env) (s3bn : State)
    (h58 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump (stateAt e58 s3bn))
    (hp3b : s3bn.pc = "60") (hmem3 : s3bn.mem = s0.mem)
    (h50e58 : lookupName e58 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h46e58 : lookupName e58 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h9e58 : lookupName e58 "%9" = some (.ptr o))
    (h52e58 : lookupName e58 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)))
    (h3e58 : lookupName e58 "%3" = some (.ptr epA))
    (h48e58 : lookupName e58 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2e58 : lookupName e58 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h49e58 : lookupName e58 "%49" = some (.int 64 (BitVec.ofNat 64 k)))
    (h19e58 : lookupName e58 "%19" = some (.ptr xslot))
    (h5e58 : lookupName e58 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h1e58 : lookupName e58 "%1" = some (.ptr winA))
    (h20e58 : lookupName e58 "%20" = some (.ptr stkA))
    (h51e58 : lookupName e58 "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (e60 : Env) (e64 : Env) (s4b0 s4b s4 s5b0 s5b s5 : State)
    (he60 : e60 = ("%63", .ptr (stkA + (sp - 1))) ::
      ("%62", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
      ("%61", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e58)
    (he64 : e64 = valueDispatch_e64 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length
      epA o e60)
    (hs4b0 : s4b0 = { s3bn with pc := "64", pre := some s3bn.pc })
    (hs4b : s4b = { s4b0 with mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) })
    (hs4 : s4 = stateAt e60 s4b)
    (hs5b0 : s5b0 = { s4b with pc := "98", pre := some s4b.pc })
    (hs5b : s5b = { s5b0 with mem := writeBytes s4b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8) })
    (hs5 : s5 = stateAt e64 s5b) :
    sp ≠ 0 ∧ ∃ s1 s2 s3 s4 s5,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 ∧
        s1.pc = "55" ∧ s2.pc = "58" ∧ s3.pc = "60" ∧
        s4.pc = "64" ∧ s5.pc = "98" ∧ s5.pre = some "64" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .objFirst
          ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
        WalkSim s5 n ep epA xslot xj nxp
          ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩
          o "%72" winA stkA ∧
        lookupName s5.env "%75" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s5.env "%74" =
          some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 1)))) ∧
        lookupName s5.env "%65" = some (.int 32 (BitVec.ofNat 32 (sp + 1))) ∧
        lookupName s5.env "%49" = some (.int 64 (BitVec.ofNat 64 k)) := by
  have hsp32 : sp < 2 ^ 32 := by
    have := valueDispatch_depthLimit_lt l
    omega
  have hs4b' : s4b = { s3bn with pc := "64", pre := some s3bn.pc, mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) } := by
    rw [hs4b, hs4b0]
  have hs5b' : s5b = { s4b with pc := "98", pre := some s4b.pc, mem := writeBytes s4b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8) } := by
    rw [hs5b, hs5b0]
  have hp4 : s4b.pc = "64" := by
    rw [hs4b']
  have hload : readBytes s4b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 (epAt ep n (k + 1))).toNat) 4) := by
    have hs4bm : s4b.mem = writeBytes s0.mem (stkA + (sp - 1))
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) := by
      simp only [hs4b', hmem3]
    have hval : (BitVec.ofNat 32 (epAt ep n (k + 1))).toNat =
        epAt ep n (k + 1) := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hpk1_32
    rw [hs4bm, hval]
    rw [readBytes_writeBytes_outside s0.mem _ 4 (epA + (k + 1) * 4)
      (stkA + (sp - 1))
      (by rcases hdisjStkEp with h | h
          · right; simp only [natToBytes_length]; omega
          · left; omega)]
    exact hsim.hepMem (k + 1) hk1le
  have h50e60 : lookupName e60 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h50e58
  have h46e60 : lookupName e60 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h46e58
  have h9e60 : lookupName e60 "%9" = some (.ptr o) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h9e58
  have h52e60 : lookupName e60 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h52e58
  have h3e60 : lookupName e60 "%3" = some (.ptr epA) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3e58
  have h48e60 : lookupName e60 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h48e58
  have h2e60 : lookupName e60 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h2e58
  have h49e60 : lookupName e60 "%49" = some (.int 64 (BitVec.ofNat 64 k)) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h49e58
  have h19e60 : lookupName e60 "%19" = some (.ptr xslot) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h19e58
  have h5e60 : lookupName e60 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h5e58
  have h1e60 : lookupName e60 "%1" = some (.ptr winA) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h1e58
  have h20e60 : lookupName e60 "%20" = some (.ptr stkA) := by
    rw [he60]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h20e58
  have hstep60 := valueDispatch_obj_pos_step60 (sub := sub) (e58 := e58)
    (s3bn := s3bn) (e60 := e60) (s4b0 := s4b0) (s4b := s4b) (s4 := s4)
    (sp := sp) (frame := frame) (stkA := stkA)
    hsp0 hsp32 hp3b he60 hs4b0 hs4b hs4 h50e58 h51e58 h20e58
  have hstep64 := valueDispatch_obj_pos_step64 (sub := sub) (e60 := e60)
    (s4b := s4b)
    (pk := epAt ep n k) (pk1 := epAt ep n (k + 1)) (k := k) (sp := sp)
    (L := out.length) (n := n) (epA := epA) (o := o)
    hp4
    h50e60 h46e60 h9e60 h52e60 h3e60 h48e60 h2e60
    hklt hcountlt hpk1_32 hload
    (by rcases hdisjEp with h | h
        · left; omega
        · right; omega) hnext (by omega)
  have hmk := valueDispatch_obj_pos_markers (s4b := s4b) (s5b0 := s5b0) (s5b := s5b)
    (s5 := s5) (e64 := e64)
    (m := writeBytes s4b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8))
    hp4 hs5b0 hs5b hs5
  obtain ⟨lk75, lk74, lk65, lk49, lk2, lk3, lk19, lk5, lk9, lk72, lk1, lk20⟩ :=
    valueDispatch_e64_lookups' (pk := epAt ep n k) (pk1 := epAt ep n (k + 1))
      (k := k) (sp := sp) (L := out.length) (epA := epA) (o := o) (n := n)
      (nxp := nxp) (xslot := xslot) (winA := winA) (stkA := stkA)
      (e := e60) (e' := e64) he64
      h49e60 h2e60 h3e60 h19e60 h5e60 h9e60 h1e60 h20e60
  have hbuf := valueDispatch_obj_pos_buf (env := env) (s0 := s0)
    (pk := epAt ep n k) (n := n) (k := k) (sp := sp) (frame := frame) (p := p)
    (stk := stk) (out := out) (ep := ep) (epA := epA) (xslot := xslot) (xj := xj)
    (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
    hsim hpos30 (by omega) hdisjStkO
  have hsimw := valueDispatch_obj_pos_sim (env := env) (s0 := s0) (s3bn := s3bn)
    (s4b := s4b) (s5b := s5b) (s5 := s5) (e64 := e64)
    (pk := epAt ep n k) (n := n) (k := k) (sp := sp) (frame := frame) (p := p)
    (stk := stk) (out := out) (ep := ep) (epA := epA) (xslot := xslot) (xj := xj)
    (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
    hsp0 hmem3 hs4b' hs5b' hs5 lk2 lk3 lk19 lk5 lk9 lk72 lk1 lk20 hsim hbuf
    hdisjEp hdisjX hdisjStkEp hdisjStkX hdisjStkO
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .value
      ⟨k, sp, frame, stk, p, out⟩ = .cont .objFirst
      ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
        epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_value_open_brace l bs ep xp hi n k sp frame stk out (epAt ep n k)
      rfl hatB hspd
  refine ⟨hsp0, s1, s2, stateAt e58 s3bn, s4, s5, h45, h55, h58, hstep60,
    (by simpa only [hs4, hs5, hs5b', he64] using hstep64),
    hp1, hp2, ?_, ?_, hmk.1, hmk.2, hmodel, hsimw, ?_, ?_, ?_, ?_⟩
  · simpa only [stateAt] using hp3b
  · simpa only [hs4, stateAt] using hp4
  · simpa only [hs5, valueDispatch_stateAt_env] using lk75
  · simpa only [hs5, valueDispatch_stateAt_env] using lk74
  · simpa only [hs5, valueDispatch_stateAt_env] using lk65
  · simpa only [hs5, valueDispatch_stateAt_env] using lk49

/-! ### Block 86's run: the array arm's record store -/

/-- Block 86's binder environment, newest first. -/
def valueDispatch_e86 (pk pk1 k sp L epA o : Nat) (e : Env) : Env :=
  ("%96", .int 1 1) :: ("%95", .int 64 (BitVec.ofNat 64 pk1)) :: ("%94", .int 32 (BitVec.ofNat 32 pk1)) :: ("%93", .ptr (epA + (k + 1) * 4)) :: ("%92", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%91", .ptr (o + 8 * L)) :: ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e

/-- **Block 86's instruction run.** -/
theorem valueDispatch_run86_arr (calls : Calls) (e : Env) (st : State)
    (pk pk1 k sp L n epA o : Nat)
    (h46 : lookupName e "%46" = some (.int 64 (BitVec.ofNat 64 pk)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h52 : lookupName e "%52" = some (.int 64 (BitVec.ofNat 64 L)))
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h48 : lookupName e "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hk1 : k + 1 < 2 ^ 63) (hL : L < 2 ^ 63) (hpk1 : pk1 < 2 ^ 32)
    (hload : readBytes st.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4))
    (hdisjRec : epA + (k + 1) * 4 + 4 ≤ o + 8 * L ∨
      o + 8 * L + 8 ≤ epA + (k + 1) * 4)
    (hnext : pk1 < n) (hn : n < 2 ^ 64) :
    denoteCode calls block86.instrs (stateAt e st) =
      some (stateAt (valueDispatch_e86 pk pk1 k sp L epA o e)
        { st with mem :=
            (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8))}) := by
  have h72sum : (BitVec.ofNat 64 L : BitVec 64) +
      (0x0000000000000001#64 : BitVec 64) = BitVec.ofNat 64 (L + 1) := by
    rw [BitVec.ofNat_add_ofNat]
  have h75v : (BitVec.ofNat 64 ((BitVec.ofNat 32 pk1).toNat) : BitVec 64) =
      BitVec.ofNat 64 pk1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpk1]
  have h73addr : ((BitVec.ofNat 64 (k + 1)).signExtend 64).toNat = k + 1 := by
    rw [show (BitVec.ofNat 64 (k + 1)).signExtend 64 = BitVec.ofNat 64 (k + 1)
      from by simp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
  have h71addr : ((BitVec.ofNat 64 L).toNat : Nat) = L := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : L < 2 ^ 64)]
  have h76v : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 pk1) = 1 :=
    evalICmp_ugt_ofNat (a := n) (b := pk1) (by omega) (by omega) hnext
  unfold block86
  rw [denoteCode_shl_imm (calls := calls) (env := e) (s := st)
    (d := "%87") (a := "%46") (x := BitVec.ofNat 64 pk)
    (c := 0x0000000000000004#64) (ha := h46)]
  rw [denoteCode_shl_imm (calls := calls)
    (env := ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e) (s := st)
    (d := "%88") (a := "%46") (x := BitVec.ofNat 64 pk)
    (c := 0x0000000000000022#64) (ha := by block_lk)]
  rw [denoteCode_add_imm (calls := calls)
    (env := ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e) (s := st)
    (d := "%89") (a := "%88") (x := (BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))
    (c := 0x0000000400000000#64) (ha := by block_lk)]
  rw [denoteCode_or_reg (calls := calls)
    (env := ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e) (s := st)
    (d := "%90") (a := "%89") (b := "%87")
    (x := ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))
    (y := (BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)) (ha := by block_lk) (hb := by block_lk)]
  rw [valueDispatch_denoteCode_gep64_reg (calls := calls)
    (env := ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e) (s := st)
    (d := "%91") (base := "%9") (off := "%52") (a := o) (idx := BitVec.ofNat 64 L)
    (hb := by block_lk) (ho := by block_lk)
    (hpos := by rw [h71addr]; omega)]
  rw [h71addr, Nat.mul_comm L 8]
  rw [denoteCode_store64 (calls := calls)
    (env := ("%91", .ptr (o + 8 * L)) :: ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e) (s := st)
    (v := "%90") (p := "%91") (x := valueDispatch_w90 pk) (a := o + 8 * L)
    (hv := by block_lk) (hp := by block_lk)]
  have hload' : readBytes (writeBytes st.mem (o + 8 * L)
      (natToBytes (valueDispatch_w90 pk).toNat 8)) (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4) := by
    rw [readBytes_writeBytes_outside st.mem _ 4 (epA + (k + 1) * 4) (o + 8 * L)
      (by rcases hdisjRec with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    exact hload
  rw [denoteCode_add_imm (calls := calls)
    (env := ("%91", .ptr (o + 8 * L)) :: ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8)) })
    (d := "%92") (a := "%52") (x := BitVec.ofNat 64 L)
    (c := 0x0000000000000001#64) (ha := by block_lk)]
  rw [h72sum]
  rw [firstCuts_denoteCode_gep32_reg (calls := calls)
    (env := ("%92", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%91", .ptr (o + 8 * L)) :: ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8)) })
    (d := "%93") (base := "%3") (off := "%48") (a := epA)
    (idx := BitVec.ofNat 64 (k + 1))
    (hb := by block_lk) (ho := by block_lk)
    (hpos := by rw [h73addr]; omega)]
  rw [h73addr]
  rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := calls)
    (env := ("%93", .ptr (epA + (k + 1) * 4)) :: ("%92", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%91", .ptr (o + 8 * L)) :: ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L)
      (natToBytes (valueDispatch_w90 pk).toNat 8)) })
    (d := "%94") (p := "%93") (a := epA + (k + 1) * 4)
    (v := BitVec.ofNat 32 pk1)
    (hp := by block_lk) (hv := hload')]
  rw [denoteCode_zext (calls := calls)
    (env := ("%94", .int 32 (BitVec.ofNat 32 pk1)) :: ("%93", .ptr (epA + (k + 1) * 4)) :: ("%92", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%91", .ptr (o + 8 * L)) :: ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8)) })
    (d := "%95") (v := "%94") (wIn := 32) (wOut := 64)
    (x := BitVec.ofNat 32 pk1) (hv := by block_lk)]
  rw [h75v]
  rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := calls)
    (env := ("%95", .int 64 (BitVec.ofNat 64 pk1)) :: ("%94", .int 32 (BitVec.ofNat 32 pk1)) :: ("%93", .ptr (epA + (k + 1) * 4)) :: ("%92", .int 64 (BitVec.ofNat 64 (L + 1))) :: ("%91", .ptr (o + 8 * L)) :: ("%90", .int 64 ((((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64)) ||| ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat)))) :: ("%89", .int 64 (((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat)) + (0x0000000400000000#64 : BitVec 64))) :: ("%88", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000022#64 : BitVec 64).toNat))) :: ("%87", .int 64 ((BitVec.ofNat 64 pk) <<< ((0x0000000000000004#64 : BitVec 64).toNat))) :: e)
    (s := { st with mem := (writeBytes st.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8)) })
    (d := "%96") (a := "%2") (b := "%95") (pred := .ugt) (w := 64)
    (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 pk1)
    (ha := by block_lk) (hb := by block_lk)]
  rw [h76v]
  simp only [denoteCode_nil, valueDispatch_e86, cells]

/-! ### The array cutpoint -/

/-- The array arm's environment after block 86: the cells the block installs
and the caller's environment, as one set of lookups stated on an abstract
environment.  A consumer reads them once instead of unfolding the block's
whole chain per fact. -/
theorem valueDispatch_e86_lookups (pk pk1 k sp L epA o n nxp xslot winA stkA : Nat)
    (e : Env)
    (h48 : lookupName e "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h50 : lookupName e "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h19 : lookupName e "%19" = some (.ptr xslot))
    (h5 : lookupName e "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h1 : lookupName e "%1" = some (.ptr winA))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%95" =
      some (.int 64 (BitVec.ofNat 64 pk1))) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%48" =
      some (.int 64 (BitVec.ofNat 64 (k + 1)))) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%50" =
      some (.int 32 (BitVec.ofNat 32 sp))) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%2" =
      some (.int 64 (BitVec.ofNat 64 n))) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%3" = some (.ptr epA)) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%19" = some (.ptr xslot)) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%5" =
      some (.int 64 (BitVec.ofNat 64 nxp))) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%9" = some (.ptr o)) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%92" =
      some (.int 64 (BitVec.ofNat 64 (L + 1)))) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%1" = some (.ptr winA)) ∧
    (lookupName (valueDispatch_e86 pk pk1 k sp L epA o e) "%20" = some (.ptr stkA)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h48
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h50
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h2
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h19
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h5
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h9
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h1
  · simp only [valueDispatch_e86]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h20

/-- The lookups block 86 installs, stated on a named environment. -/
theorem valueDispatch_e86_lookups'
    (pk pk1 k sp L epA o n nxp xslot winA stkA : Nat) (e e' : Env)
    (he : e' = valueDispatch_e86 pk pk1 k sp L epA o e)
    (h48 : lookupName e "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h50 : lookupName e "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h19 : lookupName e "%19" = some (.ptr xslot))
    (h5 : lookupName e "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h1 : lookupName e "%1" = some (.ptr winA))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    (lookupName e' "%95" = some (.int 64 (BitVec.ofNat 64 pk1))) ∧
    (lookupName e' "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1)))) ∧
    (lookupName e' "%50" = some (.int 32 (BitVec.ofNat 32 sp))) ∧
    (lookupName e' "%2" = some (.int 64 (BitVec.ofNat 64 n))) ∧
    (lookupName e' "%3" = some (.ptr epA)) ∧
    (lookupName e' "%19" = some (.ptr xslot)) ∧
    (lookupName e' "%5" = some (.int 64 (BitVec.ofNat 64 nxp))) ∧
    (lookupName e' "%9" = some (.ptr o)) ∧
    (lookupName e' "%92" = some (.int 64 (BitVec.ofNat 64 (L + 1)))) ∧
    (lookupName e' "%1" = some (.ptr winA)) ∧
    (lookupName e' "%20" = some (.ptr stkA)) := by
  subst he
  exact valueDispatch_e86_lookups pk pk1 k sp L epA o n nxp xslot winA stkA e
    h48 h50 h2 h3 h19 h5 h9 h1 h20

/-! ### The array cutpoint, depth zero -/

/-- The block fields the array depth-zero store leaves at `244`. -/
theorem valueDispatch_arr_zero_markers (s3b s4b0 s4b s4 : State) (e86 : Env) (m : Mem)
    (hp3b : s3b.pc = "86")
    (hs4b0 : s4b0 = { s3b with pc := "244", pre := some s3b.pc })
    (hs4b : s4b = { s4b0 with mem := m })
    (hs4 : s4 = stateAt e86 s4b) :
    s4.pc = "244" ∧ s4.pre = some "86" := by
  subst hs4b0
  subst hs4b
  subst hs4
  refine ⟨?_, ?_⟩
  · simp only [stateAt]
  · simp only [stateAt, hp3b]

/-- Block 86's terminator dispatch at its exit state. -/
theorem valueDispatch_term86 (env : Env) (s : State) (bs : Mem)
    (h96 : evalOperand (stateAt env { s with mem := bs }) (.reg "%96") =
      some (.int 1 1)) :
    execTerm (stateAt env { s with mem := bs }) block86.term =
      .jump (stateAt env { s with pc := "244", pre := some s.pc, mem := bs }) := by
  simp only [block86, execTerm, h96]
  rfl

/-- Block 86's run on the depth-zero arm: the record store and its jump to `244`. -/
theorem valueDispatch_arr_zero_step86
    (sub : Calls) (e80 : Env) (s3b : State)
    (pk pk1 k sp L n epA o : Nat)
    (hp3b : s3b.pc = "86")
    (h46 : lookupName e80 "%46" = some (.int 64 (BitVec.ofNat 64 pk)))
    (h9 : lookupName e80 "%9" = some (.ptr o))
    (h52 : lookupName e80 "%52" = some (.int 64 (BitVec.ofNat 64 L)))
    (h3 : lookupName e80 "%3" = some (.ptr epA))
    (h48 : lookupName e80 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2 : lookupName e80 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hk1 : k + 1 < 2 ^ 63) (hL : L < 2 ^ 63) (hpk1 : pk1 < 2 ^ 32)
    (hload : readBytes s3b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4))
    (hdisjRec : epA + (k + 1) * 4 + 4 ≤ o + 8 * L ∨
      o + 8 * L + 8 ≤ epA + (k + 1) * 4)
    (hnext : pk1 < n) (hn : n < 2 ^ 64) :
    LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt e80 s3b) =
      .jump (stateAt (valueDispatch_e86 pk pk1 k sp L epA o e80)
        { s3b with pc := "244", pre := some s3b.pc, mem := writeBytes s3b.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8) }) := by
  have hbody86 := valueDispatch_run86_arr (walkCalls sub) e80 s3b pk pk1 k sp L n epA o
    h46 h9 h52 h3 h48 h2 hk1 hL hpk1 hload hdisjRec hnext hn
  have hl : lookupName (valueDispatch_e86 pk pk1 k sp L epA o e80) "%96" =
      some (.int 1 1) := by
    simp only [valueDispatch_e86, cells]
    rw [lookupName_cons_self]
  have h96 : evalOperand (stateAt (valueDispatch_e86 pk pk1 k sp L epA o e80)
      { s3b with mem := writeBytes s3b.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8) }) (.reg "%96") =
      some (.int 1 1) := by
    exact evalOperand_reg_of _ _ _ _ hl
  have hterm := valueDispatch_term86
    (env := valueDispatch_e86 pk pk1 k sp L epA o e80) (s := s3b)
    (bs := writeBytes s3b.mem (o + 8 * L)
      (natToBytes (valueDispatch_w90 pk).toNat 8)) h96
  have hfind86 : walkCutFunction.findBlock "86" = some block86 := by decide
  have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
    (s := stateAt e80 s3b) (s' := stateAt (valueDispatch_e86 pk pk1 k sp L epA o e80)
      { s3b with mem := writeBytes s3b.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8) }) (b := block86)
    (by rw [show block86.name = "86" from rfl]; simpa only [stateAt] using hp3b)
    hfind86 hbody86
  exact h.trans hterm
/-- The simulation relation after the depth-zero array record store. -/
theorem valueDispatch_arr_zero_sim
    (env : Env) (s0 s3b s4b s4 : State) (e86 : Env)
    (pk n k sp frame p : Nat) (stk : List Nat) (out : List UInt64)
    (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp = 0)
    (hmem3 : s3b.mem = s0.mem)
    (hs4b : s4b = { s3b with pc := "244", pre := some s3b.pc, mem := writeBytes s3b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w90 pk).toNat 8) })
    (hs4 : s4 = stateAt e86 s4b)
    (h2 : lookupName e86 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e86 "%3" = some (.ptr epA))
    (h19 : lookupName e86 "%19" = some (.ptr xslot))
    (h5 : lookupName e86 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e86 "%9" = some (.ptr o))
    (h92 : lookupName e86 "%92" = some (.int 64 (BitVec.ofNat 64 (out.length + 1))))
    (h1 : lookupName e86 "%1" = some (.ptr winA))
    (h20 : lookupName e86 "%20" = some (.ptr stkA))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (hbuf : RecordsAt (writeBytes s0.mem (o + 8 * out.length)
        (natToBytes (valueDispatch_w90 pk).toNat 8)) o
        (recWord 0 pk (pk + 1) :: out).reverse)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot) :
    WalkSim s4 n ep epA xslot xj nxp
      ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
        pk, recWord 0 pk (pk + 1) :: out⟩ o "%92" winA stkA := by
  have hmem : s4.mem = writeBytes s0.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w90 pk).toNat 8) := by
    simp only [hs4, hs4b, stateAt, hmem3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hs4, valueDispatch_stateAt_env] using h2
  · simpa only [hs4, valueDispatch_stateAt_env] using h3
  · intro j hj
    rw [hmem]
    rw [readBytes_writeBytes_outside s0.mem _ 4 (epA + j * 4) (o + 8 * out.length)
      (by rcases hdisjEp with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    exact hsim.hepMem j hj
  · simpa only [hs4, valueDispatch_stateAt_env] using h19
  · simpa only [hs4, valueDispatch_stateAt_env] using h5
  · rw [hmem]
    rw [readBytes_writeBytes_outside s0.mem _ 8 xslot (o + 8 * out.length)
      (by rcases hdisjX with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    exact hsim.hxjMem
  · simpa only [hs4, valueDispatch_stateAt_env] using h9
  · simpa only [hs4, valueDispatch_stateAt_env, List.length_cons] using h92
  · simpa only [hmem] using hbuf
  · simpa only [hs4, valueDispatch_stateAt_env] using h1
  · simpa only [hs4, valueDispatch_stateAt_env] using h20
  · intro j hj
    have hj' : j + 1 < sp + 1 := by simpa using hj
    rw [hsp0] at hj'
    exact absurd hj' (by omega)

/-- The depth-zero arm of the array cutpoint: block 80 sends the run to 86,
whose record store lands at 244.  The block 45/77/80 prefix and the lookups on
its final environment arrive from `value_cutpoint_array`. -/
theorem valueDispatch_arr_zero
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp = 0)
    (hpk1_32 : epAt ep n (k + 1) < 2 ^ 32)
    (hk1le : k + 1 ≤ ep.length)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n (k + 1) < n)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hatB : atB bs (epAt ep n k) = 0x5B)
    (hspd : sp < depthLimit l)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (s1 s2 : State)
    (h45 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1)
    (h55 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (hp1 : s1.pc = "77") (hp2 : s2.pc = "80")
    (e80 : Env) (s3b : State)
    (h58 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump (stateAt e80 s3b))
    (hp3b : s3b.pc = "86") (hmem3 : s3b.mem = s0.mem)
    (h46e80 : lookupName e80 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h9e80 : lookupName e80 "%9" = some (.ptr o))
    (h52e80 : lookupName e80 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)))
    (h3e80 : lookupName e80 "%3" = some (.ptr epA))
    (h48e80 : lookupName e80 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2e80 : lookupName e80 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h50e80 : lookupName e80 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h19e80 : lookupName e80 "%19" = some (.ptr xslot))
    (h5e80 : lookupName e80 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h1e80 : lookupName e80 "%1" = some (.ptr winA))
    (h20e80 : lookupName e80 "%20" = some (.ptr stkA))
    (e86 : Env) (s4b0 s4b s4 : State)
    (he86 : e86 = valueDispatch_e86 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length epA o e80)
    (hs4b0 : s4b0 = { s3b with pc := "244", pre := some s3b.pc })
    (hs4b : s4b = { s4b0 with mem := writeBytes s3b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8) })
    (hs4 : s4 = stateAt e86 s4b) :
    sp = 0 ∧ ∃ s1 s2 s3 s4,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        s1.pc = "77" ∧ s2.pc = "80" ∧ s3.pc = "86" ∧ s4.pc = "244" ∧
        s4.pre = some "86" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .arrFirst
          ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
        WalkSim s4 n ep epA xslot xj nxp
          ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out⟩
          o "%92" winA stkA ∧
        lookupName s4.env "%95" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s4.env "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
        lookupName s4.env "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
  have hload0 : readBytes s3b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 (epAt ep n (k + 1))).toNat) 4) := by
    rw [hmem3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpk1_32]
    simpa only [stateAt] using hsim.hepMem (k + 1) hk1le
  have hs4b' : s4b = { s3b with pc := "244", pre := some s3b.pc, mem := writeBytes s3b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8) } := by
    rw [hs4b, hs4b0]
  have hstep86 := valueDispatch_arr_zero_step86 (sub := sub) (e80 := e80) (s3b := s3b)
    (pk := epAt ep n k) (pk1 := epAt ep n (k + 1)) (k := k) (sp := sp)
    (L := out.length) (n := n) (epA := epA) (o := o)
    hp3b
    h46e80 h9e80 h52e80 h3e80 h48e80 h2e80
    hklt hcountlt hpk1_32 hload0
    (by rcases hdisjEp with h | h
        · left; omega
        · right; omega) hnext (by omega)
  have hmk := valueDispatch_arr_zero_markers (s3b := s3b) (s4b0 := s4b0) (s4b := s4b)
    (s4 := s4) (e86 := e86)
    (m := writeBytes s3b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8))
    hp3b hs4b0 hs4b hs4
  obtain ⟨lk95, lk48, lk50, lk2, lk3, lk19, lk5, lk9, lk92, lk1, lk20⟩ :=
    valueDispatch_e86_lookups' (pk := epAt ep n k) (pk1 := epAt ep n (k + 1))
      (k := k) (sp := sp) (L := out.length) (epA := epA) (o := o) (n := n)
      (nxp := nxp) (xslot := xslot) (winA := winA) (stkA := stkA)
      (e := e80) (e' := e86) he86
      h48e80 h50e80 h2e80 h3e80 h19e80 h5e80 h9e80 h1e80 h20e80
  have hbuf : RecordsAt (writeBytes s0.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8)) o
      (recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out).reverse := by
    rw [List.reverse_cons]
    rw [valueDispatch_word_arr (epAt ep n k) hpos30]
    simpa [List.length_reverse] using
      (RecordsAt_append s0.mem o out.reverse
        (LeanLLVM.Refinement.recWord 0 (epAt ep n k) (epAt ep n k + 1)) hsim.hbuf)
  have hsimw := valueDispatch_arr_zero_sim (env := env) (s0 := s0) (s3b := s3b)
    (s4b := s4b) (s4 := s4) (e86 := e86)
    (pk := epAt ep n k) (n := n) (k := k) (sp := sp) (frame := frame) (p := p)
    (stk := stk) (out := out) (ep := ep) (epA := epA) (xslot := xslot) (xj := xj)
    (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
    hsp0 hmem3 hs4b' hs4 lk2 lk3 lk19 lk5 lk9 lk92 lk1 lk20 hsim hbuf
    hdisjEp hdisjX
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .value
      ⟨k, sp, frame, stk, p, out⟩ = .cont .arrFirst
      ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
        epAt ep n k, recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_value_open_bracket l bs ep xp hi n k sp frame stk out (epAt ep n k)
      rfl hatB hspd
  refine ⟨hsp0, s1, s2, stateAt e80 s3b, s4, h45, h55, h58,
    (by simpa only [hs4, hs4b', he86] using hstep86),
    hp1, hp2, ?_, hmk.1, hmk.2, hmodel, hsimw, ?_, ?_, ?_⟩
  · simpa only [stateAt] using hp3b
  · simpa only [hs4, valueDispatch_stateAt_env] using lk95
  · simpa only [hs4, valueDispatch_stateAt_env] using lk48
  · simpa only [hs4, valueDispatch_stateAt_env] using lk50

/-! ### The array cutpoint, depth above zero -/

/-- The block fields the array successor store leaves at `244`. -/
theorem valueDispatch_arr_pos_markers (s4b s5b0 s5b s5 : State) (e86 : Env) (m : Mem)
    (hp4 : s4b.pc = "86")
    (hs5b0 : s5b0 = { s4b with pc := "244", pre := some s4b.pc })
    (hs5b : s5b = { s5b0 with mem := m })
    (hs5 : s5 = stateAt e86 s5b) :
    s5.pc = "244" ∧ s5.pre = some "86" := by
  subst hs5b0
  subst hs5b
  subst hs5
  refine ⟨?_, ?_⟩
  · simp only [stateAt]
  · simp only [stateAt, hp4]

/-- Block 82's run on the successor arm: the enclosing frame byte's store and
its jump to `86`. -/
theorem valueDispatch_arr_pos_step82
    (sub : Calls) (e80 : Env) (s3bn : State) (e82 : Env) (s4b0 s4b s4 : State)
    (sp frame : Nat) (stkA : Nat)
    (hsp0 : sp ≠ 0) (hsp32 : sp < 2 ^ 32)
    (hp3b : s3bn.pc = "82")
    (he82 : e82 = ("%85", .ptr (stkA + (sp - 1))) ::
      ("%84", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
      ("%83", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e80)
    (hs4b0 : s4b0 = { s3bn with pc := "86", pre := some s3bn.pc })
    (hs4b : s4b = { s4b0 with mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) })
    (hs4 : s4 = stateAt e82 s4b)
    (h50 : lookupName e80 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h51 : lookupName e80 "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h20 : lookupName e80 "%20" = some (.ptr stkA)) :
    LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt e80 s3bn) = .jump s4 := by
  have hspos : 1 ≤ sp := by omega
  have hu32 : (BitVec.ofNat 32 sp : BitVec 32) + (0xffffffff#32 : BitVec 32) =
      BitVec.ofNat 32 (sp - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have hm : (BitVec.ofNat 32 sp).toNat = sp := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsp32]
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    have hr : (BitVec.ofNat 32 (sp - 1)).toNat = sp - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hm, hff, hr]
    rw [show sp + (2 ^ 32 - 1) = (sp - 1) + 1 * 2 ^ 32 by omega,
      Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have h84toNat : (BitVec.ofNat 64 ((BitVec.ofNat 32 (sp - 1)).toNat) : BitVec 64) =
      BitVec.ofNat 64 (sp - 1) := by
    have hinner : (BitVec.ofNat 32 (sp - 1)).toNat = sp - 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega : sp - 1 < 2 ^ 32)
    rw [hinner]
  have h85addr : ((BitVec.ofNat 64 (sp - 1)).signExtend 64).toNat = sp - 1 := by
    rw [show (BitVec.ofNat 64 (sp - 1)).signExtend 64 = BitVec.ofNat 64 (sp - 1)
      from by simp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sp - 1 < 2 ^ 64)]
  have hbody82 : denoteCode (walkCalls sub) block82.instrs (stateAt e80 s3bn) =
      some (stateAt e82 { s3bn with mem := (writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))}) := by
    unfold block82
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_add_imm_w (calls := walkCalls sub)
      (env := e80) (s := s3bn) (d := "%83") (a := "%50") (w := 32)
      (x := BitVec.ofNat 32 sp) (c := 0xffffffff#32) (ha := h50)]
    rw [hu32]
    rw [denoteCode_zext (calls := walkCalls sub)
      (env := ("%83", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e80) (s := s3bn)
      (d := "%84") (v := "%83") (wIn := 32) (wOut := 64)
      (x := BitVec.ofNat 32 (sp - 1)) (hv := by block_lk)]
    rw [h84toNat]
    rw [denoteCode_gep8_reg (calls := walkCalls sub)
      (env := ("%84", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
        ("%83", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e80) (s := s3bn)
      (d := "%85") (base := "%20") (off := "%84") (a := stkA)
      (idx := BitVec.ofNat 64 (sp - 1))
      (hb := by block_lk) (ho := by block_lk) (hpos := by rw [h85addr]; omega)]
    rw [h85addr]
    rw [valueDispatch_denoteCode_store8 (calls := walkCalls sub)
      (env := ("%85", .ptr (stkA + (sp - 1))) ::
        ("%84", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
        ("%83", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e80) (s := s3bn)
      (v := "%51") (p := "%85") (x := BitVec.ofNat 8 frame) (a := stkA + (sp - 1))
      (hv := by block_lk) (hp := by block_lk)]
    simp only [denoteCode_nil, cells]
    rw [he82]
  have hterm82 : execTerm (stateAt e82
      { s3bn with mem := (writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))}) block82.term = .jump s4 := by
    rw [hs4, hs4b, hs4b0]
    simp only [block82, execTerm]
    rfl
  have hfind82 : walkCutFunction.findBlock "82" = some block82 := by decide
  have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
    (s := stateAt e80 s3bn) (s' := stateAt e82
      { s3bn with mem := (writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))}) (b := block82)
    (by rw [show block82.name = "82" from rfl]; simpa only [stateAt] using hp3b)
    hfind82 hbody82
  rw [h, hterm82]

/-- Block 86's run on the successor arm. -/
theorem valueDispatch_arr_pos_step86
    (sub : Calls) (e82 : Env) (s4b : State)
    (pk pk1 k sp L n epA o : Nat)
    (hp4 : s4b.pc = "86")
    (h46 : lookupName e82 "%46" = some (.int 64 (BitVec.ofNat 64 pk)))
    (h9 : lookupName e82 "%9" = some (.ptr o))
    (h52 : lookupName e82 "%52" = some (.int 64 (BitVec.ofNat 64 L)))
    (h3 : lookupName e82 "%3" = some (.ptr epA))
    (h48 : lookupName e82 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2 : lookupName e82 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hk1 : k + 1 < 2 ^ 63) (hL : L < 2 ^ 63) (hpk1 : pk1 < 2 ^ 32)
    (hload : readBytes s4b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 pk1).toNat) 4))
    (hdisjRec : epA + (k + 1) * 4 + 4 ≤ o + 8 * L ∨
      o + 8 * L + 8 ≤ epA + (k + 1) * 4)
    (hnext : pk1 < n) (hn : n < 2 ^ 64) :
    LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt e82 s4b) =
      .jump (stateAt (valueDispatch_e86 pk pk1 k sp L epA o e82)
        { s4b with pc := "244", pre := some s4b.pc, mem := writeBytes s4b.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8) }) := by
  have hbody86 := valueDispatch_run86_arr (walkCalls sub) e82 s4b pk pk1 k sp L n epA o
    h46 h9 h52 h3 h48 h2 hk1 hL hpk1 hload hdisjRec hnext hn
  have hl : lookupName (valueDispatch_e86 pk pk1 k sp L epA o e82) "%96" =
      some (.int 1 1) := by
    simp only [valueDispatch_e86, cells]
    rw [lookupName_cons_self]
  have h96 : evalOperand (stateAt (valueDispatch_e86 pk pk1 k sp L epA o e82)
      { s4b with mem := writeBytes s4b.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8) }) (.reg "%96") =
      some (.int 1 1) := by
    exact evalOperand_reg_of _ _ _ _ hl
  have hterm := valueDispatch_term86
    (env := valueDispatch_e86 pk pk1 k sp L epA o e82) (s := s4b)
    (bs := writeBytes s4b.mem (o + 8 * L)
      (natToBytes (valueDispatch_w90 pk).toNat 8)) h96
  have hfind86 : walkCutFunction.findBlock "86" = some block86 := by decide
  have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
    (s := stateAt e82 s4b) (s' := stateAt (valueDispatch_e86 pk pk1 k sp L epA o e82)
      { s4b with mem := writeBytes s4b.mem (o + 8 * L) (natToBytes (valueDispatch_w90 pk).toNat 8) }) (b := block86)
    (by rw [show block86.name = "86" from rfl]; simpa only [stateAt] using hp4)
    hfind86 hbody86
  exact h.trans hterm
/-- The simulation relation after the array successor arm's two stores. -/
theorem valueDispatch_arr_pos_sim
    (env : Env) (s0 s3bn s4b s5b s5 : State) (e86 : Env)
    (pk n k sp frame p : Nat) (stk : List Nat) (out : List UInt64)
    (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp ≠ 0)
    (hmem3 : s3bn.mem = s0.mem)
    (hs4b : s4b = { s3bn with pc := "86", pre := some s3bn.pc, mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) })
    (hs5b : s5b = { s4b with pc := "244", pre := some s4b.pc, mem := writeBytes s4b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w90 pk).toNat 8) })
    (hs5 : s5 = stateAt e86 s5b)
    (h2 : lookupName e86 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName e86 "%3" = some (.ptr epA))
    (h19 : lookupName e86 "%19" = some (.ptr xslot))
    (h5 : lookupName e86 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName e86 "%9" = some (.ptr o))
    (h92 : lookupName e86 "%92" = some (.int 64 (BitVec.ofNat 64 (out.length + 1))))
    (h1 : lookupName e86 "%1" = some (.ptr winA))
    (h20 : lookupName e86 "%20" = some (.ptr stkA))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (hbuf : RecordsAt (writeBytes (writeBytes s0.mem (stkA + (sp - 1))
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
      (o + 8 * out.length) (natToBytes (valueDispatch_w90 pk).toNat 8)) o
      (recWord 0 pk (pk + 1) :: out).reverse)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA) :
    WalkSim s5 n ep epA xslot xj nxp
      ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
        pk, recWord 0 pk (pk + 1) :: out⟩ o "%92" winA stkA := by
  have hspos : 1 ≤ sp := by omega
  have hmem : s5.mem = writeBytes (writeBytes s0.mem (stkA + (sp - 1))
      (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
      (o + 8 * out.length) (natToBytes (valueDispatch_w90 pk).toNat 8) := by
    simp only [hs5, hs5b, hs4b, stateAt, hmem3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hs5, valueDispatch_stateAt_env] using h2
  · simpa only [hs5, valueDispatch_stateAt_env] using h3
  · intro j hj
    rw [hmem]
    rw [readBytes_writeBytes_outside _ _ 4 (epA + j * 4) (o + 8 * out.length)
      (by rcases hdisjEp with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    rw [readBytes_writeBytes_outside s0.mem _ 4 (epA + j * 4) (stkA + (sp - 1))
      (by rcases hdisjStkEp with h | h
          · right; simp only [natToBytes_length]; omega
          · left; omega)]
    exact hsim.hepMem j hj
  · simpa only [hs5, valueDispatch_stateAt_env] using h19
  · simpa only [hs5, valueDispatch_stateAt_env] using h5
  · rw [hmem]
    rw [readBytes_writeBytes_outside _ _ 8 xslot (o + 8 * out.length)
      (by rcases hdisjX with h | h
          · left; omega
          · right; simp only [natToBytes_length]; omega)]
    rw [readBytes_writeBytes_outside s0.mem _ 8 xslot (stkA + (sp - 1))
      (by rcases hdisjStkX with h | h
          · right; simp only [natToBytes_length]; omega
          · left; omega)]
    exact hsim.hxjMem
  · simpa only [hs5, valueDispatch_stateAt_env] using h9
  · simpa only [hs5, valueDispatch_stateAt_env, List.length_cons] using h92
  · simpa only [hmem] using hbuf
  · simpa only [hs5, valueDispatch_stateAt_env] using h1
  · simpa only [hs5, valueDispatch_stateAt_env] using h20
  · intro j hj
    rw [if_neg hsp0]
    have hjsp : j < sp := by
      have hj' : j + 1 < sp + 1 := by simpa using hj
      omega
    by_cases hj0 : j = 0
    · subst hj0
      rw [hmem]
      rw [readBytes_writeBytes_outside _ _ 1 (stkA + (sp + 1 - 2 - 0))
        (o + 8 * out.length)
        (by rcases hdisjStkO with h | h
            · left; omega
            · right; simp only [natToBytes_length]; omega)]
      rw [show stkA + (sp + 1 - 2 - 0) = stkA + (sp - 1) by omega]
      have hsame := readBytes_writeBytes_same s0.mem
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) (addr := stkA + (sp - 1))
      rw [show (natToBytes ((BitVec.ofNat 8 frame).toNat) 1).length = 1
        from natToBytes_length _ _] at hsame
      rw [hsame]
      rw [valueDispatch_natToBytes_ofNat8]
      rfl
    · rw [hmem]
      rw [readBytes_writeBytes_outside _ _ 1 (stkA + (sp + 1 - 2 - j))
        (o + 8 * out.length)
        (by rcases hdisjStkO with h | h
            · left; omega
            · right; simp only [natToBytes_length]; omega)]
      rw [readBytes_writeBytes_outside s0.mem _ 1 (stkA + (sp + 1 - 2 - j))
        (stkA + (sp - 1))
        (by left; omega)]
      rw [show (frame :: stk).getD j 0 = stk.getD (j - 1) 0 by
        cases j with
        | zero => exact absurd rfl hj0
        | succ j => rfl]
      rw [show stkA + (sp + 1 - 2 - j) = stkA + (sp - 2 - (j - 1)) by omega]
      exact hsim.hstk (j - 1) (by show (j - 1) + 1 < sp; omega)

/-- The record buffer after the array successor arm's two stores. -/
theorem valueDispatch_arr_pos_buf
    (env : Env) (s0 : State) (pk n k sp frame p : Nat) (stk : List Nat)
    (out : List UInt64) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (hpos30 : pk + 1 < 2 ^ 30)
    (hspos : 1 ≤ sp)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA) :
    RecordsAt (writeBytes (writeBytes s0.mem (stkA + (sp - 1))
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
      (o + 8 * out.length) (natToBytes (valueDispatch_w90 pk).toNat 8)) o
      (recWord 0 pk (pk + 1) :: out).reverse := by
  have hrec := RecordsAt_append s0.mem o out.reverse
    (LeanLLVM.Refinement.recWord 0 pk (pk + 1)) hsim.hbuf
  rw [valueDispatch_word_arr pk hpos30]
  intro i hi
  rw [List.reverse_cons]
  have hiL : i ≤ out.length := by
    have := hi
    simp only [List.length_cons, List.length_reverse] at this
    omega
  by_cases hlt : i < out.length
  · have hget : (out.reverse ++ [LeanLLVM.Refinement.recWord 0 pk (pk + 1)]).getD i 0
        = out.reverse.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_reverse]; omega)]
    rw [hget]
    rw [valueDispatch_readBytes_double_write_below s0.mem
      (natToBytes ((BitVec.ofNat 8 frame).toNat) 1)
      (natToBytes (LeanLLVM.Refinement.recWord 0 pk (pk + 1)).toNat 8)
      (stkA + (sp - 1)) (o + 8 * out.length) o i (by omega)
      (by rcases hdisjStkO with h | h
          · left; simp only [natToBytes_length]; omega
          · right; omega)]
    have hmem := hrec i (by
      simp only [List.length_append, List.length_reverse, List.length_cons,
        List.length_nil]
      omega)
    rw [hget] at hmem
    simpa only [List.length_reverse] using hmem
  · have hie : i = out.length := by omega
    subst hie
    have hsame : readBytes (writeBytes (writeBytes s0.mem (stkA + (sp - 1))
          (natToBytes ((BitVec.ofNat 8 frame).toNat) 1)) (o + 8 * out.length)
          (natToBytes (LeanLLVM.Refinement.recWord 0 pk (pk + 1)).toNat 8))
        (o + 8 * out.length) 8 =
        some (natToBytes (LeanLLVM.Refinement.recWord 0 pk (pk + 1)).toNat 8) := by
      simpa only [natToBytes_length] using
        (readBytes_writeBytes_same
          (writeBytes s0.mem (stkA + (sp - 1))
            (natToBytes ((BitVec.ofNat 8 frame).toNat) 1))
          (natToBytes (LeanLLVM.Refinement.recWord 0 pk (pk + 1)).toNat 8)
          (addr := o + 8 * out.length))
    rw [hsame]
    rw [show out.length = out.reverse.length from (List.length_reverse).symm]
    rw [getD_append_singleton]

/-- The depth-above-zero arm of the array cutpoint: block 80 sends the run
through block 82's stack store and then block 86's record store, landing at
244. -/
theorem valueDispatch_arr_pos
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hsp0 : sp ≠ 0)
    (hpk1_32 : epAt ep n (k + 1) < 2 ^ 32)
    (hk1le : k + 1 ≤ ep.length)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n (k + 1) < n)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hatB : atB bs (epAt ep n k) = 0x5B)
    (hspd : sp < depthLimit l)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA)
    (s1 s2 : State)
    (h45 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1)
    (h55 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (hp1 : s1.pc = "77") (hp2 : s2.pc = "80")
    (e80 : Env) (s3bn : State)
    (h58 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump (stateAt e80 s3bn))
    (hp3b : s3bn.pc = "82") (hmem3 : s3bn.mem = s0.mem)
    (h46e80 : lookupName e80 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h9e80 : lookupName e80 "%9" = some (.ptr o))
    (h52e80 : lookupName e80 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)))
    (h3e80 : lookupName e80 "%3" = some (.ptr epA))
    (h48e80 : lookupName e80 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h2e80 : lookupName e80 "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h50e80 : lookupName e80 "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h19e80 : lookupName e80 "%19" = some (.ptr xslot))
    (h5e80 : lookupName e80 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h1e80 : lookupName e80 "%1" = some (.ptr winA))
    (h20e80 : lookupName e80 "%20" = some (.ptr stkA))
    (h51e80 : lookupName e80 "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (e82 : Env) (e86 : Env) (s4b0 s4b s4 s5b0 s5b s5 : State)
    (he82 : e82 = ("%85", .ptr (stkA + (sp - 1))) ::
      ("%84", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
      ("%83", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e80)
    (he86 : e86 = valueDispatch_e86 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length
      epA o e82)
    (hs4b0 : s4b0 = { s3bn with pc := "86", pre := some s3bn.pc })
    (hs4b : s4b = { s4b0 with mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) })
    (hs4 : s4 = stateAt e82 s4b)
    (hs5b0 : s5b0 = { s4b with pc := "244", pre := some s4b.pc })
    (hs5b : s5b = { s5b0 with mem := writeBytes s4b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8) })
    (hs5 : s5 = stateAt e86 s5b) :
    sp ≠ 0 ∧ ∃ s1 s2 s3 s4 s5,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 ∧
        s1.pc = "77" ∧ s2.pc = "80" ∧ s3.pc = "82" ∧
        s4.pc = "86" ∧ s5.pc = "244" ∧ s5.pre = some "86" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .arrFirst
          ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
        WalkSim s5 n ep epA xslot xj nxp
          ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out⟩
          o "%92" winA stkA ∧
        lookupName s5.env "%95" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s5.env "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
        lookupName s5.env "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
  have hsp32 : sp < 2 ^ 32 := by
    have := valueDispatch_depthLimit_lt l
    omega
  have hs4b' : s4b = { s3bn with pc := "86", pre := some s3bn.pc, mem := writeBytes s3bn.mem (stkA + (sp - 1)) (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) } := by
    rw [hs4b, hs4b0]
  have hs5b' : s5b = { s4b with pc := "244", pre := some s4b.pc, mem := writeBytes s4b.mem (o + 8 * out.length) (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8) } := by
    rw [hs5b, hs5b0]
  have hp4 : s4b.pc = "86" := by
    rw [hs4b']
  have hload : readBytes s4b.mem (epA + (k + 1) * 4) 4 =
      some (natToBytes ((BitVec.ofNat 32 (epAt ep n (k + 1))).toNat) 4) := by
    have hs4bm : s4b.mem = writeBytes s0.mem (stkA + (sp - 1))
        (natToBytes ((BitVec.ofNat 8 frame).toNat) 1) := by
      simp only [hs4b', hmem3]
    have hval : (BitVec.ofNat 32 (epAt ep n (k + 1))).toNat =
        epAt ep n (k + 1) := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hpk1_32
    rw [hs4bm, hval]
    rw [readBytes_writeBytes_outside s0.mem _ 4 (epA + (k + 1) * 4)
      (stkA + (sp - 1))
      (by rcases hdisjStkEp with h | h
          · right; simp only [natToBytes_length]; omega
          · left; omega)]
    exact hsim.hepMem (k + 1) hk1le
  have h46e82 : lookupName e82 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h46e80
  have h9e82 : lookupName e82 "%9" = some (.ptr o) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h9e80
  have h52e82 : lookupName e82 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h52e80
  have h3e82 : lookupName e82 "%3" = some (.ptr epA) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3e80
  have h48e82 : lookupName e82 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h48e80
  have h2e82 : lookupName e82 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h2e80
  have h50e82 : lookupName e82 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h50e80
  have h19e82 : lookupName e82 "%19" = some (.ptr xslot) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h19e80
  have h5e82 : lookupName e82 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h5e80
  have h1e82 : lookupName e82 "%1" = some (.ptr winA) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h1e80
  have h20e82 : lookupName e82 "%20" = some (.ptr stkA) := by
    rw [he82]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h20e80
  have hstep82 := valueDispatch_arr_pos_step82 (sub := sub) (e80 := e80)
    (s3bn := s3bn) (e82 := e82) (s4b0 := s4b0) (s4b := s4b) (s4 := s4)
    (sp := sp) (frame := frame) (stkA := stkA)
    hsp0 hsp32 hp3b he82 hs4b0 hs4b hs4 h50e80 h51e80 h20e80
  have hstep86 := valueDispatch_arr_pos_step86 (sub := sub) (e82 := e82)
    (s4b := s4b)
    (pk := epAt ep n k) (pk1 := epAt ep n (k + 1)) (k := k) (sp := sp)
    (L := out.length) (n := n) (epA := epA) (o := o)
    hp4
    h46e82 h9e82 h52e82 h3e82 h48e82 h2e82
    hklt hcountlt hpk1_32 hload
    (by rcases hdisjEp with h | h
        · left; omega
        · right; omega) hnext (by omega)
  have hmk := valueDispatch_arr_pos_markers (s4b := s4b) (s5b0 := s5b0) (s5b := s5b)
    (s5 := s5) (e86 := e86)
    (m := writeBytes s4b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8))
    hp4 hs5b0 hs5b hs5
  obtain ⟨lk95, lk48, lk50, lk2, lk3, lk19, lk5, lk9, lk92, lk1, lk20⟩ :=
    valueDispatch_e86_lookups' (pk := epAt ep n k) (pk1 := epAt ep n (k + 1))
      (k := k) (sp := sp) (L := out.length) (epA := epA) (o := o) (n := n)
      (nxp := nxp) (xslot := xslot) (winA := winA) (stkA := stkA)
      (e := e82) (e' := e86) he86
      h48e82 h50e82 h2e82 h3e82 h19e82 h5e82 h9e82 h1e82 h20e82
  have hbuf := valueDispatch_arr_pos_buf (env := env) (s0 := s0)
    (pk := epAt ep n k) (n := n) (k := k) (sp := sp) (frame := frame) (p := p)
    (stk := stk) (out := out) (ep := ep) (epA := epA) (xslot := xslot) (xj := xj)
    (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
    hsim hpos30 (by omega) hdisjStkO
  have hsimw := valueDispatch_arr_pos_sim (env := env) (s0 := s0) (s3bn := s3bn)
    (s4b := s4b) (s5b := s5b) (s5 := s5) (e86 := e86)
    (pk := epAt ep n k) (n := n) (k := k) (sp := sp) (frame := frame) (p := p)
    (stk := stk) (out := out) (ep := ep) (epA := epA) (xslot := xslot) (xj := xj)
    (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
    hsp0 hmem3 hs4b' hs5b' hs5 lk2 lk3 lk19 lk5 lk9 lk92 lk1 lk20 hsim hbuf
    hdisjEp hdisjX hdisjStkEp hdisjStkX hdisjStkO
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .value
      ⟨k, sp, frame, stk, p, out⟩ = .cont .arrFirst
      ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
        epAt ep n k, recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_value_open_bracket l bs ep xp hi n k sp frame stk out (epAt ep n k)
      rfl hatB hspd
  refine ⟨hsp0, s1, s2, stateAt e80 s3bn, s4, s5, h45, h55, h58, hstep82,
    (by simpa only [hs4, hs5, hs5b', he86] using hstep86),
    hp1, hp2, ?_, ?_, hmk.1, hmk.2, hmodel, hsimw, ?_, ?_, ?_⟩
  · simpa only [stateAt] using hp3b
  · simpa only [hs4, stateAt] using hp4
  · simpa only [hs5, valueDispatch_stateAt_env] using lk95
  · simpa only [hs5, valueDispatch_stateAt_env] using lk48
  · simpa only [hs5, valueDispatch_stateAt_env] using lk50

/-! ### The object-close proof vocabulary -/

/-! ### Control-step vocabulary -/

/-- The state a jump lands in. -/
def afterValueClose_jumpTo (s : State) (t : String) : State :=
  { s with pc := t, pre := some s.pc }

theorem afterValueClose_execTerm_condbr_true {s : State} {c : Operand} {bit : BitVec 1}
    {t f : String} (h : evalOperand s c = some (.int 1 bit)) (hb : bit = 1) :
    execTerm s (.condbr c t f) = .jump (afterValueClose_jumpTo s t) := by
  simp [execTerm, h, hb, afterValueClose_jumpTo]

theorem afterValueClose_execTerm_condbr_false {s : State} {c : Operand} {bit : BitVec 1}
    {t f : String} (h : evalOperand s c = some (.int 1 bit)) (hb : bit = 0) :
    execTerm s (.condbr c t f) = .jump (afterValueClose_jumpTo s f) := by
  simp [execTerm, h, hb, afterValueClose_jumpTo]

theorem afterValueClose_execTerm_br (s : State) (t : String) :
    execTerm s (.br t) = .jump (afterValueClose_jumpTo s t) := rfl

theorem afterValueClose_stateAt_self (env : Env) (s : State) (h : s.env = env) :
    stateAt env s = s := by
  subst h
  cases s
  rfl

/-! ### Width-generic instruction steps -/

/-- `%d = icmp <pred> iW %a, <c>`, at any width. -/
theorem afterValueClose_step_icmp_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (pred : IPred) {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.icmp d pred w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int 1 (evalICmp pred x c)) :: env) s) := by
  simpa only [stateAt, State.bind]
    using evalInstr_icmp
      (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int w x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of _ w c)

theorem afterValueClose_denoteCode_icmp_imm_w (calls : Calls) (env : Env) (s : State)
    (d a : String) (pred : IPred) {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.icmp d pred w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp pred x c)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_icmp_imm_w calls env s d a pred ha)]

/-- `%d = add iW %a, <c>`, at any width. -/
theorem afterValueClose_step_add_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.binop d .add w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int w (x + c)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
    using evalInstr_binop (r := (x + c).toNat)
      (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int w x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of _ w c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

theorem afterValueClose_denoteCode_add_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .add w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x + c)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_add_imm_w calls env s d a ha)]

/-- `%d = or iW %a, %b`, at any width. -/
theorem afterValueClose_step_or_reg_w (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (stateAt env s) (.binop d .or w (.reg a) (.reg b)) =
      some (stateAt ((d, .int w (x ||| y)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
    using evalInstr_binop (r := (x ||| y).toNat)
      (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int w x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s b (.int w y) hb)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

theorem afterValueClose_denoteCode_or_reg_w (calls : Calls) (env : Env) (s : State)
    (d a b : String) {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .or w (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x ||| y)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_or_reg_w calls env s d a b ha hb)]

/-- `%d = or iW %a, <c>`, at any width. -/
theorem afterValueClose_step_or_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.binop d .or w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int w (x ||| c)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
    using evalInstr_binop (r := (x ||| c).toNat)
      (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int w x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of _ w c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

theorem afterValueClose_denoteCode_or_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .or w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x ||| c)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_or_imm_w calls env s d a ha)]

/-- `%d = shl iW %a, <c>`, at any width, the register-first form block 304 emits. -/
theorem afterValueClose_step_shl_reg_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.binop d .shl w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int w (x <<< c.toNat)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
    using evalInstr_binop (op := .shl) (r := (x <<< c.toNat).toNat)
      (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int w x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of _ w c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

theorem afterValueClose_denoteCode_shl_reg_imm_w (calls : Calls) (env : Env) (s : State)
    (d a : String) {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .shl w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x <<< c.toNat)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_shl_reg_imm_w calls env s d a ha)]

/-- `%d = icmp ugt i64 %a, %b`. -/
theorem afterValueClose_step_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y)) :
    evalInstr calls (stateAt env s) (.icmp d .ugt 64 (.reg a) (.reg b)) =
      some (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  simpa only [stateAt, State.bind]
    using evalInstr_icmp
      (ha := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s b (.int 64 y) hb)

theorem afterValueClose_denoteCode_icmp_ugt_reg (calls : Calls) (env : Env) (s : State)
    (d a b : String) {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x)) (hb : lookupName env b = some (.int 64 y))
    (is : List Instr) :
    denoteCode calls (.icmp d .ugt 64 (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_icmp_ugt_reg calls env s d a b ha hb)]

/-! ### Normalised `getelementptr`, loads and `zext` at `ofNat` indices -/

theorem afterValueClose_ofNat_toNat {w i : Nat} (h : i < 2 ^ w) :
    (BitVec.ofNat w i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem afterValueClose_loadValue_i8_of_readBytes {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 1 = some bs) :
    loadValue m (.int 8) a = some (.int 8 (BitVec.ofNat 8 (bytesToNat bs))) := by
  simp only [loadValue, show (8 + 7) / 8 = 1 from rfl,
    show (8 = 0) = False from by decide, ite_false, hr]

theorem afterValueClose_loadValue_i32_of_readBytes {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 4 = some bs) :
    loadValue m (.int 32) a = some (.int 32 (BitVec.ofNat 32 (bytesToNat bs))) := by
  simp only [loadValue, show (32 + 7) / 8 = 4 from rfl,
    show (32 = 0) = False from by decide, ite_false, hr]

/-- `%d = getelementptr i32, ptr %base, i64 %idx`. -/
theorem afterValueClose_step_gep32_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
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

/-- `%d = getelementptr i64, ptr %base, i64 %idx`. -/
theorem afterValueClose_step_gep64_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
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

theorem afterValueClose_denoteCode_gep32_reg (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 32) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + idx.toNat * 4)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_gep32_reg calls env s d base off hb ho hpos)]

theorem afterValueClose_denoteCode_gep64_reg (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 64) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + idx.toNat * 8)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_gep64_reg calls env s d base off hb ho hpos)]

/-- `%d = getelementptr i32, ptr %base, i64 <ofNat i>`. -/
theorem afterValueClose_denoteCode_gep32_ofNat (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a i : Nat}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 (BitVec.ofNat 64 i)))
    (hi : i < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 32) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + i * 4)) :: env) s) := by
  have hi64 : i < 2 ^ 64 := lt_trans hi (by decide : (2 : Nat) ^ 63 < 2 ^ 64)
  rw [afterValueClose_denoteCode_gep32_reg calls env s d base off hb ho
    (by rw [afterValueClose_ofNat_toNat hi64]; exact hi) is]
  simp only [afterValueClose_ofNat_toNat hi64]

/-- `%d = getelementptr i8, ptr %base, i64 <ofNat i>`. -/
theorem afterValueClose_denoteCode_gep8_ofNat (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a i : Nat}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 (BitVec.ofNat 64 i)))
    (hi : i < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + i)) :: env) s) := by
  have hi64 : i < 2 ^ 64 := lt_trans hi (by decide : (2 : Nat) ^ 63 < 2 ^ 64)
  have hse : (BitVec.ofNat 64 i).signExtend 64 = BitVec.ofNat 64 i := by simp
  rw [denoteCode_gep8_reg calls env s d base off hb ho
    (by rw [hse, afterValueClose_ofNat_toNat hi64]; exact hi) is]
  simp only [hse, afterValueClose_ofNat_toNat hi64]

/-- `%d = getelementptr i64, ptr %base, i64 <ofNat i>`. -/
theorem afterValueClose_denoteCode_gep64_ofNat (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a i : Nat}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 (BitVec.ofNat 64 i)))
    (hi : i < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 64) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + i * 8)) :: env) s) := by
  have hi64 : i < 2 ^ 64 := lt_trans hi (by decide : (2 : Nat) ^ 63 < 2 ^ 64)
  rw [afterValueClose_denoteCode_gep64_reg calls env s d base off hb ho
    (by rw [afterValueClose_ofNat_toNat hi64]; exact hi) is]
  simp only [afterValueClose_ofNat_toNat hi64]

/-- `%d = load i32, ptr %p`, at a word below `2 ^ 32`. -/
theorem afterValueClose_step_load32_ofNat (calls : Calls) (env : Env) (s : State) (d p : String)
    {a v : Nat}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some (natToBytes v 4)) (hv32 : v < 2 ^ 32) :
    evalInstr calls (stateAt env s) (.load d (.int 32) (.reg p)) =
      some (stateAt ((d, .int 32 (BitVec.ofNat 32 v)) :: env) s) := by
  have hv' : readBytes s.mem a 4 = some (natToBytes (BitVec.ofNat 32 v).toNat 4) := by
    rw [afterValueClose_ofNat_toNat hv32]
    exact hv
  have hval : loadValue s.mem (.int 32) a = some (.int 32 (BitVec.ofNat 32 v)) := by
    rw [afterValueClose_loadValue_i32_of_readBytes hv', natToBytes_toNat,
      show (256 : Nat) ^ 4 = 2 ^ 32 from by decide,
      Nat.mod_eq_of_lt (by rw [afterValueClose_ofNat_toNat hv32]; exact hv32),
      afterValueClose_ofNat_toNat hv32]
  rw [evalInstr_load (hp := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (hv := by simpa only [stateAt] using hval)]
  simp [stateAt, State.bind]

theorem afterValueClose_denoteCode_load32_ofNat (calls : Calls) (env : Env) (s : State)
    (d p : String) {a v : Nat}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some (natToBytes v 4)) (hv32 : v < 2 ^ 32)
    (is : List Instr) :
    denoteCode calls (.load d (.int 32) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 32 (BitVec.ofNat 32 v)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_load32_ofNat calls env s d p hp hv hv32)]

/-- A one-byte load, read as the low byte of a natural. -/
theorem afterValueClose_step_load1 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a m : Nat}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 1 = some (natToBytes m 1)) :
    evalInstr calls (stateAt env s) (.load d (.int 8) (.reg p)) =
      some (stateAt ((d, .int 8 (BitVec.ofNat 8 m)) :: env) s) := by
  have hmm : (BitVec.ofNat 8 (m % 256) : BitVec 8) = BitVec.ofNat 8 m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (2 : Nat) ^ 8 = 256 from by decide,
      Nat.mod_mod]
  have hv' : loadValue s.mem (.int 8) a = some (.int 8 (BitVec.ofNat 8 m)) := by
    rw [afterValueClose_loadValue_i8_of_readBytes hv, natToBytes_toNat,
      show (256 : Nat) ^ 1 = 256 from by decide, hmm]
  rw [evalInstr_load (hp := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (hv := by simpa only [stateAt] using hv')]
  simp [stateAt, State.bind]

theorem afterValueClose_denoteCode_load1 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a m : Nat}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 1 = some (natToBytes m 1)) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 m)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_load1 calls env s d p hp hv)]

/-- `%d = zext i32 <ofNat a> to i64`. -/
theorem afterValueClose_step_zext32_ofNat (calls : Calls) (env : Env) (s : State) (d v : String)
    {a : Nat}
    (hv : lookupName env v = some (.int 32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32) :
    evalInstr calls (stateAt env s) (.zext d 32 64 (.reg v)) =
      some (stateAt ((d, .int 64 (BitVec.ofNat 64 a)) :: env) s) := by
  rw [step_zext calls env s d v 32 64 hv]
  simp only [stateAt, State.bind, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem afterValueClose_denoteCode_zext32_ofNat (calls : Calls) (env : Env) (s : State)
    (d v : String) {a : Nat}
    (hv : lookupName env v = some (.int 32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (is : List Instr) :
    denoteCode calls (.zext d 32 64 (.reg v) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 64 (BitVec.ofNat 64 a)) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_zext32_ofNat calls env s d v hv ha)]

/-! ### Arithmetic on the depth registers -/

/-- The all-ones immediate is `2 ^ 32 - 1`. -/
theorem afterValueClose_neg_one_32 : (0xffffffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 32 - 1) := by
  decide

/-- The `-2` immediate is `2 ^ 32 - 2`. -/
theorem afterValueClose_neg_two_32 : (0xfffffffe#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 32 - 2) := by
  decide

/-- `sp + (2 ^ 32 - 1)` is `sp - 1` at 32 bits, for a positive depth. -/
theorem afterValueClose_sp_sub_one (sp : Nat) (hpos : 0 < sp) (hlt : sp < 2 ^ 32) :
    (BitVec.ofNat 32 sp : BitVec 32) + (0xffffffff#32) = BitVec.ofNat 32 (sp - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hmod : 4294967295 % 2 ^ 32 = 4294967295 := by
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    omega
  rw [hmod]
  have hsp : sp % 2 ^ 32 = sp := Nat.mod_eq_of_lt hlt
  rw [hsp]
  have h1 : sp - 1 < 2 ^ 32 := by omega
  have hdecomp : sp + 4294967295 = (sp - 1) + 2 ^ 32 := by omega
  rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt h1]

/-- `sp + (2 ^ 32 - 2)` is `sp - 2` at 32 bits, for a depth of at least two. -/
theorem afterValueClose_sp_sub_two (sp : Nat) (hsp2 : 2 ≤ sp) (hlt : sp < 2 ^ 32) :
    (BitVec.ofNat 32 sp : BitVec 32) + (0xfffffffe#32) = BitVec.ofNat 32 (sp - 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hmod : 4294967294 % 2 ^ 32 = 4294967294 := by
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    omega
  rw [hmod]
  have hsp : sp % 2 ^ 32 = sp := Nat.mod_eq_of_lt hlt
  rw [hsp]
  have h1 : sp - 2 < 2 ^ 32 := by omega
  have hdecomp : sp + 4294967294 = (sp - 2) + 2 ^ 32 := by omega
  rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt h1]

/-- The `-1` chain step, normalised to `sp - 1`. -/
theorem afterValueClose_step_add_neg1 (calls : Calls) (env : Env) (s : State) (d a : String)
    {sp : Nat}
    (ha : lookupName env a = some (.int 32 (BitVec.ofNat 32 sp)))
    (hpos : 0 < sp) (hlt : sp < 2 ^ 32) :
    evalInstr calls (stateAt env s)
        (.binop d .add 32 (.reg a) (.imm (.int 32 (0xffffffff#32)))) =
      some (stateAt ((d, .int 32 (BitVec.ofNat 32 (sp - 1))) :: env) s) := by
  rw [afterValueClose_step_add_imm_w calls env s d a ha, afterValueClose_sp_sub_one sp hpos hlt]

theorem afterValueClose_denoteCode_add_neg1 (calls : Calls) (env : Env) (s : State) (d a : String)
    {sp : Nat}
    (ha : lookupName env a = some (.int 32 (BitVec.ofNat 32 sp)))
    (hpos : 0 < sp) (hlt : sp < 2 ^ 32) (is : List Instr) :
    denoteCode calls
        (.binop d .add 32 (.reg a) (.imm (.int 32 (0xffffffff#32))) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 32 (BitVec.ofNat 32 (sp - 1))) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_add_neg1 calls env s d a ha hpos hlt)]

/-- The `-2` chain step, normalised to `sp - 2`. -/
theorem afterValueClose_step_add_neg2 (calls : Calls) (env : Env) (s : State) (d a : String)
    {sp : Nat}
    (ha : lookupName env a = some (.int 32 (BitVec.ofNat 32 sp)))
    (hsp2 : 2 ≤ sp) (hlt : sp < 2 ^ 32) :
    evalInstr calls (stateAt env s)
        (.binop d .add 32 (.reg a) (.imm (.int 32 (0xfffffffe#32)))) =
      some (stateAt ((d, .int 32 (BitVec.ofNat 32 (sp - 2))) :: env) s) := by
  rw [afterValueClose_step_add_imm_w calls env s d a ha, afterValueClose_sp_sub_two sp hsp2 hlt]

theorem afterValueClose_denoteCode_add_neg2 (calls : Calls) (env : Env) (s : State) (d a : String)
    {sp : Nat}
    (ha : lookupName env a = some (.int 32 (BitVec.ofNat 32 sp)))
    (hsp2 : 2 ≤ sp) (hlt : sp < 2 ^ 32) (is : List Instr) :
    denoteCode calls
        (.binop d .add 32 (.reg a) (.imm (.int 32 (0xfffffffe#32))) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 32 (BitVec.ofNat 32 (sp - 2))) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_add_neg2 calls env s d a ha hsp2 hlt)]

/-- `%d = add iW <ofNat m>, <ofNat c>`. -/
theorem afterValueClose_step_add_imm_ofNat (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {m c : Nat}
    (ha : lookupName env a = some (.int w (BitVec.ofNat w m))) :
    evalInstr calls (stateAt env s)
        (.binop d .add w (.reg a) (.imm (.int w (BitVec.ofNat w c)))) =
      some (stateAt ((d, .int w (BitVec.ofNat w (m + c))) :: env) s) := by
  rw [afterValueClose_step_add_imm_w calls env s d a ha, ← BitVec.ofNat_add]

theorem afterValueClose_denoteCode_add_imm_ofNat (calls : Calls) (env : Env) (s : State)
    (d a : String) {w : Nat} {m c : Nat}
    (ha : lookupName env a = some (.int w (BitVec.ofNat w m))) (is : List Instr) :
    denoteCode calls
        (.binop d .add w (.reg a) (.imm (.int w (BitVec.ofNat w c))) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (BitVec.ofNat w (m + c))) :: env) s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _ (afterValueClose_step_add_imm_ofNat calls env s d a ha)]

/-! ### The one-byte record word -/

/-- The three-field one-byte record word is the model's `recWord`. -/
theorem afterValueClose_recBitsOne_eq_recWord (tag p : Nat) (htag : tag < 6)
    (hp : p + 1 < 2 ^ 30) :
    (recBitsOne tag p).toNat = (LeanLLVM.Refinement.recWord tag p (p + 1)).toNat := by
  have hp30 : p < 2 ^ 30 := by omega
  have hp64 : p % 2 ^ 64 = p :=
    Nat.mod_eq_of_lt (lt_trans hp30 (by decide : (2 : Nat) ^ 30 < 2 ^ 64))
  have hp164 : (p + 1) % 2 ^ 64 = p + 1 :=
    Nat.mod_eq_of_lt (lt_trans hp (by decide : (2 : Nat) ^ 30 < 2 ^ 64))
  have hshift4 : ((BitVec.ofNat 64 p) <<< 4).toNat = p * 16 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hp64, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by
      have hmul : p * 16 < 2 ^ 30 * 16 :=
        Nat.mul_lt_mul_of_pos_right hp30 (by decide : 0 < 16)
      have he : (2 : Nat) ^ 30 * 16 = 2 ^ 34 := by decide
      rw [he] at hmul
      exact lt_trans hmul (by decide : (2 : Nat) ^ 34 < 2 ^ 64))]
  have hshift34 : ((BitVec.ofNat 64 (p + 1)) <<< 34).toNat = (p + 1) * 2 ^ 34 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hp164, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by
      have hmul : (p + 1) * 2 ^ 34 < 2 ^ 30 * 2 ^ 34 :=
        Nat.mul_lt_mul_of_pos_right hp (by decide : 0 < 2 ^ 34)
      have he : (2 : Nat) ^ 30 * 2 ^ 34 = 2 ^ 64 := by decide
      rw [he] at hmul
      exact hmul)]
  unfold recBitsOne
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [hshift4, hshift34]
  have htag64 : tag % 2 ^ 64 = tag :=
    Nat.mod_eq_of_lt (lt_trans htag (by decide : (6 : Nat) < 2 ^ 64))
  rw [htag64]
  have h34 : (2 : Nat) ^ 34 = 17179869184 := by decide
  have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
  have hzero1 : (p * 16) &&& ((p + 1) * 2 ^ 34) = 0 := by
    apply and_eq_zero_lt (k := 34)
    · have hmul : p * 16 < 2 ^ 30 * 16 :=
        Nat.mul_lt_mul_of_pos_right hp30 (by decide : 0 < 16)
      have he : (2 : Nat) ^ 30 * 16 = 2 ^ 34 := by decide
      rw [he] at hmul
      exact hmul
    · rw [Nat.mul_mod_left]
  have hab : (p * 16) ||| ((p + 1) * 2 ^ 34) = p * 16 + (p + 1) * 2 ^ 34 :=
    Nat.lor_eq_add_of_and_eq_zero _ _ hzero1
  have hsum16 : (p * 16 + (p + 1) * 2 ^ 34) % 2 ^ 4 = 0 := by
    have h16 : (2 : Nat) ^ 4 = 16 := by decide
    rw [h16]
    have hsplit : p * 16 + (p + 1) * 2 ^ 34 = 16 * (p + (p + 1) * 2 ^ 30) := by
      have h34' : (2 : Nat) ^ 34 = 16 * 2 ^ 30 := by decide
      rw [h34']
      calc p * 16 + (p + 1) * (16 * 2 ^ 30)
          = p * 16 + ((p + 1) * 16) * 2 ^ 30 := by rw [Nat.mul_assoc]
        _ = p * 16 + (16 * (p + 1)) * 2 ^ 30 := by rw [Nat.mul_comm (p + 1) 16]
        _ = p * 16 + 16 * ((p + 1) * 2 ^ 30) := by rw [Nat.mul_assoc]
        _ = 16 * p + 16 * ((p + 1) * 2 ^ 30) := by rw [Nat.mul_comm p 16]
        _ = 16 * (p + (p + 1) * 2 ^ 30) := by rw [← Nat.mul_add]
    rw [hsplit]
    exact Nat.mul_mod_right 16 _
  have hzero2 : (p * 16 + (p + 1) * 2 ^ 34) &&& tag = 0 := by
    rw [Nat.and_comm]
    exact and_eq_zero_lt tag _ 4 (lt_of_lt_of_le htag (by decide : (6 : Nat) ≤ 2 ^ 4)) hsum16
  have hlor2 : (p * 16 + (p + 1) * 2 ^ 34) ||| tag =
      p * 16 + (p + 1) * 2 ^ 34 + tag :=
    Nat.lor_eq_add_of_and_eq_zero _ _ hzero2
  rw [hab, hlor2]
  unfold LeanLLVM.Refinement.recWord
  rw [LeanLLVM.JSON.enc_toNat (tag := tag) (start := p) (stop := p + 1)
    (by omega) (by omega) (by omega)]
  have h24 : (2 : Nat) ^ 4 = 16 := by decide
  rw [h24]
  omega

/-- `ofNat ((p + 1) * 2 ^ 34)` is `ofNat (p + 1) <<< 34`. -/
theorem afterValueClose_ofNat_mul_shift (p : Nat) (hp : p + 1 < 2 ^ 30) :
    (BitVec.ofNat 64 ((p + 1) * 2 ^ 34) : BitVec 64)
      = BitVec.ofNat 64 (p + 1) <<< 34 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : (p + 1) % 2 ^ 64 = p + 1 :=
    Nat.mod_eq_of_lt (lt_trans hp (by decide : (2 : Nat) ^ 30 < 2 ^ 64))
  rw [h1]

/-- Block 304's first two `or` operands. -/
def afterValueClose_raw308 (p : Nat) : BitVec 64 :=
  ((BitVec.ofNat 64 p) <<< 4) |||
    (((BitVec.ofNat 64 p) <<< 34) + (0x0000000400000000#64))

/-- Block 304's stored word. -/
def afterValueClose_raw309 (p : Nat) : BitVec 64 :=
  afterValueClose_raw308 p ||| (0x0000000000000003#64)

/-- Block 304's stored word is `recWord 3 p (p + 1)`. -/
theorem afterValueClose_raw309_toNat (p : Nat) (hp : p + 1 < 2 ^ 30) :
    (afterValueClose_raw309 p).toNat = (LeanLLVM.Refinement.recWord 3 p (p + 1)).toNat := by
  have h4 : (0x0000000400000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 34) := by decide
  have h3 : (0x0000000000000003#64 : BitVec 64) = BitVec.ofNat 64 3 := by decide
  have hE : afterValueClose_raw309 p = recBitsOne 3 p := by
    unfold afterValueClose_raw309 afterValueClose_raw308 recBitsOne
    rw [h4, h3, high_field p hp, afterValueClose_ofNat_mul_shift p hp]
  rw [hE, afterValueClose_recBitsOne_eq_recWord 3 p (by decide) hp]

/-! ### The comparison values the depth tests read -/

theorem afterValueClose_evalICmp_eq_ofNat_zero_false {w a : Nat} (hpos : 0 < a)
    (hlt : a < 2 ^ w) :
    evalICmp .eq (BitVec.ofNat w a) (0 : BitVec w) = 0 := by
  have hne : (BitVec.ofNat w a : BitVec w) ≠ 0 := by
    intro hh
    have h := congrArg BitVec.toNat hh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
    simp at h
    omega
  have hd : decide (BitVec.ofNat w a = (0 : BitVec w)) = false :=
    decide_eq_false hne
  simp only [evalICmp, hd]
  rfl

theorem afterValueClose_evalICmp_eq_zero_true {w : Nat} :
    evalICmp .eq (0 : BitVec w) (0 : BitVec w) = 1 := by
  simp [evalICmp]

/-- The arithmetic of `x + 1` at `ofNat`. -/
theorem afterValueClose_ofNat_add_one (m : Nat) (hm : m + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 m : BitVec 64) + 1 = BitVec.ofNat 64 (m + 1) := by
  change BitVec.ofNat 64 m + BitVec.ofNat 64 1 = BitVec.ofNat 64 (m + 1)
  rw [← BitVec.ofNat_add]

/-! ### The simulation relation under environment extension and a record store -/

theorem afterValueClose_lookup_cells_of_not_mem (env0 : Env) (n : String) :
    ∀ (extra : List (String × LeanLLVM.Value)), (∀ c ∈ extra, c.1 ≠ n) →
      lookupName (cells extra env0) n = lookupName env0 n
  | [], _ => rfl
  | c :: cs, h => by
      simp only [cells]
      rw [lookupName_cons_ne _ _ (h c (List.mem_cons_self ..))]
      exact afterValueClose_lookup_cells_of_not_mem env0 n cs
        (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- `WalkSim` depends only on the environment and the memory. -/
theorem afterValueClose_walkSim_congr {s s' : State} {n : Nat} {ep : List Nat} {epA xslot : Nat}
    {xj nxp : Nat} {w : WSt} {o : Nat} {countReg : String} {winA stkA : Nat}
    (henv : s'.env = s.env) (hmem : s'.mem = s.mem)
    (h : WalkSim s n ep epA xslot xj nxp w o countReg winA stkA) :
    WalkSim s' n ep epA xslot xj nxp w o countReg winA stkA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [henv]; exact h.hn
  · rw [henv]; exact h.hep
  · intro j hj; rw [hmem]; exact h.hepMem j hj
  · rw [henv]; exact h.h19
  · rw [henv]; exact h.h5
  · rw [hmem]; exact h.hxjMem
  · rw [henv]; exact h.h9
  · rw [henv]; exact h.hcount
  · rw [hmem]; exact h.hbuf
  · rw [henv]; exact h.hwin
  · rw [henv]; exact h.h20
  · intro j hj; rw [hmem]; exact h.hstk j hj

/-- Extending the environment with cells that shadow none of the relation's
registers preserves `WalkSim`. -/
theorem afterValueClose_walkSim_cells {s : State} {n : Nat} {ep : List Nat} {epA xslot : Nat}
    {xj nxp : Nat} {w : WSt} {o : Nat} {countReg : String} {winA stkA : Nat}
    (extra : List (String × LeanLLVM.Value))
    (hsim : WalkSim s n ep epA xslot xj nxp w o countReg winA stkA)
    (hnames : ∀ c ∈ extra, c.1 ≠ "%2" ∧ c.1 ≠ "%3" ∧ c.1 ≠ "%19" ∧
      c.1 ≠ "%5" ∧ c.1 ≠ "%9" ∧ c.1 ≠ "%1" ∧ c.1 ≠ "%20" ∧ c.1 ≠ countReg) :
    WalkSim (stateAt (cells extra s.env) s) n ep epA xslot xj nxp w o countReg winA stkA := by
  have hn2 : ∀ c ∈ extra, c.1 ≠ "%2" := fun c hc => (hnames c hc).1
  have hn3 : ∀ c ∈ extra, c.1 ≠ "%3" := fun c hc => (hnames c hc).2.1
  have hn19 : ∀ c ∈ extra, c.1 ≠ "%19" := fun c hc => (hnames c hc).2.2.1
  have hn5 : ∀ c ∈ extra, c.1 ≠ "%5" := fun c hc => (hnames c hc).2.2.2.1
  have hn9 : ∀ c ∈ extra, c.1 ≠ "%9" := fun c hc => (hnames c hc).2.2.2.2.1
  have hn1 : ∀ c ∈ extra, c.1 ≠ "%1" := fun c hc => (hnames c hc).2.2.2.2.2.1
  have hn20 : ∀ c ∈ extra, c.1 ≠ "%20" := fun c hc => (hnames c hc).2.2.2.2.2.2.1
  have hnc : ∀ c ∈ extra, c.1 ≠ countReg := fun c hc => (hnames c hc).2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [stateAt]
  · rw [afterValueClose_lookup_cells_of_not_mem s.env "%2" extra hn2]; exact hsim.hn
  · rw [afterValueClose_lookup_cells_of_not_mem s.env "%3" extra hn3]; exact hsim.hep
  · intro j hj; exact hsim.hepMem j hj
  · rw [afterValueClose_lookup_cells_of_not_mem s.env "%19" extra hn19]; exact hsim.h19
  · rw [afterValueClose_lookup_cells_of_not_mem s.env "%5" extra hn5]; exact hsim.h5
  · exact hsim.hxjMem
  · rw [afterValueClose_lookup_cells_of_not_mem s.env "%9" extra hn9]; exact hsim.h9
  · rw [afterValueClose_lookup_cells_of_not_mem s.env countReg extra hnc]; exact hsim.hcount
  · exact hsim.hbuf
  · rw [afterValueClose_lookup_cells_of_not_mem s.env "%1" extra hn1]; exact hsim.hwin
  · rw [afterValueClose_lookup_cells_of_not_mem s.env "%20" extra hn20]; exact hsim.h20
  · intro j hj; exact hsim.hstk j hj

/-- Re-binding the count register to another register holding the same count. -/
theorem afterValueClose_walkSim_rebind {s : State} {n : Nat} {ep : List Nat} {epA xslot : Nat}
    {xj nxp : Nat} {w : WSt} {o : Nat} {countReg countReg' : String} {winA stkA : Nat}
    (hsim : WalkSim s n ep epA xslot xj nxp w o countReg winA stkA)
    (hcount' : lookupName s.env countReg' = some (.int 64 (BitVec.ofNat 64 w.out.length))) :
    WalkSim s n ep epA xslot xj nxp w o countReg' winA stkA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsim.hn
  · exact hsim.hep
  · exact hsim.hepMem
  · exact hsim.h19
  · exact hsim.h5
  · exact hsim.hxjMem
  · exact hsim.h9
  · exact hcount'
  · exact hsim.hbuf
  · exact hsim.hwin
  · exact hsim.h20
  · exact hsim.hstk

/-- A record store at the buffer's next slot, outside the entry array, the
escape cursor and the stack, extends the buffer and keeps the frame. -/
theorem afterValueClose_walkSim_store {s : State} {n : Nat} {ep : List Nat} {epA xslot : Nat}
    {xj nxp : Nat} {w : WSt} {o : Nat} {countReg countReg' : String} {winA stkA : Nat}
    (hsim : WalkSim s n ep epA xslot xj nxp w o countReg winA stkA)
    (x : UInt64) (start : Nat) (p' : Nat)
    (hstart : start = o + 8 * w.out.length)
    (hcount : lookupName s.env countReg' =
      some (.int 64 (BitVec.ofNat 64 (w.out.length + 1))))
    (hep : epA + (ep.length + 1) * 4 ≤ start ∨ start + 8 ≤ epA)
    (hx : xslot + 8 ≤ start ∨ start + 8 ≤ xslot)
    (hst : stkA + w.sp ≤ start ∨ start + 8 ≤ stkA) :
    WalkSim ({ s with mem := writeBytes s.mem start (natToBytes x.toNat 8) }) n ep epA
      xslot xj nxp ⟨w.k + 1, w.sp, w.frame, w.stk, p', x :: w.out⟩ o countReg' winA stkA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsim.hn
  · exact hsim.hep
  · intro j hj
    rw [readBytes_writeBytes_outside s.mem (natToBytes x.toNat 8) 4 (epA + j * 4) start (by
      rcases hep with h | h
      · left; omega
      · right; rw [natToBytes_length]; omega)]
    exact hsim.hepMem j hj
  · exact hsim.h19
  · exact hsim.h5
  · rw [readBytes_writeBytes_outside s.mem (natToBytes x.toNat 8) 8 xslot start (by
      rcases hx with h | h
      · left; exact h
      · right; rw [natToBytes_length]; exact h)]
    exact hsim.hxjMem
  · exact hsim.h9
  · simpa only [List.length_cons] using hcount
  · have hra := RecordsAt_append s.mem o w.out.reverse x hsim.hbuf
    rw [List.length_reverse, ← hstart] at hra
    simpa [List.reverse_cons] using hra
  · exact hsim.hwin
  · exact hsim.h20
  · intro j hj
    have hj' : j + 1 < w.sp := hj
    show readBytes (writeBytes s.mem start (natToBytes x.toNat 8))
        (stkA + (w.sp - 2 - j)) 1 = some (natToBytes (w.stk.getD j 0) 1)
    rw [readBytes_writeBytes_outside s.mem (natToBytes x.toNat 8) 1
      (stkA + (w.sp - 2 - j)) start (by
        rcases hst with h | h
        · left; omega
        · right; rw [natToBytes_length]; omega)]
    exact hsim.hstk j hj'

/-- The object's pop: the stack's frame becomes current and the depth drops. -/
theorem afterValueClose_walkSim_pop {s : State} {n : Nat} {ep : List Nat} {epA xslot : Nat}
    {xj nxp : Nat} {w : WSt} {o : Nat} {countReg countReg' : String} {winA stkA : Nat}
    (hsim : WalkSim s n ep epA xslot xj nxp w o countReg winA stkA)
    (p' : Nat)
    (hcount' : lookupName s.env countReg' = some (.int 64 (BitVec.ofNat 64 w.out.length))) :
    WalkSim s n ep epA xslot xj nxp
      ⟨w.k, w.sp - 1, w.stk.headD 0, w.stk.tail, p', w.out⟩ o countReg' winA stkA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsim.hn
  · exact hsim.hep
  · exact hsim.hepMem
  · exact hsim.h19
  · exact hsim.h5
  · exact hsim.hxjMem
  · exact hsim.h9
  · exact hcount'
  · exact hsim.hbuf
  · exact hsim.hwin
  · exact hsim.h20
  · intro j hj
    have hj0 : j + 1 < w.sp - 1 := hj
    have hj' : j + 1 + 1 < w.sp := by omega
    show readBytes s.mem (stkA + (w.sp - 1 - 2 - j)) 1 =
      some (natToBytes (w.stk.tail.getD j 0) 1)
    have hold := hsim.hstk (j + 1) hj'
    have hidx : w.sp - 1 - 2 - j = w.sp - 2 - (j + 1) := by omega
    rw [hidx]
    have hget : w.stk.tail.getD j 0 = w.stk.getD (j + 1) 0 := by
      cases w.stk <;> simp [List.getD]
    rw [hget]
    exact hold


/-! ### The chain tactic -/

macro "afterValueClose_step" : tactic => `(tactic|
  (first
   | rw [afterValueClose_denoteCode_add_neg1 _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_add_neg2 _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_add_imm_ofNat _ _ _ _ _ ?_ _]
   | rw [afterValueClose_denoteCode_add_imm_w _ _ _ _ _ ?_ _]
   | rw [afterValueClose_denoteCode_or_reg_w _ _ _ _ _ _ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_or_imm_w _ _ _ _ _ ?_ _]
   | rw [afterValueClose_denoteCode_shl_reg_imm_w _ _ _ _ _ ?_ _]
   | rw [afterValueClose_denoteCode_icmp_imm_w _ _ _ _ _ _ ?_ _]
   | rw [afterValueClose_denoteCode_icmp_ugt_reg _ _ _ _ _ _ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_gep32_ofNat _ _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_gep8_ofNat _ _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_gep64_ofNat _ _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_load32_ofNat _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_load1 _ _ _ _ _ ?_ ?_ _]
   | rw [afterValueClose_denoteCode_zext32_ofNat _ _ _ _ _ ?_ ?_ _]
   | rw [denoteCode_store64 _ _ _ _ _ ?_ ?_ _]
   | block_phi_run))


/-! ### The block runs -/

/-- Block 280's phi run and depth test. -/
theorem afterValueClose_run280 (calls : Calls) (env : Env) (s : State)
    (k sp frame : Nat) (out : List UInt64)
    (hpre : s.pre = some "198")
    (h205 : lookupName env "%205" = some (.int 64 (BitVec.ofNat 64 out.length)))
    (h51 : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h50 : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h161 : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k))) :
    denoteCode calls block280.instrs (stateAt env s) =
      some (stateAt (cells
        [("%285", .int 1 (evalICmp .eq (BitVec.ofNat 32 sp) (0 : BitVec 32))),
         ("%284", .int 64 (BitVec.ofNat 64 k)),
         ("%283", .int 32 (BitVec.ofNat 32 sp)),
         ("%282", .int 8 (BitVec.ofNat 8 frame)),
         ("%281", .int 64 (BitVec.ofNat 64 out.length))] env) s) := by
  unfold block280
  repeat afterValueClose_step
  block_close


/-- Block 292: the entry index advances and the entry is read. -/
theorem afterValueClose_run292 (calls : Calls) (env : Env) (s : State)
    (k close n epA : Nat) (hklt : k < 2 ^ 63) (hclose32 : close < 2 ^ 32)
    (h284 : lookupName env "%284" = some (.int 64 (BitVec.ofNat 64 k)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hload : readBytes s.mem (epA + k * 4) 4 = some (natToBytes close 4)) :
    denoteCode calls block292.instrs (stateAt env s) =
      some (stateAt (cells
        [("%297", .int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))),
         ("%296", .int 64 (BitVec.ofNat 64 close)),
         ("%295", .int 32 (BitVec.ofNat 32 close)),
         ("%294", .ptr (epA + k * 4)),
         ("%293", .int 64 (BitVec.ofNat 64 (k + 1)))] env) s) := by
  unfold block292
  repeat afterValueClose_step
  block_close


/-- Block 299: the frame byte is tested and the document byte loaded. -/
theorem afterValueClose_run299 (calls : Calls) (env : Env) (s : State)
    (frame winA close : Nat)
    (h282 : lookupName env "%282" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h1 : lookupName env "%1" = some (.ptr winA))
    (h296 : lookupName env "%296" = some (.int 64 (BitVec.ofNat 64 close)))
    (hclose63 : close < 2 ^ 63)
    (hbyte : readBytes s.mem (winA + close) 1 = some [0x7D]) :
    denoteCode calls block299.instrs (stateAt env s) =
      some (stateAt (cells
        [("%302", .int 8 (BitVec.ofNat 8 125)),
         ("%301", .ptr (winA + close)),
         ("%300", .int 1 (evalICmp .eq (BitVec.ofNat 8 frame) (0 : BitVec 8)))] env) s) := by
  unfold block299
  have hbyte' : readBytes s.mem (winA + close) 1 = some (natToBytes 125 1) := by
    rw [show natToBytes 125 1 = [0x7D] from by decide]
    exact hbyte
  repeat afterValueClose_step
  block_close


/-- Block 304: the tag-3 record is built and stored. -/
theorem afterValueClose_run304 (calls : Calls) (env : Env) (s : State)
    (close outlen o : Nat) (hp30 : close + 1 < 2 ^ 30) (houtlt : outlen < 2 ^ 63)
    (h296 : lookupName env "%296" = some (.int 64 (BitVec.ofNat 64 close)))
    (h9 : lookupName env "%9" = some (.ptr o))
    (h281 : lookupName env "%281" = some (.int 64 (BitVec.ofNat 64 outlen))) :
    denoteCode calls block304.instrs (stateAt env s) =
      some (stateAt (cells
        [("%311", .int 64 (BitVec.ofNat 64 (outlen + 1))),
         ("%310", .ptr (o + outlen * 8)),
         ("%309", .int 64 (afterValueClose_raw309 close)),
         ("%308", .int 64 (afterValueClose_raw308 close)),
         ("%307", .int 64 (((BitVec.ofNat 64 close) <<< 34) + (0x0000000400000000#64))),
         ("%306", .int 64 ((BitVec.ofNat 64 close) <<< 34)),
         ("%305", .int 64 ((BitVec.ofNat 64 close) <<< 4))] env)
        ({ s with mem := (writeBytes s.mem (o + outlen * 8)
            (natToBytes (afterValueClose_raw309 close).toNat 8)) })) := by
  unfold block304
  rw [afterValueClose_denoteCode_shl_reg_imm_w (calls := calls) (env := env) (s := s)
    (d := "%305") (a := "%296") (x := BitVec.ofNat 64 close)
    (c := (0x0000000000000004#64)) (ha := h296)]
  rw [afterValueClose_denoteCode_shl_reg_imm_w (calls := calls) (s := s)
    (env := ("%305", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)) :: env)
    (d := "%306") (a := "%296") (x := BitVec.ofNat 64 close)
    (c := (0x0000000000000022#64))
    (ha := by rw [lookupName_cons_ne _ _ (by decide)]; exact h296)]
  rw [afterValueClose_denoteCode_add_imm_w (calls := calls) (s := s)
    (env := ("%306", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat)) ::
      ("%305", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)) :: env)
    (d := "%307") (a := "%306")
    (x := (BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat)
    (c := (0x0000000400000000#64))
    (ha := by rw [lookupName_cons_self])]
  rw [afterValueClose_denoteCode_or_reg_w (calls := calls) (s := s)
    (env := ("%307", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
        (0x0000000400000000#64))) ::
      ("%306", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat)) ::
      ("%305", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)) :: env)
    (d := "%308") (a := "%305") (b := "%307")
    (x := (BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)
    (y := ((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
      (0x0000000400000000#64))
    (ha := by rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]; exact lookupName_cons_self _ _ _)
    (hb := by rw [lookupName_cons_self])]
  rw [afterValueClose_denoteCode_or_imm_w (calls := calls) (s := s)
    (env := ("%308", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
        (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
          (0x0000000400000000#64)))) ::
      ("%307", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
        (0x0000000400000000#64))) ::
      ("%306", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat)) ::
      ("%305", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)) :: env)
    (d := "%309") (a := "%308")
    (x := ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
      (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
        (0x0000000400000000#64)))
    (c := (0x0000000000000003#64))
    (ha := by rw [lookupName_cons_self])]
  rw [afterValueClose_denoteCode_gep64_ofNat (calls := calls) (s := s)
    (env := ("%309", .int 64 ((((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
        (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
          (0x0000000400000000#64))) ||| (0x0000000000000003#64))) ::
      ("%308", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
        (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
          (0x0000000400000000#64)))) ::
      ("%307", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
        (0x0000000400000000#64))) ::
      ("%306", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat)) ::
      ("%305", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)) :: env)
    (d := "%310") (base := "%9") (off := "%281") (a := o) (i := outlen) (hi := houtlt)
    (hb := by repeat rw [lookupName_cons_ne _ _ (by decide)]; exact h9)
    (ho := by repeat rw [lookupName_cons_ne _ _ (by decide)]; exact h281)]
  rw [denoteCode_store64 (calls := calls) (s := s)
    (env := ("%310", .ptr (o + outlen * 8)) ::
      ("%309", .int 64 ((((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
        (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
          (0x0000000400000000#64))) ||| (0x0000000000000003#64))) ::
      ("%308", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
        (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
          (0x0000000400000000#64)))) ::
      ("%307", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
        (0x0000000400000000#64))) ::
      ("%306", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat)) ::
      ("%305", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)) :: env)
    (v := "%309") (p := "%310")
    (x := (((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
      (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
        (0x0000000400000000#64))) ||| (0x0000000000000003#64))
    (a := o + outlen * 8)
    (hv := by rw [lookupName_cons_ne _ _ (by decide)]; exact lookupName_cons_self _ _ _)
    (hp := by rw [lookupName_cons_self])]
  rw [afterValueClose_denoteCode_add_imm_ofNat (calls := calls)
    (env := ("%310", .ptr (o + outlen * 8)) ::
      ("%309", .int 64 ((((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
        (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
          (0x0000000400000000#64))) ||| (0x0000000000000003#64))) ::
      ("%308", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat) |||
        (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
          (0x0000000400000000#64)))) ::
      ("%307", .int 64 (((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat) +
        (0x0000000400000000#64))) ::
      ("%306", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000022#64).toNat)) ::
      ("%305", .int 64 ((BitVec.ofNat 64 close) <<< (0x0000000000000004#64).toNat)) :: env)
    (d := "%311") (a := "%281") (m := outlen) (c := 1)
    (ha := by repeat rw [lookupName_cons_ne _ _ (by decide)]; exact h281)]
  rw [denoteCode_nil]
  rfl
/-- Block 258's phi run and depth test. -/
theorem afterValueClose_run258 (calls : Calls) (env : Env) (s : State)
    (k sp outlen : Nat)
    (hpre : s.pre = some "304") (hpos : 0 < sp) (hsp32 : sp < 2 ^ 32)
    (h311 : lookupName env "%311" = some (.int 64 (BitVec.ofNat 64 (outlen + 1))))
    (h283 : lookupName env "%283" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h293 : lookupName env "%293" = some (.int 64 (BitVec.ofNat 64 (k + 1)))) :
    denoteCode calls block258.instrs (stateAt env s) =
      some (stateAt (cells
        [("%263", .int 1 (evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32))),
         ("%262", .int 32 (BitVec.ofNat 32 (sp - 1))),
         ("%261", .int 64 (BitVec.ofNat 64 (k + 1))),
         ("%260", .int 32 (BitVec.ofNat 32 sp)),
         ("%259", .int 64 (BitVec.ofNat 64 (outlen + 1)))] env) s) := by
  unfold block258
  repeat afterValueClose_step
  block_close


/-- Block 264: the enclosing frame is loaded off the stack. -/
theorem afterValueClose_run264 (calls : Calls) (env : Env) (s : State)
    (sp stkA m : Nat) (hsp2 : 2 ≤ sp) (hsp32 : sp < 2 ^ 32)
    (hsp232 : sp - 2 < 2 ^ 32) (hsp263 : sp - 2 < 2 ^ 63)
    (h260 : lookupName env "%260" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h20 : lookupName env "%20" = some (.ptr stkA))
    (hload : readBytes s.mem (stkA + (sp - 2)) 1 = some (natToBytes m 1)) :
    denoteCode calls block264.instrs (stateAt env s) =
      some (stateAt (cells
        [("%268", .int 8 (BitVec.ofNat 8 m)),
         ("%267", .ptr (stkA + (sp - 2))),
         ("%266", .int 64 (BitVec.ofNat 64 (sp - 2))),
         ("%265", .int 32 (BitVec.ofNat 32 (sp - 2)))] env) s) := by
  unfold block264
  repeat afterValueClose_step
  block_close


/-! ### The cutpoint -/

/-! ### The environment layers

Each layer's cells are written once, as a definition.  A leaf that consumes a
layer takes the layer's lookup facts as hypotheses on the *parent* environment
and returns them on the new one, so no goal ever compares two spellings of a
deep environment. -/

def afterValueClose_cells280 (k sp frame outlen : Nat) : List (String × LeanLLVM.Value) :=
  [("%285", .int 1 (evalICmp .eq (BitVec.ofNat 32 sp) (0 : BitVec 32))),
   ("%284", .int 64 (BitVec.ofNat 64 k)),
   ("%283", .int 32 (BitVec.ofNat 32 sp)),
   ("%282", .int 8 (BitVec.ofNat 8 frame)),
   ("%281", .int 64 (BitVec.ofNat 64 outlen))]

def afterValueClose_cells292 (close k epA n : Nat) : List (String × LeanLLVM.Value) :=
  [("%297", .int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))),
   ("%296", .int 64 (BitVec.ofNat 64 close)),
   ("%295", .int 32 (BitVec.ofNat 32 close)),
   ("%294", .ptr (epA + k * 4)),
   ("%293", .int 64 (BitVec.ofNat 64 (k + 1)))]

def afterValueClose_cells299 (frame winA close : Nat) : List (String × LeanLLVM.Value) :=
  [("%302", .int 8 (BitVec.ofNat 8 125)),
   ("%301", .ptr (winA + close)),
   ("%300", .int 1 (evalICmp .eq (BitVec.ofNat 8 frame) (0 : BitVec 8)))]

def afterValueClose_cells304 (close outlen o : Nat) : List (String × LeanLLVM.Value) :=
  [("%311", .int 64 (BitVec.ofNat 64 (outlen + 1))),
   ("%310", .ptr (o + outlen * 8)),
   ("%309", .int 64 (afterValueClose_raw309 close)),
   ("%308", .int 64 (afterValueClose_raw308 close)),
   ("%307", .int 64 (((BitVec.ofNat 64 close) <<< 34) + (0x0000000400000000#64))),
   ("%306", .int 64 ((BitVec.ofNat 64 close) <<< 34)),
   ("%305", .int 64 ((BitVec.ofNat 64 close) <<< 4))]

def afterValueClose_cells258 (k sp outlen : Nat) : List (String × LeanLLVM.Value) :=
  [("%263", .int 1 (evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32))),
   ("%262", .int 32 (BitVec.ofNat 32 (sp - 1))),
   ("%261", .int 64 (BitVec.ofNat 64 (k + 1))),
   ("%260", .int 32 (BitVec.ofNat 32 sp)),
   ("%259", .int 64 (BitVec.ofNat 64 (outlen + 1)))]

def afterValueClose_cells264 (stk : List Nat) (sp stkA : Nat) : List (String × LeanLLVM.Value) :=
  [("%268", .int 8 (BitVec.ofNat 8 (stk.getD 0 0))),
   ("%267", .ptr (stkA + (sp - 2))),
   ("%266", .int 64 (BitVec.ofNat 64 (sp - 2))),
   ("%265", .int 32 (BitVec.ofNat 32 (sp - 2)))]

/-! ### The names side conditions

One declaration per layer: the layer's cells shadow none of the relation's
registers.  `dsimp only` reduces the pair projection before `decide`, because
`decide` requires a closed proposition and the cells' values mention the
cutpoint's variables. -/

theorem afterValueClose_names280 (k sp frame outlen : Nat) :
    ∀ c ∈ afterValueClose_cells280 k sp frame outlen,
      c.1 ≠ "%2" ∧ c.1 ≠ "%3" ∧ c.1 ≠ "%19" ∧ c.1 ≠ "%5" ∧
      c.1 ≠ "%9" ∧ c.1 ≠ "%1" ∧ c.1 ≠ "%20" ∧ c.1 ≠ "%205" := by
  intro c hc
  simp only [afterValueClose_cells280, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem afterValueClose_names292 (close k epA n : Nat) :
    ∀ c ∈ afterValueClose_cells292 close k epA n,
      c.1 ≠ "%2" ∧ c.1 ≠ "%3" ∧ c.1 ≠ "%19" ∧ c.1 ≠ "%5" ∧
      c.1 ≠ "%9" ∧ c.1 ≠ "%1" ∧ c.1 ≠ "%20" ∧ c.1 ≠ "%205" := by
  intro c hc
  simp only [afterValueClose_cells292, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem afterValueClose_names299 (frame winA close : Nat) :
    ∀ c ∈ afterValueClose_cells299 frame winA close,
      c.1 ≠ "%2" ∧ c.1 ≠ "%3" ∧ c.1 ≠ "%19" ∧ c.1 ≠ "%5" ∧
      c.1 ≠ "%9" ∧ c.1 ≠ "%1" ∧ c.1 ≠ "%20" ∧ c.1 ≠ "%205" := by
  intro c hc
  simp only [afterValueClose_cells299, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> dsimp only <;> decide

theorem afterValueClose_names304 (close outlen o : Nat) :
    ∀ c ∈ afterValueClose_cells304 close outlen o,
      c.1 ≠ "%2" ∧ c.1 ≠ "%3" ∧ c.1 ≠ "%19" ∧ c.1 ≠ "%5" ∧
      c.1 ≠ "%9" ∧ c.1 ≠ "%1" ∧ c.1 ≠ "%20" ∧ c.1 ≠ "%205" := by
  intro c hc
  simp only [afterValueClose_cells304, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem afterValueClose_names258 (k sp outlen : Nat) :
    ∀ c ∈ afterValueClose_cells258 k sp outlen,
      c.1 ≠ "%2" ∧ c.1 ≠ "%3" ∧ c.1 ≠ "%19" ∧ c.1 ≠ "%5" ∧
      c.1 ≠ "%9" ∧ c.1 ≠ "%1" ∧ c.1 ≠ "%20" ∧ c.1 ≠ "%311" := by
  intro c hc
  simp only [afterValueClose_cells258, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem afterValueClose_names264 (stk : List Nat) (sp stkA : Nat) :
    ∀ c ∈ afterValueClose_cells264 stk sp stkA,
      c.1 ≠ "%2" ∧ c.1 ≠ "%3" ∧ c.1 ≠ "%19" ∧ c.1 ≠ "%5" ∧
      c.1 ≠ "%9" ∧ c.1 ≠ "%1" ∧ c.1 ≠ "%20" ∧ c.1 ≠ "%259" := by
  intro c hc
  simp only [afterValueClose_cells264, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-! ### The transports -/

theorem afterValueClose_sim280 (s s' : State) (e' : Env) (n : Nat) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (w : WSt) (k sp frame outlen : Nat)
    (hsim : WalkSim s n ep epA xslot xj nxp w o "%205" winA stkA)
    (he' : e' = cells (afterValueClose_cells280 k sp frame outlen) s.env)
    (hs' : s' = stateAt e' s) :
    WalkSim s' n ep epA xslot xj nxp w o "%205" winA stkA := by
  subst he'
  subst hs'
  exact afterValueClose_walkSim_cells _ hsim (afterValueClose_names280 k sp frame outlen)

theorem afterValueClose_sim292 (s s' : State) (e' : Env) (n : Nat) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (w : WSt) (close k : Nat)
    (hsim : WalkSim s n ep epA xslot xj nxp w o "%205" winA stkA)
    (he' : e' = cells (afterValueClose_cells292 close k epA n) s.env)
    (hs' : s' = stateAt e' s) :
    WalkSim s' n ep epA xslot xj nxp w o "%205" winA stkA := by
  subst he'
  subst hs'
  exact afterValueClose_walkSim_cells _ hsim (afterValueClose_names292 close k epA n)

theorem afterValueClose_sim299 (s s' : State) (e' : Env) (n : Nat) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (w : WSt) (frame close : Nat)
    (hsim : WalkSim s n ep epA xslot xj nxp w o "%205" winA stkA)
    (he' : e' = cells (afterValueClose_cells299 frame winA close) s.env)
    (hs' : s' = stateAt e' s) :
    WalkSim s' n ep epA xslot xj nxp w o "%205" winA stkA := by
  subst he'
  subst hs'
  exact afterValueClose_walkSim_cells _ hsim (afterValueClose_names299 frame winA close)

theorem afterValueClose_sim304 (s : State) (n : Nat) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (close outlen : Nat)
    (hsim : WalkSim s n ep epA xslot xj nxp ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA)
    (hcount311 : lookupName (cells (afterValueClose_cells304 close outlen o) s.env) "%311" =
      some (.int 64 (BitVec.ofNat 64 (out.length + 1))))
    (h309 : (afterValueClose_raw309 close).toNat = (recWord 3 close (close + 1)).toNat)
    (hdEp : epA + (ep.length + 1) * 4 ≤ o + out.length * 8 ∨
      o + out.length * 8 + 8 ≤ epA)
    (hdX : xslot + 8 ≤ o + out.length * 8 ∨ o + out.length * 8 + 8 ≤ xslot)
    (hdStk : stkA + sp ≤ o + out.length * 8 ∨ o + out.length * 8 + 8 ≤ stkA) :
    WalkSim (stateAt (cells (afterValueClose_cells304 close outlen o) s.env)
      ({ s with mem := (writeBytes s.mem (o + out.length * 8)
        (natToBytes (afterValueClose_raw309 close).toNat 8)) } : State)) n ep epA xslot xj nxp
      ⟨k + 1, sp, frame, stk, close, recWord 3 close (close + 1) :: out⟩ o "%311" winA stkA := by
  have hcells : WalkSim (stateAt (cells (afterValueClose_cells304 close outlen o) s.env) s)
      n ep epA xslot xj nxp ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_cells _ hsim (afterValueClose_names304 close outlen o)
  have hstore := afterValueClose_walkSim_store (s := stateAt (cells (afterValueClose_cells304 close outlen o) s.env) s)
    (hsim := hcells) (x := recWord 3 close (close + 1)) (start := o + out.length * 8)
    (p' := close) (hstart := by rw [Nat.mul_comm out.length 8]) (hcount := hcount311)
    (hep := hdEp) (hx := hdX) (hst := hdStk)
  refine afterValueClose_walkSim_congr (by rfl) ?_ hstore
  show writeBytes s.mem (o + out.length * 8)
      (natToBytes (afterValueClose_raw309 close).toNat 8) =
    writeBytes s.mem (o + out.length * 8)
      (natToBytes (recWord 3 close (close + 1)).toNat 8)
  rw [h309]

theorem afterValueClose_sim258 (s : State) (n : Nat) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (k sp frame : Nat) (stk : List Nat) (p : Nat) (outlen : Nat) (out : List UInt64)
    (hsim : WalkSim s n ep epA xslot xj nxp ⟨k + 1, sp, frame, stk, p, out⟩ o "%311" winA stkA)
    (hcount259 : lookupName (cells (afterValueClose_cells258 k sp outlen) s.env) "%259" =
      some (.int 64 (BitVec.ofNat 64 out.length))) :
    WalkSim (stateAt (cells (afterValueClose_cells258 k sp outlen) s.env) s) n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, p, out⟩ o "%259" winA stkA := by
  have hcells := afterValueClose_walkSim_cells (s := s) _ hsim (afterValueClose_names258 k sp outlen)
  exact afterValueClose_walkSim_pop (hsim := hcells) (p' := p) (hcount' := hcount259)

theorem afterValueClose_sim264 (s : State) (n : Nat) (ep : List Nat) (epA xslot xj nxp o winA stkA : Nat)
    (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hsim : WalkSim s n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, p, out⟩ o "%259" winA stkA) :
    WalkSim (stateAt (cells (afterValueClose_cells264 stk sp stkA) s.env) s) n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, p, out⟩ o "%259" winA stkA :=
  afterValueClose_walkSim_cells _ hsim (afterValueClose_names264 stk sp stkA)
/-! ### The block steps

One declaration per block: the block's own body application, one `execTerm`
computation and one state transport.  Each conclusion names its exit state as a
parameter with an equation, so the caller's state is the witness. -/

theorem afterValueClose_step280 (calls : Calls) (e : Env) (s : State) (e' : Env) (s' : State)
    (k sp frame : Nat) (out : List UInt64)
    (hpc : s.pc = "280") (hpre : s.pre = some "198")
    (he' : e' = cells (afterValueClose_cells280 k sp frame out.length) e)
    (hs' : s' = afterValueClose_jumpTo (stateAt e' s) "292")
    (h205 : lookupName e "%205" = some (.int 64 (BitVec.ofNat 64 out.length)))
    (h51 : lookupName e "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h50 : lookupName e "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h161 : lookupName e "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (hspos : 0 < sp) (hsp32 : sp < 2 ^ 32) :
    LeanLLVM.step (walkCalls calls) walkCutFunction (stateAt e s) = .jump s' := by
  subst he'
  subst hs'
  have hbody : denoteCode (walkCalls calls) block280.instrs (stateAt e s) =
      some (stateAt (cells (afterValueClose_cells280 k sp frame out.length) e) s) :=
    afterValueClose_run280 (walkCalls calls) e s k sp frame out hpre h205 h51 h50 h161
  have lk285 : lookupName (cells (afterValueClose_cells280 k sp frame out.length) e) "%285" =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 32 sp) (0 : BitVec 32))) := by
    simp only [cells, afterValueClose_cells280]
    rw [lookupName_cons_self]
  have h285val : evalICmp .eq (BitVec.ofNat 32 sp) (0 : BitVec 32) = 0 :=
    afterValueClose_evalICmp_eq_ofNat_zero_false hspos hsp32
  have hop285 : evalOperand (stateAt (cells (afterValueClose_cells280 k sp frame out.length) e) s)
      (.reg "%285") = some (.int 1 0) := by
    rw [LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (cells (afterValueClose_cells280 k sp frame out.length) e) s "%285"
      (.int 1 (evalICmp .eq (BitVec.ofNat 32 sp) (0 : BitVec 32))) lk285]
    rw [h285val]
  have hterm : execTerm (stateAt (cells (afterValueClose_cells280 k sp frame out.length) e) s)
      block280.term = .jump (afterValueClose_jumpTo
        (stateAt (cells (afterValueClose_cells280 k sp frame out.length) e) s) "292") := by
    have h := afterValueClose_execTerm_condbr_false (t := "286") (f := "292") hop285
      (rfl : (0 : BitVec 1) = 0)
    simpa [block280, afterValueClose_jumpTo] using h
  have hfind : walkCutFunction.findBlock "280" = some block280 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := stateAt e s) (s' := stateAt (cells (afterValueClose_cells280 k sp frame out.length) e) s)
    (b := block280) (by simpa [stateAt, block280] using hpc) hfind hbody
  rw [hstep]
  exact hterm

theorem afterValueClose_step292 (calls : Calls) (e : Env) (s : State) (e' : Env) (s' : State)
    (k close epA n : Nat)
    (hpc : s.pc = "292")
    (he' : e' = cells (afterValueClose_cells292 close k epA n) e)
    (hs' : s' = afterValueClose_jumpTo (stateAt e' s) "299")
    (h284 : lookupName e "%284" = some (.int 64 (BitVec.ofNat 64 k)))
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (hklt : k < 2 ^ 63) (hclose32 : close < 2 ^ 32)
    (hclose : close < n) (hn64 : n < 2 ^ 64) (hclose64 : close < 2 ^ 64)
    (hload : readBytes s.mem (epA + k * 4) 4 = some (natToBytes close 4)) :
    LeanLLVM.step (walkCalls calls) walkCutFunction (stateAt e s) = .jump s' := by
  subst he'
  subst hs'
  have hbody : denoteCode (walkCalls calls) block292.instrs (stateAt e s) =
      some (stateAt (cells (afterValueClose_cells292 close k epA n) e) s) :=
    afterValueClose_run292 (walkCalls calls) e s k close n epA hklt hclose32 h284 h3 h2 hload
  have lk297 : lookupName (cells (afterValueClose_cells292 close k epA n) e) "%297" =
      some (.int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))) := by
    simp only [cells, afterValueClose_cells292]
    rw [lookupName_cons_self]
  have h297val : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close) = 1 :=
    evalICmp_ugt_ofNat (a := n) (b := close) hn64 hclose64 hclose
  have hop297 : evalOperand (stateAt (cells (afterValueClose_cells292 close k epA n) e) s)
      (.reg "%297") = some (.int 1 1) := by
    rw [LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (cells (afterValueClose_cells292 close k epA n) e) s "%297"
      (.int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))) lk297]
    rw [h297val]
  have hterm : execTerm (stateAt (cells (afterValueClose_cells292 close k epA n) e) s)
      block292.term = .jump (afterValueClose_jumpTo
        (stateAt (cells (afterValueClose_cells292 close k epA n) e) s) "299") := by
    have h := afterValueClose_execTerm_condbr_true (t := "299") (f := "298") hop297
      (rfl : (1 : BitVec 1) = 1)
    simpa [block292, afterValueClose_jumpTo] using h
  have hfind : walkCutFunction.findBlock "292" = some block292 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := stateAt e s) (s' := stateAt (cells (afterValueClose_cells292 close k epA n) e) s)
    (b := block292) (by simpa [stateAt, block292] using hpc) hfind hbody
  rw [hstep]
  exact hterm

theorem afterValueClose_step299 (calls : Calls) (e : Env) (s : State) (e' : Env) (s' : State)
    (frame winA close : Nat)
    (hpc : s.pc = "299")
    (he' : e' = cells (afterValueClose_cells299 frame winA close) e)
    (hs' : s' = afterValueClose_jumpTo (stateAt e' s) "303")
    (h282 : lookupName e "%282" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h1 : lookupName e "%1" = some (.ptr winA))
    (h296 : lookupName e "%296" = some (.int 64 (BitVec.ofNat 64 close)))
    (hclose63 : close < 2 ^ 63)
    (hbyte : readBytes s.mem (winA + close) 1 = some [0x7D])
    (hframe : frame = 0) :
    LeanLLVM.step (walkCalls calls) walkCutFunction (stateAt e s) = .jump s' := by
  subst he'
  subst hs'
  have hbody : denoteCode (walkCalls calls) block299.instrs (stateAt e s) =
      some (stateAt (cells (afterValueClose_cells299 frame winA close) e) s) :=
    afterValueClose_run299 (walkCalls calls) e s frame winA close h282 h1 h296 hclose63 hbyte
  have lk300 : lookupName (cells (afterValueClose_cells299 frame winA close) e) "%300" =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 8 frame) (0 : BitVec 8))) := by
    simp only [cells, afterValueClose_cells299]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h300val : evalICmp .eq (BitVec.ofNat 8 frame) (0 : BitVec 8) = 1 := by
    rw [hframe]
    exact afterValueClose_evalICmp_eq_zero_true
  have hop300 : evalOperand (stateAt (cells (afterValueClose_cells299 frame winA close) e) s)
      (.reg "%300") = some (.int 1 1) := by
    rw [LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (cells (afterValueClose_cells299 frame winA close) e) s "%300"
      (.int 1 (evalICmp .eq (BitVec.ofNat 8 frame) (0 : BitVec 8))) lk300]
    rw [h300val]
  have hterm : execTerm (stateAt (cells (afterValueClose_cells299 frame winA close) e) s)
      block299.term = .jump (afterValueClose_jumpTo
        (stateAt (cells (afterValueClose_cells299 frame winA close) e) s) "303") := by
    have h := afterValueClose_execTerm_condbr_true (t := "303") (f := "324") hop300
      (rfl : (1 : BitVec 1) = 1)
    simpa [block299, afterValueClose_jumpTo] using h
  have hfind : walkCutFunction.findBlock "299" = some block299 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := stateAt e s) (s' := stateAt (cells (afterValueClose_cells299 frame winA close) e) s)
    (b := block299) (by simpa [stateAt, block299] using hpc) hfind hbody
  rw [hstep]
  exact hterm

theorem afterValueClose_step303 (calls : Calls) (s : State) (s' : State)
    (hpc : s.pc = "303")
    (hs' : s' = afterValueClose_jumpTo s "304")
    (h302 : lookupName s.env "%302" = some (.int 8 (BitVec.ofNat 8 125))) :
    LeanLLVM.step (walkCalls calls) walkCutFunction s = .jump s' := by
  subst hs'
  have hbody : denoteCode (walkCalls calls) block303.instrs s = some s := by
    simp [block303]
  have hv302 : (BitVec.ofNat 8 125 : BitVec 8) = 0x7d#8 := by decide
  have hop302 : evalOperand s (.reg "%302") = some (.int 8 0x7d#8) := by
    have h := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of s.env s "%302"
      (.int 8 (BitVec.ofNat 8 125)) h302
    rw [hv302] at h
    exact h
  have hfind303 : ([(LeanLLVM.Const.int 8 0x7d#8, "304"),
      (LeanLLVM.Const.int 8 0x2c#8, "313")].find?
      (fun c => c.1.toValue = some (.int 8 0x7d#8))).map (·.2) = some "304" := by decide
  have hterm : execTerm s block303.term = .jump (afterValueClose_jumpTo s "304") := by
    simp [block303, execTerm, hop302, hfind303, afterValueClose_jumpTo]
  have hfind : walkCutFunction.findBlock "303" = some block303 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := s) (s' := s) (b := block303) (by simpa [block303] using hpc) hfind hbody
  rw [hstep]
  exact hterm

theorem afterValueClose_step304 (calls : Calls) (e : Env) (s : State) (e' : Env) (s' : State)
    (close outlen o : Nat)
    (hpc : s.pc = "304")
    (he' : e' = cells (afterValueClose_cells304 close outlen o) e)
    (hs' : s' = afterValueClose_jumpTo (stateAt e' ({ s with mem := (writeBytes s.mem (o + outlen * 8)
        (natToBytes (afterValueClose_raw309 close).toNat 8)) } : State)) "258")
    (hp30 : close + 1 < 2 ^ 30) (houtlt : outlen < 2 ^ 63)
    (h296 : lookupName e "%296" = some (.int 64 (BitVec.ofNat 64 close)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h281 : lookupName e "%281" = some (.int 64 (BitVec.ofNat 64 outlen))) :
    LeanLLVM.step (walkCalls calls) walkCutFunction (stateAt e s) = .jump s' := by
  subst he'
  subst hs'
  have hbody : denoteCode (walkCalls calls) block304.instrs (stateAt e s) =
      some (stateAt (cells (afterValueClose_cells304 close outlen o) e)
        ({ s with mem := (writeBytes s.mem (o + outlen * 8)
            (natToBytes (afterValueClose_raw309 close).toNat 8)) })) :=
    afterValueClose_run304 (walkCalls calls) e s close outlen o hp30 houtlt h296 h9 h281
  have hterm : execTerm (stateAt (cells (afterValueClose_cells304 close outlen o) e)
      ({ s with mem := (writeBytes s.mem (o + outlen * 8)
          (natToBytes (afterValueClose_raw309 close).toNat 8)) })) block304.term =
      .jump (afterValueClose_jumpTo (stateAt (cells (afterValueClose_cells304 close outlen o) e)
        ({ s with mem := (writeBytes s.mem (o + outlen * 8)
            (natToBytes (afterValueClose_raw309 close).toNat 8)) })) "258") := by
    have h := afterValueClose_execTerm_br
      (stateAt (cells (afterValueClose_cells304 close outlen o) e)
        ({ s with mem := (writeBytes s.mem (o + outlen * 8)
            (natToBytes (afterValueClose_raw309 close).toNat 8)) })) "258"
    simpa [block304, afterValueClose_jumpTo] using h
  have hfind : walkCutFunction.findBlock "304" = some block304 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := stateAt e s) (s' := stateAt (cells (afterValueClose_cells304 close outlen o) e)
      ({ s with mem := (writeBytes s.mem (o + outlen * 8)
          (natToBytes (afterValueClose_raw309 close).toNat 8)) })) (b := block304)
    (by simpa [stateAt, block304] using hpc) hfind hbody
  rw [hstep]
  exact hterm

theorem afterValueClose_step258_direct (calls : Calls) (e : Env) (s : State) (e' : Env) (s' : State)
    (k sp outlen : Nat) (hsp1 : sp = 1)
    (hpc : s.pc = "258") (hpre : s.pre = some "304")
    (he' : e' = cells (afterValueClose_cells258 k sp outlen) e)
    (hs' : s' = afterValueClose_jumpTo (stateAt e' s) "280")
    (hpos : 0 < sp) (hsp32 : sp < 2 ^ 32)
    (h311 : lookupName e "%311" = some (.int 64 (BitVec.ofNat 64 (outlen + 1))))
    (h283 : lookupName e "%283" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h293 : lookupName e "%293" = some (.int 64 (BitVec.ofNat 64 (k + 1)))) :
    LeanLLVM.step (walkCalls calls) walkCutFunction (stateAt e s) = .jump s' := by
  subst he'
  subst hs'
  have hbody : denoteCode (walkCalls calls) block258.instrs (stateAt e s) =
      some (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s) :=
    afterValueClose_run258 (walkCalls calls) e s k sp outlen hpre hpos hsp32 h311 h283 h293
  have lk263 : lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%263" =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32))) := by
    simp only [cells, afterValueClose_cells258]
    rw [lookupName_cons_self]
  have h263val : evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32) = 1 := by
    rw [hsp1]
    exact afterValueClose_evalICmp_eq_zero_true
  have hop263 : evalOperand (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s)
      (.reg "%263") = some (.int 1 1) := by
    rw [LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (cells (afterValueClose_cells258 k sp outlen) e) s "%263"
      (.int 1 (evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32))) lk263]
    rw [h263val]
  have hterm : execTerm (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s)
      block258.term = .jump (afterValueClose_jumpTo
        (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s) "280") := by
    have h := afterValueClose_execTerm_condbr_true (t := "280") (f := "264") hop263
      (rfl : (1 : BitVec 1) = 1)
    simpa [block258, afterValueClose_jumpTo] using h
  have hfind : walkCutFunction.findBlock "258" = some block258 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := stateAt e s) (s' := stateAt (cells (afterValueClose_cells258 k sp outlen) e) s)
    (b := block258) (by simpa [stateAt, block258] using hpc) hfind hbody
  rw [hstep]
  exact hterm

theorem afterValueClose_step258_pop (calls : Calls) (e : Env) (s : State) (e' : Env) (s' : State)
    (k sp outlen : Nat) (hspne : sp ≠ 1) (hsp2 : 2 ≤ sp)
    (hpc : s.pc = "258") (hpre : s.pre = some "304")
    (he' : e' = cells (afterValueClose_cells258 k sp outlen) e)
    (hs' : s' = afterValueClose_jumpTo (stateAt e' s) "264")
    (hpos : 0 < sp) (hsp32 : sp < 2 ^ 32)
    (h311 : lookupName e "%311" = some (.int 64 (BitVec.ofNat 64 (outlen + 1))))
    (h283 : lookupName e "%283" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h293 : lookupName e "%293" = some (.int 64 (BitVec.ofNat 64 (k + 1)))) :
    LeanLLVM.step (walkCalls calls) walkCutFunction (stateAt e s) = .jump s' := by
  subst he'
  subst hs'
  have hbody : denoteCode (walkCalls calls) block258.instrs (stateAt e s) =
      some (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s) :=
    afterValueClose_run258 (walkCalls calls) e s k sp outlen hpre hpos hsp32 h311 h283 h293
  have lk263 : lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%263" =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32))) := by
    simp only [cells, afterValueClose_cells258]
    rw [lookupName_cons_self]
  have h263val : evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32) = 0 :=
    afterValueClose_evalICmp_eq_ofNat_zero_false (by omega) (by omega)
  have hop263 : evalOperand (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s)
      (.reg "%263") = some (.int 1 0) := by
    rw [LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (cells (afterValueClose_cells258 k sp outlen) e) s "%263"
      (.int 1 (evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32))) lk263]
    rw [h263val]
  have hterm : execTerm (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s)
      block258.term = .jump (afterValueClose_jumpTo
        (stateAt (cells (afterValueClose_cells258 k sp outlen) e) s) "264") := by
    have h := afterValueClose_execTerm_condbr_false (t := "280") (f := "264") hop263
      (rfl : (0 : BitVec 1) = 0)
    simpa [block258, afterValueClose_jumpTo] using h
  have hfind : walkCutFunction.findBlock "258" = some block258 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := stateAt e s) (s' := stateAt (cells (afterValueClose_cells258 k sp outlen) e) s)
    (b := block258) (by simpa [stateAt, block258] using hpc) hfind hbody
  rw [hstep]
  exact hterm

theorem afterValueClose_step264 (calls : Calls) (e : Env) (s : State) (e' : Env) (s' : State)
    (stk : List Nat) (sp stkA : Nat)
    (hpc : s.pc = "264")
    (he' : e' = cells (afterValueClose_cells264 stk sp stkA) e)
    (hs' : s' = afterValueClose_jumpTo (stateAt e' s) "280")
    (hsp2 : 2 ≤ sp) (hsp32 : sp < 2 ^ 32) (hsp232 : sp - 2 < 2 ^ 32)
    (hsp263 : sp - 2 < 2 ^ 63)
    (h260 : lookupName e "%260" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h20 : lookupName e "%20" = some (.ptr stkA))
    (hload : readBytes s.mem (stkA + (sp - 2)) 1 = some (natToBytes (stk.getD 0 0) 1)) :
    LeanLLVM.step (walkCalls calls) walkCutFunction (stateAt e s) = .jump s' := by
  subst he'
  subst hs'
  have hbody : denoteCode (walkCalls calls) block264.instrs (stateAt e s) =
      some (stateAt (cells (afterValueClose_cells264 stk sp stkA) e) s) :=
    afterValueClose_run264 (walkCalls calls) e s sp stkA (stk.getD 0 0)
      hsp2 hsp32 hsp232 hsp263 h260 h20 hload
  have hterm : execTerm (stateAt (cells (afterValueClose_cells264 stk sp stkA) e) s)
      block264.term = .jump (afterValueClose_jumpTo
        (stateAt (cells (afterValueClose_cells264 stk sp stkA) e) s) "280") := by
    have h := afterValueClose_execTerm_br
      (stateAt (cells (afterValueClose_cells264 stk sp stkA) e) s) "280"
    simpa [block264, afterValueClose_jumpTo] using h
  have hfind : walkCutFunction.findBlock "264" = some block264 := by decide
  have hstep := step_at (calls := walkCalls calls) (f := walkCutFunction)
    (s := stateAt e s) (s' := stateAt (cells (afterValueClose_cells264 stk sp stkA) e) s)
    (b := block264) (by simpa [stateAt, block264] using hpc) hfind hbody
  rw [hstep]
  exact hterm
/-! ### The layer lookups

One declaration per layer.  Each peels its own cells once and passes the
inherited registers through as hypotheses, so no goal unfolds more than one
layer. -/

theorem afterValueClose_env280_lookups (e : Env) (k sp frame outlen epA n o winA stkA : Nat)
    (h3 : lookupName e "%3" = some (.ptr epA))
    (h2 : lookupName e "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h1 : lookupName e "%1" = some (.ptr winA))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%284" =
        some (.int 64 (BitVec.ofNat 64 k)) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%283" =
        some (.int 32 (BitVec.ofNat 32 sp)) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%282" =
        some (.int 8 (BitVec.ofNat 8 frame)) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%281" =
        some (.int 64 (BitVec.ofNat 64 outlen)) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%3" =
        some (.ptr epA) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%2" =
        some (.int 64 (BitVec.ofNat 64 n)) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%1" =
        some (.ptr winA) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%9" =
        some (.ptr o) ∧
    lookupName (cells (afterValueClose_cells280 k sp frame outlen) e) "%20" =
        some (.ptr stkA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cells, afterValueClose_cells280]
     repeat rw [lookupName_cons_ne _ _ (by decide)]
     first | rw [lookupName_cons_self] | exact h3 | exact h2 | exact h1 | exact h9 | exact h20)

theorem afterValueClose_env292_lookups (e : Env) (close k epA n sp frame outlen winA o stkA : Nat)
    (h283 : lookupName e "%283" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h282 : lookupName e "%282" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h281 : lookupName e "%281" = some (.int 64 (BitVec.ofNat 64 outlen)))
    (h1 : lookupName e "%1" = some (.ptr winA))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%296" =
        some (.int 64 (BitVec.ofNat 64 close)) ∧
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%293" =
        some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%283" =
        some (.int 32 (BitVec.ofNat 32 sp)) ∧
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%282" =
        some (.int 8 (BitVec.ofNat 8 frame)) ∧
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%281" =
        some (.int 64 (BitVec.ofNat 64 outlen)) ∧
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%1" =
        some (.ptr winA) ∧
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%9" =
        some (.ptr o) ∧
    lookupName (cells (afterValueClose_cells292 close k epA n) e) "%20" =
        some (.ptr stkA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cells, afterValueClose_cells292]
     repeat rw [lookupName_cons_ne _ _ (by decide)]
     first | rw [lookupName_cons_self] | exact h283 | exact h282 | exact h281
           | exact h1 | exact h9 | exact h20)

theorem afterValueClose_env299_lookups (e : Env) (frame winA close k sp outlen o stkA : Nat)
    (h296 : lookupName e "%296" = some (.int 64 (BitVec.ofNat 64 close)))
    (h293 : lookupName e "%293" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h283 : lookupName e "%283" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h281 : lookupName e "%281" = some (.int 64 (BitVec.ofNat 64 outlen)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    lookupName (cells (afterValueClose_cells299 frame winA close) e) "%302" =
        some (.int 8 (BitVec.ofNat 8 125)) ∧
    lookupName (cells (afterValueClose_cells299 frame winA close) e) "%296" =
        some (.int 64 (BitVec.ofNat 64 close)) ∧
    lookupName (cells (afterValueClose_cells299 frame winA close) e) "%293" =
        some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
    lookupName (cells (afterValueClose_cells299 frame winA close) e) "%283" =
        some (.int 32 (BitVec.ofNat 32 sp)) ∧
    lookupName (cells (afterValueClose_cells299 frame winA close) e) "%281" =
        some (.int 64 (BitVec.ofNat 64 outlen)) ∧
    lookupName (cells (afterValueClose_cells299 frame winA close) e) "%9" =
        some (.ptr o) ∧
    lookupName (cells (afterValueClose_cells299 frame winA close) e) "%20" =
        some (.ptr stkA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cells, afterValueClose_cells299]
     repeat rw [lookupName_cons_ne _ _ (by decide)]
     first | rw [lookupName_cons_self] | exact h296 | exact h293 | exact h283
           | exact h281 | exact h9 | exact h20)

theorem afterValueClose_env304_lookups (e : Env) (close outlen o k sp stkA : Nat)
    (h296 : lookupName e "%296" = some (.int 64 (BitVec.ofNat 64 close)))
    (h293 : lookupName e "%293" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h283 : lookupName e "%283" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h281 : lookupName e "%281" = some (.int 64 (BitVec.ofNat 64 outlen)))
    (h9 : lookupName e "%9" = some (.ptr o))
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    lookupName (cells (afterValueClose_cells304 close outlen o) e) "%311" =
        some (.int 64 (BitVec.ofNat 64 (outlen + 1))) ∧
    lookupName (cells (afterValueClose_cells304 close outlen o) e) "%296" =
        some (.int 64 (BitVec.ofNat 64 close)) ∧
    lookupName (cells (afterValueClose_cells304 close outlen o) e) "%293" =
        some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
    lookupName (cells (afterValueClose_cells304 close outlen o) e) "%283" =
        some (.int 32 (BitVec.ofNat 32 sp)) ∧
    lookupName (cells (afterValueClose_cells304 close outlen o) e) "%281" =
        some (.int 64 (BitVec.ofNat 64 outlen)) ∧
    lookupName (cells (afterValueClose_cells304 close outlen o) e) "%9" =
        some (.ptr o) ∧
    lookupName (cells (afterValueClose_cells304 close outlen o) e) "%20" =
        some (.ptr stkA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cells, afterValueClose_cells304]
     repeat rw [lookupName_cons_ne _ _ (by decide)]
     first | rw [lookupName_cons_self] | exact h296 | exact h293 | exact h283
           | exact h281 | exact h9 | exact h20)

theorem afterValueClose_env258_lookups (e : Env) (k sp outlen stkA : Nat)
    (h20 : lookupName e "%20" = some (.ptr stkA)) :
    lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%263" =
        some (.int 1 (evalICmp .eq (BitVec.ofNat 32 (sp - 1)) (0 : BitVec 32))) ∧
    lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%262" =
        some (.int 32 (BitVec.ofNat 32 (sp - 1))) ∧
    lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%261" =
        some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
    lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%260" =
        some (.int 32 (BitVec.ofNat 32 sp)) ∧
    lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%259" =
        some (.int 64 (BitVec.ofNat 64 (outlen + 1))) ∧
    lookupName (cells (afterValueClose_cells258 k sp outlen) e) "%20" =
        some (.ptr stkA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cells, afterValueClose_cells258]
     repeat rw [lookupName_cons_ne _ _ (by decide)]
     first | rw [lookupName_cons_self] | exact h20)

theorem afterValueClose_env264_lookups (e : Env) (k sp stkA : Nat) (stk : List Nat)
    (h261 : lookupName e "%261" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h262 : lookupName e "%262" = some (.int 32 (BitVec.ofNat 32 (sp - 1)))) :
    lookupName (cells (afterValueClose_cells264 stk sp stkA) e) "%268" =
        some (.int 8 (BitVec.ofNat 8 (stk.getD 0 0))) ∧
    lookupName (cells (afterValueClose_cells264 stk sp stkA) e) "%261" =
        some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
    lookupName (cells (afterValueClose_cells264 stk sp stkA) e) "%262" =
        some (.int 32 (BitVec.ofNat 32 (sp - 1))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [cells, afterValueClose_cells264]
     repeat rw [lookupName_cons_ne _ _ (by decide)]
     first | rw [lookupName_cons_self] | exact h261 | exact h262)
/-! ### The frozen conclusion, named once -/

def afterValueClose_closeObjStmt (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat) : Prop :=
    ∃ s1 s2 s3 s4 s5 s6,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6 ∧
      s1.pc = "292" ∧ s2.pc = "299" ∧ s3.pc = "303" ∧
      s4.pc = "304" ∧ s5.pc = "258" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, p, out⟩ =
        .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .closeObj
        ⟨k + 1, sp, frame, stk, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
        .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
      ((sp = 1 ∧ s6.pc = "280" ∧ s6.pre = some "258" ∧
          WalkSim s6 n ep epA xslot xj nxp
            ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
              recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩
            o "%259" winA stkA ∧
          lookupName s6.env "%261" =
            some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
          lookupName s6.env "%262" =
            some (.int 32 (BitVec.ofNat 32 (sp - 1)))) ∨
        (sp ≠ 1 ∧ s6.pc = "264" ∧ s6.pre = some "258" ∧ ∃ s7,
          LeanLLVM.step (walkCalls sub) walkCutFunction s6 = .jump s7 ∧
          s7.pc = "280" ∧ s7.pre = some "264" ∧
          WalkSim s7 n ep epA xslot xj nxp
            ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
              recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩
            o "%259" winA stkA ∧
          lookupName s7.env "%261" =
            some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
          lookupName s7.env "%262" =
            some (.int 32 (BitVec.ofNat 32 (sp - 1))) ∧
          lookupName s7.env "%268" =
            some (.int 8 (BitVec.ofNat 8 (stk.headD 0)))))

/-! ### The branch assemblies -/

theorem afterValueClose_close_direct_core
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (s1 s2 s3 s4 s5 s6 : State)
    (hmodelAv : LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
      ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩)
    (hmodelCo : LeanLLVM.Refinement.step l bs ep xp hi n .closeObj
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩)
    (hstep1 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1)
    (hstep2 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (hstep3 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3)
    (hstep4 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4)
    (hstep5 : LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5)
    (hstep6 : LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6)
    (hp1 : s1.pc = "292") (hp2 : s2.pc = "299") (hp3 : s3.pc = "303")
    (hp4 : s4.pc = "304") (hp5 : s5.pc = "258")
    (hsp1 : sp = 1)
    (hpc6 : s6.pc = "280") (hpre6 : s6.pre = some "258")
    (hsim6 : WalkSim s6 n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA)
    (h261 : lookupName s6.env "%261" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h262 : lookupName s6.env "%262" = some (.int 32 (BitVec.ofNat 32 (sp - 1)))) :
    afterValueClose_closeObjStmt sub env s0 l bs ep xp hi k sp frame stk p n out
      epA xslot xj nxp o winA stkA := by
  unfold afterValueClose_closeObjStmt
  refine ⟨s1, s2, s3, s4, s5, s6, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6,
    hp1, hp2, hp3, hp4, hp5, hmodelAv, hmodelCo, ?_⟩
  exact Or.inl ⟨hsp1, hpc6, hpre6, hsim6, h261, h262⟩

theorem afterValueClose_close_pop_core
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (s1 s2 s3 s4 s5 s6 : State)
    (hmodelAv : LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
      ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩)
    (hmodelCo : LeanLLVM.Refinement.step l bs ep xp hi n .closeObj
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩)
    (hstep1 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1)
    (hstep2 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (hstep3 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3)
    (hstep4 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4)
    (hstep5 : LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5)
    (hstep6 : LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6)
    (hp1 : s1.pc = "292") (hp2 : s2.pc = "299") (hp3 : s3.pc = "303")
    (hp4 : s4.pc = "304") (hp5 : s5.pc = "258")
    (hspne : sp ≠ 1)
    (hpc6 : s6.pc = "264") (hpre6 : s6.pre = some "258")
    (s7 : State)
    (hstep7 : LeanLLVM.step (walkCalls sub) walkCutFunction s6 = .jump s7)
    (hp7 : s7.pc = "280") (hpre7 : s7.pre = some "264")
    (hsim7 : WalkSim s7 n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA)
    (h261 : lookupName s7.env "%261" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h262 : lookupName s7.env "%262" = some (.int 32 (BitVec.ofNat 32 (sp - 1))))
    (h268 : lookupName s7.env "%268" = some (.int 8 (BitVec.ofNat 8 (stk.headD 0)))) :
    afterValueClose_closeObjStmt sub env s0 l bs ep xp hi k sp frame stk p n out
      epA xslot xj nxp o winA stkA := by
  unfold afterValueClose_closeObjStmt
  refine ⟨s1, s2, s3, s4, s5, s6, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6,
    hp1, hp2, hp3, hp4, hp5, hmodelAv, hmodelCo, ?_⟩
  exact Or.inr ⟨hspne, hpc6, hpre6, s7, hstep7, hp7, hpre7, hsim7, h261, h262, h268⟩

theorem afterValueClose_close_direct
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "198")
    (hk : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (hsp : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (hfrm : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hspos : 0 < sp)
    (hsp32 : sp < 2 ^ 32)
    (hframe : frame = 0)
    (hnlt : n < 2 ^ 30)
    (hklt : k < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hclose : epAt ep n k < n)
    (hclose32 : epAt ep n k < 2 ^ 32)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x7D])
    (hatB : atB bs (epAt ep n k) = 0x7D)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ xslot)
    (hdisjStk : stkA + sp ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA)
    (hsp1 : sp = 1) :
    afterValueClose_closeObjStmt sub env s0 l bs ep xp hi k sp frame stk p n out
      epA xslot xj nxp o winA stkA := by
  let env280 : Env := cells (afterValueClose_cells280 k sp frame out.length) env
  let s1 : State := afterValueClose_jumpTo (stateAt env280 (stateAt env s0)) "292"
  let env292 : Env := cells (afterValueClose_cells292 (epAt ep n k) k epA n) env280
  let s2 : State := afterValueClose_jumpTo (stateAt env292 s1) "299"
  let env299 : Env := cells (afterValueClose_cells299 frame winA (epAt ep n k)) env292
  let s3 : State := afterValueClose_jumpTo (stateAt env299 s2) "303"
  let s4 : State := afterValueClose_jumpTo s3 "304"
  let env304 : Env := cells (afterValueClose_cells304 (epAt ep n k) out.length o) env299
  let t304 : State := stateAt env304 ({ s4 with mem := (writeBytes s4.mem (o + out.length * 8)
      (natToBytes (afterValueClose_raw309 (epAt ep n k)).toNat 8)) } : State)
  let s5 : State := afterValueClose_jumpTo t304 "258"
  let env258 : Env := cells (afterValueClose_cells258 k sp out.length) env304
  let t258 : State := stateAt env258 s5
  let s6 : State := afterValueClose_jumpTo t258 "280"
  have hp30 : epAt ep n k + 1 < 2 ^ 30 := by omega
  have hclose63 : epAt ep n k < 2 ^ 63 :=
    lt_trans hclose32 (by decide : (2 : Nat) ^ 32 < 2 ^ 63)
  have hn64 : n < 2 ^ 64 := lt_trans hnlt (by decide : (2 : Nat) ^ 30 < 2 ^ 64)
  have hclose64 : epAt ep n k < 2 ^ 64 :=
    lt_trans hclose32 (by decide : (2 : Nat) ^ 32 < 2 ^ 64)
  have hkle : k ≤ ep.length := by
    by_contra h
    have h1 : ep.length ≤ k := Nat.le_of_lt (Nat.lt_of_not_le h)
    have h2 := epAt_of_le (ep := ep) (n := n) (k := k) h1
    omega
  have hload292 : readBytes s1.mem (epA + k * 4) 4 =
      some (natToBytes (epAt ep n k) 4) := by
    have h := hsim.hepMem k hkle
    simpa [s1, afterValueClose_jumpTo, stateAt] using h
  have hbyte299 : readBytes s2.mem (winA + epAt ep n k) 1 = some [0x7D] := by
    simpa [s2, s1, afterValueClose_jumpTo, stateAt] using hbyte
  have h309 : (afterValueClose_raw309 (epAt ep n k)).toNat =
      (recWord 3 (epAt ep n k) (epAt ep n k + 1)).toNat :=
    afterValueClose_raw309_toNat (epAt ep n k) hp30
  have hdisjEp' : epA + (ep.length + 1) * 4 ≤ o + out.length * 8 ∨
      o + out.length * 8 + 8 ≤ epA := by
    rw [Nat.mul_comm out.length 8]
    exact hdisjEp
  have hdisjX' : xslot + 8 ≤ o + out.length * 8 ∨
      o + out.length * 8 + 8 ≤ xslot := by
    rw [Nat.mul_comm out.length 8]
    exact hdisjX
  have hdisjStk' : stkA + sp ≤ o + out.length * 8 ∨
      o + out.length * 8 + 8 ≤ stkA := by
    rw [Nat.mul_comm out.length 8]
    exact hdisjStk
  have hmodelAv : LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
      ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_afterValue_object_close l bs ep xp hi n k sp frame stk p out
      (by omega) hframe hatB
  have hmodelCo : LeanLLVM.Refinement.step l bs ep xp hi n .closeObj
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_closeObj l bs ep xp hi n (k + 1) sp frame stk (epAt ep n k)
      (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out) (by omega)
  obtain ⟨h284, h283, h282, h281, h3, h2, h1, h9, h20⟩ :=
    afterValueClose_env280_lookups env k sp frame out.length epA n o winA stkA
      hsim.hep hsim.hn hsim.hwin hsim.h9 hsim.h20
  have hsim_t280 : WalkSim (stateAt env280 (stateAt env s0)) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_sim280 (stateAt env s0) (stateAt env280 (stateAt env s0)) env280
      n ep epA xslot xj nxp o winA stkA ⟨k, sp, frame, stk, p, out⟩
      k sp frame out.length hsim (by rfl) (by rfl)
  have hsim_s1 : WalkSim s1 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t280
  have hstep280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 :=
    afterValueClose_step280 sub env (stateAt env s0) env280 s1
      k sp frame out hpc hpre (by rfl) (by rfl)
      hsim.hcount hfrm hsp hk hspos hsp32
  have hstep292 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 :=
    afterValueClose_step292 sub env280 s1 env292 s2 k (epAt ep n k) epA n
      (by rfl) (by rfl) (by rfl) h284 h3 h2 hklt hclose32 hclose hn64 hclose64 hload292
  obtain ⟨h296, h293, h283, h282, h281, h1, h9, h20⟩ :=
    afterValueClose_env292_lookups env280 (epAt ep n k) k epA n sp frame out.length winA o stkA
      h283 h282 h281 h1 h9 h20
  have hsim_t292 : WalkSim (stateAt env292 s1) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_sim292 s1 (stateAt env292 s1) env292 n ep epA xslot xj nxp o winA stkA
      ⟨k, sp, frame, stk, p, out⟩ (epAt ep n k) k hsim_s1 (by rfl) (by rfl)
  have hsim_s2 : WalkSim s2 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t292
  have hstep299 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 :=
    afterValueClose_step299 sub env292 s2 env299 s3 frame winA (epAt ep n k)
      (by rfl) (by rfl) (by rfl) h282 h1 h296 hclose63 hbyte299 hframe
  obtain ⟨h302, h296, h293, h283, h281, h9, h20⟩ :=
    afterValueClose_env299_lookups env292 frame winA (epAt ep n k) k sp out.length o stkA
      h296 h293 h283 h281 h9 h20
  have hsim_t299 : WalkSim (stateAt env299 s2) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_sim299 s2 (stateAt env299 s2) env299 n ep epA xslot xj nxp o winA stkA
      ⟨k, sp, frame, stk, p, out⟩ frame (epAt ep n k) hsim_s2 (by rfl) (by rfl)
  have hsim_s3 : WalkSim s3 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t299
  have hsim_s4 : WalkSim s4 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_s3
  have hstep303 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 :=
    afterValueClose_step303 sub s3 s4 (by rfl) (by rfl) h302
  have hstep304 : LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 :=
    afterValueClose_step304 sub env299 s4 env304 s5
      (epAt ep n k) out.length o (by rfl) (by rfl) (by rfl)
      hp30 hcountlt h296 h9 h281
  obtain ⟨h311, h296, h293, h283, h281, h9, h20⟩ :=
    afterValueClose_env304_lookups env299 (epAt ep n k) out.length o k sp stkA
      h296 h293 h283 h281 h9 h20
  have hsim_t304 : WalkSim t304 n ep epA xslot xj nxp
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%311" winA stkA :=
    afterValueClose_sim304 s4 n ep epA xslot xj nxp o winA stkA k sp frame stk p out
      (epAt ep n k) out.length hsim_s4 h311 h309 hdisjEp' hdisjX' hdisjStk'
  have hsim_s5 : WalkSim s5 n ep epA xslot xj nxp
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%311" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t304
  have hstep258 : LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6 :=
    afterValueClose_step258_direct sub env304 s5 env258 s6 k sp out.length hsp1
      (by rfl) (by rfl) (by rfl) (by rfl) hspos hsp32 h311 h283 h293
  obtain ⟨h263, h262, h261, h260, h259, h20⟩ :=
    afterValueClose_env258_lookups env304 k sp out.length stkA h20
  have hsim_t258 : WalkSim (stateAt env258 s5) n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA :=
    afterValueClose_sim258 s5 n ep epA xslot xj nxp o winA stkA k sp frame stk
      (epAt ep n k) out.length
      (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out) hsim_s5 h259
  have hsim_s6 : WalkSim s6 n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t258
  exact afterValueClose_close_direct_core sub env s0 l bs ep xp hi k sp frame stk p n out
    epA xslot xj nxp o winA stkA s1 s2 s3 s4 s5 s6 hmodelAv hmodelCo
    hstep280 hstep292 hstep299 hstep303 hstep304 hstep258
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    hsp1 (by rfl) (by rfl) hsim_s6 h261 h262

theorem afterValueClose_close_pop
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "198")
    (hk : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (hsp : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (hfrm : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hspos : 0 < sp)
    (hsp32 : sp < 2 ^ 32)
    (hframe : frame = 0)
    (hnlt : n < 2 ^ 30)
    (hklt : k < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hclose : epAt ep n k < n)
    (hclose32 : epAt ep n k < 2 ^ 32)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x7D])
    (hatB : atB bs (epAt ep n k) = 0x7D)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ xslot)
    (hdisjStk : stkA + sp ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA)
    (hspne : sp ≠ 1) :
    afterValueClose_closeObjStmt sub env s0 l bs ep xp hi k sp frame stk p n out
      epA xslot xj nxp o winA stkA := by
  let env280 : Env := cells (afterValueClose_cells280 k sp frame out.length) env
  let s1 : State := afterValueClose_jumpTo (stateAt env280 (stateAt env s0)) "292"
  let env292 : Env := cells (afterValueClose_cells292 (epAt ep n k) k epA n) env280
  let s2 : State := afterValueClose_jumpTo (stateAt env292 s1) "299"
  let env299 : Env := cells (afterValueClose_cells299 frame winA (epAt ep n k)) env292
  let s3 : State := afterValueClose_jumpTo (stateAt env299 s2) "303"
  let s4 : State := afterValueClose_jumpTo s3 "304"
  let env304 : Env := cells (afterValueClose_cells304 (epAt ep n k) out.length o) env299
  let t304 : State := stateAt env304 ({ s4 with mem := (writeBytes s4.mem (o + out.length * 8)
      (natToBytes (afterValueClose_raw309 (epAt ep n k)).toNat 8)) } : State)
  let s5 : State := afterValueClose_jumpTo t304 "258"
  let env258 : Env := cells (afterValueClose_cells258 k sp out.length) env304
  let t258 : State := stateAt env258 s5
  let s6 : State := afterValueClose_jumpTo t258 "264"
  let env264 : Env := cells (afterValueClose_cells264 stk sp stkA) env258
  let t264 : State := stateAt env264 s6
  let s7 : State := afterValueClose_jumpTo t264 "280"
  have hp30 : epAt ep n k + 1 < 2 ^ 30 := by omega
  have hclose63 : epAt ep n k < 2 ^ 63 :=
    lt_trans hclose32 (by decide : (2 : Nat) ^ 32 < 2 ^ 63)
  have hn64 : n < 2 ^ 64 := lt_trans hnlt (by decide : (2 : Nat) ^ 30 < 2 ^ 64)
  have hclose64 : epAt ep n k < 2 ^ 64 :=
    lt_trans hclose32 (by decide : (2 : Nat) ^ 32 < 2 ^ 64)
  have hkle : k ≤ ep.length := by
    by_contra h
    have h1 : ep.length ≤ k := Nat.le_of_lt (Nat.lt_of_not_le h)
    have h2 := epAt_of_le (ep := ep) (n := n) (k := k) h1
    omega
  have hsp2 : 2 ≤ sp := by omega
  have hload292 : readBytes s1.mem (epA + k * 4) 4 =
      some (natToBytes (epAt ep n k) 4) := by
    have h := hsim.hepMem k hkle
    simpa [s1, afterValueClose_jumpTo, stateAt] using h
  have hbyte299 : readBytes s2.mem (winA + epAt ep n k) 1 = some [0x7D] := by
    simpa [s2, s1, afterValueClose_jumpTo, stateAt] using hbyte
  have h309 : (afterValueClose_raw309 (epAt ep n k)).toNat =
      (recWord 3 (epAt ep n k) (epAt ep n k + 1)).toNat :=
    afterValueClose_raw309_toNat (epAt ep n k) hp30
  have hdisjEp' : epA + (ep.length + 1) * 4 ≤ o + out.length * 8 ∨
      o + out.length * 8 + 8 ≤ epA := by
    rw [Nat.mul_comm out.length 8]
    exact hdisjEp
  have hdisjX' : xslot + 8 ≤ o + out.length * 8 ∨
      o + out.length * 8 + 8 ≤ xslot := by
    rw [Nat.mul_comm out.length 8]
    exact hdisjX
  have hdisjStk' : stkA + sp ≤ o + out.length * 8 ∨
      o + out.length * 8 + 8 ≤ stkA := by
    rw [Nat.mul_comm out.length 8]
    exact hdisjStk
  have hmodelAv : LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
      ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_afterValue_object_close l bs ep xp hi n k sp frame stk p out
      (by omega) hframe hatB
  have hmodelCo : LeanLLVM.Refinement.step l bs ep xp hi n .closeObj
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ :=
    step_closeObj l bs ep xp hi n (k + 1) sp frame stk (epAt ep n k)
      (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out) (by omega)
  obtain ⟨h284, h283, h282, h281, h3, h2, h1, h9, h20⟩ :=
    afterValueClose_env280_lookups env k sp frame out.length epA n o winA stkA
      hsim.hep hsim.hn hsim.hwin hsim.h9 hsim.h20
  have hsim_t280 : WalkSim (stateAt env280 (stateAt env s0)) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_sim280 (stateAt env s0) (stateAt env280 (stateAt env s0)) env280
      n ep epA xslot xj nxp o winA stkA ⟨k, sp, frame, stk, p, out⟩
      k sp frame out.length hsim (by rfl) (by rfl)
  have hsim_s1 : WalkSim s1 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t280
  have hstep280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 :=
    afterValueClose_step280 sub env (stateAt env s0) env280 s1
      k sp frame out hpc hpre (by rfl) (by rfl)
      hsim.hcount hfrm hsp hk hspos hsp32
  have hstep292 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 :=
    afterValueClose_step292 sub env280 s1 env292 s2 k (epAt ep n k) epA n
      (by rfl) (by rfl) (by rfl) h284 h3 h2 hklt hclose32 hclose hn64 hclose64 hload292
  obtain ⟨h296, h293, h283, h282, h281, h1, h9, h20⟩ :=
    afterValueClose_env292_lookups env280 (epAt ep n k) k epA n sp frame out.length winA o stkA
      h283 h282 h281 h1 h9 h20
  have hsim_t292 : WalkSim (stateAt env292 s1) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_sim292 s1 (stateAt env292 s1) env292 n ep epA xslot xj nxp o winA stkA
      ⟨k, sp, frame, stk, p, out⟩ (epAt ep n k) k hsim_s1 (by rfl) (by rfl)
  have hsim_s2 : WalkSim s2 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t292
  have hstep299 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 :=
    afterValueClose_step299 sub env292 s2 env299 s3 frame winA (epAt ep n k)
      (by rfl) (by rfl) (by rfl) h282 h1 h296 hclose63 hbyte299 hframe
  obtain ⟨h302, h296, h293, h283, h281, h9, h20⟩ :=
    afterValueClose_env299_lookups env292 frame winA (epAt ep n k) k sp out.length o stkA
      h296 h293 h283 h281 h9 h20
  have hsim_t299 : WalkSim (stateAt env299 s2) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_sim299 s2 (stateAt env299 s2) env299 n ep epA xslot xj nxp o winA stkA
      ⟨k, sp, frame, stk, p, out⟩ frame (epAt ep n k) hsim_s2 (by rfl) (by rfl)
  have hsim_s3 : WalkSim s3 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t299
  have hsim_s4 : WalkSim s4 n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_s3
  have hstep303 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 :=
    afterValueClose_step303 sub s3 s4 (by rfl) (by rfl) h302
  have hstep304 : LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 :=
    afterValueClose_step304 sub env299 s4 env304 s5
      (epAt ep n k) out.length o (by rfl) (by rfl) (by rfl)
      hp30 hcountlt h296 h9 h281
  obtain ⟨h311, h296, h293, h283, h281, h9, h20⟩ :=
    afterValueClose_env304_lookups env299 (epAt ep n k) out.length o k sp stkA
      h296 h293 h283 h281 h9 h20
  have hsim_t304 : WalkSim t304 n ep epA xslot xj nxp
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%311" winA stkA :=
    afterValueClose_sim304 s4 n ep epA xslot xj nxp o winA stkA k sp frame stk p out
      (epAt ep n k) out.length hsim_s4 h311 h309 hdisjEp' hdisjX' hdisjStk'
  have hsim_s5 : WalkSim s5 n ep epA xslot xj nxp
      ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%311" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t304
  have hstep258 : LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6 :=
    afterValueClose_step258_pop sub env304 s5 env258 s6 k sp out.length
      hspne hsp2 (by rfl) (by rfl) (by rfl) (by rfl) hspos hsp32 h311 h283 h293
  obtain ⟨h263, h262, h261, h260, h259, h20⟩ :=
    afterValueClose_env258_lookups env304 k sp out.length stkA h20
  have hsim_t258 : WalkSim (stateAt env258 s5) n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA :=
    afterValueClose_sim258 s5 n ep epA xslot xj nxp o winA stkA k sp frame stk
      (epAt ep n k) out.length
      (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out) hsim_s5 h259
  have hsim_s6 : WalkSim s6 n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t258
  have hload264 : readBytes s6.mem (stkA + (sp - 2)) 1 =
      some (natToBytes (stk.getD 0 0) 1) :=
    hsim_s5.hstk 0 (by show 0 + 1 < sp; omega)
  have hsp232 : sp - 2 < 2 ^ 32 := by omega
  have hsp263 : sp - 2 < 2 ^ 63 :=
    lt_trans hsp232 (by decide : (2 : Nat) ^ 32 < 2 ^ 63)
  have h260s6 : lookupName s6.env "%260" = some (.int 32 (BitVec.ofNat 32 sp)) := h260
  have h20s6 : lookupName s6.env "%20" = some (.ptr stkA) := h20
  have hstep264 : LeanLLVM.step (walkCalls sub) walkCutFunction s6 = .jump s7 :=
    afterValueClose_step264 sub env258 s6 env264 s7 stk sp stkA
      (by rfl) (by rfl) (by rfl) hsp2 hsp32 hsp232 hsp263 h260s6 h20s6 hload264
  have hsim_t264 : WalkSim t264 n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA :=
    afterValueClose_sim264 s6 n ep epA xslot xj nxp o winA stkA k sp frame stk
      (epAt ep n k)
      (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out) hsim_s6
  have hsim_s7 : WalkSim s7 n ep epA xslot xj nxp
      ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ o "%259" winA stkA :=
    afterValueClose_walkSim_congr (by rfl) (by rfl) hsim_t264
  obtain ⟨h268, h261, h262⟩ :=
    afterValueClose_env264_lookups env258 k sp stkA stk h261 h262
  have hget : stk.getD 0 0 = stk.headD 0 := by
    cases stk <;> simp [List.getD]
  have l261' : lookupName s7.env "%261" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := h261
  have l262' : lookupName s7.env "%262" = some (.int 32 (BitVec.ofNat 32 (sp - 1))) := h262
  have l268 : lookupName s7.env "%268" = some (.int 8 (BitVec.ofNat 8 (stk.headD 0))) := by
    rw [← hget]
    exact h268
  exact afterValueClose_close_pop_core sub env s0 l bs ep xp hi k sp frame stk p n out
    epA xslot xj nxp o winA stkA s1 s2 s3 s4 s5 s6 hmodelAv hmodelCo
    hstep280 hstep292 hstep299 hstep303 hstep304 hstep258
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    hspne (by rfl) (by rfl) s7 hstep264 (by rfl) (by rfl) hsim_s7 l261' l262' l268

/-- **The value dispatch, object arm.**  A `{` at the entry index pushes a
frame and enters the object's first-key path, in four steps at depth zero and
five above it. -/
theorem value_cutpoint_object
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "45")
    (hpre : s0.pre = some "233")
    (h241 : lookupName env "%241" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h240 : lookupName env "%240" = some (.int 32 (BitVec.ofNat 32 (epAt ep n k))))
    (h238 : lookupName env "%238" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h237 : lookupName env "%237" = some (.int 64 (BitVec.ofNat 64 k)))
    (h236 : lookupName env "%236" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h235 : lookupName env "%235" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h42 : lookupName env "%42" = some (.int 32 (BitVec.ofNat 32 (depthLimit l))))
    (hspd : sp < depthLimit l)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n (k + 1) < n)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x7B])
    (hatB : atB bs (epAt ep n k) = 0x7B)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA) :
    let w : WSt := ⟨k + 1, sp + 1, 0,
      (if sp = 0 then stk else frame :: stk), epAt ep n k,
      recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩
    (sp = 0 ∧ ∃ s1 s2 s3 s4,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        s1.pc = "55" ∧ s2.pc = "58" ∧ s3.pc = "64" ∧ s4.pc = "98" ∧
        s4.pre = some "64" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .objFirst w ∧
        WalkSim s4 n ep epA xslot xj nxp w o "%72" winA stkA ∧
        lookupName s4.env "%75" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s4.env "%74" =
          some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 1)))) ∧
        lookupName s4.env "%65" = some (.int 32 (BitVec.ofNat 32 (sp + 1))) ∧
        lookupName s4.env "%49" = some (.int 64 (BitVec.ofNat 64 k))) ∨
    (sp ≠ 0 ∧ ∃ s1 s2 s3 s4 s5,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 ∧
        s1.pc = "55" ∧ s2.pc = "58" ∧ s3.pc = "60" ∧
        s4.pc = "64" ∧ s5.pc = "98" ∧ s5.pre = some "64" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .objFirst w ∧
        WalkSim s5 n ep epA xslot xj nxp w o "%72" winA stkA ∧
        lookupName s5.env "%75" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s5.env "%74" =
          some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 1)))) ∧
        lookupName s5.env "%65" = some (.int 32 (BitVec.ofNat 32 (sp + 1))) ∧
        lookupName s5.env "%49" = some (.int 64 (BitVec.ofNat 64 k))) := by
  -- bounds the two arms share
  have hpk1_32 : epAt ep n (k + 1) < 2 ^ 32 := by omega
  have hk1len : k + 1 < ep.length := by
    by_contra hle
    have hge : ep.length ≤ k + 1 := by omega
    have := epAt_of_le (ep := ep) (n := n) (k := k + 1) hge
    omega
  have hk1le : k + 1 ≤ ep.length := by omega
  -- block 45: the seven `233` phis, the dispatch address, the byte
  let vs : List (String × Value) :=
    [("%46", .int 64 (BitVec.ofNat 64 (epAt ep n k))),
     ("%47", .int 32 (BitVec.ofNat 32 (epAt ep n k))),
     ("%48", .int 64 (BitVec.ofNat 64 (k + 1))),
     ("%49", .int 64 (BitVec.ofNat 64 k)),
     ("%50", .int 32 (BitVec.ofNat 32 sp)),
     ("%51", .int 8 (BitVec.ofNat 8 frame)),
     ("%52", .int 64 (BitVec.ofNat 64 out.length))]
  let ePhi : Env := runCells vs env
  let e53 : Env :=
    ("%53", .ptr (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) :: ePhi
  let e45 : Env :=
    ("%54", .int 8 (BitVec.ofNat 8 (0x7B : UInt8).toNat)) :: e53
  have hpre0 : (stateAt env s0).pre = some "233" := by simpa [stateAt] using hpre
  have hsel : PhiSelects (stateAt env s0) "233"
      [{ dst := "%46", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
       { dst := "%47", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
       { dst := "%48", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000001#64)), ("233", .reg "%238")] },
       { dst := "%49", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%237")] },
       { dst := "%50", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
       { dst := "%51", ty := LeanLLVM.Ty.int 8,
         incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
       { dst := "%52", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%234")] }]
      vs := by
    refine PhiSelects.cons (op := .reg "%241") (by decide)
      (evalOperand_reg_of env s0 "%241" _ h241) ?_
    refine PhiSelects.cons (op := .reg "%240") (by decide)
      (evalOperand_reg_of env s0 "%240" _ h240) ?_
    refine PhiSelects.cons (op := .reg "%238") (by decide)
      (evalOperand_reg_of env s0 "%238" _ h238) ?_
    refine PhiSelects.cons (op := .reg "%237") (by decide)
      (evalOperand_reg_of env s0 "%237" _ h237) ?_
    refine PhiSelects.cons (op := .reg "%236") (by decide)
      (evalOperand_reg_of env s0 "%236" _ h236) ?_
    refine PhiSelects.cons (op := .reg "%235") (by decide)
      (evalOperand_reg_of env s0 "%235" _ h235) ?_
    refine PhiSelects.cons (op := .reg "%234") (by decide)
      (evalOperand_reg_of env s0 "%234" _ hsim.hcount) ?_
    exact PhiSelects.nil
  have hpos : ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat < 2 ^ 63 := by
    have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
        BitVec.ofNat 64 (epAt ep n k) := by simp
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbyte' : readBytes s0.mem
      (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat) 1 =
      some [0x7B] := by
    have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
        BitVec.ofNat 64 (epAt ep n k) := by simp
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [stateAt] using hbyte
  have hbody45 : denoteCode (walkCalls sub) block45.instrs (stateAt env s0) =
      some (stateAt e45 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        ([{ dst := "%46", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
          { dst := "%47", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
          { dst := "%48", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000001#64)),
              ("233", .reg "%238")] },
          { dst := "%49", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%237")] },
          { dst := "%50", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
          { dst := "%51", ty := LeanLLVM.Ty.int 8,
            incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
          { dst := "%52", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%234")] }].map PhiSpec.instr ++
          [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
           Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]) (stateAt env s0) =
        some (stateAt e45 (stateAt env s0))
    have hrest : startsWithPhi
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] = false := by decide
    rw [denoteCode_phiRun hpre0 hsel hrest]
    rw [stateAt_bindAll_runCells]
    have h1 : lookupName ePhi "%1" = some (.ptr winA) := by
      simp only [ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hwin
    have h46 : lookupName ePhi "%46" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
      simp only [ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    show denoteCode (walkCalls sub)
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] (stateAt ePhi s0) =
        some (stateAt e45 (stateAt env s0))
    rw [denoteCode_gep8_reg (calls := walkCalls sub) (env := ePhi) (s := s0) (d := "%53")
      (base := "%1") (off := "%46") (a := winA)
      (idx := BitVec.ofNat 64 (epAt ep n k)) h1 h46 hpos
      (is := [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")])]
    show denoteCode (walkCalls sub) [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]
        (stateAt e53 s0) = some (stateAt e45 (stateAt env s0))
    have h53 : lookupName e53 "%53" = some (.ptr
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) := by
      simp [e53]
    rw [denoteCode_load8 (calls := walkCalls sub) (env := e53) (s := s0) (d := "%54")
      (p := "%53") (b := 0x7B) h53 hbyte' (is := [])]
    rw [denoteCode_nil]
    simp only [stateAt, e45]
  let s1b : State := { stateAt env s0 with pc := "55", pre := some (stateAt env s0).pc }
  let s1 : State := stateAt e45 s1b
  have hterm45 : execTerm (stateAt e45 (stateAt env s0)) block45.term = .jump s1 := by
    have h54 : evalOperand (stateAt e45 (stateAt env s0)) (.reg "%54") =
        some (.int 8 0x7B#8) := by
      simp [stateAt, evalOperand, e45, e53, ePhi, vs, runCells, cells, lookupName]
    have hfind : ([(LeanLLVM.Const.int 8 0x7b#8, "55"),
                   (LeanLLVM.Const.int 8 0x5b#8, "77"),
                   (LeanLLVM.Const.int 8 0x22#8, "160")].find?
        (fun c => c.1.toValue = some (Value.int 8 0x7B#8))).map (·.2) =
        some "55" := by decide
    simp [block45, execTerm, h54, hfind]
    rfl
  have hstep45 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 := by
    have hfind45 : walkCutFunction.findBlock "45" = some block45 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e45 (stateAt env s0)) (b := block45)
      (by simpa [stateAt, block45] using hpc) hfind45 hbody45
    rw [h, hterm45]
  -- block 55: depth test
  let e55 : Env := ("%56", .int 1 (evalICmp .ult (BitVec.ofNat 32 sp)
    (BitVec.ofNat 32 (depthLimit l)))) :: e45
  let s2b : State := { s1b with pc := "58", pre := some s1b.pc }
  let s2 : State := stateAt e55 s2b
  have h50e45 : lookupName e45 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h42e45 : lookupName e45 "%42" = some (.int 32 (BitVec.ofNat 32 (depthLimit l))) := by
    simp only [e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h42
  have hbody55 : denoteCode (walkCalls sub) block55.instrs (stateAt e45 s1b) =
      some (stateAt e55 s1b) := by
    unfold block55
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := walkCalls sub)
      (env := e45) (s := s1b) (d := "%56") (a := "%50") (b := "%42")
      (pred := .ult) (w := 32) (x := BitVec.ofNat 32 sp)
      (y := BitVec.ofNat 32 (depthLimit l)) (ha := h50e45) (hb := h42e45)]
    simp only [denoteCode_nil, e55]
  have h56v : evalICmp .ult (BitVec.ofNat 32 sp) (BitVec.ofNat 32 (depthLimit l)) = 1 := by
    have hdl : depthLimit l < 2 ^ 32 := valueDispatch_depthLimit_lt l
    exact valueDispatch_evalICmp_ult32 (by omega) hdl hspd
  have hterm55 : execTerm (stateAt e55 s1b) block55.term = .jump s2 := by
    have h56 : evalOperand (stateAt e55 s1b) (.reg "%56") = some (.int 1 1) := by
      have hl : lookupName (stateAt e55 s1b).env "%56" =
          some (.int 1 (evalICmp .ult (BitVec.ofNat 32 sp)
            (BitVec.ofNat 32 (depthLimit l)))) := by
        simp only [stateAt, e55]
        rw [lookupName_cons_self]
      simp [evalOperand, hl, h56v]
    simp [block55, execTerm, h56]
    rfl
  have hstep55 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 := by
    have hfind55 : walkCutFunction.findBlock "55" = some block55 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s1) (s' := stateAt e55 s1b) (b := block55) (by rfl) hfind55 hbody55
    rw [h, hterm55]
  -- block 58: the depth-zero test
  let e58 : Env := ("%59", .int 1 (evalICmp .eq (BitVec.ofNat 32 sp)
    (0x00000000#32 : BitVec 32))) :: e55
  have h50e55 : lookupName e55 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbody58 : denoteCode (walkCalls sub) block58.instrs (stateAt e55 s2b) =
      some (stateAt e58 s2b) := by
    unfold block58
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w (calls := walkCalls sub)
      (env := e55) (s := s2b) (d := "%59") (a := "%50") (pred := .eq) (w := 32)
      (x := BitVec.ofNat 32 sp) (c := (0x00000000#32 : BitVec 32)) (ha := h50e55)]
    simp only [denoteCode_nil, e58]
  have h59cell : evalICmp .eq (BitVec.ofNat 32 sp) (0x00000000#32 : BitVec 32) =
      evalICmp .eq (BitVec.ofNat 32 sp) (BitVec.ofNat 32 0) := rfl
  have h50e58 : lookupName e58 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h46e58 : lookupName e58 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h9e58 : lookupName e58 "%9" = some (.ptr o) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h9
  have h52e58 : lookupName e58 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h3e58 : lookupName e58 "%3" = some (.ptr epA) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  have h48e58 : lookupName e58 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h2e58 : lookupName e58 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  have h49e58 : lookupName e58 "%49" = some (.int 64 (BitVec.ofNat 64 k)) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h19e58 : lookupName e58 "%19" = some (.ptr xslot) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have h5e58 : lookupName e58 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h5
  have h1e58 : lookupName e58 "%1" = some (.ptr winA) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hwin
  have h20e58 : lookupName e58 "%20" = some (.ptr stkA) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  have h51e58 : lookupName e58 "%51" = some (.int 8 (BitVec.ofNat 8 frame)) := by
    simp only [e58, e55, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  by_cases hsp0 : sp = 0
  · let s3b : State := { s2b with pc := "64", pre := some s2b.pc }
    have h59v : evalICmp .eq (BitVec.ofNat 32 sp) (0x00000000#32 : BitVec 32) = 1 := by
      rw [hsp0]
      simp [evalICmp]
    have hterm58 : execTerm (stateAt e58 s2b) block58.term = .jump (stateAt e58 s3b) := by
      have h59 : evalOperand (stateAt e58 s2b) (.reg "%59") = some (.int 1 1) := by
        have hl : lookupName (stateAt e58 s2b).env "%59" =
            some (.int 1 (evalICmp .eq (BitVec.ofNat 32 sp)
              (0x00000000#32 : BitVec 32))) := by
          simp only [stateAt, e58]
          rw [lookupName_cons_self]
        simp [evalOperand, hl, h59v]
      simp only [block58, execTerm, h59]
      rfl
    have hstep58 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 =
        .jump (stateAt e58 s3b) := by
      have hfind58 : walkCutFunction.findBlock "58" = some block58 := by decide
      have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
        (s := s2) (s' := stateAt e58 s2b) (b := block58) (by rfl) hfind58 hbody58
      rw [h, hterm58]
    refine Or.inl ?_
    let e64 : Env := valueDispatch_e64 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length epA o e58
    let s4b0 : State := { s3b with pc := "98", pre := some s3b.pc }
    let s4b : State := { s4b0 with mem := (writeBytes s3b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8)) }
    let s4 : State := stateAt e64 s4b
    exact valueDispatch_obj_zero (sub := sub) (env := env) (s0 := s0)
      (l := l) (bs := bs) (ep := ep) (xp := xp) (hi := hi) (k := k) (sp := sp)
      (frame := frame) (stk := stk) (p := p) (n := n) (out := out) (epA := epA)
      (xslot := xslot) (xj := xj) (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
      hsp0 hpk1_32 hk1le hpos30 hnlt hnext hklt hcountlt hatB hspd hdisjEp hdisjX
      hdisjStkO hdisjStkEp hdisjStkX hsim s1 s2 hstep45 hstep55 rfl rfl
      e58 s3b hstep58 rfl (by simp only [s3b, s2b, s1b, stateAt])
      h50e58 h46e58 h9e58 h52e58 h3e58 h48e58 h2e58 h49e58 h19e58 h5e58 h1e58 h20e58
      e64 s4b0 s4b s4 rfl rfl rfl rfl
  · let s3bn : State := { s2b with pc := "60", pre := some s2b.pc }
    have h59v : evalICmp .eq (BitVec.ofNat 32 sp) (0x00000000#32 : BitVec 32) = 0 := by
      have hsp32 : sp < 2 ^ 32 := by
        have := valueDispatch_depthLimit_lt l
        omega
      exact valueDispatch_evalICmp_eq32_false hsp32 hsp0
    have hterm58 : execTerm (stateAt e58 s2b) block58.term = .jump (stateAt e58 s3bn) := by
      have h59 : evalOperand (stateAt e58 s2b) (.reg "%59") = some (.int 1 0) := by
        have hl : lookupName (stateAt e58 s2b).env "%59" =
            some (.int 1 (evalICmp .eq (BitVec.ofNat 32 sp)
              (0x00000000#32 : BitVec 32))) := by
          simp only [stateAt, e58]
          rw [lookupName_cons_self]
        simp [evalOperand, hl, h59v]
      simp only [block58, execTerm, h59]
      rfl
    have hstep58 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 =
        .jump (stateAt e58 s3bn) := by
      have hfind58 : walkCutFunction.findBlock "58" = some block58 := by decide
      have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
        (s := s2) (s' := stateAt e58 s2b) (b := block58) (by rfl) hfind58 hbody58
      rw [h, hterm58]
    refine Or.inr ?_
    let e60 : Env := ("%63", .ptr (stkA + (sp - 1))) ::
      ("%62", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
      ("%61", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e58
    let s4b0 : State := { s3bn with pc := "64", pre := some s3bn.pc }
    let s4b : State := { s4b0 with mem := (writeBytes s3bn.mem (stkA + (sp - 1))
      (natToBytes ((BitVec.ofNat 8 frame).toNat) 1)) }
    let s4 : State := stateAt e60 s4b
    let e64 : Env := valueDispatch_e64 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length epA o e60
    let s5b0 : State := { s4b with pc := "98", pre := some s4b.pc }
    let s5b : State := { s5b0 with mem := (writeBytes s4b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w70 (epAt ep n k)).toNat 8)) }
    let s5 : State := stateAt e64 s5b
    exact valueDispatch_obj_pos (sub := sub) (env := env) (s0 := s0)
      (l := l) (bs := bs) (ep := ep) (xp := xp) (hi := hi) (k := k) (sp := sp)
      (frame := frame) (stk := stk) (p := p) (n := n) (out := out) (epA := epA)
      (xslot := xslot) (xj := xj) (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
      hsp0 hpk1_32 hk1le hpos30 hnlt hnext hklt hcountlt hatB hspd hdisjEp hdisjX
      hdisjStkO hdisjStkEp hdisjStkX hsim s1 s2 hstep45 hstep55 rfl rfl
      e58 s3bn hstep58 rfl (by simp only [s3bn, s2b, s1b, stateAt])
      h50e58 h46e58 h9e58 h52e58 h3e58 h48e58 h2e58 h49e58 h19e58 h5e58 h1e58 h20e58
      h51e58 e60 e64 s4b0 s4b s4 s5b0 s5b s5 rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The value dispatch, array arm.**  A `[` at the entry index pushes a
frame and enters the array's first-element path, in four steps at depth zero
and five above it. -/
theorem value_cutpoint_array
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "45")
    (hpre : s0.pre = some "233")
    (h241 : lookupName env "%241" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h240 : lookupName env "%240" = some (.int 32 (BitVec.ofNat 32 (epAt ep n k))))
    (h238 : lookupName env "%238" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h237 : lookupName env "%237" = some (.int 64 (BitVec.ofNat 64 k)))
    (h236 : lookupName env "%236" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h235 : lookupName env "%235" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h42 : lookupName env "%42" = some (.int 32 (BitVec.ofNat 32 (depthLimit l))))
    (hspd : sp < depthLimit l)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n (k + 1) < n)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x5B])
    (hatB : atB bs (epAt ep n k) = 0x5B)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA) :
    let w : WSt := ⟨k + 1, sp + 1, 1,
      (if sp = 0 then stk else frame :: stk), epAt ep n k,
      recWord 0 (epAt ep n k) (epAt ep n k + 1) :: out⟩
    (sp = 0 ∧ ∃ s1 s2 s3 s4,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        s1.pc = "77" ∧ s2.pc = "80" ∧ s3.pc = "86" ∧ s4.pc = "244" ∧
        s4.pre = some "86" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .arrFirst w ∧
        WalkSim s4 n ep epA xslot xj nxp w o "%92" winA stkA ∧
        lookupName s4.env "%95" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s4.env "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
        lookupName s4.env "%50" = some (.int 32 (BitVec.ofNat 32 sp))) ∨
    (sp ≠ 0 ∧ ∃ s1 s2 s3 s4 s5,
        LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
        LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 ∧
        s1.pc = "77" ∧ s2.pc = "80" ∧ s3.pc = "82" ∧
        s4.pc = "86" ∧ s5.pc = "244" ∧ s5.pre = some "86" ∧
        LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ = .cont .arrFirst w ∧
        WalkSim s5 n ep epA xslot xj nxp w o "%92" winA stkA ∧
        lookupName s5.env "%95" =
          some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
        lookupName s5.env "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
        lookupName s5.env "%50" = some (.int 32 (BitVec.ofNat 32 sp))) := by
  have hpk1_32 : epAt ep n (k + 1) < 2 ^ 32 := by omega
  have hk1len : k + 1 < ep.length := by
    by_contra hle
    have hge : ep.length ≤ k + 1 := by omega
    have := epAt_of_le (ep := ep) (n := n) (k := k + 1) hge
    omega
  have hk1le : k + 1 ≤ ep.length := by omega
  let vs : List (String × Value) :=
    [("%46", .int 64 (BitVec.ofNat 64 (epAt ep n k))),
     ("%47", .int 32 (BitVec.ofNat 32 (epAt ep n k))),
     ("%48", .int 64 (BitVec.ofNat 64 (k + 1))),
     ("%49", .int 64 (BitVec.ofNat 64 k)),
     ("%50", .int 32 (BitVec.ofNat 32 sp)),
     ("%51", .int 8 (BitVec.ofNat 8 frame)),
     ("%52", .int 64 (BitVec.ofNat 64 out.length))]
  let ePhi : Env := runCells vs env
  let e53 : Env :=
    ("%53", .ptr (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) :: ePhi
  let e45 : Env :=
    ("%54", .int 8 (BitVec.ofNat 8 (0x5B : UInt8).toNat)) :: e53
  have hpre0 : (stateAt env s0).pre = some "233" := by simpa [stateAt] using hpre
  have hsel : PhiSelects (stateAt env s0) "233"
      [{ dst := "%46", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
       { dst := "%47", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
       { dst := "%48", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000001#64)), ("233", .reg "%238")] },
       { dst := "%49", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%237")] },
       { dst := "%50", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
       { dst := "%51", ty := LeanLLVM.Ty.int 8,
         incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
       { dst := "%52", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%234")] }]
      vs := by
    refine PhiSelects.cons (op := .reg "%241") (by decide)
      (evalOperand_reg_of env s0 "%241" _ h241) ?_
    refine PhiSelects.cons (op := .reg "%240") (by decide)
      (evalOperand_reg_of env s0 "%240" _ h240) ?_
    refine PhiSelects.cons (op := .reg "%238") (by decide)
      (evalOperand_reg_of env s0 "%238" _ h238) ?_
    refine PhiSelects.cons (op := .reg "%237") (by decide)
      (evalOperand_reg_of env s0 "%237" _ h237) ?_
    refine PhiSelects.cons (op := .reg "%236") (by decide)
      (evalOperand_reg_of env s0 "%236" _ h236) ?_
    refine PhiSelects.cons (op := .reg "%235") (by decide)
      (evalOperand_reg_of env s0 "%235" _ h235) ?_
    refine PhiSelects.cons (op := .reg "%234") (by decide)
      (evalOperand_reg_of env s0 "%234" _ hsim.hcount) ?_
    exact PhiSelects.nil
  have hpos : ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat < 2 ^ 63 := by
    have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
        BitVec.ofNat 64 (epAt ep n k) := by simp
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbyte' : readBytes s0.mem
      (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat) 1 =
      some [0x5B] := by
    have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
        BitVec.ofNat 64 (epAt ep n k) := by simp
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [stateAt] using hbyte
  have hbody45 : denoteCode (walkCalls sub) block45.instrs (stateAt env s0) =
      some (stateAt e45 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        ([{ dst := "%46", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
          { dst := "%47", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
          { dst := "%48", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000001#64)),
              ("233", .reg "%238")] },
          { dst := "%49", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%237")] },
          { dst := "%50", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
          { dst := "%51", ty := LeanLLVM.Ty.int 8,
            incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
          { dst := "%52", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%234")] }].map PhiSpec.instr ++
          [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
           Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]) (stateAt env s0) =
        some (stateAt e45 (stateAt env s0))
    have hrest : startsWithPhi
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] = false := by decide
    rw [denoteCode_phiRun hpre0 hsel hrest]
    rw [stateAt_bindAll_runCells]
    have h1 : lookupName ePhi "%1" = some (.ptr winA) := by
      simp only [ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hwin
    have h46 : lookupName ePhi "%46" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
      simp only [ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    show denoteCode (walkCalls sub)
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] (stateAt ePhi s0) =
        some (stateAt e45 (stateAt env s0))
    rw [denoteCode_gep8_reg (calls := walkCalls sub) (env := ePhi) (s := s0) (d := "%53")
      (base := "%1") (off := "%46") (a := winA)
      (idx := BitVec.ofNat 64 (epAt ep n k)) h1 h46 hpos
      (is := [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")])]
    show denoteCode (walkCalls sub) [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]
        (stateAt e53 s0) = some (stateAt e45 (stateAt env s0))
    have h53 : lookupName e53 "%53" = some (.ptr
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) := by
      simp [e53]
    rw [denoteCode_load8 (calls := walkCalls sub) (env := e53) (s := s0) (d := "%54")
      (p := "%53") (b := 0x5B) h53 hbyte' (is := [])]
    rw [denoteCode_nil]
    simp only [stateAt, e45]
  let s1b : State := { stateAt env s0 with pc := "77", pre := some (stateAt env s0).pc }
  let s1 : State := stateAt e45 s1b
  have hterm45 : execTerm (stateAt e45 (stateAt env s0)) block45.term = .jump s1 := by
    have h54 : evalOperand (stateAt e45 (stateAt env s0)) (.reg "%54") =
        some (.int 8 0x5B#8) := by
      simp [stateAt, evalOperand, e45, e53, ePhi, vs, runCells, cells, lookupName]
    have hfind : ([(LeanLLVM.Const.int 8 0x7b#8, "55"),
                   (LeanLLVM.Const.int 8 0x5b#8, "77"),
                   (LeanLLVM.Const.int 8 0x22#8, "160")].find?
        (fun c => c.1.toValue = some (Value.int 8 0x5B#8))).map (·.2) =
        some "77" := by decide
    simp [block45, execTerm, h54, hfind]
    rfl
  have hstep45 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 := by
    have hfind45 : walkCutFunction.findBlock "45" = some block45 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e45 (stateAt env s0)) (b := block45)
      (by simpa [stateAt, block45] using hpc) hfind45 hbody45
    rw [h, hterm45]
  let e77 : Env := ("%78", .int 1 (evalICmp .ult (BitVec.ofNat 32 sp)
    (BitVec.ofNat 32 (depthLimit l)))) :: e45
  let s2b : State := { s1b with pc := "80", pre := some s1b.pc }
  let s2 : State := stateAt e77 s2b
  have h50e45 : lookupName e45 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h42e45 : lookupName e45 "%42" = some (.int 32 (BitVec.ofNat 32 (depthLimit l))) := by
    simp only [e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h42
  have hbody77 : denoteCode (walkCalls sub) block77.instrs (stateAt e45 s1b) =
      some (stateAt e77 s1b) := by
    unfold block77
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := walkCalls sub)
      (env := e45) (s := s1b) (d := "%78") (a := "%50") (b := "%42")
      (pred := .ult) (w := 32) (x := BitVec.ofNat 32 sp)
      (y := BitVec.ofNat 32 (depthLimit l)) (ha := h50e45) (hb := h42e45)]
    simp only [denoteCode_nil, e77]
  have h78v : evalICmp .ult (BitVec.ofNat 32 sp) (BitVec.ofNat 32 (depthLimit l)) = 1 := by
    have hdl : depthLimit l < 2 ^ 32 := valueDispatch_depthLimit_lt l
    exact valueDispatch_evalICmp_ult32 (by omega) hdl hspd
  have hterm77 : execTerm (stateAt e77 s1b) block77.term = .jump s2 := by
    have h78 : evalOperand (stateAt e77 s1b) (.reg "%78") = some (.int 1 1) := by
      have hl : lookupName (stateAt e77 s1b).env "%78" =
          some (.int 1 (evalICmp .ult (BitVec.ofNat 32 sp)
            (BitVec.ofNat 32 (depthLimit l)))) := by
        simp only [stateAt, e77]
        rw [lookupName_cons_self]
      simp [evalOperand, hl, h78v]
    simp [block77, execTerm, h78]
    rfl
  have hstep77 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 := by
    have hfind77 : walkCutFunction.findBlock "77" = some block77 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s1) (s' := stateAt e77 s1b) (b := block77) (by rfl) hfind77 hbody77
    rw [h, hterm77]
  let e80 : Env := ("%81", .int 1 (evalICmp .eq (BitVec.ofNat 32 sp)
    (0x00000000#32 : BitVec 32))) :: e77
  have h50e77 : lookupName e77 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbody80 : denoteCode (walkCalls sub) block80.instrs (stateAt e77 s2b) =
      some (stateAt e80 s2b) := by
    unfold block80
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w (calls := walkCalls sub)
      (env := e77) (s := s2b) (d := "%81") (a := "%50") (pred := .eq) (w := 32)
      (x := BitVec.ofNat 32 sp) (c := (0x00000000#32 : BitVec 32)) (ha := h50e77)]
    simp only [denoteCode_nil, e80]
  have h46e80 : lookupName e80 "%46" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h9e80 : lookupName e80 "%9" = some (.ptr o) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h9
  have h52e80 : lookupName e80 "%52" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h3e80 : lookupName e80 "%3" = some (.ptr epA) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  have h48e80 : lookupName e80 "%48" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h2e80 : lookupName e80 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  have h50e80 : lookupName e80 "%50" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h19e80 : lookupName e80 "%19" = some (.ptr xslot) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have h5e80 : lookupName e80 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h5
  have h1e80 : lookupName e80 "%1" = some (.ptr winA) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hwin
  have h20e80 : lookupName e80 "%20" = some (.ptr stkA) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  have h51e80 : lookupName e80 "%51" = some (.int 8 (BitVec.ofNat 8 frame)) := by
    simp only [e80, e77, e45, e53, ePhi, vs, runCells, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  by_cases hsp0 : sp = 0
  · let s3b : State := { s2b with pc := "86", pre := some s2b.pc }
    have h81v : evalICmp .eq (BitVec.ofNat 32 sp) (0x00000000#32 : BitVec 32) = 1 := by
      rw [hsp0]
      simp [evalICmp]
    have hterm80 : execTerm (stateAt e80 s2b) block80.term = .jump (stateAt e80 s3b) := by
      have h81 : evalOperand (stateAt e80 s2b) (.reg "%81") = some (.int 1 1) := by
        have hl : lookupName (stateAt e80 s2b).env "%81" =
            some (.int 1 (evalICmp .eq (BitVec.ofNat 32 sp)
              (0x00000000#32 : BitVec 32))) := by
          simp only [stateAt, e80]
          rw [lookupName_cons_self]
        simp [evalOperand, hl, h81v]
      simp only [block80, execTerm, h81]
      rfl
    have hstep80 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 =
        .jump (stateAt e80 s3b) := by
      have hfind80 : walkCutFunction.findBlock "80" = some block80 := by decide
      have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
        (s := s2) (s' := stateAt e80 s2b) (b := block80) (by rfl) hfind80 hbody80
      rw [h, hterm80]
    refine Or.inl ?_
    let e86 : Env := valueDispatch_e86 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length epA o e80
    let s4b0 : State := { s3b with pc := "244", pre := some s3b.pc }
    let s4b : State := { s4b0 with mem := (writeBytes s3b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8)) }
    let s4 : State := stateAt e86 s4b
    exact valueDispatch_arr_zero (sub := sub) (env := env) (s0 := s0)
      (l := l) (bs := bs) (ep := ep) (xp := xp) (hi := hi) (k := k) (sp := sp)
      (frame := frame) (stk := stk) (p := p) (n := n) (out := out) (epA := epA)
      (xslot := xslot) (xj := xj) (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
      hsp0 hpk1_32 hk1le hpos30 hnlt hnext hklt hcountlt hatB hspd hdisjEp hdisjX
      hdisjStkO hdisjStkEp hdisjStkX hsim s1 s2 hstep45 hstep77 rfl rfl
      e80 s3b hstep80 rfl (by simp only [s3b, s2b, s1b, stateAt])
      h46e80 h9e80 h52e80 h3e80 h48e80 h2e80 h50e80 h19e80 h5e80 h1e80 h20e80
      e86 s4b0 s4b s4 rfl rfl rfl rfl
  · let s3bn : State := { s2b with pc := "82", pre := some s2b.pc }
    have h81v : evalICmp .eq (BitVec.ofNat 32 sp) (0x00000000#32 : BitVec 32) = 0 := by
      have hsp32 : sp < 2 ^ 32 := by
        have := valueDispatch_depthLimit_lt l
        omega
      exact valueDispatch_evalICmp_eq32_false hsp32 hsp0
    have hterm80 : execTerm (stateAt e80 s2b) block80.term = .jump (stateAt e80 s3bn) := by
      have h81 : evalOperand (stateAt e80 s2b) (.reg "%81") = some (.int 1 0) := by
        have hl : lookupName (stateAt e80 s2b).env "%81" =
            some (.int 1 (evalICmp .eq (BitVec.ofNat 32 sp)
              (0x00000000#32 : BitVec 32))) := by
          simp only [stateAt, e80]
          rw [lookupName_cons_self]
        simp [evalOperand, hl, h81v]
      simp only [block80, execTerm, h81]
      rfl
    have hstep80 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 =
        .jump (stateAt e80 s3bn) := by
      have hfind80 : walkCutFunction.findBlock "80" = some block80 := by decide
      have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
        (s := s2) (s' := stateAt e80 s2b) (b := block80) (by rfl) hfind80 hbody80
      rw [h, hterm80]
    refine Or.inr ?_
    let e82 : Env := ("%85", .ptr (stkA + (sp - 1))) ::
      ("%84", .int 64 (BitVec.ofNat 64 (sp - 1))) ::
      ("%83", .int 32 (BitVec.ofNat 32 (sp - 1))) :: e80
    let s4b0 : State := { s3bn with pc := "86", pre := some s3bn.pc }
    let s4b : State := { s4b0 with mem := (writeBytes s3bn.mem (stkA + (sp - 1))
      (natToBytes ((BitVec.ofNat 8 frame).toNat) 1)) }
    let s4 : State := stateAt e82 s4b
    let e86 : Env := valueDispatch_e86 (epAt ep n k) (epAt ep n (k + 1)) k sp out.length epA o e82
    let s5b0 : State := { s4b with pc := "244", pre := some s4b.pc }
    let s5b : State := { s5b0 with mem := (writeBytes s4b.mem (o + 8 * out.length)
      (natToBytes (valueDispatch_w90 (epAt ep n k)).toNat 8)) }
    let s5 : State := stateAt e86 s5b
    exact valueDispatch_arr_pos (sub := sub) (env := env) (s0 := s0)
      (l := l) (bs := bs) (ep := ep) (xp := xp) (hi := hi) (k := k) (sp := sp)
      (frame := frame) (stk := stk) (p := p) (n := n) (out := out) (epA := epA)
      (xslot := xslot) (xj := xj) (nxp := nxp) (o := o) (winA := winA) (stkA := stkA)
      hsp0 hpk1_32 hk1le hpos30 hnlt hnext hklt hcountlt hatB hspd hdisjEp hdisjX
      hdisjStkO hdisjStkEp hdisjStkX hsim s1 s2 hstep45 hstep77 rfl rfl
      e80 s3bn hstep80 rfl (by simp only [s3bn, s2b, s1b, stateAt])
      h46e80 h9e80 h52e80 h3e80 h48e80 h2e80 h50e80 h19e80 h5e80 h1e80 h20e80
      h51e80 e82 e86 s4b0 s4b s4 s5b0 s5b s5 rfl rfl rfl rfl rfl rfl rfl rfl




/-- **The value dispatch, scalar arm.**  Any other byte takes the scalar path:
the IR branches to the scalar block and the model takes `scalarStep` at the
advanced index. -/
theorem value_cutpoint_scalar
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat) (b : UInt8)
    (hpc : s0.pc = "45")
    (hpre : s0.pre = some "233")
    (h241 : lookupName env "%241" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h240 : lookupName env "%240" = some (.int 32 (BitVec.ofNat 32 (epAt ep n k))))
    (h238 : lookupName env "%238" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h237 : lookupName env "%237" = some (.int 64 (BitVec.ofNat 64 k)))
    (h236 : lookupName env "%236" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h235 : lookupName env "%235" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [b])
    (hb22 : b ≠ 0x22) (hb7b : b ≠ 0x7B) (hb5b : b ≠ 0x5B)
    (hatB : atB bs (epAt ep n k) = b)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA) :
    ∃ s1,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      s1.pc = "343" ∧ s1.pre = some "45" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .value
        ⟨k, sp, frame, stk, p, out⟩ =
        scalarStep bs ep n ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ := by
  -- the seven bindings the `233` edge's `phi` run selects, in block order
  let vs : List (String × Value) :=
    [("%46", .int 64 (BitVec.ofNat 64 (epAt ep n k))),
     ("%47", .int 32 (BitVec.ofNat 32 (epAt ep n k))),
     ("%48", .int 64 (BitVec.ofNat 64 (k + 1))),
     ("%49", .int 64 (BitVec.ofNat 64 k)),
     ("%50", .int 32 (BitVec.ofNat 32 sp)),
     ("%51", .int 8 (BitVec.ofNat 8 frame)),
     ("%52", .int 64 (BitVec.ofNat 64 out.length))]
  -- the entry array's cursor, the dispatch address, and the final environment
  let envPhi : Env := runCells vs env
  let env53 : Env :=
    ("%53", .ptr (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) :: envPhi
  let env45 : Env :=
    ("%54", .int 8 (BitVec.ofNat 8 b.toNat)) :: env53
  have hpre0 : (stateAt env s0).pre = some "233" := by simpa [stateAt] using hpre
  have hsel : PhiSelects (stateAt env s0) "233"
      [{ dst := "%46", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
       { dst := "%47", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
       { dst := "%48", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000001#64)), ("233", .reg "%238")] },
       { dst := "%49", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%237")] },
       { dst := "%50", ty := LeanLLVM.Ty.int 32,
         incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
       { dst := "%51", ty := LeanLLVM.Ty.int 8,
         incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
       { dst := "%52", ty := LeanLLVM.Ty.int 64,
         incoming := [("39", .imm (.int 64 0x0000000000000000#64)), ("233", .reg "%234")] }]
      vs := by
    refine PhiSelects.cons (op := .reg "%241") (by decide)
      (evalOperand_reg_of env s0 "%241" _ h241) ?_
    refine PhiSelects.cons (op := .reg "%240") (by decide)
      (evalOperand_reg_of env s0 "%240" _ h240) ?_
    refine PhiSelects.cons (op := .reg "%238") (by decide)
      (evalOperand_reg_of env s0 "%238" _ h238) ?_
    refine PhiSelects.cons (op := .reg "%237") (by decide)
      (evalOperand_reg_of env s0 "%237" _ h237) ?_
    refine PhiSelects.cons (op := .reg "%236") (by decide)
      (evalOperand_reg_of env s0 "%236" _ h236) ?_
    refine PhiSelects.cons (op := .reg "%235") (by decide)
      (evalOperand_reg_of env s0 "%235" _ h235) ?_
    refine PhiSelects.cons (op := .reg "%234") (by decide)
      (evalOperand_reg_of env s0 "%234" _ hsim.hcount) ?_
    exact PhiSelects.nil
  have hpos : ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat < 2 ^ 63 := by
    have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
        BitVec.ofNat 64 (epAt ep n k) := by simp
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  -- one step: the `phi` run, the dispatch address, and the byte
  have hbody : denoteCode (walkCalls sub) block45.instrs (stateAt env s0) =
      some (stateAt env45 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        ([{ dst := "%46", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .reg "%37"), ("233", .reg "%241")] },
          { dst := "%47", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .reg "%36"), ("233", .reg "%240")] },
          { dst := "%48", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000001#64)),
              ("233", .reg "%238")] },
          { dst := "%49", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%237")] },
          { dst := "%50", ty := LeanLLVM.Ty.int 32,
            incoming := [("39", .imm (.int 32 0x00000000#32)), ("233", .reg "%236")] },
          { dst := "%51", ty := LeanLLVM.Ty.int 8,
            incoming := [("39", .imm (.int 8 0x00#8)), ("233", .reg "%235")] },
          { dst := "%52", ty := LeanLLVM.Ty.int 64,
            incoming := [("39", .imm (.int 64 0x0000000000000000#64)),
              ("233", .reg "%234")] }].map PhiSpec.instr ++
          [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
           Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]) (stateAt env s0) =
        some (stateAt env45 (stateAt env s0))
    have hrest : startsWithPhi
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] = false := by decide
    rw [denoteCode_phiRun hpre0 hsel hrest]
    rw [stateAt_bindAll_runCells]
    have h1 : lookupName envPhi "%1" = some (.ptr winA) := by
      simp only [envPhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hwin
    have h46 : lookupName envPhi "%46" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
      simp only [envPhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    show denoteCode (walkCalls sub)
        [Instr.gep "%53" (LeanLLVM.Ty.int 8) (.reg "%1") (.reg "%46"),
         Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")] (stateAt envPhi s0) =
        some (stateAt env45 (stateAt env s0))
    rw [denoteCode_gep8_reg (calls := walkCalls sub) (env := envPhi) (s := s0) (d := "%53")
      (base := "%1") (off := "%46") (a := winA)
      (idx := BitVec.ofNat 64 (epAt ep n k)) h1 h46 hpos
      (is := [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")])]
    have hbyte' : readBytes s0.mem
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat) 1 =
        some [b] := by
      have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
          BitVec.ofNat 64 (epAt ep n k) := by simp
      rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa [stateAt] using hbyte
    show denoteCode (walkCalls sub) [Instr.load "%54" (LeanLLVM.Ty.int 8) (.reg "%53")]
        (stateAt env53 s0) = some (stateAt env45 (stateAt env s0))
    have h53 : lookupName env53 "%53" = some (.ptr
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) := by
      simp [env53]
    rw [denoteCode_load8 (calls := walkCalls sub) (env := env53) (s := s0) (d := "%54")
      (p := "%53") h53 hbyte' (is := [])]
    rw [denoteCode_nil]
    simp only [stateAt, env45]
  -- the jump's destination state and its predecessor
  let s1 : State := { stateAt env45 (stateAt env s0) with
    pc := "343", pre := some (stateAt env45 (stateAt env s0)).pc }
  have hs1pc : s1.pc = "343" := rfl
  have hs1pre : s1.pre = some "45" := by
    change some (stateAt env45 (stateAt env s0)).pc = some "45"
    rw [show (stateAt env45 (stateAt env s0)).pc = s0.pc from rfl, hpc]
  -- the dispatch byte is none of the switch's three cases, so the default is taken
  have h7b : ¬ (Const.int 8 0x7b#8).toValue =
      some (Value.int 8 b.toBitVec) := by
    simp only [Const.toValue, Option.some.injEq, Value.int.injEq, true_and]
    exact fun hh => w1_lane2_bv8_ne hb7b (eq_of_heq hh)
  have h5b : ¬ (Const.int 8 0x5b#8).toValue =
      some (Value.int 8 b.toBitVec) := by
    simp only [Const.toValue, Option.some.injEq, Value.int.injEq, true_and]
    exact fun hh => w1_lane2_bv8_ne hb5b (eq_of_heq hh)
  have h22 : ¬ (Const.int 8 0x22#8).toValue =
      some (Value.int 8 b.toBitVec) := by
    simp only [Const.toValue, Option.some.injEq, Value.int.injEq, true_and]
    exact fun hh => w1_lane2_bv8_ne hb22 (eq_of_heq hh)
  have hfind0 : ([(LeanLLVM.Const.int 8 0x7b#8, "55"),
                  (LeanLLVM.Const.int 8 0x5b#8, "77"),
                  (LeanLLVM.Const.int 8 0x22#8, "160")].find?
      (fun c => c.1.toValue = some (Value.int 8 b.toBitVec))) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · subst hx; simpa using h7b
    · subst hx; simpa using h5b
    · subst hx; simpa using h22
  have hfind : ([(LeanLLVM.Const.int 8 0x7b#8, "55"),
                 (LeanLLVM.Const.int 8 0x5b#8, "77"),
                 (LeanLLVM.Const.int 8 0x22#8, "160")].find?
      (fun c => c.1.toValue = some (Value.int 8 b.toBitVec))).map (·.2) =
      none := by
    rw [hfind0]
    rfl
  have hterm : execTerm (stateAt env45 (stateAt env s0)) block45.term = .jump s1 := by
    have h54 : evalOperand (stateAt env45 (stateAt env s0)) (.reg "%54") =
        some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
      simp [stateAt, evalOperand, env45, env53, envPhi, vs, runCells]
    simp [block45, execTerm, h54, hfind]
    rfl
  have hstep : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 := by
    have hfind45 : walkCutFunction.findBlock "45" = some block45 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt env45 (stateAt env s0)) (b := block45)
      (by simpa [stateAt, block45] using hpc) hfind45 hbody
    rw [h, hterm]
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .value
      ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      scalarStep bs ep n ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ := by
    simp [LeanLLVM.Refinement.step, hatB, hb7b, hb5b, hb22]
  exact ⟨s1, hstep, hs1pc, hs1pre, hmodel⟩
/-- **The object key body.**  From block 118 entered from 98, a key body with
no escape writes its record word, the colon writes its own, and control returns
to the value dispatch two entries later. -/
theorem keyBody_cutpoint
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p close n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "118")
    (hpre : s0.pre = some "98")
    (h49 : lookupName env "%49" = some (.int 64 (BitVec.ofNat 64 (k - 2))))
    (h74 : lookupName env "%74" = some (.int 32 (BitVec.ofNat 32 p)))
    (h65 : lookupName env "%65" = some (.int 32 (BitVec.ofNat 32 sp)))
    (hframe : frame = 0)
    (hk2 : 2 ≤ k)
    (hklt : k < 2 ^ 63)
    (hklt2 : k + 2 < 2 ^ 63)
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
    (h35 : lookupName env "%35" = some (.ptr (o + 8)))
    (hcolonLt : epAt ep n (k + 1) < n)
    (hcolon32 : epAt ep n (k + 1) < 2 ^ 32)
    (hcolonByte : readBytes (stateAt env s0).mem
      (winA + epAt ep n (k + 1)) 1 = some [0x3A])
    (hcolonAtB : atB bs (epAt ep n (k + 1)) = 0x3A)
    (hnextLt : epAt ep n (k + 2) < n)
    (hnext32 : epAt ep n (k + 2) < 2 ^ 32)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 16 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 16 ≤ xslot)
    (hdisjStk : stkA + sp ≤ o + 8 * out.length ∨
      o + 8 * out.length + 16 ≤ stkA)
    (hdisjWin : winA + n ≤ o + 8 * out.length ∨
      o + 8 * out.length + 16 ≤ winA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%72" winA stkA) :
    ∃ s1 s2 s3 s4 s5 s6,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6 ∧
      s1.pc = "130" ∧ s2.pc = "207" ∧ s3.pc = "220" ∧
      s4.pc = "225" ∧ s5.pc = "233" ∧ s6.pc = "45" ∧
      s6.pre = some "233" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .keyBody
        ⟨k, sp, frame, stk, p, out⟩ =
        .cont .expectColon ⟨k + 1, sp, frame, stk, p,
          recWord 10 p (close + 1) :: out⟩ ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .expectColon
        ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩ =
        .cont .value ⟨k + 2, sp, frame, stk, epAt ep n (k + 1),
          recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
            recWord 10 p (close + 1) :: out⟩ ∧
      WalkSim s6 n ep epA xslot xj nxp
        ⟨k + 2, sp, frame, stk, epAt ep n (k + 1),
          recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
            recWord 10 p (close + 1) :: out⟩
        o "%234" winA stkA ∧
      lookupName s6.env "%235" = some (.int 8 (BitVec.ofNat 8 0)) ∧
      lookupName s6.env "%236" = some (.int 32 (BitVec.ofNat 32 sp)) ∧
      lookupName s6.env "%237" = some (.int 64 (BitVec.ofNat 64 (k + 2))) ∧
      lookupName s6.env "%238" = some (.int 64 (BitVec.ofNat 64 (k + 3))) ∧
      lookupName s6.env "%240" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 2)))) ∧
      lookupName s6.env "%241" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 2)))) := by
  -- the two `ep` reads at `k + 1` and `k + 2` are inside the staged array
  have hk1le : k + 1 ≤ ep.length := by
    by_contra h
    have hge : ep.length ≤ k + 1 := by omega
    rw [epAt_of_le hge] at hcolonLt
    omega
  have hk2le : k + 2 ≤ ep.length := by
    by_contra h
    have hge : ep.length ≤ k + 2 := by omega
    rw [epAt_of_le hge] at hnextLt
    omega
  have hclose1 : close + 1 < 2 ^ 30 := by omega
  have hstart30 : epAt ep n (k + 1) + 1 < 2 ^ 30 := by omega
  have hs2 : lookupName (stateAt env s0).env "%2" =
      some (.int 64 (BitVec.ofNat 64 n)) := hsim.hn
  have hs3 : lookupName (stateAt env s0).env "%3" = some (.ptr epA) := hsim.hep
  have hs19 : lookupName (stateAt env s0).env "%19" = some (.ptr xslot) := hsim.h19
  have hs5 : lookupName (stateAt env s0).env "%5" =
      some (.int 64 (BitVec.ofNat 64 nxp)) := hsim.h5
  have hs9 : lookupName (stateAt env s0).env "%9" = some (.ptr o) := hsim.h9
  have hs1 : lookupName (stateAt env s0).env "%1" = some (.ptr winA) := hsim.hwin
  have hs20 : lookupName (stateAt env s0).env "%20" = some (.ptr stkA) := hsim.h20
  have hpos213 : (BitVec.ofNat 64 out.length).toNat < 2 ^ 63 := by
    rw [w1_lane3_toNat_ofNat64 (by omega : out.length < 2 ^ 64)]
    omega
  -- the two stored words and their canonical byte strings
  let start : Nat := epAt ep n (k + 1)
  let w10 : List UInt8 := natToBytes (recWord 10 p (close + 1)).toNat 8
  let w5 : List UInt8 :=
    natToBytes (recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1)).toNat 8
  let x212 : BitVec 64 :=
    ((BitVec.ofNat 64 close <<< 34) + 0x0000000400000000#64) |||
      ((BitVec.ofNat 64 (p + 1) <<< 4) + 0xfffffffffffffffa#64)
  let x230 : BitVec 64 :=
    ((BitVec.ofNat 64 start <<< 4) |||
      ((BitVec.ofNat 64 start <<< 34) + 0x0000000400000000#64)) |||
      0x0000000000000005#64
  have hx212 : x212.toNat = (recWord 10 p (close + 1)).toNat := by
    have h1 : (0x0000000400000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 34) := by decide
    have h2 : (0xfffffffffffffffa#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 6) := by decide
    simp only [x212, h1, h2]
    change (recBits (BitVec.ofNat 64 close) (BitVec.ofNat 64 (p + 1))).toNat =
      (recWord 10 p (close + 1)).toNat
    exact word_eq p close hp30 hclose1
  have hx230 : x230.toNat =
      (recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1)).toNat := by
    have h1 : (0x0000000400000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 34) := by decide
    have h2 : (0x0000000000000005#64 : BitVec 64) = BitVec.ofNat 64 5 := by decide
    simp only [x230, start, h1, h2]
    exact w1_lane3_recWord5 (epAt ep n (k + 1)) hstart30
  -- block 118's `phi` run and instruction chain
  let specs118 : List PhiSpec :=
    [{ dst := "%119", ty := LeanLLVM.Ty.int 64,
       incoming := [("112", .reg "%113"), ("98", .reg "%72")] },
     { dst := "%120", ty := LeanLLVM.Ty.int 32,
       incoming := [("112", .reg "%321"), ("98", .reg "%74")] },
     { dst := "%121", ty := LeanLLVM.Ty.int 32,
       incoming := [("112", .reg "%283"), ("98", .reg "%65")] },
     { dst := "%122", ty := LeanLLVM.Ty.int 64,
       incoming := [("112", .reg "%284"), ("98", .reg "%49")] }]
  let vs118 : List (String × Value) :=
    [("%119", .int 64 (BitVec.ofNat 64 out.length)),
     ("%120", .int 32 (BitVec.ofNat 32 p)),
     ("%121", .int 32 (BitVec.ofNat 32 sp)),
     ("%122", .int 64 (BitVec.ofNat 64 (k - 2)))]
  let rest118 : List Instr :=
    [Instr.gep "%123" (LeanLLVM.Ty.int 32) (.reg "%3") (.reg "%122"),
     Instr.gep "%124" (LeanLLVM.Ty.int 8) (.reg "%123")
       (.imm (LeanLLVM.Const.int 64 0x0000000000000008#64)),
     Instr.load "%125" (LeanLLVM.Ty.int 32) (.reg "%124"),
     Instr.zext "%126" 32 64 (.reg "%125"),
     Instr.icmp "%127" (LeanLLVM.IPred.ugt) 64 (.reg "%2") (.reg "%126"),
     Instr.zext "%128" 32 64 (.reg "%120")]
  let e118phi : Env := runCells vs118 env
  let e123 : Env := ("%123", .ptr (epA + (k - 2) * 4)) :: e118phi
  let e124 : Env := ("%124", .ptr (epA + (k - 2) * 4 + 8)) :: e123
  let e125 : Env := ("%125", .int 32 (BitVec.ofNat 32 close)) :: e124
  let e126 : Env := ("%126", .int 64 (BitVec.ofNat 64 close)) :: e125
  let e127 : Env := ("%127", .int 1 (1#1)) :: e126
  let e118 : Env := ("%128", .int 64 (BitVec.ofNat 64 p)) :: e127
  let s1 : State := { stateAt e118 (stateAt env s0) with
    pc := "130", pre := some (stateAt e118 (stateAt env s0)).pc }
  have hpre0 : (stateAt env s0).pre = some "98" := by simpa [stateAt] using hpre
  have h119ev : evalOperand (stateAt env s0) (.reg "%72") =
      some (.int 64 (BitVec.ofNat 64 out.length)) :=
    evalOperand_reg_of env s0 "%72" _ hsim.hcount
  have h120ev : evalOperand (stateAt env s0) (.reg "%74") =
      some (.int 32 (BitVec.ofNat 32 p)) :=
    evalOperand_reg_of env s0 "%74" _ h74
  have h121ev : evalOperand (stateAt env s0) (.reg "%65") =
      some (.int 32 (BitVec.ofNat 32 sp)) :=
    evalOperand_reg_of env s0 "%65" _ h65
  have h122ev : evalOperand (stateAt env s0) (.reg "%49") =
      some (.int 64 (BitVec.ofNat 64 (k - 2))) :=
    evalOperand_reg_of env s0 "%49" _ h49
  have hsel118 : PhiSelects (stateAt env s0) "98" specs118 vs118 := by
    refine PhiSelects.cons (op := .reg "%72") (by decide) h119ev ?_
    refine PhiSelects.cons (op := .reg "%74") (by decide) h120ev ?_
    refine PhiSelects.cons (op := .reg "%65") (by decide) h121ev ?_
    refine PhiSelects.cons (op := .reg "%49") (by decide) h122ev ?_
    exact PhiSelects.nil
  have hrest118 : startsWithPhi rest118 = false := by decide
  have hpos123 : ((BitVec.ofNat 64 (k - 2)).signExtend 64).toNat < 2 ^ 63 := by
    rw [show (BitVec.ofNat 64 (k - 2)).signExtend 64 = BitVec.ofNat 64 (k - 2) from by simp,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbody118 : denoteCode (walkCalls sub) block118.instrs (stateAt env s0) =
      some (stateAt e118 (stateAt env s0)) := by
    rw [show block118.instrs = specs118.map PhiSpec.instr ++ rest118 from rfl]
    rw [denoteCode_phiRun hpre0 hsel118 hrest118]
    rw [stateAt_bindAll_runCells]
    change denoteCode (walkCalls sub) rest118
        (stateAt e118phi s0) = some (stateAt e118 s0)
    have h3e : lookupName e118phi "%3" = some (.ptr epA) := by
      simp only [e118phi, vs118, runCells]
      w1_peel
    have h122e : lookupName e118phi "%122" =
        some (.int 64 (BitVec.ofNat 64 (k - 2))) := by
      simp only [e118phi, vs118, runCells]
      w1_peel
    rw [firstCuts_denoteCode_gep32_reg (calls := walkCalls sub) (env := e118phi) (s := s0)
      (d := "%123") (base := "%3") (off := "%122") (a := epA)
      (idx := BitVec.ofNat 64 (k - 2)) h3e h122e hpos123]
    rw [show (BitVec.ofNat 64 (k - 2)).signExtend 64 = BitVec.ofNat 64 (k - 2) from by simp,
      w1_lane3_toNat_ofNat64 (by omega : k - 2 < 2 ^ 64)]
    have h123e : lookupName e123 "%123" = some (.ptr (epA + (k - 2) * 4)) := by
      simp only [e123]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_gep8_lit_w (calls := walkCalls sub)
      (env := e123) (s := s0) (d := "%124") (base := "%123") (a := epA + (k - 2) * 4)
      (w := 64) (n := (0x0000000000000008#64 : BitVec 64)) h123e (by decide)]
    rw [show (((0x0000000000000008#64 : BitVec 64)).signExtend 64).toNat = 8 from by decide]
    have hread125 : readBytes (stateAt e124 s0).mem (epA + (k - 2) * 4 + 8) 4 =
        some (natToBytes (BitVec.ofNat 32 close).toNat 4) := by
      have h := hsim.hepMem k hkle
      rw [hclose] at h
      rw [show (BitVec.ofNat 32 close).toNat = close from by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclose32]]
      rw [show epA + (k - 2) * 4 + 8 = epA + k * 4 by omega]
      simpa [stateAt] using h
    have h124e : lookupName e124 "%124" = some (.ptr (epA + (k - 2) * 4 + 8)) := by
      simp only [e124]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := walkCalls sub)
      (env := e124) (s := s0) (d := "%125") (p := "%124")
      (a := epA + (k - 2) * 4 + 8) (v := BitVec.ofNat 32 close) h124e hread125]
    have h125e : lookupName e125 "%125" = some (.int 32 (BitVec.ofNat 32 close)) := by
      simp only [e125]
      rw [lookupName_cons_self]
    rw [denoteCode_zext (calls := walkCalls sub) (env := e125) (s := s0) (d := "%126")
      (v := "%125") (wIn := 32) (wOut := 64) (x := BitVec.ofNat 32 close) h125e]
    rw [show (BitVec.ofNat 32 close).toNat = close from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclose32]]
    have h2e : lookupName e126 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
      simp only [e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    have h126e : lookupName e126 "%126" = some (.int 64 (BitVec.ofNat 64 close)) := by
      simp only [e126]
      rw [lookupName_cons_self]
    have hugt127 : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close) = 1#1 := by
      refine (evalICmp_ugt_one_iff_toNat _ _).mpr ?_
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := walkCalls sub)
      (env := e126) (s := s0) (d := "%127") (a := "%2") (b := "%126")
      (pred := .ugt) (w := 64) (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 close)
      h2e h126e]
    rw [hugt127]
    have h120e : lookupName e127 "%120" = some (.int 32 (BitVec.ofNat 32 p)) := by
      simp only [e127, e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    rw [denoteCode_zext (calls := walkCalls sub) (env := e127) (s := s0) (d := "%128")
      (v := "%120") (wIn := 32) (wOut := 64) (x := BitVec.ofNat 32 p) h120e]
    rw [show (BitVec.ofNat 32 p).toNat = p from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
    rw [denoteCode_nil]
  have hterm118 : execTerm (stateAt e118 (stateAt env s0)) block118.term = .jump s1 := by
    have h127 : evalOperand (stateAt e118 (stateAt env s0)) (.reg "%127") =
        some (.int 1 (1#1)) := by
      have hl : lookupName (stateAt e118 (stateAt env s0)).env "%127" =
          some (.int 1 (1#1)) := by
        show lookupName e118 "%127" = some (.int 1 (1#1))
        simp only [e118, e127]
        rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
      simp [evalOperand, hl]
    simpa [block118] using execTerm_condbr_one (stateAt e118 (stateAt env s0))
      (.reg "%127") "130" "129" (1#1) h127 rfl
  have hstep118 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 := by
    have hfind118 : walkCutFunction.findBlock "118" = some block118 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e118 (stateAt env s0)) (b := block118)
      (by simpa [stateAt, block118] using hpc) hfind118 hbody118
    rw [h, hterm118]
  have hs1pc : s1.pc = "130" := rfl
  -- block 130
  let e131 : Env := ("%131", .int 64 (BitVec.ofNat 64 p ^^^ 0xffffffffffffffff#64)) :: e118
  let e132 : Env :=
    ("%132", .int 64 (BitVec.ofNat 64 close +
      (BitVec.ofNat 64 p ^^^ 0xffffffffffffffff#64))) :: e131
  let e133 : Env := ("%133", .int 64 (BitVec.ofNat 64 (p + 1))) :: e132
  let e134 : Env := ("%134", .int 64 (BitVec.ofNat 64 xj)) :: e133
  let e130 : Env := ("%135", .int 1 (0#1)) :: e134
  let s2 : State := { stateAt e130 s1 with
    pc := "207", pre := some (stateAt e130 s1).pc }
  have hbody130 : denoteCode (walkCalls sub) block130.instrs s1 =
      some (stateAt e130 s1) := by
    change denoteCode (walkCalls sub)
        [Instr.binop "%131" (LeanLLVM.BinOp.xor) 64 (LeanLLVM.Operand.reg "%128")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xffffffffffffffff#64)),
         Instr.binop "%132" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%126")
           (LeanLLVM.Operand.reg "%131"),
         Instr.binop "%133" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%128")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
         Instr.load "%134" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%19"),
         Instr.icmp "%135" (LeanLLVM.IPred.ult) 64 (LeanLLVM.Operand.reg "%134")
           (LeanLLVM.Operand.reg "%5")]
        (stateAt e118 s1) = some (stateAt e130 s1)
    have h128e : lookupName e118 "%128" = some (.int 64 (BitVec.ofNat 64 p)) := by
      simp only [e118]
      rw [lookupName_cons_self]
    rw [denoteCode_xor_imm (calls := walkCalls sub) (env := e118) (s := s1) (d := "%131")
      (a := "%128") (x := BitVec.ofNat 64 p) (c := 0xffffffffffffffff#64) h128e]
    have h126e : lookupName e131 "%126" = some (.int 64 (BitVec.ofNat 64 close)) := by
      simp only [e131, e118, e127, e126]
      w1_peel
    have h131e : lookupName e131 "%131" =
        some (.int 64 (BitVec.ofNat 64 p ^^^ 0xffffffffffffffff#64)) := by
      simp only [e131]
      rw [lookupName_cons_self]
    rw [denoteCode_add_reg (calls := walkCalls sub) (env := e131) (s := s1) (d := "%132")
      (a := "%126") (b := "%131") (x := BitVec.ofNat 64 close)
      (y := BitVec.ofNat 64 p ^^^ 0xffffffffffffffff#64) h126e h131e]
    have h128e2 : lookupName e132 "%128" = some (.int 64 (BitVec.ofNat 64 p)) := by
      simp only [e132, e131, e118]
      w1_peel
    rw [denoteCode_add_imm (calls := walkCalls sub) (env := e132) (s := s1) (d := "%133")
      (a := "%128") (x := BitVec.ofNat 64 p) (c := 0x0000000000000001#64) h128e2]
    rw [show (BitVec.ofNat 64 p + 0x0000000000000001#64 : BitVec 64) =
        BitVec.ofNat 64 (p + 1) from by rw [BitVec.ofNat_add_ofNat]]
    have h19e : lookupName e133 "%19" = some (.ptr xslot) := by
      simp only [e133, e132, e131, e118, e127, e126, e125, e124, e123, e118phi, vs118,
        runCells]
      w1_peel
    have hread134 : readBytes (stateAt e133 s1).mem xslot 8 =
        some (natToBytes (BitVec.ofNat 64 xj).toNat 8) := by
      rw [show (BitVec.ofNat 64 xj).toNat = xj from w1_lane3_toNat_ofNat64 hxjlt]
      simpa [s1, stateAt] using hsim.hxjMem
    rw [denoteCode_load64 (calls := walkCalls sub) (env := e133) (s := s1) (d := "%134")
      (p := "%19") (a := xslot) (v := BitVec.ofNat 64 xj) h19e hread134]
    have h134e : lookupName e134 "%134" = some (.int 64 (BitVec.ofNat 64 xj)) := by
      simp only [e134]
      rw [lookupName_cons_self]
    have h5e : lookupName e134 "%5" = some (.int 64 (BitVec.ofNat 64 nxp)) := by
      simp only [e134, e133, e132, e131, e118, e127, e126, e125, e124, e123, e118phi,
        vs118, runCells]
      w1_peel
    have hult135 : evalICmp .ult (BitVec.ofNat 64 xj) (BitVec.ofNat 64 nxp) = 0#1 :=
      evalICmp_ult_ofNat_false hxjlt hnxplt (by omega)
    rw [denoteCode_icmp_ult_reg (calls := walkCalls sub) (env := e134) (s := s1)
      (d := "%135") (a := "%134") (b := "%5") (x := BitVec.ofNat 64 xj)
      (y := BitVec.ofNat 64 nxp) h134e h5e]
    rw [hult135]
    rw [denoteCode_nil]
  have hterm130 : execTerm (stateAt e130 s1) block130.term = .jump s2 := by
    have h135 : evalOperand (stateAt e130 s1) (.reg "%135") = some (.int 1 (0#1)) := by
      have hl : lookupName (stateAt e130 s1).env "%135" = some (.int 1 (0#1)) := by
        show lookupName e130 "%135" = some (.int 1 (0#1))
        simp only [e130]
        rw [lookupName_cons_self]
      simp [evalOperand, hl]
    simpa [block130] using execTerm_condbr_zero (stateAt e130 s1)
      (.reg "%135") "136" "207" (0#1) h135 rfl
  have hstep130 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 := by
    have hfind130 : walkCutFunction.findBlock "130" = some block130 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s1) (s' := stateAt e130 s1) (b := block130)
      (by simpa [block130] using hs1pc) hfind130 hbody130
    rw [h, hterm130]
  have hs2pc : s2.pc = "207" := rfl
  -- block 207
  let e208 : Env := ("%208", .int 64 (BitVec.ofNat 64 (p + 1) <<< 4)) :: e130
  let e209 : Env :=
    ("%209", .int 64 ((BitVec.ofNat 64 (p + 1) <<< 4) + 0xfffffffffffffffa#64)) :: e208
  let e210 : Env := ("%210", .int 64 (BitVec.ofNat 64 close <<< 34)) :: e209
  let e211 : Env :=
    ("%211", .int 64 ((BitVec.ofNat 64 close <<< 34) + 0x0000000400000000#64)) :: e210
  let e212 : Env := ("%212", .int 64 x212) :: e211
  let e213 : Env := ("%213", .ptr (o + 8 * out.length)) :: e212
  let s2m : State := { s2 with mem := writeBytes s2.mem (o + 8 * out.length) w10 }
  have mem_after1 : ∀ (m addr : Nat),
      (addr + m ≤ o + 8 * out.length ∨ o + 8 * out.length + 16 ≤ addr) →
      readBytes s2m.mem addr m = readBytes s0.mem addr m := by
    intro m addr hd
    show readBytes (writeBytes s0.mem (o + 8 * out.length) w10) addr m =
      readBytes s0.mem addr m
    rw [readBytes_writeBytes_outside s0.mem w10 m addr (o + 8 * out.length) (by
      rcases hd with h | h
      · left; omega
      · right
        rw [show w10.length = 8 from by simp [w10, natToBytes_length]]
        omega)]
  let e214 : Env := ("%214", .int 64 (BitVec.ofNat 64 (k + 2))) :: e213
  let e215 : Env := ("%215", .ptr (epA + (k + 1) * 4)) :: e214
  let e216 : Env := ("%216", .int 32 (BitVec.ofNat 32 (epAt ep n (k + 1)))) :: e215
  let e217 : Env := ("%217", .int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) :: e216
  let e218 : Env := ("%218", .int 1 (1#1)) :: e217
  let s3 : State := { stateAt e218 s2m with
    pc := "220", pre := some (stateAt e218 s2m).pc }
  have hbody207 : denoteCode (walkCalls sub) block207.instrs s2 =
      some (stateAt e218 s2m) := by
    change denoteCode (walkCalls sub)
        [Instr.binop "%208" (LeanLLVM.BinOp.shl) 64 (LeanLLVM.Operand.reg "%133")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
         Instr.binop "%209" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%208")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0xfffffffffffffffa#64)),
         Instr.binop "%210" (LeanLLVM.BinOp.shl) 64 (LeanLLVM.Operand.reg "%126")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
         Instr.binop "%211" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%210")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
         Instr.binop "%212" (LeanLLVM.BinOp.or) 64 (LeanLLVM.Operand.reg "%211")
           (LeanLLVM.Operand.reg "%209"),
         Instr.gep "%213" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%9")
           (LeanLLVM.Operand.reg "%119"),
         Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%212")
           (LeanLLVM.Operand.reg "%213"),
         Instr.binop "%214" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%122")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
         Instr.gep "%215" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%123")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000000c#64)),
         Instr.load "%216" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%215"),
         Instr.zext "%217" 32 64 (LeanLLVM.Operand.reg "%216"),
         Instr.icmp "%218" (LeanLLVM.IPred.ugt) 64 (LeanLLVM.Operand.reg "%2")
           (LeanLLVM.Operand.reg "%217")]
        (stateAt e130 s2) = some (stateAt e218 s2m)
    have h133e : lookupName e130 "%133" = some (.int 64 (BitVec.ofNat 64 (p + 1))) := by
      simp only [e130, e134, e133]
      w1_peel
    rw [denoteCode_shl_imm (calls := walkCalls sub) (env := e130) (s := s2) (d := "%208")
      (a := "%133") (x := BitVec.ofNat 64 (p + 1)) (c := 0x0000000000000004#64) h133e]
    rw [show (0x0000000000000004#64 : BitVec 64).toNat = 4 from by decide]
    have h208e : lookupName e208 "%208" =
        some (.int 64 (BitVec.ofNat 64 (p + 1) <<< 4)) := by
      simp only [e208]
      rw [lookupName_cons_self]
    rw [denoteCode_add_imm (calls := walkCalls sub) (env := e208) (s := s2) (d := "%209")
      (a := "%208") (x := BitVec.ofNat 64 (p + 1) <<< 4)
      (c := 0xfffffffffffffffa#64) h208e]
    have h126e : lookupName e209 "%126" = some (.int 64 (BitVec.ofNat 64 close)) := by
      simp only [e209, e208, e130, e134, e133, e132, e131, e118, e127, e126]
      w1_peel
    rw [denoteCode_shl_imm (calls := walkCalls sub) (env := e209) (s := s2) (d := "%210")
      (a := "%126") (x := BitVec.ofNat 64 close) (c := 0x0000000000000022#64) h126e]
    rw [show (0x0000000000000022#64 : BitVec 64).toNat = 34 from by decide]
    have h210e : lookupName e210 "%210" = some (.int 64 (BitVec.ofNat 64 close <<< 34)) := by
      simp only [e210]
      rw [lookupName_cons_self]
    rw [denoteCode_add_imm (calls := walkCalls sub) (env := e210) (s := s2) (d := "%211")
      (a := "%210") (x := BitVec.ofNat 64 close <<< 34)
      (c := 0x0000000400000000#64) h210e]
    have h211e : lookupName e211 "%211" =
        some (.int 64 ((BitVec.ofNat 64 close <<< 34) + 0x0000000400000000#64)) := by
      simp only [e211]
      rw [lookupName_cons_self]
    have h209e : lookupName e211 "%209" =
        some (.int 64 ((BitVec.ofNat 64 (p + 1) <<< 4) + 0xfffffffffffffffa#64)) := by
      simp only [e211, e210, e209]
      w1_peel
    rw [denoteCode_or_reg (calls := walkCalls sub) (env := e211) (s := s2) (d := "%212")
      (a := "%211") (b := "%209")
      (x := (BitVec.ofNat 64 close <<< 34) + 0x0000000400000000#64)
      (y := (BitVec.ofNat 64 (p + 1) <<< 4) + 0xfffffffffffffffa#64) h211e h209e]
    have h9e : lookupName e212 "%9" = some (.ptr o) := by
      simp only [e212, e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127,
        e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    have h119e : lookupName e212 "%119" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
      simp only [e212, e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127,
        e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    rw [w1_lane3_denoteCode_gep64_reg (calls := walkCalls sub) (env := e212) (s := s2)
      (d := "%213") (base := "%9") (off := "%119") (a := o)
      (idx := BitVec.ofNat 64 out.length) h9e h119e hpos213]
    rw [show (BitVec.ofNat 64 out.length).toNat = out.length from
      w1_lane3_toNat_ofNat64 (by omega : out.length < 2 ^ 64)]
    rw [show o + out.length * 8 = o + 8 * out.length by omega]
    have hx212e : lookupName e213 "%212" = some (.int 64 x212) := by
      simp only [e213]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
    have h213e : lookupName e213 "%213" = some (.ptr (o + 8 * out.length)) := by
      simp only [e213]
      rw [lookupName_cons_self]
    rw [denoteCode_store64 (calls := walkCalls sub) (env := e213) (s := s2) (v := "%212")
      (p := "%213") (x := x212) (a := o + 8 * out.length) hx212e h213e]
    rw [hx212]
    change denoteCode (walkCalls sub)
        [Instr.binop "%214" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%122")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
         Instr.gep "%215" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%123")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x000000000000000c#64)),
         Instr.load "%216" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%215"),
         Instr.zext "%217" 32 64 (LeanLLVM.Operand.reg "%216"),
         Instr.icmp "%218" (LeanLLVM.IPred.ugt) 64 (LeanLLVM.Operand.reg "%2")
           (LeanLLVM.Operand.reg "%217")]
        (stateAt e213 s2m) = some (stateAt e218 s2m)
    have h122e : lookupName e213 "%122" = some (.int 64 (BitVec.ofNat 64 (k - 2))) := by
      simp only [e213, e212, e211, e210, e209, e208, e130, e134, e133, e132, e131, e118,
        e127, e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    rw [denoteCode_add_imm (calls := walkCalls sub) (env := e213) (s := s2m) (d := "%214")
      (a := "%122") (x := BitVec.ofNat 64 (k - 2)) (c := 0x0000000000000004#64) h122e]
    rw [show (BitVec.ofNat 64 (k - 2) + 0x0000000000000004#64 : BitVec 64) =
        BitVec.ofNat 64 (k + 2) from by
      rw [BitVec.ofNat_add_ofNat, show k - 2 + 4 = k + 2 by omega]]
    have h123e : lookupName e214 "%123" = some (.ptr (epA + (k - 2) * 4)) := by
      simp only [e214, e213, e212, e211, e210, e209, e208, e130, e134, e133, e132, e131,
        e118, e127, e126, e125, e124, e123]
      w1_peel
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_gep8_lit_w (calls := walkCalls sub)
      (env := e214) (s := s2m) (d := "%215") (base := "%123") (a := epA + (k - 2) * 4)
      (w := 64) (n := (0x000000000000000c#64 : BitVec 64)) h123e (by decide)]
    rw [show (((0x000000000000000c#64 : BitVec 64)).signExtend 64).toNat = 12 from by decide]
    rw [show epA + (k - 2) * 4 + 12 = epA + (k + 1) * 4 by omega]
    have hread216 : readBytes (stateAt e215 s2m).mem (epA + (k + 1) * 4) 4 =
        some (natToBytes (BitVec.ofNat 32 (epAt ep n (k + 1))).toNat 4) := by
      rw [show (BitVec.ofNat 32 (epAt ep n (k + 1))).toNat = epAt ep n (k + 1) from by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcolon32]]
      rw [show (stateAt e215 s2m).mem = s2m.mem from rfl]
      rw [mem_after1 4 (epA + (k + 1) * 4) (by
        rcases hdisjEp with h | h
        · left; omega
        · right; omega)]
      simpa [stateAt] using hsim.hepMem (k + 1) hk1le
    have h215e : lookupName e215 "%215" = some (.ptr (epA + (k + 1) * 4)) := by
      simp only [e215]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := walkCalls sub)
      (env := e215) (s := s2m) (d := "%216") (p := "%215") (a := epA + (k + 1) * 4)
      (v := BitVec.ofNat 32 (epAt ep n (k + 1))) h215e hread216]
    have h216e : lookupName e216 "%216" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 1)))) := by
      simp only [e216]
      rw [lookupName_cons_self]
    rw [denoteCode_zext (calls := walkCalls sub) (env := e216) (s := s2m) (d := "%217")
      (v := "%216") (wIn := 32) (wOut := 64)
      (x := BitVec.ofNat 32 (epAt ep n (k + 1))) h216e]
    rw [show (BitVec.ofNat 32 (epAt ep n (k + 1))).toNat = epAt ep n (k + 1) from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcolon32]]
    have h2e : lookupName e217 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
      simp only [e217, e216, e215, e214, e213, e212, e211, e210, e209, e208, e130, e134,
        e133, e132, e131, e118, e127, e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    have h217e : lookupName e217 "%217" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) := by
      simp only [e217]
      rw [lookupName_cons_self]
    have hugt218 : evalICmp .ugt (BitVec.ofNat 64 n)
        (BitVec.ofNat 64 (epAt ep n (k + 1))) = 1#1 := by
      refine (evalICmp_ugt_one_iff_toNat _ _).mpr ?_
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := walkCalls sub)
      (env := e217) (s := s2m) (d := "%218") (a := "%2") (b := "%217")
      (pred := .ugt) (w := 64) (x := BitVec.ofNat 64 n)
      (y := BitVec.ofNat 64 (epAt ep n (k + 1))) h2e h217e]
    rw [hugt218]
    rw [denoteCode_nil]
  have hterm207 : execTerm (stateAt e218 s2m) block207.term = .jump s3 := by
    have h218 : evalOperand (stateAt e218 s2m) (.reg "%218") = some (.int 1 (1#1)) := by
      have hl : lookupName (stateAt e218 s2m).env "%218" = some (.int 1 (1#1)) := by
        show lookupName e218 "%218" = some (.int 1 (1#1))
        simp only [e218]
        rw [lookupName_cons_self]
      simp [evalOperand, hl]
    simpa [block207] using execTerm_condbr_one (stateAt e218 s2m)
      (.reg "%218") "220" "219" (1#1) h218 rfl
  have hstep207 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 := by
    have hfind207 : walkCutFunction.findBlock "207" = some block207 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s2) (s' := stateAt e218 s2m) (b := block207)
      (by simpa [block207] using hs2pc) hfind207 hbody207
    rw [h, hterm207]
  have hs3pc : s3.pc = "220" := rfl
  -- block 220
  let e221 : Env := ("%221", .ptr (winA + epAt ep n (k + 1))) :: e218
  let e222 : Env := ("%222", .int 8 (BitVec.ofNat 8 (0x3A : UInt8).toNat)) :: e221
  let e223 : Env := ("%223", .int 1 (1#1)) :: e222
  let s4 : State := { stateAt e223 s3 with
    pc := "225", pre := some (stateAt e223 s3).pc }
  have hbody220 : denoteCode (walkCalls sub) block220.instrs s3 =
      some (stateAt e223 s3) := by
    change denoteCode (walkCalls sub)
        [Instr.gep "%221" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1")
           (LeanLLVM.Operand.reg "%217"),
         Instr.load "%222" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%221"),
         Instr.icmp "%223" (LeanLLVM.IPred.eq) 8 (LeanLLVM.Operand.reg "%222")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x3a#8))]
        (stateAt e218 s3) = some (stateAt e223 s3)
    have h1e : lookupName e218 "%1" = some (.ptr winA) := by
      simp only [e218, e217, e216, e215, e214, e213, e212, e211, e210, e209, e208, e130,
        e134, e133, e132, e131, e118, e127, e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    have h217e : lookupName e218 "%217" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) := by
      simp only [e218, e217]
      w1_peel
    have hpos221 : ((BitVec.ofNat 64 (epAt ep n (k + 1))).signExtend 64).toNat < 2 ^ 63 := by
      rw [show (BitVec.ofNat 64 (epAt ep n (k + 1))).signExtend 64 =
          BitVec.ofNat 64 (epAt ep n (k + 1)) from by simp,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [denoteCode_gep8_reg (calls := walkCalls sub) (env := e218) (s := s3) (d := "%221")
      (base := "%1") (off := "%217") (a := winA)
      (idx := BitVec.ofNat 64 (epAt ep n (k + 1))) h1e h217e hpos221]
    rw [show (BitVec.ofNat 64 (epAt ep n (k + 1))).signExtend 64 =
        BitVec.ofNat 64 (epAt ep n (k + 1)) from by simp,
      w1_lane3_toNat_ofNat64 (by omega : epAt ep n (k + 1) < 2 ^ 64)]
    have hcolonBytePost : readBytes (stateAt e221 s3).mem
        (winA + epAt ep n (k + 1)) 1 = some [0x3A] := by
      have hw : readBytes s3.mem (winA + epAt ep n (k + 1)) 1 =
          readBytes s0.mem (winA + epAt ep n (k + 1)) 1 := by
        show readBytes (writeBytes s0.mem (o + 8 * out.length) w10)
          (winA + epAt ep n (k + 1)) 1 = _
        rw [readBytes_writeBytes_outside s0.mem w10 1
          (winA + epAt ep n (k + 1)) (o + 8 * out.length) (by
            rcases hdisjWin with h | h
            · left; omega
            · right
              rw [show w10.length = 8 from by simp [w10, natToBytes_length]]
              omega)]
      rw [show (stateAt e221 s3).mem = s3.mem from rfl, hw]
      simpa [stateAt] using hcolonByte
    have h221e : lookupName e221 "%221" = some (.ptr (winA + epAt ep n (k + 1))) := by
      simp only [e221]
      rw [lookupName_cons_self]
    rw [denoteCode_load8 (calls := walkCalls sub) (env := e221) (s := s3) (d := "%222")
      (p := "%221") (a := winA + epAt ep n (k + 1)) (b := 0x3A) h221e hcolonBytePost]
    have h222e : lookupName e222 "%222" =
        some (.int 8 (BitVec.ofNat 8 (0x3A : UInt8).toNat)) := by
      simp only [e222]
      rw [lookupName_cons_self]
    have heq223 : evalICmp .eq (BitVec.ofNat 8 (0x3A : UInt8).toNat) (0x3a#8) = 1#1 := by
      refine (evalICmp_eq_one_iff _ _).mpr ?_
      decide
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w (calls := walkCalls sub)
      (env := e222) (s := s3) (d := "%223") (a := "%222") (pred := .eq) (w := 8)
      (x := BitVec.ofNat 8 (0x3A : UInt8).toNat) (c := 0x3a#8) h222e]
    rw [heq223]
    rw [denoteCode_nil]
  have hterm220 : execTerm (stateAt e223 s3) block220.term = .jump s4 := by
    have h223 : evalOperand (stateAt e223 s3) (.reg "%223") = some (.int 1 (1#1)) := by
      have hl : lookupName (stateAt e223 s3).env "%223" = some (.int 1 (1#1)) := by
        show lookupName e223 "%223" = some (.int 1 (1#1))
        simp only [e223]
        rw [lookupName_cons_self]
      simp [evalOperand, hl]
    simpa [block220] using execTerm_condbr_one (stateAt e223 s3)
      (.reg "%223") "225" "224" (1#1) h223 rfl
  have hstep220 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 := by
    have hfind220 : walkCutFunction.findBlock "220" = some block220 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s3) (s' := stateAt e223 s3) (b := block220)
      (by simpa [block220] using hs3pc) hfind220 hbody220
    rw [h, hterm220]
  have hs4pc : s4.pc = "225" := rfl
  -- block 225
  let e226 : Env := ("%226", .int 64 (BitVec.ofNat 64 start <<< 4)) :: e223
  let e227 : Env := ("%227", .int 64 (BitVec.ofNat 64 start <<< 34)) :: e226
  let e228 : Env :=
    ("%228", .int 64 ((BitVec.ofNat 64 start <<< 34) + 0x0000000400000000#64)) :: e227
  let e229 : Env :=
    ("%229", .int 64 ((BitVec.ofNat 64 start <<< 4) |||
      ((BitVec.ofNat 64 start <<< 34) + 0x0000000400000000#64))) :: e228
  let e230 : Env := ("%230", .int 64 x230) :: e229
  let e231 : Env := ("%231", .ptr (o + 8 * (out.length + 1))) :: e230
  let s4m : State := { s4 with mem := writeBytes s4.mem (o + 8 * (out.length + 1)) w5 }
  have mem_after2 : ∀ (m addr : Nat),
      (addr + m ≤ o + 8 * out.length ∨ o + 8 * out.length + 16 ≤ addr) →
      readBytes s4m.mem addr m = readBytes s0.mem addr m := by
    intro m addr hd
    show readBytes (writeBytes (writeBytes s0.mem (o + 8 * out.length) w10)
      (o + 8 * (out.length + 1)) w5) addr m = readBytes s0.mem addr m
    have h1 : readBytes (writeBytes (writeBytes s0.mem (o + 8 * out.length) w10)
        (o + 8 * (out.length + 1)) w5) addr m =
        readBytes (writeBytes s0.mem (o + 8 * out.length) w10) addr m := by
      rw [readBytes_writeBytes_outside (writeBytes s0.mem (o + 8 * out.length) w10) w5 m
        addr (o + 8 * (out.length + 1)) (by
          rcases hd with h | h
          · left; omega
          · right
            rw [show w5.length = 8 from by simp [w5, natToBytes_length]]
            omega)]
    rw [h1]
    rw [readBytes_writeBytes_outside s0.mem w10 m addr (o + 8 * out.length) (by
      rcases hd with h | h
      · left; omega
      · right
        rw [show w10.length = 8 from by simp [w10, natToBytes_length]]
        omega)]
  let e232 : Env := ("%232", .int 64 (BitVec.ofNat 64 (out.length + 2))) :: e231
  let s5 : State := { stateAt e232 s4m with
    pc := "233", pre := some (stateAt e232 s4m).pc }
  have hbody225 : denoteCode (walkCalls sub) block225.instrs s4 =
      some (stateAt e232 s4m) := by
    change denoteCode (walkCalls sub)
        [Instr.binop "%226" (LeanLLVM.BinOp.shl) 64 (LeanLLVM.Operand.reg "%217")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000004#64)),
         Instr.binop "%227" (LeanLLVM.BinOp.shl) 64 (LeanLLVM.Operand.reg "%217")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000022#64)),
         Instr.binop "%228" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%227")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000400000000#64)),
         Instr.binop "%229" (LeanLLVM.BinOp.or) 64 (LeanLLVM.Operand.reg "%226")
           (LeanLLVM.Operand.reg "%228"),
         Instr.binop "%230" (LeanLLVM.BinOp.or) 64 (LeanLLVM.Operand.reg "%229")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000005#64)),
         Instr.gep "%231" (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%35")
           (LeanLLVM.Operand.reg "%119"),
         Instr.store (LeanLLVM.Ty.int 64) (LeanLLVM.Operand.reg "%230")
           (LeanLLVM.Operand.reg "%231"),
         Instr.binop "%232" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%119")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64))]
        (stateAt e223 s4) = some (stateAt e232 s4m)
    have h217e : lookupName e223 "%217" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) := by
      simp only [e223, e222, e221, e218, e217]
      w1_peel
    rw [denoteCode_shl_imm (calls := walkCalls sub) (env := e223) (s := s4) (d := "%226")
      (a := "%217") (x := BitVec.ofNat 64 (epAt ep n (k + 1)))
      (c := 0x0000000000000004#64) h217e]
    rw [show (0x0000000000000004#64 : BitVec 64).toNat = 4 from by decide]
    have h217e2 : lookupName e226 "%217" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) := by
      simp only [e226, e223, e222, e221, e218, e217]
      w1_peel
    rw [denoteCode_shl_imm (calls := walkCalls sub) (env := e226) (s := s4) (d := "%227")
      (a := "%217") (x := BitVec.ofNat 64 (epAt ep n (k + 1)))
      (c := 0x0000000000000022#64) h217e2]
    rw [show (0x0000000000000022#64 : BitVec 64).toNat = 34 from by decide]
    have h227e : lookupName e227 "%227" =
        some (.int 64 (BitVec.ofNat 64 start <<< 34)) := by
      simp only [e227]
      rw [lookupName_cons_self]
    rw [denoteCode_add_imm (calls := walkCalls sub) (env := e227) (s := s4) (d := "%228")
      (a := "%227") (x := BitVec.ofNat 64 start <<< 34)
      (c := 0x0000000400000000#64) h227e]
    have h226e : lookupName e228 "%226" =
        some (.int 64 (BitVec.ofNat 64 start <<< 4)) := by
      simp only [e228, e227, e226]
      w1_peel
    have h228e : lookupName e228 "%228" =
        some (.int 64 ((BitVec.ofNat 64 start <<< 34) + 0x0000000400000000#64)) := by
      simp only [e228]
      rw [lookupName_cons_self]
    rw [denoteCode_or_reg (calls := walkCalls sub) (env := e228) (s := s4) (d := "%229")
      (a := "%226") (b := "%228") (x := BitVec.ofNat 64 start <<< 4)
      (y := (BitVec.ofNat 64 start <<< 34) + 0x0000000400000000#64) h226e h228e]
    have h229e : lookupName e229 "%229" =
        some (.int 64 ((BitVec.ofNat 64 start <<< 4) |||
          ((BitVec.ofNat 64 start <<< 34) + 0x0000000400000000#64))) := by
      simp only [e229]
      rw [lookupName_cons_self]
    rw [denoteCode_or_imm (calls := walkCalls sub) (env := e229) (s := s4) (d := "%230")
      (a := "%229") (x := (BitVec.ofNat 64 start <<< 4) |||
        ((BitVec.ofNat 64 start <<< 34) + 0x0000000400000000#64))
      (c := 0x0000000000000005#64) h229e]
    have h35e : lookupName e230 "%35" = some (.ptr (o + 8)) := by
      simp only [e230, e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215,
        e214, e213, e212, e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127,
        e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    have h119e : lookupName e230 "%119" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
      simp only [e230, e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215,
        e214, e213, e212, e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127,
        e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    rw [w1_lane3_denoteCode_gep64_reg (calls := walkCalls sub) (env := e230) (s := s4)
      (d := "%231") (base := "%35") (off := "%119") (a := o + 8)
      (idx := BitVec.ofNat 64 out.length) h35e h119e hpos213]
    rw [show (BitVec.ofNat 64 out.length).toNat = out.length from
      w1_lane3_toNat_ofNat64 (by omega : out.length < 2 ^ 64)]
    rw [show o + 8 + out.length * 8 = o + 8 * (out.length + 1) by omega]
    have h230e : lookupName e231 "%230" = some (.int 64 x230) := by
      simp only [e231, e230]
      w1_peel
    have h231e : lookupName e231 "%231" = some (.ptr (o + 8 * (out.length + 1))) := by
      simp only [e231]
      rw [lookupName_cons_self]
    rw [denoteCode_store64 (calls := walkCalls sub) (env := e231) (s := s4) (v := "%230")
      (p := "%231") (x := x230) (a := o + 8 * (out.length + 1)) h230e h231e]
    rw [hx230]
    change denoteCode (walkCalls sub)
        [Instr.binop "%232" (LeanLLVM.BinOp.add) 64 (LeanLLVM.Operand.reg "%119")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000002#64))]
        (stateAt e231 s4m) = some (stateAt e232 s4m)
    have h119e2 : lookupName e231 "%119" =
        some (.int 64 (BitVec.ofNat 64 out.length)) := by
      simp only [e231, e230, e229, e228, e227, e226, e223, e222, e221, e218, e217, e216,
        e215, e214, e213, e212, e211, e210, e209, e208, e130, e134, e133, e132, e131, e118,
        e127, e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    rw [denoteCode_add_imm (calls := walkCalls sub) (env := e231) (s := s4m) (d := "%232")
      (a := "%119") (x := BitVec.ofNat 64 out.length)
      (c := 0x0000000000000002#64) h119e2]
    rw [show (BitVec.ofNat 64 out.length + 0x0000000000000002#64 : BitVec 64) =
        BitVec.ofNat 64 (out.length + 2) from by rw [BitVec.ofNat_add_ofNat]]
    rw [denoteCode_nil]
  have hterm225 : execTerm (stateAt e232 s4m) block225.term = .jump s5 := by
    show execTerm (stateAt e232 s4m) (.br "233") = .jump s5
    rfl
  have hstep225 : LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 := by
    have hfind225 : walkCutFunction.findBlock "225" = some block225 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s4) (s' := stateAt e232 s4m) (b := block225)
      (by simpa [block225] using hs4pc) hfind225 hbody225
    rw [h, hterm225]
  have hs5pc : s5.pc = "233" := rfl
  -- block 233
  let vs233 : List (String × Value) :=
    [("%234", .int 64 (BitVec.ofNat 64 (out.length + 2))),
     ("%235", .int 8 (BitVec.ofNat 8 0)),
     ("%236", .int 32 (BitVec.ofNat 32 sp)),
     ("%237", .int 64 (BitVec.ofNat 64 (k + 2)))]
  let specs233 : List PhiSpec :=
    [{ dst := "%234", ty := LeanLLVM.Ty.int 64,
       incoming := [("225", .reg "%232"), ("335", .reg "%342"), ("244", .reg "%92")] },
     { dst := "%235", ty := LeanLLVM.Ty.int 8,
       incoming := [("225", .imm (.int 8 0x00#8)), ("335", .reg "%282"),
                    ("244", .imm (.int 8 0x01#8))] },
     { dst := "%236", ty := LeanLLVM.Ty.int 32,
       incoming := [("225", .reg "%121"), ("335", .reg "%283"), ("244", .reg "%245")] },
     { dst := "%237", ty := LeanLLVM.Ty.int 64,
       incoming := [("225", .reg "%214"), ("335", .reg "%293"), ("244", .reg "%48")] }]
  let rest233 : List Instr :=
    [Instr.binop "%238" (LeanLLVM.BinOp.add) 64 (.reg "%237")
       (.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
     Instr.gep "%239" (LeanLLVM.Ty.int 32) (.reg "%3") (.reg "%237"),
     Instr.load "%240" (LeanLLVM.Ty.int 32) (.reg "%239"),
     Instr.zext "%241" 32 64 (.reg "%240"),
     Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64 (.reg "%2") (.reg "%241")]
  let e233phi : Env := runCells vs233 e232
  let e238 : Env := ("%238", .int 64 (BitVec.ofNat 64 (k + 3))) :: e233phi
  let e239 : Env := ("%239", .ptr (epA + (k + 2) * 4)) :: e238
  let e240 : Env := ("%240", .int 32 (BitVec.ofNat 32 (epAt ep n (k + 2)))) :: e239
  let e241 : Env := ("%241", .int 64 (BitVec.ofNat 64 (epAt ep n (k + 2)))) :: e240
  let e242 : Env := ("%242", .int 1 (1#1)) :: e241
  let s6 : State := { stateAt e242 s5 with
    pc := "45", pre := some (stateAt e242 s5).pc }
  have hpre5 : s5.pre = some "225" := rfl
  have hpre5' : (stateAt e232 s5).pre = some "225" := by simpa [stateAt] using hpre5
  have h234ev : evalOperand s5 (.reg "%232") =
      some (.int 64 (BitVec.ofNat 64 (out.length + 2))) := by
    have hl : lookupName s5.env "%232" =
        some (.int 64 (BitVec.ofNat 64 (out.length + 2))) := by
      show lookupName e232 "%232" = some (.int 64 (BitVec.ofNat 64 (out.length + 2)))
      simp only [e232]
      rw [lookupName_cons_self]
    simp [evalOperand, hl]
  have h235ev : evalOperand s5 (.imm (.int 8 0x00#8)) =
      some (.int 8 (BitVec.ofNat 8 0)) := by
    simp [evalOperand, Const.toValue]
  have h236ev : evalOperand s5 (.reg "%121") =
      some (.int 32 (BitVec.ofNat 32 sp)) := by
    have hl : lookupName s5.env "%121" = some (.int 32 (BitVec.ofNat 32 sp)) := by
      show lookupName e232 "%121" = some (.int 32 (BitVec.ofNat 32 sp))
      simp only [e232, e231, e230, e229, e228, e227, e226, e223, e222, e221, e218, e217,
        e216, e215, e214, e213, e212, e211, e210, e209, e208, e130, e134, e133, e132, e131,
        e118, e127, e126, e125, e124, e123, e118phi, vs118, runCells]
      w1_peel
    simp [evalOperand, hl]
  have h237ev : evalOperand s5 (.reg "%214") =
      some (.int 64 (BitVec.ofNat 64 (k + 2))) := by
    have hl : lookupName s5.env "%214" = some (.int 64 (BitVec.ofNat 64 (k + 2))) := by
      show lookupName e232 "%214" = some (.int 64 (BitVec.ofNat 64 (k + 2)))
      simp only [e232, e231, e230, e229, e228, e227, e226, e223, e222, e221, e218, e217,
        e216, e215, e214]
      w1_peel
    simp [evalOperand, hl]
  have hsel233 : PhiSelects s5 "225" specs233 vs233 := by
    refine PhiSelects.cons (op := .reg "%232") (by decide) h234ev ?_
    refine PhiSelects.cons (op := .imm (.int 8 0x00#8)) (by decide) h235ev ?_
    refine PhiSelects.cons (op := .reg "%121") (by decide) h236ev ?_
    refine PhiSelects.cons (op := .reg "%214") (by decide) h237ev ?_
    exact PhiSelects.nil
  have hrest233 : startsWithPhi rest233 = false := by decide
  have hpos238 : ((BitVec.ofNat 64 (k + 2)).signExtend 64).toNat < 2 ^ 63 := by
    rw [show (BitVec.ofNat 64 (k + 2)).signExtend 64 = BitVec.ofNat 64 (k + 2) from by simp,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbody233 : denoteCode (walkCalls sub) block233.instrs s5 =
      some (stateAt e242 s5) := by
    change denoteCode (walkCalls sub) block233.instrs (stateAt e232 s5) =
      some (stateAt e242 s5)
    rw [show block233.instrs = specs233.map PhiSpec.instr ++ rest233 from rfl]
    rw [denoteCode_phiRun hpre5' hsel233 hrest233]
    rw [stateAt_bindAll_runCells]
    change denoteCode (walkCalls sub) rest233
        (stateAt e233phi s5) = some (stateAt e242 s5)
    have h237e : lookupName e233phi "%237" =
        some (.int 64 (BitVec.ofNat 64 (k + 2))) := by
      simp only [e233phi, vs233, runCells]
      w1_peel
    rw [denoteCode_add_imm (calls := walkCalls sub) (env := e233phi) (s := s5) (d := "%238")
      (a := "%237") (x := BitVec.ofNat 64 (k + 2))
      (c := 0x0000000000000001#64) h237e]
    rw [show (BitVec.ofNat 64 (k + 2) + 0x0000000000000001#64 : BitVec 64) =
        BitVec.ofNat 64 (k + 3) from by
      rw [BitVec.ofNat_add_ofNat, show k + 2 + 1 = k + 3 by omega]]
    have h3e : lookupName e238 "%3" = some (.ptr epA) := by
      simp only [e238, e233phi, vs233, runCells, e232, e231, e230, e229, e228, e227, e226,
        e223, e222, e221, e218, e217, e216, e215, e214, e213, e212, e211, e210, e209, e208,
        e130, e134, e133, e132, e131, e118, e127, e126, e125, e124, e123, e118phi, vs118]
      w1_peel
    have h237e2 : lookupName e238 "%237" =
        some (.int 64 (BitVec.ofNat 64 (k + 2))) := by
      simp only [e238, e233phi, vs233, runCells]
      w1_peel
    rw [firstCuts_denoteCode_gep32_reg (calls := walkCalls sub) (env := e238) (s := s5)
      (d := "%239") (base := "%3") (off := "%237") (a := epA)
      (idx := BitVec.ofNat 64 (k + 2)) h3e h237e2 hpos238]
    rw [show (BitVec.ofNat 64 (k + 2)).signExtend 64 = BitVec.ofNat 64 (k + 2) from by simp,
      w1_lane3_toNat_ofNat64 (by omega : k + 2 < 2 ^ 64)]
    have hread240 : readBytes (stateAt e239 s5).mem (epA + (k + 2) * 4) 4 =
        some (natToBytes (BitVec.ofNat 32 (epAt ep n (k + 2))).toNat 4) := by
      rw [show (BitVec.ofNat 32 (epAt ep n (k + 2))).toNat = epAt ep n (k + 2) from by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext32]]
      rw [show (stateAt e239 s5).mem = s4m.mem from rfl]
      rw [mem_after2 4 (epA + (k + 2) * 4) (by
        rcases hdisjEp with h | h
        · left; omega
        · right; omega)]
      simpa [stateAt] using hsim.hepMem (k + 2) hk2le
    have h239e : lookupName e239 "%239" = some (.ptr (epA + (k + 2) * 4)) := by
      simp only [e239]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := walkCalls sub)
      (env := e239) (s := s5) (d := "%240") (p := "%239") (a := epA + (k + 2) * 4)
      (v := BitVec.ofNat 32 (epAt ep n (k + 2))) h239e hread240]
    have h240e : lookupName e240 "%240" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 2)))) := by
      simp only [e240]
      rw [lookupName_cons_self]
    rw [denoteCode_zext (calls := walkCalls sub) (env := e240) (s := s5) (d := "%241")
      (v := "%240") (wIn := 32) (wOut := 64)
      (x := BitVec.ofNat 32 (epAt ep n (k + 2))) h240e]
    rw [show (BitVec.ofNat 32 (epAt ep n (k + 2))).toNat = epAt ep n (k + 2) from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext32]]
    have h2e : lookupName e241 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
      simp only [e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230, e229,
        e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212, e211,
        e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124, e123,
        e118phi, vs118]
      w1_peel
    have h241e : lookupName e241 "%241" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 2)))) := by
      simp only [e241]
      rw [lookupName_cons_self]
    have hugt242 : evalICmp .ugt (BitVec.ofNat 64 n)
        (BitVec.ofNat 64 (epAt ep n (k + 2))) = 1#1 := by
      refine (evalICmp_ugt_one_iff_toNat _ _).mpr ?_
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := walkCalls sub)
      (env := e241) (s := s5) (d := "%242") (a := "%2") (b := "%241")
      (pred := .ugt) (w := 64) (x := BitVec.ofNat 64 n)
      (y := BitVec.ofNat 64 (epAt ep n (k + 2))) h2e h241e]
    rw [hugt242]
    rw [denoteCode_nil]
  have hterm233 : execTerm (stateAt e242 s5) block233.term = .jump s6 := by
    have h242 : evalOperand (stateAt e242 s5) (.reg "%242") = some (.int 1 (1#1)) := by
      have hl : lookupName (stateAt e242 s5).env "%242" = some (.int 1 (1#1)) := by
        show lookupName e242 "%242" = some (.int 1 (1#1))
        simp only [e242]
        rw [lookupName_cons_self]
      simp [evalOperand, hl]
    simpa [block233] using execTerm_condbr_one (stateAt e242 s5)
      (.reg "%242") "45" "43" (1#1) h242 rfl
  have hstep233 : LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6 := by
    have hfind233 : walkCutFunction.findBlock "233" = some block233 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s5) (s' := stateAt e242 s5) (b := block233)
      (by simpa [block233] using hs5pc) hfind233 hbody233
    rw [h, hterm233]
  have hs6pc : s6.pc = "45" := rfl
  have hs6pre : s6.pre = some "233" := rfl
  -- the model's two steps
  have hmodel1 : LeanLLVM.Refinement.step l bs ep xp hi n .keyBody
      ⟨k, sp, frame, stk, p, out⟩ =
      .cont .expectColon ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩ := by
    have h := step_keyBody_cont l bs ep xp hi n k sp frame stk p out
      (by rw [hclose]; exact hcloseLt) (by rw [hclose]; exact hwalk)
    rw [hclose] at h
    exact h
  have hmodel2 : LeanLLVM.Refinement.step l bs ep xp hi n .expectColon
      ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩ =
      .cont .value ⟨k + 2, sp, frame, stk, epAt ep n (k + 1),
        recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
          recWord 10 p (close + 1) :: out⟩ := by
    have h := step_expectColon l bs ep xp hi n (k + 1) sp frame stk p
      (recWord 10 p (close + 1) :: out) hcolonAtB
    rw [show k + 1 + 1 = k + 2 from by omega] at h
    exact h
  -- the record buffer
  have hbuf1 : RecordsAt (writeBytes s0.mem (o + 8 * out.length) w10) o
      (out.reverse ++ [recWord 10 p (close + 1)]) := by
    have h := RecordsAt_append s0.mem o out.reverse (recWord 10 p (close + 1)) hsim.hbuf
    simpa [List.length_reverse, w10, stateAt] using h
  have hbuf2 : RecordsAt
      (writeBytes (writeBytes s0.mem (o + 8 * out.length) w10)
        (o + 8 * (out.length + 1)) w5) o
      ((out.reverse ++ [recWord 10 p (close + 1)]) ++
        [recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1)]) := by
    have h := RecordsAt_append (writeBytes s0.mem (o + 8 * out.length) w10) o
      (out.reverse ++ [recWord 10 p (close + 1)])
      (recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1)) hbuf1
    simpa [List.length_append, List.length_reverse, w5, stateAt] using h
  refine ⟨s1, s2, s3, s4, s5, s6, hstep118, hstep130, hstep207, hstep220, hstep225,
    hstep233, hs1pc, hs2pc, hs3pc, hs4pc, hs5pc, hs6pc, hs6pre, hmodel1, hmodel2, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show lookupName e242 "%2" = some (.int 64 (BitVec.ofNat 64 n))
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230,
      e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212,
      e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124,
      e123, e118phi, vs118]
    w1_peel
  · show lookupName e242 "%3" = some (.ptr epA)
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230,
      e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212,
      e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124,
      e123, e118phi, vs118]
    w1_peel
  · intro j hj
    have hd : (epA + j * 4) + 4 ≤ o + 8 * out.length ∨
        o + 8 * out.length + 16 ≤ epA + j * 4 := by
      rcases hdisjEp with h | h
      · left; omega
      · right; omega
    rw [show s6.mem = s4m.mem from rfl]
    rw [mem_after2 4 (epA + j * 4) hd]
    simpa [stateAt] using hsim.hepMem j hj
  · show lookupName e242 "%19" = some (.ptr xslot)
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230,
      e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212,
      e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124,
      e123, e118phi, vs118]
    w1_peel
  · show lookupName e242 "%5" = some (.int 64 (BitVec.ofNat 64 nxp))
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230,
      e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212,
      e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124,
      e123, e118phi, vs118]
    w1_peel
  · have hd : xslot + 8 ≤ o + 8 * out.length ∨
        o + 8 * out.length + 16 ≤ xslot := hdisjX
    rw [show s6.mem = s4m.mem from rfl]
    rw [mem_after2 8 xslot hd]
    simpa [stateAt] using hsim.hxjMem
  · show lookupName e242 "%9" = some (.ptr o)
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230,
      e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212,
      e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124,
      e123, e118phi, vs118]
    w1_peel
  · show lookupName e242 "%234" =
      some (.int 64 (BitVec.ofNat 64
        (recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
          recWord 10 p (close + 1) :: out).length))
    rw [show (recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
        recWord 10 p (close + 1) :: out).length = out.length + 2 from by
      simp only [List.length_cons]]
    show lookupName e242 "%234" = some (.int 64 (BitVec.ofNat 64 (out.length + 2)))
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells]
    w1_peel
  · show RecordsAt s6.mem o
      ((recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
        recWord 10 p (close + 1) :: out).reverse)
    rw [show (recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
        recWord 10 p (close + 1) :: out).reverse =
        (out.reverse ++ [recWord 10 p (close + 1)]) ++
          [recWord 5 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1)] from by simp]
    show RecordsAt (writeBytes (writeBytes s0.mem (o + 8 * out.length) w10)
      (o + 8 * (out.length + 1)) w5) o _
    exact hbuf2
  · show lookupName e242 "%1" = some (.ptr winA)
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230,
      e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212,
      e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124,
      e123, e118phi, vs118]
    w1_peel
  · show lookupName e242 "%20" = some (.ptr stkA)
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells, e232, e231, e230,
      e229, e228, e227, e226, e223, e222, e221, e218, e217, e216, e215, e214, e213, e212,
      e211, e210, e209, e208, e130, e134, e133, e132, e131, e118, e127, e126, e125, e124,
      e123, e118phi, vs118]
    w1_peel
  · intro j hj
    have hj' : j + 1 < sp := hj
    have hd : (stkA + (sp - 2 - j)) + 1 ≤ o + 8 * out.length ∨
        o + 8 * out.length + 16 ≤ stkA + (sp - 2 - j) := by
      rcases hdisjStk with h | h
      · left; omega
      · right; omega
    rw [show s6.mem = s4m.mem from rfl]
    change readBytes s4m.mem (stkA + (sp - 2 - j)) 1 =
      some (natToBytes (stk.getD j 0) 1)
    rw [mem_after2 1 (stkA + (sp - 2 - j)) hd]
    simpa [stateAt] using hsim.hstk j hj
  · show lookupName e242 "%235" = some (.int 8 (BitVec.ofNat 8 0))
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells]
    w1_peel
  · show lookupName e242 "%236" = some (.int 32 (BitVec.ofNat 32 sp))
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells]
    w1_peel
  · show lookupName e242 "%237" = some (.int 64 (BitVec.ofNat 64 (k + 2)))
    simp only [e242, e241, e240, e239, e238, e233phi, vs233, runCells]
    w1_peel
  · show lookupName e242 "%238" = some (.int 64 (BitVec.ofNat 64 (k + 3)))
    simp only [e242, e241, e240, e239, e238]
    w1_peel
  · show lookupName e242 "%240" =
      some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 2))))
    simp only [e242, e241, e240]
    w1_peel
  · show lookupName e242 "%241" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 2))))
    simp only [e242, e241]
    w1_peel
/-! ### The concrete key-body instance -/
/-- **The object close.**  A `}` at the entry index writes its record word and
pops the stack: directly at depth one, and through the pop block above it. -/
theorem afterValue_closeObj
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "198")
    (hk : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (hsp : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (hfrm : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hspos : 0 < sp)
    (hsp32 : sp < 2 ^ 32)
    (hframe : frame = 0)
    (hnlt : n < 2 ^ 30)
    (hklt : k < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hclose : epAt ep n k < n)
    (hclose32 : epAt ep n k < 2 ^ 32)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x7D])
    (hatB : atB bs (epAt ep n k) = 0x7D)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStk : stkA + sp ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA) :
    ∃ s1 s2 s3 s4 s5 s6,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s4 = .jump s5 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s5 = .jump s6 ∧
      s1.pc = "292" ∧ s2.pc = "299" ∧ s3.pc = "303" ∧
      s4.pc = "304" ∧ s5.pc = "258" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, p, out⟩ =
        .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .closeObj
        ⟨k + 1, sp, frame, stk, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
        .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
      ((sp = 1 ∧ s6.pc = "280" ∧ s6.pre = some "258" ∧
          WalkSim s6 n ep epA xslot xj nxp
            ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
              recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩
            o "%259" winA stkA ∧
          lookupName s6.env "%261" =
            some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
          lookupName s6.env "%262" =
            some (.int 32 (BitVec.ofNat 32 (sp - 1)))) ∨
        (sp ≠ 1 ∧ s6.pc = "264" ∧ s6.pre = some "258" ∧ ∃ s7,
          LeanLLVM.step (walkCalls sub) walkCutFunction s6 = .jump s7 ∧
          s7.pc = "280" ∧ s7.pre = some "264" ∧
          WalkSim s7 n ep epA xslot xj nxp
            ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
              recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩
            o "%259" winA stkA ∧
          lookupName s7.env "%261" =
            some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
          lookupName s7.env "%262" =
            some (.int 32 (BitVec.ofNat 32 (sp - 1))) ∧
          lookupName s7.env "%268" =
            some (.int 8 (BitVec.ofNat 8 (stk.headD 0))))) := by
  by_cases hsp1 : sp = 1
  · exact afterValueClose_close_direct sub env s0 l bs ep xp hi k sp frame stk p n out
      epA xslot xj nxp o winA stkA hpc hpre hk hsp hfrm hspos hsp32 hframe hnlt hklt
      hcountlt hclose hclose32 hbyte hatB hdisjEp hdisjX hdisjStk hsim hsp1
  · exact afterValueClose_close_pop sub env s0 l bs ep xp hi k sp frame stk p n out
      epA xslot xj nxp o winA stkA hpc hpre hk hsp hfrm hspos hsp32 hframe hnlt hklt
      hcountlt hclose hclose32 hbyte hatB hdisjEp hdisjX hdisjStk hsim hsp1


/-! ### The byte algebra the count and error stores need -/

/-- `natToBytes` at `n` bytes depends only on the low `256 ^ n` bits. -/
theorem w1_lane5_natToBytes_mod_pow (v : Nat) :
    ∀ n, natToBytes (v % 256 ^ n) n = natToBytes v n
  | 0 => rfl
  | n + 1 => by
      have hpow : 256 ^ (n + 1) = 256 * 256 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      simp only [natToBytes]
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
        w1_lane5_natToBytes_mod_pow (v / 256) n]

/-- An eight-byte word is its value modulo `2 ^ 64`. -/
theorem w1_lane5_natToBytes_mod_two_pow (v : Nat) :
    natToBytes (v % 2 ^ 64) 8 = natToBytes v 8 := by
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [← h256]
  exact w1_lane5_natToBytes_mod_pow v 8

/-! ### Frame survival across the four header stores -/

/-- A write disjoint from the record buffer leaves `RecordsAt` unchanged. -/
theorem w1_lane5_RecordsAt_write (m : Mem) (o : Nat) (ws : List UInt64)
    (addr : Nat) (bs : List UInt8) (h : RecordsAt m o ws)
    (hdisj : o + 8 * ws.length ≤ addr ∨ addr + bs.length ≤ o) :
    RecordsAt (writeBytes m addr bs) o ws := by
  intro j hj
  have hm := h j hj
  have hout : o + 8 * j + 8 ≤ addr ∨ addr + bs.length ≤ o + 8 * j := by
    rcases hdisj with h | h
    · left; omega
    · right; omega
  rw [readBytes_writeBytes_outside m bs 8 (o + 8 * j) addr hout]
  exact hm

/-! ### The `icmp ugt` the accept branch reads -/

/-- `icmp ugt` at two 64-bit naturals is clear when the order fails. -/
theorem w1_lane5_evalICmp_ugt_ofNat_eq_zero {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : ¬ b < a) :
    evalICmp .ugt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 0 := by
  simp only [evalICmp, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, decide_eq_false h]
  rfl

/-! ### A two-argument void call and the two callees block 578 and 579 use -/

/-- The `memset` block 578 issues: sixteen zero bytes at the error slot. -/
theorem w1_lane5_step_callVoid_memset (sub : Calls) (env : Env) (s : State)
    (p : String) {a : Nat} (hp : lookupName env p = some (.ptr a)) :
    evalInstr (walkCalls sub) (stateAt env s)
      (.callVoid "llvm.memset.p0.i64"
        [(Ty.ptr, .reg p), (Ty.int 8, .imm (.int 8 (0x00#8))),
         (Ty.int 64, .imm (.int 64 (0x10#64))),
         (Ty.int 1, .imm (.int 1 (0x0#1)))]) =
      some (stateAt env { s with
        mem := writeBytes s.mem a (List.replicate 16 (0 : UInt8)) }) := by
  have hpv : evalOperand (stateAt env s) (.reg p) = some (.ptr a) :=
    LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp
  have hargs : evalOperands (stateAt env s)
      [(Ty.ptr, .reg p), (Ty.int 8, .imm (.int 8 (0x00#8))),
       (Ty.int 64, .imm (.int 64 (0x10#64))),
       (Ty.int 1, .imm (.int 1 (0x0#1)))] =
      some [.ptr a, .int 8 (0x00#8), .int 64 (0x10#64), .int 1 (0x0#1)] := by
    simp [evalOperands, hpv, LeanLLVM.Refinement.BlockEval.evalOperand_lit_of]
  have hc : walkCalls sub "llvm.memset.p0.i64"
      [.ptr a, .int 8 (0x00#8), .int 64 (0x10#64), .int 1 (0x0#1)]
      (stateAt env s).mem (stateAt env s).next =
      some ({ ret := .int 1 0, mem := writeBytes (stateAt env s).mem a (List.replicate 16 (0 : UInt8)), next := (stateAt env s).next } : CallOutcome) := by
    simp [walkCalls]
  simp only [evalInstr, hargs, hc]
  simp [stateAt]

/-- A `lifetime.end` marker writes nothing. -/
theorem w1_lane5_step_lifetime_end (sub : Calls) (env : Env) (s : State)
    (p : String) {a : Nat} {c : BitVec 64}
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr (walkCalls sub) (stateAt env s)
      (.callVoid "llvm.lifetime.end.p0"
        [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, .reg p)]) =
      some (stateAt env s) := by
  have hpv : evalOperand (stateAt env s) (.reg p) = some (.ptr a) :=
    LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp
  have hargs : evalOperands (stateAt env s)
      [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, .reg p)] =
      some [.int 64 c, .ptr a] := by
    simp [evalOperands, hpv, LeanLLVM.Refinement.BlockEval.evalOperand_lit_of]
  have hc : walkCalls sub "llvm.lifetime.end.p0" [.int 64 c, .ptr a]
      (stateAt env s).mem (stateAt env s).next =
      some ({ ret := .int 1 0, mem := (stateAt env s).mem, next := (stateAt env s).next } : CallOutcome) := by
    simp [walkCalls]
  simp only [evalInstr, hargs, hc]

theorem w1_lane5_denoteCode_callVoid_memset (sub : Calls) (env : Env) (s : State)
    (p : String) {a : Nat} (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode (walkCalls sub)
        (.callVoid "llvm.memset.p0.i64"
          [(Ty.ptr, .reg p), (Ty.int 8, .imm (.int 8 (0x00#8))),
           (Ty.int 64, .imm (.int 64 (0x10#64))),
           (Ty.int 1, .imm (.int 1 (0x0#1)))] :: is) (stateAt env s) =
      denoteCode (walkCalls sub) is
        (stateAt env { s with
          mem := writeBytes s.mem a (List.replicate 16 (0 : UInt8)) }) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _
    (w1_lane5_step_callVoid_memset sub env s p hp)]

theorem w1_lane5_denoteCode_lifetime_end (sub : Calls) (env : Env) (s : State)
    (p : String) {a : Nat} {c : BitVec 64}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode (walkCalls sub)
        (.callVoid "llvm.lifetime.end.p0"
          [(Ty.int 64, .imm (.int 64 c)), (Ty.ptr, .reg p)] :: is) (stateAt env s) =
      denoteCode (walkCalls sub) is (stateAt env s) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _
    (w1_lane5_step_lifetime_end sub env s p hp)]

/-- `store i64 <x>, ptr %p`. -/
theorem w1_lane5_step_store64_imm (calls : Calls) (env : Env) (s : State)
    (x : BitVec 64) (p : String) {a : Nat}
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s)
      (.store (.int 64) (.imm (.int 64 x)) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
  have hpv : evalOperand (stateAt env s) (.reg p) = some (.ptr a) :=
    LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp
  have hval : evalOperand (stateAt env s) (.imm (.int 64 x)) = some (.int 64 x) :=
    LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt env s) 64 x
  have hs : storeValue (stateAt env s) (.int 64) (.int 64 x) a =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
    simp [storeValue, stateAt]
  simp only [evalInstr, hval, hpv, hs]

theorem w1_lane5_denoteCode_store64_imm (calls : Calls) (env : Env) (s : State)
    (x : BitVec 64) (p : String) {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (.imm (.int 64 x)) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
  rw [LeanLLVM.Refinement.BlockEval.denoteCode_cons_of _ _ _ _ _
    (w1_lane5_step_store64_imm calls env s x p hp)]

/-- The accept tail shared by the direct and the re-entry cutpoint: from a state
at `286` whose `%281`, `%284` and `%285` are the phi run's values, the walk
takes `286 -> 578 -> 579 -> ret 0`, writing the three counts and zeroing the
error slot, while the record buffer survives every header store. -/
theorem w1_lane5_accept_tail
    (sub : Calls) (s : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA cslot rslot oslot errA : Nat)
    (a21 a22 : Nat) (countReg : String)
    (hpc : s.pc = "286")
    (h281 : lookupName s.env "%281" = some (.int 64 (BitVec.ofNat 64 out.length)))
    (h284 : lookupName s.env "%284" = some (.int 64 (BitVec.ofNat 64 k)))
    (h285 : lookupName s.env "%285" = some (.int 1 (1 : BitVec 1)))
    (hsp0 : sp = 0)
    (hkle : k ≤ ep.length)
    (hklt : k < 2 ^ 63)
    (hnext : n ≤ epAt ep n k)
    (hnext32 : epAt ep n k < 2 ^ 32)
    (hc : lookupName s.env "%10" = some (.ptr cslot))
    (hr : lookupName s.env "%11" = some (.ptr rslot))
    (ho : lookupName s.env "%12" = some (.ptr oslot))
    (he : lookupName s.env "%13" = some (.ptr errA))
    (h21 : lookupName s.env "%21" = some (.ptr a21))
    (h22 : lookupName s.env "%22" = some (.ptr a22))
    (hdisjC : o + 8 * out.length ≤ cslot ∨ cslot + 8 ≤ o)
    (hdisjR : o + 8 * out.length ≤ rslot ∨ rslot + 8 ≤ o)
    (hdisjO : o + 8 * out.length ≤ oslot ∨ oslot + 8 ≤ o)
    (hdisjE : o + 8 * out.length ≤ errA ∨ errA + 16 ≤ o)
    (hdisjCR : cslot + 8 ≤ rslot ∨ rslot + 8 ≤ cslot)
    (hdisjCO : cslot + 8 ≤ oslot ∨ oslot + 8 ≤ cslot)
    (hdisjCE : cslot + 8 ≤ errA ∨ errA + 16 ≤ cslot)
    (hdisjRO : rslot + 8 ≤ oslot ∨ oslot + 8 ≤ rslot)
    (hdisjRE : rslot + 8 ≤ errA ∨ errA + 16 ≤ rslot)
    (hdisjOE : oslot + 8 ≤ errA ∨ errA + 16 ≤ oslot)
    (hsim : WalkSim s n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o countReg winA stkA) :
    ∃ s2 s3 s4,
      LeanLLVM.step (walkCalls sub) walkCutFunction s = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
        .ret (some (.int 32 (BitVec.ofNat 32 0))) s4 ∧
      s2.pc = "578" ∧ s3.pc = "579" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, p, out⟩ = .halt (.ok out.reverse) ∧
      readBytes s4.mem cslot 8 = some (natToBytes out.length 8) ∧
      readBytes s4.mem rslot 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem oslot 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem errA 16 = some (List.replicate 16 0) ∧
      RecordsAt s4.mem o out.reverse := by
  let e0 : Env := s.env
  have hs : stateAt e0 s = s := rfl
  let e1 : Env := ("%287", .ptr (epA + k * 4)) :: e0
  let e2 : Env := ("%288", .int 32 (BitVec.ofNat 32 (epAt ep n k))) :: e1
  let e3 : Env := ("%289", .int 64 (BitVec.ofNat 64 (epAt ep n k))) :: e2
  let e4 : Env := ("%290", .int 1 0) :: e3
  let C : List UInt8 := natToBytes out.length 8
  let R : List UInt8 := natToBytes 0 8
  let O : List UInt8 := natToBytes 0 8
  let Z : List UInt8 := List.replicate 16 (0 : UInt8)
  have hse : (BitVec.ofNat 64 k).signExtend 64 = BitVec.ofNat 64 k := by simp
  have h287val : ((BitVec.ofNat 64 k).signExtend 64).toNat = k := by
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h287pos : ((BitVec.ofNat 64 k).signExtend 64).toNat < 2 ^ 63 := by
    rw [h287val]; exact hklt
  have hvload : readBytes s.mem (epA + k * 4) 4 =
      some (natToBytes (BitVec.ofNat 32 (epAt ep n k)).toNat 4) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext32]
    exact hsim.hepMem k hkle
  have h290eq : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 (epAt ep n k)) = 0 := by
    refine w1_lane5_evalICmp_ugt_ofNat_eq_zero ?_ ?_ ?_
    · omega
    · omega
    · omega
  have hbody286 : denoteCode (walkCalls sub) block286.instrs (stateAt e0 s) =
      some (stateAt e4 s) := by
    show denoteCode (walkCalls sub)
        [Instr.gep "%287" (.int 32) (.reg "%3") (.reg "%284"),
         Instr.load "%288" (.int 32) (.reg "%287"),
         Instr.zext "%289" 32 64 (.reg "%288"),
         Instr.icmp "%290" .ugt 64 (.reg "%2") (.reg "%289")] (stateAt e0 s) =
      some (stateAt e4 s)
    rw [firstCuts_denoteCode_gep32_reg (calls := walkCalls sub) (env := e0) (s := s)
      (d := "%287") (base := "%3") (off := "%284") (a := epA)
      (idx := BitVec.ofNat 64 k) hsim.hep h284 h287pos
      (is := [Instr.load "%288" (.int 32) (.reg "%287"),
              Instr.zext "%289" 32 64 (.reg "%288"),
              Instr.icmp "%290" .ugt 64 (.reg "%2") (.reg "%289")])]
    rw [h287val]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := walkCalls sub)
      (env := ("%287", .ptr (epA + k * 4)) :: e0) (s := s)
      (d := "%288") (p := "%287") (a := epA + k * 4)
      (v := BitVec.ofNat 32 (epAt ep n k)) (by simp) hvload
      (is := [Instr.zext "%289" 32 64 (.reg "%288"),
              Instr.icmp "%290" .ugt 64 (.reg "%2") (.reg "%289")])]
    rw [denoteCode_zext (calls := walkCalls sub)
      (env := ("%288", .int 32 (BitVec.ofNat 32 (epAt ep n k))) :: e1) (s := s)
      (d := "%289") (v := "%288") (wIn := 32) (wOut := 64)
      (x := BitVec.ofNat 32 (epAt ep n k)) (by simp)
      (is := [Instr.icmp "%290" .ugt 64 (.reg "%2") (.reg "%289")])]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext32]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := walkCalls sub)
      (env := ("%289", .int 64 (BitVec.ofNat 64 (epAt ep n k))) :: e2) (s := s)
      (d := "%290") (a := "%2") (b := "%289") (pred := .ugt) (w := 64)
      (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 (epAt ep n k))
      (by
        simp only [e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hsim.hn)
      (by
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        rw [lookupName_cons_self])
      (is := [])]
    rw [h290eq]
    show denoteCode (walkCalls sub) [] (stateAt e4 s) = some (stateAt e4 s)
    rw [denoteCode_nil]
  let s2 : State := { stateAt e4 s with
    pc := "578", pre := some (stateAt e4 s).pc }
  have hop290 : evalOperand (stateAt e4 s) (.reg "%290") = some (.int 1 0) := by
    refine LeanLLVM.Refinement.BlockEval.evalOperand_reg_of e4 s "%290" (.int 1 0) ?_
    simp only [e4]
    rw [lookupName_cons_self]
  have hterm286 : execTerm (stateAt e4 s) block286.term = .jump s2 := by
    simp [block286, execTerm, hop290, s2,
      if_neg (by decide : ¬ ((0 : BitVec 1) = 1)),
      if_pos (by decide : (0 : BitVec 1) = 0)]
  have hfind286 : walkCutFunction.findBlock "286" = some block286 := by decide
  have hstep286 : LeanLLVM.step (walkCalls sub) walkCutFunction s = .jump s2 := by
    have hh := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt e0 s) (s' := stateAt e4 s) (b := block286)
      (by simpa [stateAt, block286] using hpc) hfind286 hbody286
    rw [hterm286] at hh
    rw [hs] at hh
    exact hh
  let M1 : Mem := writeBytes s.mem cslot C
  let M2 : Mem := writeBytes M1 rslot R
  let M3 : Mem := writeBytes M2 oslot O
  let M4 : Mem := writeBytes M3 errA Z
  let X1 : State := { s2 with mem := writeBytes s2.mem cslot (natToBytes out.length 8) }
  let X2 : State := { X1 with mem := writeBytes X1.mem rslot (natToBytes 0 8) }
  let X3 : State := { X2 with mem := writeBytes X2.mem oslot (natToBytes 0 8) }
  let X4 : State := { X3 with mem := writeBytes X3.mem errA (List.replicate 16 0) }
  let sT : State := X4
  let s3 : State := { sT with pc := "579", pre := some "578" }
  have hs2 : stateAt e4 s2 = s2 := rfl
  have hbody578 : denoteCode (walkCalls sub) block578.instrs (stateAt e4 s2) =
      some (stateAt e4 sT) := by
    show denoteCode (walkCalls sub)
        [Instr.store (.int 64) (.reg "%281") (.reg "%10"),
         Instr.store (.int 64) (.imm (.int 64 (0x0#64))) (.reg "%11"),
         Instr.store (.int 64) (.imm (.int 64 (0x0#64))) (.reg "%12"),
         Instr.callVoid "llvm.memset.p0.i64"
           [(.ptr, .reg "%13"), (.int 8, .imm (.int 8 (0x0#8))),
            (.int 64, .imm (.int 64 (0x10#64))),
            (.int 1, .imm (.int 1 (0x0#1)))]] (stateAt e4 s2) =
      some (stateAt e4 sT)
    rw [denoteCode_store64 (calls := walkCalls sub) (env := e4) (s := s2)
      (v := "%281") (p := "%10") (x := BitVec.ofNat 64 out.length) (a := cslot)
      (by
        simp only [e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h281)
      (by
        simp only [e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hc)
      (is := [Instr.store (.int 64) (.imm (.int 64 (0x0#64))) (.reg "%11"),
              Instr.store (.int 64) (.imm (.int 64 (0x0#64))) (.reg "%12"),
              Instr.callVoid "llvm.memset.p0.i64"
                [(.ptr, .reg "%13"), (.int 8, .imm (.int 8 (0x0#8))),
                 (.int 64, .imm (.int 64 (0x10#64))),
                 (.int 1, .imm (.int 1 (0x0#1)))]])]
    rw [BitVec.toNat_ofNat, w1_lane5_natToBytes_mod_two_pow]
    rw [w1_lane5_denoteCode_store64_imm (calls := walkCalls sub) (env := e4)
      (x := (0x0#64)) (p := "%11") (a := rslot)
      (hp := by
        simp only [e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hr)
      (is := [Instr.store (.int 64) (.imm (.int 64 (0x0#64))) (.reg "%12"),
              Instr.callVoid "llvm.memset.p0.i64"
                [(.ptr, .reg "%13"), (.int 8, .imm (.int 8 (0x0#8))),
                 (.int 64, .imm (.int 64 (0x10#64))),
                 (.int 1, .imm (.int 1 (0x0#1)))]])]
    rw [BitVec.toNat_ofNat, Nat.zero_mod]
    rw [w1_lane5_denoteCode_store64_imm (calls := walkCalls sub) (env := e4)
      (x := (0x0#64)) (p := "%12") (a := oslot)
      (hp := by
        simp only [e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact ho)
      (is := [Instr.callVoid "llvm.memset.p0.i64"
                [(.ptr, .reg "%13"), (.int 8, .imm (.int 8 (0x0#8))),
                 (.int 64, .imm (.int 64 (0x10#64))),
                 (.int 1, .imm (.int 1 (0x0#1)))]])]
    rw [BitVec.toNat_ofNat, Nat.zero_mod]
    rw [w1_lane5_denoteCode_callVoid_memset (sub := sub) (env := e4)
      (p := "%13") (a := errA)
      (hp := by
        simp only [e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact he)
      (is := [])]
    rw [denoteCode_nil]
  have hterm578 : execTerm (stateAt e4 sT) block578.term = .jump s3 := by
    simp only [block578, execTerm, s3, sT, X1, X2, X3, X4, s2, stateAt]
  have hfind578 : walkCutFunction.findBlock "578" = some block578 := by decide
  have hstep578 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 := by
    have hh := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt e4 s2) (s' := stateAt e4 sT) (b := block578)
      (by simp [stateAt, s2, block578]) hfind578 hbody578
    rw [hterm578] at hh
    rw [hs2] at hh
    exact hh
  let e580 : Env := ("%580", .int 32 (0 : BitVec 32)) :: e4
  let s4 : State := stateAt e580 s3
  have hs3 : stateAt e4 s3 = s3 := by
    dsimp only [s3, sT, X1, X2, X3, X4, s2, stateAt]
  have hinc580 : phiIncoming "578"
      [("43", .imm (.int 32 0x1#32)),
       ("57", .imm (.int 32 0x2#32)),
       ("97", .imm (.int 32 0x1#32)),
       ("291", .imm (.int 32 0x1#32)),
       ("578", .imm (.int 32 0x0#32)),
       ("298", .imm (.int 32 0x1#32)),
       ("312", .imm (.int 32 0x1#32)),
       ("111", .imm (.int 32 0x1#32)),
       ("117", .imm (.int 32 0x1#32)),
       ("219", .imm (.int 32 0x1#32)),
       ("224", .imm (.int 32 0x1#32)),
       ("157", .imm (.int 32 0x1#32)),
       ("334", .imm (.int 32 0x1#32)),
       ("110", .imm (.int 32 0x1#32)),
       ("79", .imm (.int 32 0x2#32)),
       ("243", .imm (.int 32 0x1#32)),
       ("129", .imm (.int 32 0x1#32)),
       ("166", .imm (.int 32 0x1#32)),
       ("193", .imm (.int 32 0x1#32)),
       ("483", .imm (.int 32 0x1#32)),
       ("546", .imm (.int 32 0x1#32)),
       ("471", .imm (.int 32 0x1#32)),
       ("577", .imm (.int 32 0x1#32))] = some (.imm (.int 32 0x0#32)) := by decide
  have hbody579 : denoteCode (walkCalls sub) block579.instrs (stateAt e4 s3) =
      some (stateAt e580 s3) := by
    show denoteCode (walkCalls sub)
        [Instr.phi "%580" (.int 32)
           [("43", .imm (.int 32 0x1#32)),
            ("57", .imm (.int 32 0x2#32)),
            ("97", .imm (.int 32 0x1#32)),
            ("291", .imm (.int 32 0x1#32)),
            ("578", .imm (.int 32 0x0#32)),
            ("298", .imm (.int 32 0x1#32)),
            ("312", .imm (.int 32 0x1#32)),
            ("111", .imm (.int 32 0x1#32)),
            ("117", .imm (.int 32 0x1#32)),
            ("219", .imm (.int 32 0x1#32)),
            ("224", .imm (.int 32 0x1#32)),
            ("157", .imm (.int 32 0x1#32)),
            ("334", .imm (.int 32 0x1#32)),
            ("110", .imm (.int 32 0x1#32)),
            ("79", .imm (.int 32 0x2#32)),
            ("243", .imm (.int 32 0x1#32)),
            ("129", .imm (.int 32 0x1#32)),
            ("166", .imm (.int 32 0x1#32)),
            ("193", .imm (.int 32 0x1#32)),
            ("483", .imm (.int 32 0x1#32)),
            ("546", .imm (.int 32 0x1#32)),
            ("471", .imm (.int 32 0x1#32)),
            ("577", .imm (.int 32 0x1#32))],
         Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x18#64)), (.ptr, .reg "%22")],
         Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x4a8#64)), (.ptr, .reg "%21")],
         Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x208#64)), (.ptr, .reg "%20")],
         Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x8#64)), (.ptr, .reg "%19")]]
        (stateAt e4 s3) = some (stateAt e580 s3)
    rw [denoteCode_phi (calls := walkCalls sub) (env := e4) (s := s3)
      (d := "%580") (ty := .int 32) (p := "578")
      (inc := [("43", .imm (.int 32 0x1#32)),
               ("57", .imm (.int 32 0x2#32)),
               ("97", .imm (.int 32 0x1#32)),
               ("291", .imm (.int 32 0x1#32)),
               ("578", .imm (.int 32 0x0#32)),
               ("298", .imm (.int 32 0x1#32)),
               ("312", .imm (.int 32 0x1#32)),
               ("111", .imm (.int 32 0x1#32)),
               ("117", .imm (.int 32 0x1#32)),
               ("219", .imm (.int 32 0x1#32)),
               ("224", .imm (.int 32 0x1#32)),
               ("157", .imm (.int 32 0x1#32)),
               ("334", .imm (.int 32 0x1#32)),
               ("110", .imm (.int 32 0x1#32)),
               ("79", .imm (.int 32 0x2#32)),
               ("243", .imm (.int 32 0x1#32)),
               ("129", .imm (.int 32 0x1#32)),
               ("166", .imm (.int 32 0x1#32)),
               ("193", .imm (.int 32 0x1#32)),
               ("483", .imm (.int 32 0x1#32)),
               ("546", .imm (.int 32 0x1#32)),
               ("471", .imm (.int 32 0x1#32)),
               ("577", .imm (.int 32 0x1#32))])
      (op := .imm (.int 32 0x0#32)) (v := .int 32 0x0#32)
      (hpre := rfl) hinc580 (LeanLLVM.Refinement.BlockEval.evalOperand_lit_of _ 32 0x0#32)
      (is := [Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x18#64)), (.ptr, .reg "%22")],
              Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x4a8#64)), (.ptr, .reg "%21")],
              Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x208#64)), (.ptr, .reg "%20")],
              Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x8#64)), (.ptr, .reg "%19")]])
      (hst := by decide)]
    show denoteCode (walkCalls sub)
        [Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x18#64)), (.ptr, .reg "%22")],
         Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x4a8#64)), (.ptr, .reg "%21")],
         Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x208#64)), (.ptr, .reg "%20")],
         Instr.callVoid "llvm.lifetime.end.p0"
           [(.int 64, .imm (.int 64 0x8#64)), (.ptr, .reg "%19")]]
        (stateAt e580 s3) = some (stateAt e580 s3)
    rw [w1_lane5_denoteCode_lifetime_end (sub := sub) (env := e580)
      (s := s3) (p := "%22") (a := a22) (c := 0x18#64)
      (by
        simp only [e580, e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h22)
      (is := [Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x4a8#64)), (.ptr, .reg "%21")],
              Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x208#64)), (.ptr, .reg "%20")],
              Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x8#64)), (.ptr, .reg "%19")]])]
    rw [w1_lane5_denoteCode_lifetime_end (sub := sub) (env := e580)
      (s := s3) (p := "%21") (a := a21) (c := 0x4a8#64)
      (by
        simp only [e580, e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h21)
      (is := [Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x208#64)), (.ptr, .reg "%20")],
              Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x8#64)), (.ptr, .reg "%19")]])]
    rw [w1_lane5_denoteCode_lifetime_end (sub := sub) (env := e580)
      (s := s3) (p := "%20") (a := stkA) (c := 0x208#64)
      (by
        simp only [e580, e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hsim.h20)
      (is := [Instr.callVoid "llvm.lifetime.end.p0"
                [(.int 64, .imm (.int 64 0x8#64)), (.ptr, .reg "%19")]])]
    rw [w1_lane5_denoteCode_lifetime_end (sub := sub) (env := e580)
      (s := s3) (p := "%19") (a := xslot) (c := 0x8#64)
      (by
        simp only [e580, e4, e3, e2, e1, e0]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hsim.h19)
      (is := [])]
    show denoteCode (walkCalls sub) [] (stateAt e580 s3) = some (stateAt e580 s3)
    rw [denoteCode_nil]
  have hop580 : evalOperand (stateAt e580 s3) (.reg "%580") = some (.int 32 0) := by
    refine LeanLLVM.Refinement.BlockEval.evalOperand_reg_of e580 s3 "%580" (.int 32 0) ?_
    simp only [e580]
    rw [lookupName_cons_self]
  have hterm579 : execTerm (stateAt e580 s3) block579.term =
      .ret (some (.int 32 (BitVec.ofNat 32 0))) s4 := by
    simp only [block579, execTerm, hop580, s4]
    rfl
  have hfind579 : walkCutFunction.findBlock "579" = some block579 := by decide
  have hstep579 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
      .ret (some (.int 32 (BitVec.ofNat 32 0))) s4 := by
    have hh := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt e4 s3) (s' := stateAt e580 s3) (b := block579)
      (by simp [stateAt, s3, block579]) hfind579 hbody579
    rw [hterm579] at hh
    rw [hs3] at hh
    exact hh
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
      ⟨k, sp, frame, stk, p, out⟩ = .halt (.ok out.reverse) := by
    simpa [hsp0] using
      step_afterValue_top_accept l bs ep xp hi n k frame stk p out hnext
  have hZlen : Z.length = 16 := by simp [Z]
  have hRlen : R.length = 8 := by
    dsimp only [R]
    exact natToBytes_length 0 8
  have hOlen : O.length = 8 := by
    dsimp only [O]
    exact natToBytes_length 0 8
  have hClen : C.length = 8 := by
    dsimp only [C]
    exact natToBytes_length out.length 8
  have hC : readBytes M4 cslot 8 = some C := by
    have h1 : readBytes M4 cslot 8 = readBytes M3 cslot 8 := by
      rw [show M4 = writeBytes M3 errA Z from rfl]
      exact readBytes_writeBytes_outside M3 Z 8 cslot errA (by
        rcases hdisjCE with h | h
        · left; exact h
        · right; rw [hZlen]; exact h)
    have h2 : readBytes M3 cslot 8 = readBytes M2 cslot 8 := by
      rw [show M3 = writeBytes M2 oslot O from rfl]
      exact readBytes_writeBytes_outside M2 O 8 cslot oslot (by
        rcases hdisjCO with h | h
        · left; exact h
        · right; rw [hOlen]; exact h)
    have h3 : readBytes M2 cslot 8 = readBytes M1 cslot 8 := by
      rw [show M2 = writeBytes M1 rslot R from rfl]
      exact readBytes_writeBytes_outside M1 R 8 cslot rslot (by
        rcases hdisjCR with h | h
        · left; exact h
        · right; rw [hRlen]; exact h)
    have h4 : readBytes M1 cslot 8 = some C := by
      rw [show M1 = writeBytes s.mem cslot C from rfl, ← hClen]
      exact readBytes_writeBytes_same s.mem C
    calc readBytes M4 cslot 8 = readBytes M3 cslot 8 := h1
      _ = readBytes M2 cslot 8 := h2
      _ = readBytes M1 cslot 8 := h3
      _ = some C := h4
  have hR : readBytes M4 rslot 8 = some R := by
    have h1 : readBytes M4 rslot 8 = readBytes M3 rslot 8 := by
      rw [show M4 = writeBytes M3 errA Z from rfl]
      exact readBytes_writeBytes_outside M3 Z 8 rslot errA (by
        rcases hdisjRE with h | h
        · left; exact h
        · right; rw [hZlen]; exact h)
    have h2 : readBytes M3 rslot 8 = readBytes M2 rslot 8 := by
      rw [show M3 = writeBytes M2 oslot O from rfl]
      exact readBytes_writeBytes_outside M2 O 8 rslot oslot (by
        rcases hdisjRO with h | h
        · left; exact h
        · right; rw [hOlen]; exact h)
    have h3 : readBytes M2 rslot 8 = some R := by
      rw [show M2 = writeBytes M1 rslot R from rfl, ← hRlen]
      exact readBytes_writeBytes_same M1 R
    calc readBytes M4 rslot 8 = readBytes M3 rslot 8 := h1
      _ = readBytes M2 rslot 8 := h2
      _ = some R := h3
  have hO : readBytes M4 oslot 8 = some O := by
    have h1 : readBytes M4 oslot 8 = readBytes M3 oslot 8 := by
      rw [show M4 = writeBytes M3 errA Z from rfl]
      exact readBytes_writeBytes_outside M3 Z 8 oslot errA (by
        rcases hdisjOE with h | h
        · left; exact h
        · right; rw [hZlen]; exact h)
    have h2 : readBytes M3 oslot 8 = some O := by
      rw [show M3 = writeBytes M2 oslot O from rfl, ← hOlen]
      exact readBytes_writeBytes_same M2 O
    calc readBytes M4 oslot 8 = readBytes M3 oslot 8 := h1
      _ = some O := h2
  have hE : readBytes M4 errA 16 = some Z := by
    rw [show M4 = writeBytes M3 errA Z from rfl, ← hZlen]
    exact readBytes_writeBytes_same M3 Z
  have hbuf : RecordsAt M4 o out.reverse := by
    have h1 : RecordsAt M1 o out.reverse := by
      rw [show M1 = writeBytes s.mem cslot C from rfl]
      refine w1_lane5_RecordsAt_write s.mem o out.reverse cslot C hsim.hbuf ?_
      rcases hdisjC with h | h
      · left; simpa [List.length_reverse] using h
      · right; simpa [hClen] using h
    have h2 : RecordsAt M2 o out.reverse := by
      rw [show M2 = writeBytes M1 rslot R from rfl]
      refine w1_lane5_RecordsAt_write M1 o out.reverse rslot R h1 ?_
      rcases hdisjR with h | h
      · left; simpa [List.length_reverse] using h
      · right; simpa [hRlen] using h
    have h3 : RecordsAt M3 o out.reverse := by
      rw [show M3 = writeBytes M2 oslot O from rfl]
      refine w1_lane5_RecordsAt_write M2 o out.reverse oslot O h2 ?_
      rcases hdisjO with h | h
      · left; simpa [List.length_reverse] using h
      · right; simpa [hOlen] using h
    have h4 : RecordsAt M4 o out.reverse := by
      rw [show M4 = writeBytes M3 errA Z from rfl]
      refine w1_lane5_RecordsAt_write M3 o out.reverse errA Z h3 ?_
      rcases hdisjE with h | h
      · left; simpa [List.length_reverse] using h
      · right; simpa [hZlen] using h
    exact h4
  have hs4mem : s4.mem = M4 := by
    dsimp only [s4, s3, sT, s2, stateAt, X1, X2, X3, X4, M1, M2, M3, M4]
  refine ⟨s2, s3, s4, hstep286, hstep578, hstep579, rfl, rfl, hmodel, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4mem]; simpa [C] using hC
  · rw [hs4mem]; simpa [R] using hR
  · rw [hs4mem]; simpa [O] using hO
  · rw [hs4mem]; simpa [Z] using hE
  · rw [hs4mem]; exact hbuf

/-- **The terminal accept.**  At depth zero with the entry index at the
sentinel, the walk stores the counts and returns status zero. -/
theorem afterValue_accept
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA cslot rslot oslot errA : Nat)
    (a21 a22 : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "198")
    (hk : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (hsp : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (hfrm : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hsp0 : sp = 0)
    (hkle : k ≤ ep.length)
    (hnlt : n < 2 ^ 30)
    (hklt : k < 2 ^ 63)
    (hnext : n ≤ epAt ep n k)
    (hnext32 : epAt ep n k < 2 ^ 32)
    (hc : lookupName env "%10" = some (.ptr cslot))
    (hr : lookupName env "%11" = some (.ptr rslot))
    (ho : lookupName env "%12" = some (.ptr oslot))
    (he : lookupName env "%13" = some (.ptr errA))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hdisjC : o + 8 * out.length ≤ cslot ∨ cslot + 8 ≤ o)
    (hdisjR : o + 8 * out.length ≤ rslot ∨ rslot + 8 ≤ o)
    (hdisjO : o + 8 * out.length ≤ oslot ∨ oslot + 8 ≤ o)
    (hdisjE : o + 8 * out.length ≤ errA ∨ errA + 16 ≤ o)
    (hdisjCR : cslot + 8 ≤ rslot ∨ rslot + 8 ≤ cslot)
    (hdisjCO : cslot + 8 ≤ oslot ∨ oslot + 8 ≤ cslot)
    (hdisjCE : cslot + 8 ≤ errA ∨ errA + 16 ≤ cslot)
    (hdisjRO : rslot + 8 ≤ oslot ∨ oslot + 8 ≤ rslot)
    (hdisjRE : rslot + 8 ≤ errA ∨ errA + 16 ≤ rslot)
    (hdisjOE : oslot + 8 ≤ errA ∨ errA + 16 ≤ oslot)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA) :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
        .ret (some (.int 32 (BitVec.ofNat 32 0))) s4 ∧
      s1.pc = "286" ∧ s2.pc = "578" ∧ s3.pc = "579" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, p, out⟩ = .halt (.ok out.reverse) ∧
      readBytes s4.mem cslot 8 = some (natToBytes out.length 8) ∧
      readBytes s4.mem rslot 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem oslot 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem errA 16 = some (List.replicate 16 0) ∧
      RecordsAt s4.mem o out.reverse := by
  subst sp
  let vs : List (String × LeanLLVM.Value) :=
    [("%281", .int 64 (BitVec.ofNat 64 out.length)),
     ("%282", .int 8 (BitVec.ofNat 8 frame)),
     ("%283", .int 32 (BitVec.ofNat 32 0)),
     ("%284", .int 64 (BitVec.ofNat 64 k))]
  let ePhi : Env := runCells vs env
  let e285 : Env := ("%285", .int 1 (evalICmp .eq (BitVec.ofNat 32 0) (BitVec.ofNat 32 0))) :: ePhi
  have hbit : evalICmp .eq (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = 1 := by decide
  have hpre0 : (stateAt env s0).pre = some "198" := by simpa [stateAt] using hpre
  let inc281 : List (String × Operand) :=
    [("198", .reg "%205"), ("565", .reg "%568"), ("264", .reg "%259"),
     ("258", .reg "%259"), ("275", .reg "%270"), ("269", .reg "%270"),
     ("574", .reg "%568")]
  let inc282 : List (String × Operand) :=
    [("198", .reg "%51"), ("565", .reg "%51"), ("264", .reg "%268"),
     ("258", .imm (.int 8 (0x00#8))), ("275", .reg "%279"),
     ("269", .reg "%271"), ("574", .reg "%51")]
  let inc283 : List (String × Operand) :=
    [("198", .reg "%50"), ("565", .reg "%50"), ("264", .reg "%262"),
     ("258", .reg "%262"), ("275", .reg "%272"), ("269", .reg "%272"),
     ("574", .reg "%50")]
  let inc284 : List (String × Operand) :=
    [("198", .reg "%161"), ("565", .reg "%48"), ("264", .reg "%261"),
     ("258", .reg "%261"), ("275", .reg "%273"), ("269", .reg "%273"),
     ("574", .reg "%48")]
  let spec281 : PhiSpec :=
    { dst := "%281", ty := LeanLLVM.Ty.int 64, incoming := inc281 }
  let spec282 : PhiSpec :=
    { dst := "%282", ty := LeanLLVM.Ty.int 8, incoming := inc282 }
  let spec283 : PhiSpec :=
    { dst := "%283", ty := LeanLLVM.Ty.int 32, incoming := inc283 }
  let spec284 : PhiSpec :=
    { dst := "%284", ty := LeanLLVM.Ty.int 64, incoming := inc284 }
  have hsel : PhiSelects (stateAt env s0) "198"
      [spec281, spec282, spec283, spec284] vs := by
    refine PhiSelects.cons (p := "198") (sp := spec281)
      (op := .reg "%205") (v := .int 64 (BitVec.ofNat 64 out.length))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%205" _ hsim.hcount) ?_
    refine PhiSelects.cons (p := "198") (sp := spec282)
      (op := .reg "%51") (v := .int 8 (BitVec.ofNat 8 frame))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%51" _ hfrm) ?_
    refine PhiSelects.cons (p := "198") (sp := spec283)
      (op := .reg "%50") (v := .int 32 (BitVec.ofNat 32 0))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%50" _ hsp) ?_
    refine PhiSelects.cons (p := "198") (sp := spec284)
      (op := .reg "%161") (v := .int 64 (BitVec.ofNat 64 k))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%161" _ hk) ?_
    exact PhiSelects.nil
  have hbody280 : denoteCode (walkCalls sub) block280.instrs (stateAt env s0) =
      some (stateAt e285 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        ([spec281, spec282, spec283, spec284].map PhiSpec.instr ++
          [Instr.icmp "%285" .eq 32 (.reg "%283") (.imm (.int 32 (0x00000000#32)))])
        (stateAt env s0) = some (stateAt e285 (stateAt env s0))
    have hrest : startsWithPhi
        [Instr.icmp "%285" .eq 32 (.reg "%283") (.imm (.int 32 (0x00000000#32)))] =
        false := by decide
    rw [denoteCode_phiRun hpre0 hsel hrest]
    rw [stateAt_bindAll_runCells]
    show denoteCode (walkCalls sub)
        [Instr.icmp "%285" .eq 32 (.reg "%283") (.imm (.int 32 (0x00000000#32)))]
        (stateAt ePhi s0) = some (stateAt e285 (stateAt env s0))
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w
      (calls := walkCalls sub) (env := ePhi) (s := s0) (d := "%285") (a := "%283")
      (pred := .eq) (x := BitVec.ofNat 32 0) (c := BitVec.ofNat 32 0)
      (by
        simp only [ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        rw [lookupName_cons_self])
      (is := [])]
    simp only [denoteCode_nil, stateAt, e285]
  let s1 : State := { stateAt e285 (stateAt env s0) with
    pc := "286", pre := some (stateAt e285 (stateAt env s0)).pc }
  have hop285 : evalOperand (stateAt e285 (stateAt env s0)) (.reg "%285") =
      some (.int 1 1) := by
    refine LeanLLVM.Refinement.BlockEval.evalOperand_reg_of e285 (stateAt env s0) "%285" (.int 1 1) ?_
    simp only [e285]
    rw [lookupName_cons_self, hbit]
  have hterm280 : execTerm (stateAt e285 (stateAt env s0)) block280.term = .jump s1 := by
    simp [block280, execTerm, hop285, s1,
      if_pos (rfl : (1 : BitVec 1) = 1)]
  have hfind280 : walkCutFunction.findBlock "280" = some block280 := by decide
  have hstep280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) =
      .jump s1 := by
    have hh := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e285 (stateAt env s0)) (b := block280)
      (by simpa [stateAt, block280] using hpc) hfind280 hbody280
    rw [hterm280] at hh
    exact hh
  have wsim1 : WalkSim s1 n ep epA xslot xj nxp
      ⟨k, 0, frame, stk, p, out⟩ o "%205" winA stkA := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hn
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hep
    · exact hsim.hepMem
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h19
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h5
    · exact hsim.hxjMem
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h9
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hcount
    · exact hsim.hbuf
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hwin
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h20
    · exact hsim.hstk
  obtain ⟨s2, s3, s4, hstep286, hstep578, hstep579, hs2pc, hs3pc,
    hmodel, hC, hR, hO, hE, hbuf⟩ :=
    w1_lane5_accept_tail (sub := sub) (s := s1) (l := l) (bs := bs)
      (ep := ep) (xp := xp) (hi := hi) (k := k) (sp := 0) (frame := frame)
      (stk := stk) (p := p) (n := n) (out := out) (epA := epA)
      (xslot := xslot) (xj := xj) (nxp := nxp) (o := o) (winA := winA)
      (stkA := stkA) (cslot := cslot) (rslot := rslot) (oslot := oslot)
      (errA := errA) (a21 := a21) (a22 := a22) (countReg := "%205")
      rfl
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        rw [lookupName_cons_self])
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        rw [lookupName_cons_self])
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        rw [lookupName_cons_self, hbit])
      rfl hkle hklt hnext hnext32
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hc)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hr)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact ho)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact he)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h21)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h22)
      hdisjC hdisjR hdisjO hdisjE hdisjCR hdisjCO hdisjCE hdisjRO hdisjRE hdisjOE
      wsim1
  exact ⟨s1, s2, s3, s4, hstep280, hstep286, hstep578, hstep579,
    rfl, hs2pc, hs3pc, hmodel, hC, hR, hO, hE, hbuf⟩


/-- **The terminal refusal.**  At depth zero with a trailing byte, the walk
stores the trailing-data word and returns status one. -/
theorem afterValue_refuse
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA errA : Nat)
    (a21 a22 : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "198")
    (hk : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (hsp : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (hfrm : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hsp0 : sp = 0)
    (hkle : k ≤ ep.length)
    (hnlt : n < 2 ^ 30)
    (hklt : k < 2 ^ 63)
    (htrail : epAt ep n k < n)
    (htrail32 : epAt ep n k < 2 ^ 32)
    (he : lookupName env "%13" = some (.ptr errA))
    (h23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA) :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
        .ret (some (.int 32 (BitVec.ofNat 32 1))) s4 ∧
      s1.pc = "286" ∧ s2.pc = "291" ∧ s3.pc = "579" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, p, out⟩ =
        .halt (refAt bs rTrailingData (epAt ep n k)) ∧
      readBytes s4.mem errA 4 = some (natToBytes 1 4) ∧
      readBytes s4.mem (errA + 4) 4 = some (natToBytes 14 4) ∧
      readBytes s4.mem (errA + 8) 8 = some (natToBytes (epAt ep n k) 8) ∧
      loadsCode (refusedWord (refAt bs rTrailingData (epAt ep n k))).reason = 14 := by
  -- the exit edge's `phi` selections, in block order
  let vs : List (String × Value) :=
    [("%281", .int 64 (BitVec.ofNat 64 out.length)),
     ("%282", .int 8 (BitVec.ofNat 8 frame)),
     ("%283", .int 32 (BitVec.ofNat 32 sp)),
     ("%284", .int 64 (BitVec.ofNat 64 k))]
  let envPhi : Env := runCells vs env
  let e285 : Env := ("%285", .int 1 1#1) :: envPhi
  let sA : State := stateAt env s0
  let s0mid : State := { env := sA.env, mem := sA.mem, next := sA.next, pc := "286", pre := sA.pc }
  let s1 : State := stateAt e285 s0mid
  have hpre0 : (stateAt env s0).pre = some "198" := by simpa [stateAt] using hpre
  have hsel : PhiSelects (stateAt env s0) "198"
      [{ dst := "%281", ty := LeanLLVM.Ty.int 64,
         incoming := [("198", .reg "%205"), ("565", .reg "%568"),
           ("264", .reg "%259"), ("258", .reg "%259"), ("275", .reg "%270"),
           ("269", .reg "%270"), ("574", .reg "%568")] },
       { dst := "%282", ty := LeanLLVM.Ty.int 8,
         incoming := [("198", .reg "%51"), ("565", .reg "%51"),
           ("264", .reg "%268"), ("258", .imm (.int 8 0x00#8)),
           ("275", .reg "%279"), ("269", .reg "%271"), ("574", .reg "%51")] },
       { dst := "%283", ty := LeanLLVM.Ty.int 32,
         incoming := [("198", .reg "%50"), ("565", .reg "%50"),
           ("264", .reg "%262"), ("258", .reg "%262"), ("275", .reg "%272"),
           ("269", .reg "%272"), ("574", .reg "%50")] },
       { dst := "%284", ty := LeanLLVM.Ty.int 64,
         incoming := [("198", .reg "%161"), ("565", .reg "%48"),
           ("264", .reg "%261"), ("258", .reg "%261"), ("275", .reg "%273"),
           ("269", .reg "%273"), ("574", .reg "%48")] }]
      vs := by
    refine PhiSelects.cons (op := .reg "%205") (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%205" _ hsim.hcount) ?_
    refine PhiSelects.cons (op := .reg "%51") (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%51" _ hfrm) ?_
    refine PhiSelects.cons (op := .reg "%50") (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%50" _ hsp) ?_
    refine PhiSelects.cons (op := .reg "%161") (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%161" _ hk) ?_
    exact PhiSelects.nil
  have hbit : evalICmp .eq (BitVec.ofNat 32 sp) (0x00000000#32) = 1#1 := by
    rw [hsp0]
    decide
  have hbody280 : denoteCode (walkCalls sub) block280.instrs (stateAt env s0) =
      some (stateAt e285 s0) := by
    show denoteCode (walkCalls sub)
      ([{ dst := "%281", ty := LeanLLVM.Ty.int 64,
          incoming := [("198", .reg "%205"), ("565", .reg "%568"),
            ("264", .reg "%259"), ("258", .reg "%259"), ("275", .reg "%270"),
            ("269", .reg "%270"), ("574", .reg "%568")] },
        { dst := "%282", ty := LeanLLVM.Ty.int 8,
          incoming := [("198", .reg "%51"), ("565", .reg "%51"),
            ("264", .reg "%268"), ("258", .imm (.int 8 0x00#8)),
            ("275", .reg "%279"), ("269", .reg "%271"), ("574", .reg "%51")] },
        { dst := "%283", ty := LeanLLVM.Ty.int 32,
          incoming := [("198", .reg "%50"), ("565", .reg "%50"),
            ("264", .reg "%262"), ("258", .reg "%262"), ("275", .reg "%272"),
            ("269", .reg "%272"), ("574", .reg "%50")] },
        { dst := "%284", ty := LeanLLVM.Ty.int 64,
          incoming := [("198", .reg "%161"), ("565", .reg "%48"),
            ("264", .reg "%261"), ("258", .reg "%261"), ("275", .reg "%273"),
            ("269", .reg "%273"), ("574", .reg "%48")] }].map PhiSpec.instr ++
        [LeanLLVM.Instr.icmp "%285" (LeanLLVM.IPred.eq) 32
           (LeanLLVM.Operand.reg "%283")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))])
      (stateAt env s0) = some (stateAt e285 s0)
    have hrest280 : startsWithPhi
        [LeanLLVM.Instr.icmp "%285" (LeanLLVM.IPred.eq) 32
           (LeanLLVM.Operand.reg "%283")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))] = false := by
      decide
    rw [denoteCode_phiRun hpre0 hsel hrest280]
    rw [stateAt_bindAll_runCells]
    have h283 : lookupName envPhi "%283" = some (.int 32 (BitVec.ofNat 32 sp)) := by
      simp only [envPhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w (calls := walkCalls sub)
      (env := envPhi) (s := s0) (d := "%285") (a := "%283")
      (pred := LeanLLVM.IPred.eq) (w := 32) (x := BitVec.ofNat 32 sp)
      (c := 0x00000000#32) h283]
    rw [hbit]
    simp only [denoteCode_nil]
    rfl
  have hstep280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) =
      .jump s1 := by
    have hfind : walkCutFunction.findBlock "280" = some block280 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e285 s0) (b := block280)
      (by simpa [stateAt, block280] using hpc) hfind hbody280
    rw [h]
    have h285op : evalOperand (stateAt e285 s0) (.reg "%285") = some (.int 1 1#1) := by
      have hl : lookupName e285 "%285" = some (.int 1 1#1) := by
        simp only [e285]
        rw [lookupName_cons_self]
      simp [evalOperand, stateAt, hl]
    rw [show block280.term = LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%285")
      "286" "292" from rfl]
    rw [execTerm_condbr_one (stateAt e285 s0) (.reg "%285") "286" "292" (1#1)
      h285op rfl]
    rfl
  -- the shared tail's environment facts, read through the five `phi` cells
  have h2' : lookupName e285 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  have h3' : lookupName e285 "%3" = some (.ptr epA) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  have h284' : lookupName e285 "%284" = some (.int 64 (BitVec.ofNat 64 k)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h13' : lookupName e285 "%13" = some (.ptr errA) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact he
  have h23' : lookupName e285 "%23" = some (.ptr (errA + 4)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h23
  have h24' : lookupName e285 "%24" = some (.ptr (errA + 8)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h24
  have h19' : lookupName e285 "%19" = some (.ptr xslot) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have h20' : lookupName e285 "%20" = some (.ptr stkA) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  have h21' : lookupName e285 "%21" = some (.ptr a21) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h21
  have h22' : lookupName e285 "%22" = some (.ptr a22) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h22
  have hread : readBytes s0mid.mem (epA + k * 4) 4 =
      some (natToBytes (epAt ep n k) 4) := hsim.hepMem k hkle
  obtain ⟨t1, t2, t3, hstep286, hstep291, hstep579, ht1, ht2, hr1, hr2, hr3⟩ :=
    w1_lane6_run286 (sub := sub) (env := e285) (s0 := s0mid)
      (ep := ep) (n := n) (k := k) (epA := epA) (errA := errA)
      (a19 := xslot) (a20 := stkA) (a21 := a21) (a22 := a22)
      (by rfl) h2' h3' h284' hklt hnlt hread htrail
      htrail32 h13' h23' h24' h19' h20' h21' h22'
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
      ⟨k, sp, frame, stk, p, out⟩ =
      .halt (refAt bs rTrailingData (epAt ep n k)) := by
    rw [hsp0]
    exact step_afterValue_top_trailing l bs ep xp hi n k frame stk p out htrail
  have hreason : (refusedWord (refAt bs rTrailingData (epAt ep n k))).reason = 15 :=
    rfl
  have hloads : loadsCode
      (refusedWord (refAt bs rTrailingData (epAt ep n k))).reason = 14 := by
    rw [hreason]
    rfl
  exact ⟨s1, t1, t2, t3, hstep280, hstep286, hstep291, hstep579, rfl, ht1, ht2,
    hmodel, hr1, hr2, hr3, hloads⟩
/-- **A string's unexpected end.**  A closing quote at or past the end refuses
with the unexpected-end word at the opening quote. -/
theorem stringRefuse_unexpectedEnd
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p close n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA errA : Nat)
    (a21 a22 : Nat)
    (hpc : s0.pc = "160")
    (hpre : s0.pre = some "45")
    (h48 : lookupName env "%48" = some (.int 64 (BitVec.ofNat 64 k)))
    (h49 : lookupName env "%49" = some (.int 64 (BitVec.ofNat 64 (k - 1))))
    (hp : lookupName env "%46" = some (.int 64 (BitVec.ofNat 64 p)))
    (hk1 : 1 ≤ k)
    (hklt : k < 2 ^ 63)
    (hnlt : n < 2 ^ 30)
    (hkle : k ≤ ep.length)
    (hclose : epAt ep n k = close)
    (hclose32 : close < 2 ^ 32)
    (hge : n ≤ close)
    (hp64 : p < 2 ^ 64)
    (he13 : lookupName env "%13" = some (.ptr errA))
    (he23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (he24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%52" winA stkA) :
    ∃ s1 s2 s3,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 =
        .ret (some (.int 32 (BitVec.ofNat 32 1))) s3 ∧
      s1.pc = "166" ∧ s2.pc = "579" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .stringValue
        ⟨k, sp, frame, stk, p, out⟩ =
        .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p }) ∧
      readBytes s3.mem errA 4 = some (natToBytes 1 4) ∧
      readBytes s3.mem (errA + 4) 4 = some (natToBytes 1 4) ∧
      readBytes s3.mem (errA + 8) 8 = some (natToBytes p 8) ∧
      loadsCode rUnexpectedEnd = 1 := by
  have hk64 : k < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hc64 : close < 2 ^ 64 := by omega
  have hktoNat : (BitVec.ofNat 64 k).toNat = k := w1_lane7_toNat_ofNat64 hk64
  have hc32toNat : (BitVec.ofNat 32 close).toNat = close := w1_lane7_toNat32_ofNat hclose32
  -- Step 1: block 160, whose test is false because the closing quote is not
  -- below the document
  let env160 : Env :=
    cells [("%165", .int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))),
           ("%164", .int 64 (BitVec.ofNat 64 close)),
           ("%163", .int 32 (BitVec.ofNat 32 close)),
           ("%162", .ptr (epA + k * 4)),
           ("%161", .int 64 ((BitVec.ofNat 64 (k - 1)) + 2))] env
  have hload160 : readBytes (stateAt env s0).mem
      (epA + (BitVec.ofNat 64 k).toNat * 4) 4 =
      some (natToBytes (BitVec.ofNat 32 close).toNat 4) := by
    have he := hsim.hepMem k hkle
    rw [hclose] at he
    simpa [hktoNat, hc32toNat, Nat.mul_comm] using he
  have hbody160 := w1_lane7_run160 (walkCalls sub) env s0
    (BitVec.ofNat 64 (k - 1)) epA (BitVec.ofNat 64 k) (BitVec.ofNat 64 n)
    (BitVec.ofNat 64 close) (BitVec.ofNat 32 close) h49 hsim.hep h48 hsim.hn
    (by simpa [hktoNat] using hklt) hload160
  have hbody160' : denoteCode (walkCalls sub) block160.instrs (stateAt env s0) =
      some (stateAt env160 (stateAt env s0)) := by
    simpa [env160, hc32toNat, hktoNat, stateAt] using hbody160
  have hbit160 : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close) = 0 :=
    w1_lane7_evalICmp_ugt_ofNat_zero hn64 hc64 (by omega)
  have hop160 : evalOperand (stateAt env160 (stateAt env s0)) (.reg "%165") =
      some (.int 1 (evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 close))) := by
    simp [stateAt, evalOperand, env160, cells, lookupName]
  have hterm160 : execTerm (stateAt env160 (stateAt env s0)) block160.term =
      .jump (w1_lane7_jumpTo (stateAt env160 (stateAt env s0)) "166") := by
    have := w1_lane7_execTerm_condbr_false (s := stateAt env160 (stateAt env s0))
      (t := "167") (f := "166") hop160 hbit160
    simpa [block160] using this
  let s1 : State := w1_lane7_jumpTo (stateAt env160 (stateAt env s0)) "166"
  have hs1pc : s1.pc = "166" := rfl
  have hstep160 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) =
      .jump s1 := by
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt env160 (stateAt env s0)) (b := block160)
      (by simpa [stateAt, block160] using hpc) (by decide) hbody160'
    rw [h, hterm160]
  -- Step 2: block 166's three error stores
  have h13_1 : lookupName env160 "%13" = some (.ptr errA) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact he13
  have h23_1 : lookupName env160 "%23" = some (.ptr (errA + 4)) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact he23
  have h24_1 : lookupName env160 "%24" = some (.ptr (errA + 8)) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact he24
  have h46_1 : lookupName env160 "%46" = some (.int 64 (BitVec.ofNat 64 p)) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    simpa [stateAt] using hp
  have hbody166 := w1_lane7_run166 (walkCalls sub) env160 s1 errA
    (BitVec.ofNat 64 p) h13_1 h23_1 h24_1 h46_1
  let m166 : Mem :=
    writeBytes
      (writeBytes
        (writeBytes s1.mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
        (errA + 4) (natToBytes ((1 : BitVec 32)).toNat 4))
      (errA + 8) (natToBytes ((BitVec.ofNat 64 p).toNat) 8)
  have hbody166' : denoteCode (walkCalls sub) block166.instrs s1 =
      some (stateAt env160 { s1 with mem := m166 }) := by
    simpa [stateAt, s1, m166, w1_lane7_jumpTo] using hbody166
  have hterm166 : execTerm (stateAt env160 { s1 with mem := m166 }) block166.term =
      .jump (w1_lane7_jumpTo (stateAt env160 { s1 with mem := m166 }) "579") := by
    simpa [block166] using
      w1_lane7_execTerm_br (stateAt env160 { s1 with mem := m166 }) "579"
  let s2 : State := w1_lane7_jumpTo (stateAt env160 { s1 with mem := m166 }) "579"
  have hs2pc : s2.pc = "579" := rfl
  have hstep166 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 := by
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s1) (s' := stateAt env160 { s1 with mem := m166 }) (b := block166)
      (by rfl) (by decide) hbody166'
    rw [h, hterm166]
  -- Step 3: the tail, whose phi answers 1 and returns
  let env579 : Env := cells [("%580", .int 32 (BitVec.ofNat 32 1))] env160
  have hpre579 : (stateAt env160 s2).pre = some "166" := rfl
  have h19_579 : lookupName env160 "%19" = some (.ptr xslot) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have h20_579 : lookupName env160 "%20" = some (.ptr stkA) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  have h21_579 : lookupName env160 "%21" = some (.ptr a21) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h21
  have h22_579 : lookupName env160 "%22" = some (.ptr a22) := by
    simp only [env160, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h22
  have hbody579 := w1_lane7_run579_166 sub env160 s2 hpre579 h19_579 h20_579 h21_579 h22_579
  have hbody579' : denoteCode (walkCalls sub) block579.instrs s2 =
      some (stateAt env579 s2) := by
    simpa [stateAt, s2, env579, w1_lane7_jumpTo] using hbody579
  have hop579 : evalOperand (stateAt env579 s2) (.reg "%580") =
      some (.int 32 (BitVec.ofNat 32 1)) := by
    simp [stateAt, evalOperand, env579, cells, lookupName]
  have hterm579 : execTerm (stateAt env579 s2) block579.term =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) (stateAt env579 s2) := by
    simpa [block579] using
      w1_lane7_execTerm_ret32 (s := stateAt env579 s2) (v := .reg "%580") hop579
  let s3 : State := stateAt env579 s2
  have hstep579 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) s3 := by
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s2) (s' := stateAt env579 s2) (b := block579)
      (by rfl) (by decide) hbody579'
    rw [h, hterm579]
  -- the model's own refusal step
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .stringValue
      ⟨k, sp, frame, stk, p, out⟩ =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p }) :=
    step_stringValue_ended l bs ep xp hi n k sp frame stk p out
      (by rw [hclose]; exact hge)
  -- the error words the stores left
  have h1toNat : ((1 : BitVec 32)).toNat = 1 := w1_lane7_toNat32_ofNat (m := 1) (by decide)
  have hpToNat : ((BitVec.ofNat 64 p)).toNat = p := w1_lane7_toNat_ofNat64 hp64
  have hmem3 : s3.mem = writeBytes
      (writeBytes
        (writeBytes (stateAt env s0).mem errA (natToBytes 1 4))
        (errA + 4) (natToBytes 1 4))
      (errA + 8) (natToBytes p 8) := by
    have h : s3.mem = writeBytes
        (writeBytes
          (writeBytes (stateAt env s0).mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
          (errA + 4) (natToBytes ((1 : BitVec 32)).toNat 4))
        (errA + 8) (natToBytes ((BitVec.ofNat 64 p).toNat) 8) := rfl
    rw [h, h1toNat, hpToNat]
  have hread1 : readBytes s3.mem errA 4 = some (natToBytes 1 4) := by
    rw [hmem3]
    rw [readBytes_writeBytes_below _ _ 4 errA (errA + 8) (by omega)]
    rw [readBytes_writeBytes_below _ _ 4 errA (errA + 4) (by omega)]
    exact readBytes_writeBytes_same _ (natToBytes 1 4)
  have hread2 : readBytes s3.mem (errA + 4) 4 = some (natToBytes 1 4) := by
    rw [hmem3]
    rw [readBytes_writeBytes_below _ _ 4 (errA + 4) (errA + 8) (by omega)]
    exact readBytes_writeBytes_same _ (natToBytes 1 4)
  have hread3 : readBytes s3.mem (errA + 8) 8 = some (natToBytes p 8) := by
    rw [hmem3]
    exact readBytes_writeBytes_same _ (natToBytes p 8)
  exact ⟨s1, s2, s3, hstep160, hstep166, hstep579, hs1pc, hs2pc, hmodel,
    hread1, hread2, hread3, by decide⟩
/-- **The unexpected-byte refusal.**  The value dispatch at an index past the
end sees a byte that starts no value, and refuses. -/
theorem valueRefuse_unexpectedByte
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA errA : Nat)
    (a21 a22 : Nat)
    (hpc : s0.pc = "43")
    (hpre : s0.pre = some "233")
    (h241 : lookupName env "%241" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (hnlt : n < 2 ^ 30)
    (hge : n ≤ epAt ep n k)
    (hpos64 : epAt ep n k < 2 ^ 64)
    (hatB : atB bs (epAt ep n k) = 0)
    (he13 : lookupName env "%13" = some (.ptr errA))
    (he23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (he24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA) :
    ∃ s1 s2,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 =
        .ret (some (.int 32 (BitVec.ofNat 32 1))) s2 ∧
      s1.pc = "579" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .value
        ⟨k, sp, frame, stk, p, out⟩ =
        .halt (refAt bs rUnexpectedByte (epAt ep n k)) ∧
      readBytes s2.mem errA 4 = some (natToBytes 1 4) ∧
      readBytes s2.mem (errA + 4) 4 = some (natToBytes 2 4) ∧
      readBytes s2.mem (errA + 8) 8 = some (natToBytes (epAt ep n k) 8) ∧
      loadsCode (refusedWord (refAt bs rUnexpectedByte (epAt ep n k))).reason = 2 := by
  -- Step 1: block 43's dispatch word and the two status words
  let env43 : Env := cells [("%44", .int 64 (BitVec.ofNat 64 (epAt ep n k)))] env
  have hpre0 : (stateAt env s0).pre = some "233" := by simpa [stateAt] using hpre
  have hbody43 := w1_lane7_run43 (walkCalls sub) env s0 errA
    (BitVec.ofNat 64 (epAt ep n k)) hpre0 he13 he23 he24 h241
  let m43 : Mem :=
    writeBytes
      (writeBytes
        (writeBytes s0.mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
        (errA + 4) (natToBytes ((2 : BitVec 32)).toNat 4))
      (errA + 8) (natToBytes ((BitVec.ofNat 64 (epAt ep n k)).toNat) 8)
  have hbody43' : denoteCode (walkCalls sub) block43.instrs (stateAt env s0) =
      some (stateAt env43 { s0 with mem := m43 }) := by
    simpa [stateAt, env43, m43] using hbody43
  have hterm43 : execTerm (stateAt env43 { s0 with mem := m43 }) block43.term =
      .jump (w1_lane7_jumpTo (stateAt env43 { s0 with mem := m43 }) "579") := by
    simpa [block43] using
      w1_lane7_execTerm_br (stateAt env43 { s0 with mem := m43 }) "579"
  let s1 : State := w1_lane7_jumpTo (stateAt env43 { s0 with mem := m43 }) "579"
  have hs1pc : s1.pc = "579" := rfl
  have hstep43 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) =
      .jump s1 := by
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt env43 { s0 with mem := m43 }) (b := block43)
      (by simpa [stateAt, block43] using hpc) (by decide) hbody43'
    rw [h, hterm43]
  -- Step 2: the tail, whose phi answers 1 and returns
  let env579 : Env := cells [("%580", .int 32 (BitVec.ofNat 32 1))] env43
  have hpre579 : (stateAt env43 s1).pre = some "43" := by
    show some (stateAt env43 { s0 with mem := m43 }).pc = some "43"
    rw [show (stateAt env43 { s0 with mem := m43 }).pc = s0.pc from rfl, hpc]
  have h19_579 : lookupName env43 "%19" = some (.ptr xslot) := by
    simp only [env43, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have h20_579 : lookupName env43 "%20" = some (.ptr stkA) := by
    simp only [env43, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  have h21_579 : lookupName env43 "%21" = some (.ptr a21) := by
    simp only [env43, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h21
  have h22_579 : lookupName env43 "%22" = some (.ptr a22) := by
    simp only [env43, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h22
  have hbody579 := w1_lane7_run579_43 sub env43 s1 hpre579 h19_579 h20_579 h21_579 h22_579
  have hbody579' : denoteCode (walkCalls sub) block579.instrs s1 =
      some (stateAt env579 s1) := by
    simpa [stateAt, s1, env579, w1_lane7_jumpTo] using hbody579
  have hop579 : evalOperand (stateAt env579 s1) (.reg "%580") =
      some (.int 32 (BitVec.ofNat 32 1)) := by
    simp [stateAt, evalOperand, env579, cells, lookupName]
  have hterm579 : execTerm (stateAt env579 s1) block579.term =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) (stateAt env579 s1) := by
    simpa [block579] using
      w1_lane7_execTerm_ret32 (s := stateAt env579 s1) (v := .reg "%580") hop579
  let s2 : State := stateAt env579 s1
  have hstep579 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) s2 := by
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s1) (s' := stateAt env579 s1) (b := block579)
      (by rfl) (by decide) hbody579'
    rw [h, hterm579]
  -- the model's own refusal step at the unexpected byte
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .value
      ⟨k, sp, frame, stk, p, out⟩ =
      .halt (refAt bs rUnexpectedByte (epAt ep n k)) :=
    step_value_unexpected l bs ep xp hi n k sp frame stk out (epAt ep n k) (0 : UInt8) rfl hatB
      (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the error words the stores left
  have h1toNat : ((1 : BitVec 32)).toNat = 1 := w1_lane7_toNat32_ofNat (m := 1) (by decide)
  have h2toNat : ((2 : BitVec 32)).toNat = 2 := w1_lane7_toNat32_ofNat (m := 2) (by decide)
  have hpToNat : ((BitVec.ofNat 64 (epAt ep n k)).toNat = epAt ep n k) :=
    w1_lane7_toNat_ofNat64 hpos64
  have hmem2 : s2.mem = writeBytes
      (writeBytes
        (writeBytes (stateAt env s0).mem errA (natToBytes 1 4))
        (errA + 4) (natToBytes 2 4))
      (errA + 8) (natToBytes (epAt ep n k) 8) := by
    have h : s2.mem = writeBytes
        (writeBytes
          (writeBytes (stateAt env s0).mem errA (natToBytes ((1 : BitVec 32)).toNat 4))
          (errA + 4) (natToBytes ((2 : BitVec 32)).toNat 4))
        (errA + 8) (natToBytes ((BitVec.ofNat 64 (epAt ep n k)).toNat) 8) := rfl
    rw [h, h1toNat, h2toNat, hpToNat]
  have hread1 : readBytes s2.mem errA 4 = some (natToBytes 1 4) := by
    rw [hmem2]
    rw [readBytes_writeBytes_below _ _ 4 errA (errA + 8) (by omega)]
    rw [readBytes_writeBytes_below _ _ 4 errA (errA + 4) (by omega)]
    exact readBytes_writeBytes_same _ (natToBytes 1 4)
  have hread2 : readBytes s2.mem (errA + 4) 4 = some (natToBytes 2 4) := by
    rw [hmem2]
    rw [readBytes_writeBytes_below _ _ 4 (errA + 4) (errA + 8) (by omega)]
    exact readBytes_writeBytes_same _ (natToBytes 2 4)
  have hread3 : readBytes s2.mem (errA + 8) 8 = some (natToBytes (epAt ep n k) 8) := by
    rw [hmem2]
    exact readBytes_writeBytes_same _ (natToBytes (epAt ep n k) 8)
  exact ⟨s1, s2, hstep43, hstep579, hs1pc, hmodel,
    hread1, hread2, hread3, by rfl⟩
/-- **The object's first key.**  At block 98 a key quote advances the entry
cursor and hands the body to the key path. -/
theorem objFirst_cutpoint
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp n : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "98")
    (hpre : s0.pre = some "64")
    (hk1 : 1 ≤ k)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (h75 : lookupName env "%75" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h74 : lookupName env "%74" = some (.int 32 (BitVec.ofNat 32 (epAt ep n k))))
    (h65 : lookupName env "%65" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h49 : lookupName env "%49" = some (.int 64 (BitVec.ofNat 64 (k - 1))))
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x22])
    (hatB : atB bs (epAt ep n k) = 0x22)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, 0, stk, p, out⟩ o "%72" winA stkA) :
    ∃ s1,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      s1.pc = "118" ∧ s1.pre = some "98" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .objFirst
        ⟨k, sp, 0, stk, p, out⟩ =
        .cont .keyBody ⟨k + 1, sp, 0, stk, epAt ep n k, out⟩ ∧
      WalkSim s1 n ep epA xslot xj nxp
        ⟨k + 1, sp, 0, stk, epAt ep n k, out⟩ o "%72" winA stkA ∧
      lookupName s1.env "%74" = some (.int 32 (BitVec.ofNat 32 (epAt ep n k))) ∧
      lookupName s1.env "%65" = some (.int 32 (BitVec.ofNat 32 sp)) ∧
      lookupName s1.env "%49" = some (.int 64 (BitVec.ofNat 64 (k - 1))) := by
  -- the dispatch address's index, and the byte it reads
  have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
      BitVec.ofNat 64 (epAt ep n k) := by simp
  have hpos : ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat < 2 ^ 63 := by
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbyte' : readBytes s0.mem
      (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat) 1 = some [0x22] := by
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [stateAt] using hbyte
  -- the block's own bindings: the address, then the byte
  let env99 : Env :=
    ("%99", .ptr (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) :: env
  let env100 : Env :=
    ("%100", .int 8 (BitVec.ofNat 8 (0x22 : UInt8).toNat)) :: env99
  let s1 : State := { stateAt env100 (stateAt env s0) with
    pc := "118", pre := some (stateAt env100 (stateAt env s0)).pc }
  have h1env : lookupName env "%1" = some (.ptr winA) := hsim.hwin
  have hbody : denoteCode (walkCalls sub) block98.instrs (stateAt env s0) =
      some (stateAt env100 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.gep "%99" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1")
           (LeanLLVM.Operand.reg "%75"),
         LeanLLVM.Instr.load "%100" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%99")]
        (stateAt env s0) = some (stateAt env100 (stateAt env s0))
    rw [denoteCode_gep8_reg (calls := walkCalls sub) (env := env) (s := s0) (d := "%99")
      (base := "%1") (off := "%75") h1env h75 hpos]
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.load "%100" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%99")]
        (stateAt env99 s0) = some (stateAt env100 (stateAt env s0))
    have h99env : lookupName env99 "%99" = some (.ptr
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) := by
      simp only [env99]
      rw [lookupName_cons_self]
    rw [denoteCode_load8 (calls := walkCalls sub) (env := env99) (s := s0) (d := "%100")
      (p := "%99") (a := winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)
      (b := 0x22) h99env hbyte']
    simp only [denoteCode_nil, stateAt, env100]
  -- the switch on the byte: `0x22` selects the key body
  have hterm : execTerm (stateAt env100 (stateAt env s0)) block98.term = .jump s1 := by
    have h100 : evalOperand (stateAt env100 (stateAt env s0)) (.reg "%100") =
        some (.int 8 0x22#8) := by
      have hl : lookupName (stateAt env100 (stateAt env s0)).env "%100" =
          some (.int 8 0x22#8) := by
        show lookupName env100 "%100" = some (.int 8 0x22#8)
        simp only [env100]
        rw [lookupName_cons_self]
        rfl
      simp [evalOperand, hl]
    have hfind : ([(LeanLLVM.Const.int 8 0x7d#8, "101"),
                   (LeanLLVM.Const.int 8 0x22#8, "118")].find?
        (fun c => c.1.toValue = some (Value.int 8 0x22#8))).map (·.2) =
        some "118" := by decide
    simp [block98, execTerm, h100, hfind]
    rfl
  have hstep : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 := by
    have hfind98 : walkCutFunction.findBlock "98" = some block98 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt env100 (stateAt env s0)) (b := block98)
      (by simpa [stateAt, block98] using hpc) hfind98 hbody
    rw [h, hterm]
  have hs1pc : s1.pc = "118" := rfl
  have hs1pre : s1.pre = some "98" := by
    change some (stateAt env100 (stateAt env s0)).pc = some "98"
    rw [show (stateAt env100 (stateAt env s0)).pc = s0.pc from rfl, hpc]
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .objFirst
      ⟨k, sp, 0, stk, p, out⟩ =
      .cont .keyBody ⟨k + 1, sp, 0, stk, epAt ep n k, out⟩ :=
    step_objFirst_key l bs ep xp hi n k sp 0 stk p out
      (by rw [hatB]; decide) hatB
  have lk74 : lookupName s1.env "%74" =
      some (.int 32 (BitVec.ofNat 32 (epAt ep n k))) := by
    simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h74
  have lk65 : lookupName s1.env "%65" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h65
  have lk49 : lookupName s1.env "%49" =
      some (.int 64 (BitVec.ofNat 64 (k - 1))) := by
    simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h49
  refine ⟨s1, hstep, hs1pc, hs1pre, hmodel, ?_, lk74, lk65, lk49⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  · intro j hj
    exact hsim.hepMem j hj
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h5
  · exact hsim.hxjMem
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h9
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hcount
  · exact hsim.hbuf
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hwin
  · simp only [s1, stateAt, env100, env99]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  · exact hsim.hstk


/-- **The array's first element.**  At block 244 a byte other than `]` keeps
the entry index and hands it to the value dispatch. -/
theorem arrFirst_cutpoint
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat) (b : UInt8)
    (hpc : s0.pc = "244")
    (hpre : s0.pre = some "86")
    (hspos : 1 ≤ sp)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (h95 : lookupName env "%95" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h48 : lookupName env "%48" = some (.int 64 (BitVec.ofNat 64 k)))
    (h50 : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 (sp - 1))))
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [b])
    (hb : b ≠ 0x5D)
    (hatB : atB bs (epAt ep n k) ≠ 0x5D)
    (hklt : k < 2 ^ 63)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n k < n)
    (hnext32 : epAt ep n k < 2 ^ 32)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, 1, stk, p, out⟩ o "%92" winA stkA) :
    ∃ s1 s2,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      s1.pc = "233" ∧ s1.pre = some "244" ∧
      s2.pc = "45" ∧ s2.pre = some "233" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .arrFirst
        ⟨k, sp, 1, stk, p, out⟩ =
        .cont .value ⟨k, sp, 1, stk, epAt ep n k, out⟩ ∧
      WalkSim s2 n ep epA xslot xj nxp
        ⟨k, sp, 1, stk, epAt ep n k, out⟩ o "%234" winA stkA ∧
      lookupName s2.env "%235" = some (.int 8 (BitVec.ofNat 8 1)) ∧
      lookupName s2.env "%236" = some (.int 32 (BitVec.ofNat 32 sp)) ∧
      lookupName s2.env "%237" = some (.int 64 (BitVec.ofNat 64 k)) ∧
      lookupName s2.env "%238" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s2.env "%240" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n k))) ∧
      lookupName s2.env "%241" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
  -- the entry array's bound, from the dispatch premise
  have hk_le : k ≤ ep.length := by
    by_contra hgt
    have hge : ep.length ≤ k := by omega
    have hdef : epAt ep n k = n := epAt_of_le hge
    omega
  -- the address index and the byte
  have hse : (BitVec.ofNat 64 (epAt ep n k)).signExtend 64 =
      BitVec.ofNat 64 (epAt ep n k) := by simp
  have hposg : ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat < 2 ^ 63 := by
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbyte' : readBytes s0.mem
      (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat) 1 = some [b] := by
    rw [hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [stateAt] using hbyte
  -- the two increments, and the two `Nat` readings the return edge needs
  have h245sum : BitVec.ofNat 32 (sp - 1) + 0x00000001#32 = BitVec.ofNat 32 sp := by
    rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel hspos]
  have h238sum : BitVec.ofNat 64 k + 0x0000000000000001#64 = BitVec.ofNat 64 (k + 1) := by
    rw [BitVec.ofNat_add_ofNat]
  have h241toNat : (BitVec.ofNat 32 (epAt ep n k)).toNat = epAt ep n k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext32]
  have hposk : ((BitVec.ofNat 64 k).signExtend 64).toNat < 2 ^ 63 := by
    rw [show (BitVec.ofNat 64 k).signExtend 64 = BitVec.ofNat 64 k from by simp,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hugt : evalICmp .ugt (BitVec.ofNat 64 n) (BitVec.ofNat 64 (epAt ep n k)) = 1#1 := by
    refine (evalICmp_ugt_one_iff_toNat _ _).mpr ?_
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  -- the first block's own bindings
  let e1 : Env := ("%245", .int 32 (BitVec.ofNat 32 sp)) :: env
  let e2 : Env :=
    ("%246", .ptr (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) :: e1
  let e3 : Env := ("%247", .int 8 (BitVec.ofNat 8 b.toNat)) :: e2
  let e4 : Env := ("%248", .int 1 0#1) :: e3
  let s1 : State := { stateAt e4 (stateAt env s0) with
    pc := "233", pre := some (stateAt e4 (stateAt env s0)).pc }
  -- the second block's `phi` run and its bindings
  let vs : List (String × Value) :=
    [("%234", .int 64 (BitVec.ofNat 64 out.length)),
     ("%235", .int 8 (BitVec.ofNat 8 1)),
     ("%236", .int 32 (BitVec.ofNat 32 sp)),
     ("%237", .int 64 (BitVec.ofNat 64 k))]
  let envPhi : Env := runCells vs e4
  let env238 : Env := ("%238", .int 64 (BitVec.ofNat 64 (k + 1))) :: envPhi
  let env239 : Env := ("%239", .ptr (epA + k * 4)) :: env238
  let env240 : Env := ("%240", .int 32 (BitVec.ofNat 32 (epAt ep n k))) :: env239
  let env241 : Env := ("%241", .int 64 (BitVec.ofNat 64 (epAt ep n k))) :: env240
  let env242 : Env := ("%242", .int 1 1#1) :: env241
  let s2 : State := { stateAt env242 s1 with
    pc := "45", pre := some (stateAt env242 s1).pc }
  -- block 244's instruction run
  have hbody1 : denoteCode (walkCalls sub) block244.instrs (stateAt env s0) =
      some (stateAt e4 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.binop "%245" (LeanLLVM.BinOp.add) 32
           (LeanLLVM.Operand.reg "%50")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000001#32)),
         LeanLLVM.Instr.gep "%246" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1")
           (LeanLLVM.Operand.reg "%95"),
         LeanLLVM.Instr.load "%247" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%246"),
         LeanLLVM.Instr.icmp "%248" (LeanLLVM.IPred.eq) 8
           (LeanLLVM.Operand.reg "%247")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x5d#8))]
        (stateAt env s0) = some (stateAt e4 (stateAt env s0))
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_add_imm_w (calls := walkCalls sub)
      (env := env) (s := s0) (d := "%245") (a := "%50") (w := 32)
      (x := BitVec.ofNat 32 (sp - 1)) (c := 0x00000001#32) h50]
    rw [h245sum]
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.gep "%246" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%1")
           (LeanLLVM.Operand.reg "%95"),
         LeanLLVM.Instr.load "%247" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%246"),
         LeanLLVM.Instr.icmp "%248" (LeanLLVM.IPred.eq) 8
           (LeanLLVM.Operand.reg "%247")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x5d#8))]
        (stateAt e1 s0) = some (stateAt e4 (stateAt env s0))
    have h1e1 : lookupName e1 "%1" = some (.ptr winA) := by
      simp only [e1]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hwin
    have h95e1 : lookupName e1 "%95" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
      simp only [e1]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h95
    rw [denoteCode_gep8_reg (calls := walkCalls sub) (env := e1) (s := s0) (d := "%246")
      (base := "%1") (off := "%95") h1e1 h95e1 hposg]
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.load "%247" (LeanLLVM.Ty.int 8) (LeanLLVM.Operand.reg "%246"),
         LeanLLVM.Instr.icmp "%248" (LeanLLVM.IPred.eq) 8
           (LeanLLVM.Operand.reg "%247")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x5d#8))]
        (stateAt e2 s0) = some (stateAt e4 (stateAt env s0))
    have h246e2 : lookupName e2 "%246" = some (.ptr
        (winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)) := by
      simp only [e2]
      rw [lookupName_cons_self]
    rw [denoteCode_load8 (calls := walkCalls sub) (env := e2) (s := s0) (d := "%247")
      (p := "%246") (a := winA + ((BitVec.ofNat 64 (epAt ep n k)).signExtend 64).toNat)
      (b := b) h246e2 hbyte']
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.icmp "%248" (LeanLLVM.IPred.eq) 8
           (LeanLLVM.Operand.reg "%247")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 8 0x5d#8))]
        (stateAt e3 s0) = some (stateAt e4 (stateAt env s0))
    have h247e3 : lookupName e3 "%247" = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
      simp only [e3]
      rw [lookupName_cons_self]
    have h248bit : evalICmp .eq (BitVec.ofNat 8 b.toNat) (0x5d#8 : BitVec 8) = 0#1 :=
      (evalICmp_eq_zero_iff _ _).mpr (firstCuts_ofNat8_ne_5d hb)
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w (calls := walkCalls sub)
      (env := e3) (s := s0) (d := "%248") (a := "%247") (pred := LeanLLVM.IPred.eq)
      (w := 8) (x := BitVec.ofNat 8 b.toNat) (c := (0x5d#8 : BitVec 8)) h247e3]
    rw [h248bit]
    simp only [denoteCode_nil, stateAt, e4]
  -- block 244's edge: the byte is not `]`, so the dispatch follows
  have hterm1 : execTerm (stateAt e4 (stateAt env s0)) block244.term = .jump s1 := by
    have h248 : evalOperand (stateAt e4 (stateAt env s0)) (.reg "%248") =
        some (.int 1 (0#1)) := by
      have hl : lookupName (stateAt e4 (stateAt env s0)).env "%248" =
          some (.int 1 (0#1)) := by
        show lookupName e4 "%248" = some (.int 1 (0#1))
        simp only [e4]
        rw [lookupName_cons_self]
      simp [evalOperand, hl]
    simpa [block244] using
      (execTerm_condbr_zero (stateAt e4 (stateAt env s0))
        (LeanLLVM.Operand.reg "%248") "249" "233" (0#1) h248 rfl)
  have hstep1 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 := by
    have hfind244 : walkCutFunction.findBlock "244" = some block244 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e4 (stateAt env s0)) (b := block244)
      (by simpa [stateAt, block244] using hpc) hfind244 hbody1
    rw [h, hterm1]
  have hs1pc : s1.pc = "233" := rfl
  have hpre1 : s1.pre = some "244" := by
    change some (stateAt e4 (stateAt env s0)).pc = some "244"
    rw [show (stateAt e4 (stateAt env s0)).pc = s0.pc from rfl, hpc]
  -- the `phi` run's incoming values, read from the edge
  have h92s : evalOperand s1 (.reg "%92") =
      some (.int 64 (BitVec.ofNat 64 out.length)) := by
    have hl : lookupName s1.env "%92" = some (.int 64 (BitVec.ofNat 64 out.length)) := by
      simp only [s1, stateAt, e4, e3, e2, e1]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hcount
    simp [evalOperand, hl]
  have h245s : evalOperand s1 (.reg "%245") = some (.int 32 (BitVec.ofNat 32 sp)) := by
    have hl : lookupName s1.env "%245" = some (.int 32 (BitVec.ofNat 32 sp)) := by
      simp only [s1, stateAt, e4, e3, e2, e1]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    simp [evalOperand, hl]
  have h48s : evalOperand s1 (.reg "%48") =
      some (.int 64 (BitVec.ofNat 64 k)) := by
    have hl : lookupName s1.env "%48" = some (.int 64 (BitVec.ofNat 64 k)) := by
      simp only [s1, stateAt, e4, e3, e2, e1]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact h48
    simp [evalOperand, hl]
  have h235s : evalOperand s1 (.imm (.int 8 0x01#8)) =
      some (.int 8 (BitVec.ofNat 8 1)) := by
    simp [evalOperand, Const.toValue]
  have hsel1 : PhiSelects s1 "244"
      [{ dst := "%234", ty := LeanLLVM.Ty.int 64,
         incoming := [("225", .reg "%232"), ("335", .reg "%342"),
                      ("244", .reg "%92")] },
       { dst := "%235", ty := LeanLLVM.Ty.int 8,
         incoming := [("225", .imm (.int 8 0x00#8)), ("335", .reg "%282"),
                      ("244", .imm (.int 8 0x01#8))] },
       { dst := "%236", ty := LeanLLVM.Ty.int 32,
         incoming := [("225", .reg "%121"), ("335", .reg "%283"),
                      ("244", .reg "%245")] },
       { dst := "%237", ty := LeanLLVM.Ty.int 64,
         incoming := [("225", .reg "%214"), ("335", .reg "%293"),
                      ("244", .reg "%48")] }]
      vs := by
    refine PhiSelects.cons (op := .reg "%92") (by decide) h92s ?_
    refine PhiSelects.cons (op := .imm (.int 8 0x01#8)) (by decide) h235s ?_
    refine PhiSelects.cons (op := .reg "%245") (by decide) h245s ?_
    refine PhiSelects.cons (op := .reg "%48") (by decide) h48s ?_
    exact PhiSelects.nil
  -- block 233's instruction run: the `phi` run, the bound test and the dispatch
  have hbody2 : denoteCode (walkCalls sub) block233.instrs s1 =
      some (stateAt env242 s1) := by
    show denoteCode (walkCalls sub)
        ([{ dst := "%234", ty := LeanLLVM.Ty.int 64,
            incoming := [("225", .reg "%232"), ("335", .reg "%342"),
                         ("244", .reg "%92")] },
          { dst := "%235", ty := LeanLLVM.Ty.int 8,
            incoming := [("225", .imm (.int 8 0x00#8)), ("335", .reg "%282"),
                         ("244", .imm (.int 8 0x01#8))] },
          { dst := "%236", ty := LeanLLVM.Ty.int 32,
            incoming := [("225", .reg "%121"), ("335", .reg "%283"),
                         ("244", .reg "%245")] },
          { dst := "%237", ty := LeanLLVM.Ty.int 64,
            incoming := [("225", .reg "%214"), ("335", .reg "%293"),
                         ("244", .reg "%48")] }].map PhiSpec.instr ++
         [LeanLLVM.Instr.binop "%238" (LeanLLVM.BinOp.add) 64
            (LeanLLVM.Operand.reg "%237")
            (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
          LeanLLVM.Instr.gep "%239" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3")
            (LeanLLVM.Operand.reg "%237"),
          LeanLLVM.Instr.load "%240" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%239"),
          LeanLLVM.Instr.zext "%241" 32 64 (LeanLLVM.Operand.reg "%240"),
          LeanLLVM.Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64
            (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%241")]) s1 =
        some (stateAt env242 s1)
    have hrest1 : startsWithPhi
        [LeanLLVM.Instr.binop "%238" (LeanLLVM.BinOp.add) 64
           (LeanLLVM.Operand.reg "%237")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
         LeanLLVM.Instr.gep "%239" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3")
           (LeanLLVM.Operand.reg "%237"),
         LeanLLVM.Instr.load "%240" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%239"),
         LeanLLVM.Instr.zext "%241" 32 64 (LeanLLVM.Operand.reg "%240"),
         LeanLLVM.Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64
           (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%241")] = false := by
      decide
    rw [denoteCode_phiRun hpre1 hsel1 hrest1]
    change denoteCode (walkCalls sub)
        [LeanLLVM.Instr.binop "%238" (LeanLLVM.BinOp.add) 64
           (LeanLLVM.Operand.reg "%237")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 64 0x0000000000000001#64)),
         LeanLLVM.Instr.gep "%239" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3")
           (LeanLLVM.Operand.reg "%237"),
         LeanLLVM.Instr.load "%240" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%239"),
         LeanLLVM.Instr.zext "%241" 32 64 (LeanLLVM.Operand.reg "%240"),
         LeanLLVM.Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64
           (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%241")]
        (stateAt envPhi s1) = some (stateAt env242 s1)
    have h237phi : lookupName envPhi "%237" =
        some (.int 64 (BitVec.ofNat 64 k)) := by
      simp only [envPhi, vs, runCells]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_add_imm_w (calls := walkCalls sub)
      (env := envPhi) (s := s1) (d := "%238") (a := "%237") (w := 64)
      (x := BitVec.ofNat 64 k) (c := 0x0000000000000001#64) h237phi]
    rw [h238sum]
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.gep "%239" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%3")
           (LeanLLVM.Operand.reg "%237"),
         LeanLLVM.Instr.load "%240" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%239"),
         LeanLLVM.Instr.zext "%241" 32 64 (LeanLLVM.Operand.reg "%240"),
         LeanLLVM.Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64
           (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%241")]
        (stateAt env238 s1) = some (stateAt env242 s1)
    have h3e238 : lookupName env238 "%3" = some (.ptr epA) := by
      simp only [env238, envPhi, vs, runCells, e4, e3, e2, e1]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hep
    have h237e238 : lookupName env238 "%237" =
        some (.int 64 (BitVec.ofNat 64 k)) := by
      simp only [env238, envPhi, vs, runCells, e4, e3, e2, e1]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    rw [firstCuts_denoteCode_gep32_reg (calls := walkCalls sub) (env := env238) (s := s1)
      (d := "%239") (base := "%3") (off := "%237") h3e238 h237e238 hposk]
    rw [show (BitVec.ofNat 64 k).signExtend 64 = BitVec.ofNat 64 k from by simp,
      show (BitVec.ofNat 64 k).toNat = k from by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.load "%240" (LeanLLVM.Ty.int 32) (LeanLLVM.Operand.reg "%239"),
         LeanLLVM.Instr.zext "%241" 32 64 (LeanLLVM.Operand.reg "%240"),
         LeanLLVM.Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64
           (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%241")]
        (stateAt env239 s1) = some (stateAt env242 s1)
    have h239 : lookupName env239 "%239" = some (.ptr (epA + k * 4)) := by
      simp only [env239]
      rw [lookupName_cons_self]
    have hread : readBytes s1.mem (epA + k * 4) 4 =
        some (natToBytes (BitVec.ofNat 32 (epAt ep n k)).toNat 4) := by
      rw [h241toNat]
      exact hsim.hepMem k hk_le
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_load_i32 (calls := walkCalls sub)
      (env := env239) (s := s1) (d := "%240") (p := "%239")
      (a := epA + k * 4) (v := BitVec.ofNat 32 (epAt ep n k)) h239 hread]
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.zext "%241" 32 64 (LeanLLVM.Operand.reg "%240"),
         LeanLLVM.Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64
           (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%241")]
        (stateAt env240 s1) = some (stateAt env242 s1)
    have h240e : lookupName env240 "%240" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n k))) := by
      simp only [env240]
      rw [lookupName_cons_self]
    rw [denoteCode_zext (calls := walkCalls sub) (env := env240) (s := s1) (d := "%241")
      (v := "%240") (wIn := 32) (wOut := 64) (x := BitVec.ofNat 32 (epAt ep n k)) h240e]
    rw [h241toNat]
    show denoteCode (walkCalls sub)
        [LeanLLVM.Instr.icmp "%242" (LeanLLVM.IPred.ugt) 64
           (LeanLLVM.Operand.reg "%2") (LeanLLVM.Operand.reg "%241")]
        (stateAt env241 s1) = some (stateAt env242 s1)
    have h2e241 : lookupName env241 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
      simp only [env241, env240, env239, env238, envPhi, vs, runCells, e4, e3, e2, e1]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hn
    have h241e : lookupName env241 "%241" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
      simp only [env241]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_reg_w (calls := walkCalls sub)
      (env := env241) (s := s1) (d := "%242") (a := "%2") (b := "%241")
      (pred := LeanLLVM.IPred.ugt) (w := 64) (x := BitVec.ofNat 64 n)
      (y := BitVec.ofNat 64 (epAt ep n k)) h2e241 h241e]
    rw [hugt]
    simp only [denoteCode_nil, stateAt, env242]
  have hterm2 : execTerm (stateAt env242 s1) block233.term = .jump s2 := by
    have h242 : evalOperand (stateAt env242 s1) (.reg "%242") = some (.int 1 (1#1)) := by
      have hl : lookupName (stateAt env242 s1).env "%242" = some (.int 1 (1#1)) := by
        show lookupName env242 "%242" = some (.int 1 (1#1))
        simp only [env242]
        rw [lookupName_cons_self]
      simp [evalOperand, hl]
    simpa [block233] using
      (execTerm_condbr_one (stateAt env242 s1)
        (LeanLLVM.Operand.reg "%242") "45" "43" (1#1) h242 rfl)
  have hstep2 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 := by
    have hfind233 : walkCutFunction.findBlock "233" = some block233 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := s1) (s' := stateAt env242 s1) (b := block233)
      (by simpa [block233] using hs1pc) hfind233 hbody2
    rw [h, hterm2]
  have hs2pc : s2.pc = "45" := rfl
  have hs2pre : s2.pre = some "233" := by
    change some (stateAt env242 s1).pc = some "233"
    rw [show (stateAt env242 s1).pc = s1.pc from rfl, hs1pc]
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .arrFirst
      ⟨k, sp, 1, stk, p, out⟩ =
      .cont .value ⟨k, sp, 1, stk, epAt ep n k, out⟩ :=
    step_arrFirst_value l bs ep xp hi n k sp 1 stk p out hatB
  have lk235 : lookupName s2.env "%235" = some (.int 8 (BitVec.ofNat 8 1)) := by
    simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk236 : lookupName s2.env "%236" = some (.int 32 (BitVec.ofNat 32 sp)) := by
    simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk237 : lookupName s2.env "%237" = some (.int 64 (BitVec.ofNat 64 k)) := by
    simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk238 : lookupName s2.env "%238" =
      some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk240 : lookupName s2.env "%240" =
      some (.int 32 (BitVec.ofNat 32 (epAt ep n k))) := by
    simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have lk241 : lookupName s2.env "%241" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n k))) := by
    simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  refine ⟨s1, s2, hstep1, hstep2, hs1pc, hpre1, hs2pc, hs2pre, hmodel, ?_,
    lk235, lk236, lk237, lk238, lk240, lk241⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  · intro j hj
    exact hsim.hepMem j hj
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h5
  · exact hsim.hxjMem
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h9
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · exact hsim.hbuf
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hwin
  · simp only [s2, stateAt, env242, env241, env240, env239, env238, envPhi, vs, runCells,
      e4, e3, e2, e1]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  · exact hsim.hstk

/-- **The accept re-entry.**  A depth-one close leaves its post-index at the
sentinel; the re-entry stores the counts and returns status zero. -/
theorem afterValue_accept_reentry
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA cslot rslot oslot errA : Nat)
    (a21 a22 : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "258")
    (h261 : lookupName env "%261" = some (.int 64 (BitVec.ofNat 64 k)))
    (h262 : lookupName env "%262" = some (.int 32 (BitVec.ofNat 32 0)))
    (hsp0 : sp = 0)
    (hkle : k ≤ ep.length)
    (hnlt : n < 2 ^ 30)
    (hklt : k < 2 ^ 63)
    (hnext : n ≤ epAt ep n k)
    (hnext32 : epAt ep n k < 2 ^ 32)
    (hc : lookupName env "%10" = some (.ptr cslot))
    (hr : lookupName env "%11" = some (.ptr rslot))
    (ho : lookupName env "%12" = some (.ptr oslot))
    (he : lookupName env "%13" = some (.ptr errA))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hdisjC : o + 8 * out.length ≤ cslot ∨ cslot + 8 ≤ o)
    (hdisjR : o + 8 * out.length ≤ rslot ∨ rslot + 8 ≤ o)
    (hdisjO : o + 8 * out.length ≤ oslot ∨ oslot + 8 ≤ o)
    (hdisjE : o + 8 * out.length ≤ errA ∨ errA + 16 ≤ o)
    (hdisjCR : cslot + 8 ≤ rslot ∨ rslot + 8 ≤ cslot)
    (hdisjCO : cslot + 8 ≤ oslot ∨ oslot + 8 ≤ cslot)
    (hdisjCE : cslot + 8 ≤ errA ∨ errA + 16 ≤ cslot)
    (hdisjRO : rslot + 8 ≤ oslot ∨ oslot + 8 ≤ rslot)
    (hdisjRE : rslot + 8 ≤ errA ∨ errA + 16 ≤ rslot)
    (hdisjOE : oslot + 8 ≤ errA ∨ errA + 16 ≤ oslot)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%259" winA stkA) :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
        .ret (some (.int 32 (BitVec.ofNat 32 0))) s4 ∧
      s1.pc = "286" ∧ s2.pc = "578" ∧ s3.pc = "579" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, p, out⟩ = .halt (.ok out.reverse) ∧
      readBytes s4.mem cslot 8 = some (natToBytes out.length 8) ∧
      readBytes s4.mem rslot 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem oslot 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem errA 16 = some (List.replicate 16 0) ∧
      RecordsAt s4.mem o out.reverse := by
  subst sp
  let vs : List (String × LeanLLVM.Value) :=
    [("%281", .int 64 (BitVec.ofNat 64 out.length)),
     ("%282", .int 8 (0x00#8)),
     ("%283", .int 32 (BitVec.ofNat 32 0)),
     ("%284", .int 64 (BitVec.ofNat 64 k))]
  let ePhi : Env := runCells vs env
  let e285 : Env := ("%285", .int 1 (evalICmp .eq (BitVec.ofNat 32 0) (BitVec.ofNat 32 0))) :: ePhi
  have hbit : evalICmp .eq (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = 1 := by decide
  have hpre0 : (stateAt env s0).pre = some "258" := by simpa [stateAt] using hpre
  let inc281 : List (String × Operand) :=
    [("198", .reg "%205"), ("565", .reg "%568"), ("264", .reg "%259"),
     ("258", .reg "%259"), ("275", .reg "%270"), ("269", .reg "%270"),
     ("574", .reg "%568")]
  let inc282 : List (String × Operand) :=
    [("198", .reg "%51"), ("565", .reg "%51"), ("264", .reg "%268"),
     ("258", .imm (.int 8 (0x00#8))), ("275", .reg "%279"),
     ("269", .reg "%271"), ("574", .reg "%51")]
  let inc283 : List (String × Operand) :=
    [("198", .reg "%50"), ("565", .reg "%50"), ("264", .reg "%262"),
     ("258", .reg "%262"), ("275", .reg "%272"), ("269", .reg "%272"),
     ("574", .reg "%50")]
  let inc284 : List (String × Operand) :=
    [("198", .reg "%161"), ("565", .reg "%48"), ("264", .reg "%261"),
     ("258", .reg "%261"), ("275", .reg "%273"), ("269", .reg "%273"),
     ("574", .reg "%48")]
  let spec281 : PhiSpec :=
    { dst := "%281", ty := LeanLLVM.Ty.int 64, incoming := inc281 }
  let spec282 : PhiSpec :=
    { dst := "%282", ty := LeanLLVM.Ty.int 8, incoming := inc282 }
  let spec283 : PhiSpec :=
    { dst := "%283", ty := LeanLLVM.Ty.int 32, incoming := inc283 }
  let spec284 : PhiSpec :=
    { dst := "%284", ty := LeanLLVM.Ty.int 64, incoming := inc284 }
  have hsel : PhiSelects (stateAt env s0) "258"
      [spec281, spec282, spec283, spec284] vs := by
    refine PhiSelects.cons (p := "258") (sp := spec281)
      (op := .reg "%259") (v := .int 64 (BitVec.ofNat 64 out.length))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%259" _ hsim.hcount) ?_
    refine PhiSelects.cons (p := "258") (sp := spec282)
      (op := .imm (.int 8 (0x00#8))) (v := .int 8 (0x00#8))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt env s0) 8 (0x00#8)) ?_
    refine PhiSelects.cons (p := "258") (sp := spec283)
      (op := .reg "%262") (v := .int 32 (BitVec.ofNat 32 0))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%262" _ h262) ?_
    refine PhiSelects.cons (p := "258") (sp := spec284)
      (op := .reg "%261") (v := .int 64 (BitVec.ofNat 64 k))
      (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%261" _ h261) ?_
    exact PhiSelects.nil
  have hbody280 : denoteCode (walkCalls sub) block280.instrs (stateAt env s0) =
      some (stateAt e285 (stateAt env s0)) := by
    show denoteCode (walkCalls sub)
        ([spec281, spec282, spec283, spec284].map PhiSpec.instr ++
          [Instr.icmp "%285" .eq 32 (.reg "%283") (.imm (.int 32 (0x00000000#32)))])
        (stateAt env s0) = some (stateAt e285 (stateAt env s0))
    have hrest : startsWithPhi
        [Instr.icmp "%285" .eq 32 (.reg "%283") (.imm (.int 32 (0x00000000#32)))] =
        false := by decide
    rw [denoteCode_phiRun hpre0 hsel hrest]
    rw [stateAt_bindAll_runCells]
    show denoteCode (walkCalls sub)
        [Instr.icmp "%285" .eq 32 (.reg "%283") (.imm (.int 32 (0x00000000#32)))]
        (stateAt ePhi s0) = some (stateAt e285 (stateAt env s0))
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w
      (calls := walkCalls sub) (env := ePhi) (s := s0) (d := "%285") (a := "%283")
      (pred := .eq) (x := BitVec.ofNat 32 0) (c := BitVec.ofNat 32 0)
      (by
        simp only [ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        rw [lookupName_cons_self])
      (is := [])]
    simp only [denoteCode_nil, stateAt, e285]
  let s1 : State := { stateAt e285 (stateAt env s0) with
    pc := "286", pre := some (stateAt e285 (stateAt env s0)).pc }
  have hop285 : evalOperand (stateAt e285 (stateAt env s0)) (.reg "%285") =
      some (.int 1 1) := by
    refine LeanLLVM.Refinement.BlockEval.evalOperand_reg_of e285 (stateAt env s0) "%285" (.int 1 1) ?_
    simp only [e285]
    rw [lookupName_cons_self, hbit]
  have hterm280 : execTerm (stateAt e285 (stateAt env s0)) block280.term = .jump s1 := by
    simp [block280, execTerm, hop285, s1,
      if_pos (rfl : (1 : BitVec 1) = 1)]
  have hfind280 : walkCutFunction.findBlock "280" = some block280 := by decide
  have hstep280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) =
      .jump s1 := by
    have hh := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e285 (stateAt env s0)) (b := block280)
      (by simpa [stateAt, block280] using hpc) hfind280 hbody280
    rw [hterm280] at hh
    exact hh
  have wsim1 : WalkSim s1 n ep epA xslot xj nxp
      ⟨k, 0, frame, stk, p, out⟩ o "%259" winA stkA := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hn
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hep
    · exact hsim.hepMem
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h19
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h5
    · exact hsim.hxjMem
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h9
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hcount
    · exact hsim.hbuf
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.hwin
    · simp only [s1, stateAt, e285, ePhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hsim.h20
    · exact hsim.hstk
  obtain ⟨s2, s3, s4, hstep286, hstep578, hstep579, hs2pc, hs3pc,
    hmodel, hC, hR, hO, hE, hbuf⟩ :=
    w1_lane5_accept_tail (sub := sub) (s := s1) (l := l) (bs := bs)
      (ep := ep) (xp := xp) (hi := hi) (k := k) (sp := 0) (frame := frame)
      (stk := stk) (p := p) (n := n) (out := out) (epA := epA)
      (xslot := xslot) (xj := xj) (nxp := nxp) (o := o) (winA := winA)
      (stkA := stkA) (cslot := cslot) (rslot := rslot) (oslot := oslot)
      (errA := errA) (a21 := a21) (a22 := a22) (countReg := "%259")
      rfl
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        rw [lookupName_cons_self])
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        rw [lookupName_cons_self])
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        rw [lookupName_cons_self, hbit])
      rfl hkle hklt hnext hnext32
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hc)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact hr)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact ho)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact he)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h21)
      (by
        simp only [s1, stateAt, e285, ePhi, vs, runCells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h22)
      hdisjC hdisjR hdisjO hdisjE hdisjCR hdisjCO hdisjCE hdisjRO hdisjRE hdisjOE
      wsim1
  exact ⟨s1, s2, s3, s4, hstep280, hstep286, hstep578, hstep579,
    rfl, hs2pc, hs3pc, hmodel, hC, hR, hO, hE, hbuf⟩


/-- **The refusal re-entry.**  A depth-one close followed by a trailing byte
returns status one with the trailing-data word. -/
theorem afterValue_refuse_reentry
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA errA : Nat)
    (a21 a22 : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "258")
    (h261 : lookupName env "%261" = some (.int 64 (BitVec.ofNat 64 k)))
    (h262 : lookupName env "%262" = some (.int 32 (BitVec.ofNat 32 0)))
    (hsp0 : sp = 0)
    (hkle : k ≤ ep.length)
    (hnlt : n < 2 ^ 30)
    (hklt : k < 2 ^ 63)
    (htrail : epAt ep n k < n)
    (htrail32 : epAt ep n k < 2 ^ 32)
    (he : lookupName env "%13" = some (.ptr errA))
    (h23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%259" winA stkA) :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
        .ret (some (.int 32 (BitVec.ofNat 32 1))) s4 ∧
      s1.pc = "286" ∧ s2.pc = "291" ∧ s3.pc = "579" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, p, out⟩ =
        .halt (refAt bs rTrailingData (epAt ep n k)) ∧
      readBytes s4.mem errA 4 = some (natToBytes 1 4) ∧
      readBytes s4.mem (errA + 4) 4 = some (natToBytes 14 4) ∧
      readBytes s4.mem (errA + 8) 8 = some (natToBytes (epAt ep n k) 8) ∧
      loadsCode (refusedWord (refAt bs rTrailingData (epAt ep n k))).reason = 14 := by
  let vs : List (String × Value) :=
    [("%281", .int 64 (BitVec.ofNat 64 out.length)),
     ("%282", .int 8 (BitVec.ofNat 8 0)),
     ("%283", .int 32 (BitVec.ofNat 32 0)),
     ("%284", .int 64 (BitVec.ofNat 64 k))]
  let envPhi : Env := runCells vs env
  let e285 : Env := ("%285", .int 1 1#1) :: envPhi
  let sA : State := stateAt env s0
  let s0mid : State := { env := sA.env, mem := sA.mem, next := sA.next, pc := "286", pre := sA.pc }
  let s1 : State := stateAt e285 s0mid
  have hpre0 : (stateAt env s0).pre = some "258" := by simpa [stateAt] using hpre
  have hsel : PhiSelects (stateAt env s0) "258"
      [{ dst := "%281", ty := LeanLLVM.Ty.int 64,
         incoming := [("198", .reg "%205"), ("565", .reg "%568"),
           ("264", .reg "%259"), ("258", .reg "%259"), ("275", .reg "%270"),
           ("269", .reg "%270"), ("574", .reg "%568")] },
       { dst := "%282", ty := LeanLLVM.Ty.int 8,
         incoming := [("198", .reg "%51"), ("565", .reg "%51"),
           ("264", .reg "%268"), ("258", .imm (.int 8 0x00#8)),
           ("275", .reg "%279"), ("269", .reg "%271"), ("574", .reg "%51")] },
       { dst := "%283", ty := LeanLLVM.Ty.int 32,
         incoming := [("198", .reg "%50"), ("565", .reg "%50"),
           ("264", .reg "%262"), ("258", .reg "%262"), ("275", .reg "%272"),
           ("269", .reg "%272"), ("574", .reg "%50")] },
       { dst := "%284", ty := LeanLLVM.Ty.int 64,
         incoming := [("198", .reg "%161"), ("565", .reg "%48"),
           ("264", .reg "%261"), ("258", .reg "%261"), ("275", .reg "%273"),
           ("269", .reg "%273"), ("574", .reg "%48")] }]
      vs := by
    refine PhiSelects.cons (op := .reg "%259") (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%259" _ hsim.hcount) ?_
    refine PhiSelects.cons (op := .imm (.int 8 0x00#8)) (by decide)
      (evalOperand_lit_of _ 8 _) ?_
    refine PhiSelects.cons (op := .reg "%262") (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%262" _ h262) ?_
    refine PhiSelects.cons (op := .reg "%261") (by decide)
      (LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s0 "%261" _ h261) ?_
    exact PhiSelects.nil
  have hbit : evalICmp .eq (BitVec.ofNat 32 0) (0x00000000#32) = 1#1 := by decide
  have hbody280 : denoteCode (walkCalls sub) block280.instrs (stateAt env s0) =
      some (stateAt e285 s0) := by
    show denoteCode (walkCalls sub)
      ([{ dst := "%281", ty := LeanLLVM.Ty.int 64,
          incoming := [("198", .reg "%205"), ("565", .reg "%568"),
            ("264", .reg "%259"), ("258", .reg "%259"), ("275", .reg "%270"),
            ("269", .reg "%270"), ("574", .reg "%568")] },
        { dst := "%282", ty := LeanLLVM.Ty.int 8,
          incoming := [("198", .reg "%51"), ("565", .reg "%51"),
            ("264", .reg "%268"), ("258", .imm (.int 8 0x00#8)),
            ("275", .reg "%279"), ("269", .reg "%271"), ("574", .reg "%51")] },
        { dst := "%283", ty := LeanLLVM.Ty.int 32,
          incoming := [("198", .reg "%50"), ("565", .reg "%50"),
            ("264", .reg "%262"), ("258", .reg "%262"), ("275", .reg "%272"),
            ("269", .reg "%272"), ("574", .reg "%50")] },
        { dst := "%284", ty := LeanLLVM.Ty.int 64,
          incoming := [("198", .reg "%161"), ("565", .reg "%48"),
            ("264", .reg "%261"), ("258", .reg "%261"), ("275", .reg "%273"),
            ("269", .reg "%273"), ("574", .reg "%48")] }].map PhiSpec.instr ++
        [LeanLLVM.Instr.icmp "%285" (LeanLLVM.IPred.eq) 32
           (LeanLLVM.Operand.reg "%283")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))])
      (stateAt env s0) = some (stateAt e285 s0)
    have hrest280 : startsWithPhi
        [LeanLLVM.Instr.icmp "%285" (LeanLLVM.IPred.eq) 32
           (LeanLLVM.Operand.reg "%283")
           (LeanLLVM.Operand.imm (LeanLLVM.Const.int 32 0x00000000#32))] = false := by
      decide
    rw [denoteCode_phiRun hpre0 hsel hrest280]
    rw [stateAt_bindAll_runCells]
    have h283 : lookupName envPhi "%283" = some (.int 32 (BitVec.ofNat 32 0)) := by
      simp only [envPhi, vs, runCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    rw [LeanLLVM.Refinement.JsonScanLane.denoteCode_icmp_imm_w (calls := walkCalls sub)
      (env := envPhi) (s := s0) (d := "%285") (a := "%283")
      (pred := LeanLLVM.IPred.eq) (w := 32) (x := BitVec.ofNat 32 0)
      (c := 0x00000000#32) h283]
    rw [hbit]
    simp only [denoteCode_nil]
    rfl
  have hstep280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) =
      .jump s1 := by
    have hfind : walkCutFunction.findBlock "280" = some block280 := by decide
    have h := step_at (calls := walkCalls sub) (f := walkCutFunction)
      (s := stateAt env s0) (s' := stateAt e285 s0) (b := block280)
      (by simpa [stateAt, block280] using hpc) hfind hbody280
    rw [h]
    have h285op : evalOperand (stateAt e285 s0) (.reg "%285") = some (.int 1 1#1) := by
      have hl : lookupName e285 "%285" = some (.int 1 1#1) := by
        simp only [e285]
        rw [lookupName_cons_self]
      simp [evalOperand, stateAt, hl]
    rw [show block280.term = LeanLLVM.Term.condbr (LeanLLVM.Operand.reg "%285")
      "286" "292" from rfl]
    rw [execTerm_condbr_one (stateAt e285 s0) (.reg "%285") "286" "292" (1#1)
      h285op rfl]
    rfl
  have h2' : lookupName e285 "%2" = some (.int 64 (BitVec.ofNat 64 n)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hn
  have h3' : lookupName e285 "%3" = some (.ptr epA) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.hep
  have h284' : lookupName e285 "%284" = some (.int 64 (BitVec.ofNat 64 k)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h13' : lookupName e285 "%13" = some (.ptr errA) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact he
  have h23' : lookupName e285 "%23" = some (.ptr (errA + 4)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h23
  have h24' : lookupName e285 "%24" = some (.ptr (errA + 8)) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h24
  have h19' : lookupName e285 "%19" = some (.ptr xslot) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h19
  have h20' : lookupName e285 "%20" = some (.ptr stkA) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hsim.h20
  have h21' : lookupName e285 "%21" = some (.ptr a21) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h21
  have h22' : lookupName e285 "%22" = some (.ptr a22) := by
    simp only [e285, envPhi, vs, runCells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h22
  have hread : readBytes s0mid.mem (epA + k * 4) 4 =
      some (natToBytes (epAt ep n k) 4) := hsim.hepMem k hkle
  obtain ⟨t1, t2, t3, hstep286, hstep291, hstep579, ht1, ht2, hr1, hr2, hr3⟩ :=
    w1_lane6_run286 (sub := sub) (env := e285) (s0 := s0mid)
      (ep := ep) (n := n) (k := k) (epA := epA) (errA := errA)
      (a19 := xslot) (a20 := stkA) (a21 := a21) (a22 := a22)
      (by rfl) h2' h3' h284' hklt hnlt hread htrail
      htrail32 h13' h23' h24' h19' h20' h21' h22'
  have hmodel : LeanLLVM.Refinement.step l bs ep xp hi n .afterValue
      ⟨k, sp, frame, stk, p, out⟩ =
      .halt (refAt bs rTrailingData (epAt ep n k)) := by
    rw [hsp0]
    exact step_afterValue_top_trailing l bs ep xp hi n k frame stk p out htrail
  have hreason : (refusedWord (refAt bs rTrailingData (epAt ep n k))).reason = 15 :=
    rfl
  have hloads : loadsCode
      (refusedWord (refAt bs rTrailingData (epAt ep n k))).reason = 14 := by
    rw [hreason]
    rfl
  exact ⟨s1, t1, t2, t3, hstep280, hstep286, hstep291, hstep579, rfl, ht1, ht2,
    hmodel, hr1, hr2, hr3, hloads⟩
example :
    ∃ s1,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt w1_lane2_env w1_lane2_state) = .jump s1 ∧
      s1.pc = "343" ∧ s1.pre = some "45" ∧
      LeanLLVM.Refinement.step Limits.default [0x31] [0] [] false 1 .value
        ⟨0, 0, 0, [], 0, []⟩ =
        scalarStep [0x31] [0] 1 ⟨1, 0, 0, [], 0, []⟩ := by
  have hsim : WalkSim (stateAt w1_lane2_env w1_lane2_state) 1 [0] 8 24 0 0
      ⟨0, 0, 0, [], 0, []⟩ 32 "%234" 0 40 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro j hj
      have hj1 : j ≤ 1 := by simpa using hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp [RecordsAt]
    · decide
    · decide
    · intro j hj
      have hj0 : j + 1 < 0 := by simpa using hj
      exact absurd hj0 (by omega)
  obtain ⟨s1, h1, h2, h3, h4⟩ :=
    value_cutpoint_scalar noCalls w1_lane2_env w1_lane2_state
      Limits.default [0x31] [0] [] false 0 0 0 [] 0 1 [] 8 24 0 0 32 0 40 0x31
      rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hsim
  exact ⟨s1, h1, h2, h3, h4⟩

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.value_cutpoint_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_cutpoint_scalar

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.objFirst_cutpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objFirst_cutpoint

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.arrFirst_cutpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arrFirst_cutpoint


example :
    ∃ (s3 : State),
      readBytes s3.mem 40 4 = some (natToBytes 1 4) ∧
      readBytes s3.mem 44 4 = some (natToBytes 1 4) ∧
      readBytes s3.mem 48 8 = some (natToBytes 0 8) := by
  let st0 : State :=
    { env := w1_lane7_strEnv, mem := w1_lane7_strMem, next := 1,
      pc := "160", pre := some "45" }
  have hsim : WalkSim (stateAt w1_lane7_strEnv st0) 4 [0] 8 32 0 0
      ⟨1, 1, 0, [], 0, []⟩ 0 "%52" 128 200 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro j hj
      have hj1 : j ≤ 1 := by simpa using hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro j hj
      simp at hj
    · decide
    · decide
    · intro j hj
      simp at hj
  obtain ⟨s1, s2, s3, _, _, _, _, _, _, hR1, hR2, hR3, _⟩ :=
    stringRefuse_unexpectedEnd (fun _ _ _ _ => none) w1_lane7_strEnv st0
      Limits.default [0x22, 0x61, 0x62, 0x63] [0] [] false 1 1 0 []
      0 4 4 [] 8 32 0 0 0 128 200 40 210 220 rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hsim
  exact ⟨s3, hR1, hR2, hR3⟩
example :
    ∃ (s2 : State),
      readBytes s2.mem 40 4 = some (natToBytes 1 4) ∧
      readBytes s2.mem 44 4 = some (natToBytes 2 4) ∧
      readBytes s2.mem 48 8 = some (natToBytes 4 8) := by
  let st0 : State :=
    { env := w1_lane7_byteEnv, mem := w1_lane7_byteMem, next := 1,
      pc := "43", pre := some "233" }
  have hsim : WalkSim (stateAt w1_lane7_byteEnv st0) 4 [4] 8 32 0 0
      ⟨1, 0, 0, [], 0, []⟩ 0 "%234" 128 200 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro j hj
      have hj1 : j ≤ 1 := by simpa using hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro j hj
      simp at hj
    · decide
    · decide
    · intro j hj
      simp at hj
  obtain ⟨s1, s2, _, _, _, _, hR1, hR2, hR3, _⟩ :=
    valueRefuse_unexpectedByte (fun _ _ _ _ => none) w1_lane7_byteEnv st0
      Limits.default [] [4] [] false 1 0 0 [] 0 4 []
      8 32 0 0 0 128 200 40 210 220 rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hsim
  exact ⟨s2, hR1, hR2, hR3⟩

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.stringRefuse_unexpectedEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stringRefuse_unexpectedEnd

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.valueRefuse_unexpectedByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueRefuse_unexpectedByte


example :
    ∃ s1 s2 s3 s4 s5 s6,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt w1_lane3_witnessKEnv w1_lane3_witnessKState) = .jump s1 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s3 = .jump s4 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s4 = .jump s5 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s5 = .jump s6 ∧
      s1.pc = "130" ∧ s2.pc = "207" ∧ s3.pc = "220" ∧
      s4.pc = "225" ∧ s5.pc = "233" ∧ s6.pc = "45" ∧
      s6.pre = some "233" ∧
      lookupName s6.env "%237" = some (.int 64 4#64) ∧
      lookupName s6.env "%238" = some (.int 64 5#64) ∧
      lookupName s6.env "%240" = some (.int 32 11#32) ∧
      lookupName s6.env "%241" = some (.int 64 11#64) := by
  have hsim : WalkSim (stateAt w1_lane3_witnessKEnv w1_lane3_witnessKState)
      12 [4, 6, 8, 10, 11] 200 300 0 0 ⟨2, 1, 0, [], 6, []⟩ 100 "%72" 0 400 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro j hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
        have hj5 : j ≤ 5 := by simpa using hj
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp [RecordsAt]
    · decide
    · decide
    · intro j hj
      have hj1 : j + 1 < 1 := hj
      omega
  obtain ⟨s1, s2, s3, s4, s5, s6,
    h01, h12, h23, h34, h45, h56,
    p1, p2, p3, p4, p5, p6, pre, _, _, _, lk235, lk236, lk237, lk238, lk240, lk241⟩ :=
    keyBody_cutpoint noCalls w1_lane3_witnessKEnv w1_lane3_witnessKState
      Limits.default w1_lane3_witnessKBytes [4, 6, 8, 10, 11] [] false
      2 1 0 [] 6 8 12 [] 200 300 0 0 100 0 400
      rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hsim
  refine ⟨s1, s2, s3, s4, s5, s6, h01, h12, h23, h34, h45, h56,
    p1, p2, p3, p4, p5, p6, pre, ?_, ?_, ?_, ?_⟩
  · exact lk237
  · exact lk238
  · exact lk240
  · exact lk241

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.keyBody_cutpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyBody_cutpoint



/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.afterValue_refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms afterValue_refuse

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.afterValue_refuse_reentry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms afterValue_refuse_reentry



/-! ### The closed cutpoints' concrete witnesses -/

/-! ### Concrete witnesses

The two instances the plan's witness rows name.  The buffer is the record
`recWord 10 0 3` at `0`, the staged entry array is at `8`, and the four header
slots are pairwise disjoint at `40`, `48`, `56` and `64` — outside the buffer,
which ends at `8`; the window is at `128`. -/

/-- The registers both witnesses read: the frame, the two 280 edges' incoming
values, and the header slots. -/
def w1_lane5_witnessEnv : Env :=
  [("%2", .int 64 3#64), ("%3", .ptr 8), ("%19", .ptr 32),
   ("%5", .int 64 0#64), ("%9", .ptr 0), ("%1", .ptr 128),
   ("%20", .ptr 200), ("%10", .ptr 40), ("%11", .ptr 48),
   ("%12", .ptr 56), ("%13", .ptr 64), ("%21", .ptr 210),
   ("%22", .ptr 220), ("%161", .int 64 2#64), ("%50", .int 32 0#32),
   ("%51", .int 8 0#8), ("%205", .int 64 1#64),
   ("%259", .int 64 1#64), ("%261", .int 64 2#64),
   ("%262", .int 32 0#32)]

/-- The direct accept's memory: the record word at `0`, the entries `0`, `2`
and the sentinel `3` at `8`, and the escape cursor's zero word at `32`. -/
def w1_lane5_accMem : Mem :=
  [(0, 0x0A), (1, 0x00), (2, 0x00), (3, 0x00),
   (4, 0x0C), (5, 0x00), (6, 0x00), (7, 0x00),
   (8, 0x00), (9, 0x00), (10, 0x00), (11, 0x00),
   (12, 0x02), (13, 0x00), (14, 0x00), (15, 0x00),
   (16, 0x03), (17, 0x00), (18, 0x00), (19, 0x00),
   (32, 0x00), (33, 0x00), (34, 0x00), (35, 0x00),
   (36, 0x00), (37, 0x00), (38, 0x00), (39, 0x00)]

/-- The re-entry accept's memory: the record word at `0`, the entries `0`, `1`,
the close position `3` and the past-the-end entry `3` at `8`. -/
def w1_lane5_renMem : Mem :=
  [(0, 0x0A), (1, 0x00), (2, 0x00), (3, 0x00),
   (4, 0x0C), (5, 0x00), (6, 0x00), (7, 0x00),
   (8, 0x00), (9, 0x00), (10, 0x00), (11, 0x00),
   (12, 0x01), (13, 0x00), (14, 0x00), (15, 0x00),
   (16, 0x03), (17, 0x00), (18, 0x00), (19, 0x00),
   (20, 0x03), (21, 0x00), (22, 0x00), (23, 0x00),
   (32, 0x00), (33, 0x00), (34, 0x00), (35, 0x00),
   (36, 0x00), (37, 0x00), (38, 0x00), (39, 0x00)]

/-- **The direct accept.**  `ep = [0, 2]`, `n = 3`, `k = 2`: the entry at the
cursor is the sentinel, so the walk stores `1, 0, 0` and zeroes the sixteen-byte
error slot at `64`. -/
example :
    ∃ (s4 : State),
      readBytes s4.mem 40 8 = some (natToBytes 1 8) ∧
      readBytes s4.mem 48 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem 56 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem 64 16 = some (List.replicate 16 0) ∧
      RecordsAt s4.mem 0 [recWord 10 0 3] := by
  let st0 : State :=
    { env := w1_lane5_witnessEnv, mem := w1_lane5_accMem, next := 1,
      pc := "280", pre := some "198" }
  have hsim : WalkSim (stateAt w1_lane5_witnessEnv st0) 3 [0, 2] 8 32 0 0
      ⟨2, 0, 0, [], 0, [recWord 10 0 3]⟩ 0 "%205" 128 200 := by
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
    · intro j hj
      have hj1 : j < 1 := by simpa using hj
      have h : j = 0 := by omega
      subst h
      decide
    · decide
    · decide
    · intro j hj
      simp at hj
  obtain ⟨s1, s2, s3, s4, _, _, _, _, _, _, _, _, hC, hR, hO, hE, hbuf⟩ :=
    afterValue_accept noCalls w1_lane5_witnessEnv st0
      Limits.default [] [0, 2] [] false 2 0 0 [] 0 3 [recWord 10 0 3]
      8 32 0 0 0 128 200 40 48 56 64 210 220
      rfl rfl (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hsim
  exact ⟨s4, hC, hR, hO, hE, hbuf⟩

/-- **The re-entry accept.**  `ep = [0, 1, 3]`, `n = 3`, `k = 2`: the close at
`258` leaves its post-index at the sentinel and the count in `%259`, so the same
tail stores `1, 0, 0` and zeroes the error slot. -/
example :
    ∃ (s4 : State),
      readBytes s4.mem 40 8 = some (natToBytes 1 8) ∧
      readBytes s4.mem 48 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem 56 8 = some (natToBytes 0 8) ∧
      readBytes s4.mem 64 16 = some (List.replicate 16 0) ∧
      RecordsAt s4.mem 0 [recWord 10 0 3] := by
  let st0 : State :=
    { env := w1_lane5_witnessEnv, mem := w1_lane5_renMem, next := 1,
      pc := "280", pre := some "258" }
  have hsim : WalkSim (stateAt w1_lane5_witnessEnv st0) 3 [0, 1, 3] 8 32 0 0
      ⟨2, 0, 0, [], 0, [recWord 10 0 3]⟩ 0 "%259" 128 200 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro j hj
      have hj3 : j ≤ 3 := by simpa using hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro j hj
      have hj1 : j < 1 := by simpa using hj
      have h : j = 0 := by omega
      subst h
      decide
    · decide
    · decide
    · intro j hj
      simp at hj
  obtain ⟨s1, s2, s3, s4, _, _, _, _, _, _, _, _, hC, hR, hO, hE, hbuf⟩ :=
    afterValue_accept_reentry noCalls w1_lane5_witnessEnv st0
      Limits.default [] [0, 1, 3] [] false 2 0 0 [] 0 3 [recWord 10 0 3]
      8 32 0 0 0 128 200 40 48 56 64 210 220
      rfl rfl (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hsim
  exact ⟨s4, hC, hR, hO, hE, hbuf⟩


/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.afterValue_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms afterValue_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.afterValue_accept_reentry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms afterValue_accept_reentry


/-! ### Concrete witnesses -/

/-- The registers the dispatch reads, with the depth limit of the default
policy. -/
def valueDispatch_witEnv : Env :=
  [("%2", .int 64 3#64), ("%3", .ptr 8), ("%19", .ptr 24), ("%5", .int 64 0#64),
   ("%9", .ptr 32), ("%1", .ptr 0), ("%20", .ptr 40), ("%42", .int 32 128#32),
   ("%241", .int 64 0#64), ("%240", .int 32 0#32), ("%238", .int 64 1#64),
   ("%237", .int 64 0#64), ("%236", .int 32 0#32), ("%235", .int 8 0#8),
   ("%234", .int 64 0#64)]

/-- The instance's memory: the opening byte at `0`, the entry positions `0`,
`1`, `3` and the past-the-end `3` at `8`, and the escape cursor's zero at
`24`. -/
def valueDispatch_witMem (b0 : UInt8) : List (Nat × UInt8) :=
  [(0, b0),
   (8, 0), (9, 0), (10, 0), (11, 0),
   (12, 1), (13, 0), (14, 0), (15, 0),
   (16, 3), (17, 0), (18, 0), (19, 0),
   (20, 3), (21, 0), (22, 0), (23, 0),
   (24, 0), (25, 0), (26, 0), (27, 0),
   (28, 0), (29, 0), (30, 0), (31, 0)]

/-- Block 45's state at `233` on that instance. -/
def valueDispatch_witState (b0 : UInt8) : State :=
  { env := valueDispatch_witEnv, mem := valueDispatch_witMem b0, next := 1, pc := "45",
    pre := some "233" }

/-- The relation at the witness instance. -/
theorem valueDispatch_witSim_obj :
    WalkSim (stateAt valueDispatch_witEnv (valueDispatch_witState 0x7B)) 3 [0, 1, 3] 8 24 0 0
      ⟨0, 0, 0, [], 0, []⟩ 32 "%234" 0 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro j hj
    have hj3 : j ≤ 3 := by simpa using hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro j hj
    exact absurd hj (by simp)
  · decide
  · decide
  · intro j hj
    dsimp only at hj
    omega

theorem valueDispatch_witSim_arr :
    WalkSim (stateAt valueDispatch_witEnv (valueDispatch_witState 0x5B)) 3 [0, 1, 3] 8 24 0 0
      ⟨0, 0, 0, [], 0, []⟩ 32 "%234" 0 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro j hj
    have hj3 : j ≤ 3 := by simpa using hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro j hj
    exact absurd hj (by simp)
  · decide
  · decide
  · intro j hj
    dsimp only at hj
    omega

/-- The object arm at the witness: `{` at `0`, first key quote at `1`. -/
example :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt valueDispatch_witEnv (valueDispatch_witState 0x7B)) = .jump s1 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s3 = .jump s4 ∧
      s1.pc = "55" ∧ s2.pc = "58" ∧ s3.pc = "64" ∧ s4.pc = "98" ∧
      lookupName s4.env "%75" = some (.int 64 1#64) ∧
      lookupName s4.env "%74" = some (.int 32 1#32) ∧
      lookupName s4.env "%65" = some (.int 32 1#32) ∧
      lookupName s4.env "%49" = some (.int 64 0#64) := by
  have h := value_cutpoint_object noCalls valueDispatch_witEnv
    (valueDispatch_witState 0x7B) Limits.default [0x7B, 0x22, 0x7D] [0, 1, 3] [] false
    0 0 0 [] 0 3 [] 8 24 0 0 32 0 40
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa [stateAt, valueDispatch_witState, epAt] using
      (by decide : readBytes (valueDispatch_witMem 0x7B) 0 1 = some [0x7B]))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    valueDispatch_witSim_obj
  dsimp only at h
  rcases h with
    ⟨_, s1, s2, s3, s4, h1, h2, h3, h4, hp1, hp2, hp3, hp4, _, _, _, l75, l74,
      l65, l49⟩ | ⟨hne, _⟩
  · exact ⟨s1, s2, s3, s4, h1, h2, h3, h4, hp1, hp2, hp3, hp4, l75, l74, l65, l49⟩
  · exact absurd rfl hne

/-- The array arm at the witness: `[` at `0`, first element at `1`. -/
example :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt valueDispatch_witEnv (valueDispatch_witState 0x5B)) = .jump s1 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s3 = .jump s4 ∧
      s1.pc = "77" ∧ s2.pc = "80" ∧ s3.pc = "86" ∧ s4.pc = "244" ∧
      lookupName s4.env "%95" = some (.int 64 1#64) ∧
      lookupName s4.env "%48" = some (.int 64 1#64) ∧
      lookupName s4.env "%50" = some (.int 32 0#32) := by
  have h := value_cutpoint_array noCalls valueDispatch_witEnv
    (valueDispatch_witState 0x5B) Limits.default [0x5B, 0x22, 0x5D] [0, 1, 3] [] false
    0 0 0 [] 0 3 [] 8 24 0 0 32 0 40
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa [stateAt, valueDispatch_witState, epAt] using
      (by decide : readBytes (valueDispatch_witMem 0x5B) 0 1 = some [0x5B]))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    valueDispatch_witSim_arr
  dsimp only at h
  rcases h with
    ⟨_, s1, s2, s3, s4, h1, h2, h3, h4, hp1, hp2, hp3, hp4, _, _, _, l95, l48,
      l50⟩ | ⟨hne, _⟩
  · exact ⟨s1, s2, s3, s4, h1, h2, h3, h4, hp1, hp2, hp3, hp4, l95, l48, l50⟩
  · exact absurd rfl hne

/-! ### The concrete witnesses -/

/-- The witness memory: the after-value record `0x7D` at the entry position
`1`, the entry array `[0, 1, 2, 3]` at `8`, the escape cursor's zero at `24`,
and the enclosing frame's byte at the stack slot `40`. -/
def afterValueClose_witMem : Mem :=
  [(0, 0x00), (1, 0x7D),
   (8, 0x00), (9, 0x00), (10, 0x00), (11, 0x00),
   (12, 0x01), (13, 0x00), (14, 0x00), (15, 0x00),
   (16, 0x02), (17, 0x00), (18, 0x00), (19, 0x00),
   (20, 0x03), (21, 0x00), (22, 0x00), (23, 0x00),
   (24, 0x00), (25, 0x00), (26, 0x00), (27, 0x00),
   (28, 0x00), (29, 0x00), (30, 0x00), (31, 0x00),
   (40, 0x00)]

/-- The witness registers, at the given depth. -/
def afterValueClose_witEnv (sp : Nat) : Env :=
  [("%2", .int 64 3#64), ("%3", .ptr 8), ("%19", .ptr 24), ("%5", .int 64 0#64),
   ("%9", .ptr 32), ("%1", .ptr 0), ("%20", .ptr 40),
   ("%161", .int 64 1#64), ("%50", .int 32 (BitVec.ofNat 32 sp)),
   ("%51", .int 8 0#8), ("%205", .int 64 0#64)]

/-- The witness state at the cutpoint, at the given depth. -/
def afterValueClose_witState (sp : Nat) : State :=
  { env := afterValueClose_witEnv sp, mem := afterValueClose_witMem, next := 1, pc := "280",
    pre := some "198" }

/-- The relation at the direct-edge instance: depth one, empty stack. -/
theorem afterValueClose_witSim_direct :
    WalkSim (stateAt (afterValueClose_witEnv 1) (afterValueClose_witState 1)) 3 [0, 1, 2] 8 24 0 0
      ⟨1, 1, 0, [], 0, []⟩ 32 "%205" 0 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro j hj
    have hj3 : j ≤ 3 := by simpa using hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro j hj
    exact absurd hj (by simp)
  · decide
  · decide
  · intro j hj
    exact absurd (show j + 1 < 1 from hj) (by omega)

/-- The relation at the pop instance: depth two, the frame `0` below. -/
theorem afterValueClose_witSim_pop :
    WalkSim (stateAt (afterValueClose_witEnv 2) (afterValueClose_witState 2)) 3 [0, 1, 2] 8 24 0 0
      ⟨1, 2, 0, [0], 0, []⟩ 32 "%205" 0 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro j hj
    have hj3 : j ≤ 3 := by simpa using hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro j hj
    exact absurd hj (by simp)
  · decide
  · decide
  · intro j hj
    have hj2 : j + 1 < 2 := by simpa using hj
    have hj0 : j = 0 := by omega
    rcases hj0 with rfl
    decide

/-- The direct edge: depth one closes the object and continues at `280`
without a pop. -/
example :
    ∃ s1 s2 s3 s4 s5 s6,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt (afterValueClose_witEnv 1) (afterValueClose_witState 1)) = .jump s1 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s3 = .jump s4 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s4 = .jump s5 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s5 = .jump s6 ∧
      s1.pc = "292" ∧ s2.pc = "299" ∧ s3.pc = "303" ∧ s4.pc = "304" ∧
      s5.pc = "258" ∧ s6.pc = "280" ∧ s6.pre = some "258" ∧
      LeanLLVM.Refinement.step Limits.default [0x00, 0x7D] [0, 1, 2] [] false 3
        .afterValue ⟨1, 1, 0, [], 0, []⟩ =
        .cont .closeObj ⟨2, 1, 0, [], 1, recWord 3 1 2 :: []⟩ ∧
      LeanLLVM.Refinement.step Limits.default [0x00, 0x7D] [0, 1, 2] [] false 3
        .closeObj ⟨2, 1, 0, [], 1, recWord 3 1 2 :: []⟩ =
        .cont .afterValue ⟨2, 0, [].headD 0, [].tail, 1, recWord 3 1 2 :: []⟩ := by
  have h := afterValue_closeObj noCalls (afterValueClose_witEnv 1)
    (afterValueClose_witState 1) Limits.default [0x00, 0x7D] [0, 1, 2] [] false
    1 1 0 [] 0 3 [] 8 24 0 0 32 0 40
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      show readBytes afterValueClose_witMem (0 + epAt [0, 1, 2] 3 1) 1 = some [0x7D]
      decide)
    (by decide) (by decide) (by decide) (by decide) afterValueClose_witSim_direct
  obtain ⟨s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, hp1, hp2, hp3, hp4, hp5,
    hm1, hm2, hfin⟩ := h
  rcases hfin with ⟨-, hpc6, hpre6, -, -, -⟩ | ⟨hne, -⟩
  · exact ⟨s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, hp1, hp2, hp3, hp4, hp5,
      hpc6, hpre6, hm1, hm2⟩
  · exact absurd rfl hne

/-- The pop edge: depth two closes the object, pops through `264`, and
continues at `280` with the enclosing frame current. -/
example :
    ∃ s1 s2 s3 s4 s5 s6,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
        (stateAt (afterValueClose_witEnv 2) (afterValueClose_witState 2)) = .jump s1 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s3 = .jump s4 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s4 = .jump s5 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s5 = .jump s6 ∧
      s1.pc = "292" ∧ s2.pc = "299" ∧ s3.pc = "303" ∧ s4.pc = "304" ∧
      s5.pc = "258" ∧ s6.pc = "264" ∧ s6.pre = some "258" ∧
      ∃ s7, LeanLLVM.step (walkCalls noCalls) walkCutFunction s6 = .jump s7 ∧
        s7.pc = "280" ∧ s7.pre = some "264" ∧
        lookupName s7.env "%268" = some (.int 8 (BitVec.ofNat 8 0)) := by
  have h := afterValue_closeObj noCalls (afterValueClose_witEnv 2)
    (afterValueClose_witState 2) Limits.default [0x00, 0x7D] [0, 1, 2] [] false
    1 2 0 [0] 0 3 [] 8 24 0 0 32 0 40
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      show readBytes afterValueClose_witMem (0 + epAt [0, 1, 2] 3 1) 1 = some [0x7D]
      decide)
    (by decide) (by decide) (by decide) (by decide) afterValueClose_witSim_pop
  obtain ⟨s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, hp1, hp2, hp3, hp4, hp5,
    -, -, hfin⟩ := h
  rcases hfin with ⟨hsp1, -⟩ | ⟨-, hpc6, hpre6, s7, hstep7, hpc7, hpre7, -, -, -, l268⟩
  · exact absurd hsp1 (by decide : (2 : Nat) ≠ 1)
  · exact ⟨s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, hp1, hp2, hp3, hp4, hp5,
      hpc6, hpre6, s7, hstep7, hpc7, hpre7, l268⟩

/-! ### The merged cutpoints' axiom pins -/

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.value_cutpoint_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_cutpoint_object

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.value_cutpoint_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_cutpoint_array

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkIR.afterValue_closeObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms afterValue_closeObj

end LeanLLVM.Refinement.JsonTapeWalkIR
