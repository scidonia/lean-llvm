/-
The real entry's prologue, the validator call, and the entry-to-dispatch phase.

`JsonTapeWalkEntrySim.lean` states the walk's cutpoint algebra over the guard
states: it takes the prologue's postcondition `EntryRun` as a hypothesis, and its
summaries and fuel bound are stated over supplied values.  This module removes
those premises at the real entry.  It simulates the entry block's 38
instructions from the block literal the walk module pins (the eight
allocations, the two `memset`s, the frame and error-record stores, the two loads
and the guard `icmp ugt`), derives `EntryRun` at the guard state `39`, and steps
to the guard-true edge `39` the fixture's entry branches to.  The prologue
phase and the guard phase compose with the summary algebra, and the validator
call in block `189` is executed through the walk's own call environment: its
status is `%191`, `%192` tests it against zero, and the zero and nonzero
variants are the refusal (`193`) and continuing (`196`) exits.  The entry and
guard steps compose to a two-block `WalkPhase` (`entry_guard_phase`); a
returning `WalkSummary` is not produced here.  `entry_fuel_bound_document`
takes that tail as a premise: the dispatch-to-close cutpoint chain that would
supply it reaches the close cutpoint `280`, and no such chain exists in this
module's import graph.  The fuel bound is derived from the entry array's length
rather than a supplied phase count; `runFuel` counts IR control steps with each
`Calls` application atomic, so the validator body's own loops are not budgeted.

The prologue reads the entry array's first word and the buffer word the walk
module calls `w8`; the frame conditions below are the caller's — the two wiped
ranges (`errA`'s sixteen bytes and the container frame at `next0 + 552`) and the
cursor slot are outside the entry array, the buffer and the cursor read.  They
are the same disjointness facts the cutpoint surface carries, at the entry.

The prologue literal is `blockEntry` and the guard block is `block39`, both
nameable through `walkRealFunction.findBlock`; their parse correspondence is the
walk module's own elaboration-time `#guard`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeWalkEntrySim
import LeanLLVM.Refinement.BlockEval
import LeanLLVM.Parser

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace LeanLLVM.Refinement.JsonTapeEntrySim

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.JsonTapeWalkIR
open LeanLLVM.Refinement.JsonTapeWalkEntrySim

/-! ### Instruction vocabulary the prologue needs

One tail-generic step per instruction shape in `blockEntry`, plus the two
address forms (`i8` offset `+1` and `-1`) the prologue's `getelementptr`s use.
Each is `denoteCode_cons_of` at one `evalInstr` unfolding, so a block proof is a
rewrite chain rather than an authoring act. -/

theorem evalInstr_alloca (calls : Calls) (s : State) (d : String) (ty : Ty)
    (al : Nat) :
    evalInstr calls s (.alloca d ty al) =
      some { s with env := (d, .ptr s.next) :: s.env, next := s.next + ty.sizeBytes } :=
  rfl

theorem denoteCode_alloca (calls : Calls) (env : Env) (s : State) (d : String)
    (ty : Ty) (al : Nat) (is : List Instr) :
    denoteCode calls (.alloca d ty al :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .ptr s.next) :: env) { s with next := s.next + ty.sizeBytes }) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _ (evalInstr_alloca calls (stateAt env s) d ty al)]
  rfl

/-- `%d = getelementptr i8, ptr %base, i64 1`. -/
theorem denoteCode_gep8_imm_one (calls : Calls) (env : Env) (s : State)
    (d base : String) {a : Nat} (hb : lookupName env base = some (.ptr a))
    (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.imm (.int 64 1#64)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + 1)) :: env) s) := by
  have hto : ((1#64 : BitVec 64).signExtend 64).toNat = 1 := by decide
  rw [denoteCode_cons_of calls
    (.gep d (.int 8) (.reg base) (.imm (.int 64 1#64))) is (stateAt env s) _
    (evalInstr_gep_i8 (hb := evalOperand_reg_of env s base (.ptr a) hb)
      (ho := rfl) (hpos := by rw [hto]; decide))]
  simp [stateAt, State.bind, Ty.sizeBytes, hto]

/-- `%d = getelementptr i8, ptr %base, i64 -1`: the backward offset `-1`, which
the model admits while the base is at least one byte. -/
theorem denoteCode_gep8_imm_neg_one (calls : Calls) (env : Env) (s : State)
    (d base : String) {a : Nat} (hb : lookupName env base = some (.ptr a))
    (ha : 1 ≤ a) (is : List Instr) :
    denoteCode calls
        (.gep d (.int 8) (.reg base) (.imm (.int 64 0xffffffffffffffff#64)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a - 1)) :: env) s) := by
  have hto : ((0xffffffffffffffff#64 : BitVec 64).signExtend 64).toNat = 2 ^ 64 - 1 := by
    decide
  have hpt : a - (2 ^ 64 -
      ((0xffffffffffffffff#64 : BitVec 64).signExtend 64).toNat) * (Ty.int 8).sizeBytes =
      a - 1 := by
    rw [hto]; simp [Ty.sizeBytes]
  rw [denoteCode_cons_of calls
    (.gep d (.int 8) (.reg base) (.imm (.int 64 0xffffffffffffffff#64))) is
    (stateAt env s) _
    (evalInstr_gep_back (elemTy := .int 8)
      (hb := evalOperand_reg_of env s base (.ptr a) hb)
      (ho := rfl)
      (hneg := by rw [hto]; omega)
      (hk := by rw [hto]; simp [Ty.sizeBytes]; omega))]
  rw [hpt]
  simp [stateAt, State.bind]

/-- A `lifetime.start` marker: the callee writes nothing, so the state is the
same before and after the call. -/
theorem evalInstr_lifetime_start (sub : Calls) (s : State) (n : BitVec 64)
    {p : String} {a : Nat} (hp : lookupName s.env p = some (.ptr a)) :
    evalInstr (walkCalls sub) s
      (.callVoid "llvm.lifetime.start.p0"
        [(.int 64, .imm (.int 64 n)), (.ptr, .reg p)]) = some s := by
  simp only [evalInstr]
  rw [show evalOperands s
      [(.int 64, .imm (.int 64 n)), (.ptr, .reg p)] =
      some [.int 64 n, .ptr a] from by
    simp [evalOperands, LeanLLVM.evalOperand_reg_of hp, evalOperand_lit_of]]
  simp [walkCalls]

theorem denoteCode_lifetime_start (sub : Calls) (env : Env) (s : State)
    (n : BitVec 64) {p : String} {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode (walkCalls sub)
        (.callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 n)), (.ptr, .reg p)] :: is)
        (stateAt env s) =
      denoteCode (walkCalls sub) is (stateAt env s) := by
  rw [denoteCode_cons_of (walkCalls sub) _ _ (stateAt env s) _
    (evalInstr_lifetime_start sub (stateAt env s) n (by simpa [stateAt] using hp))]

/-- The four-argument `memset` the prologue issues: it leaves the environment
and the allocator cursor alone and writes its count of zero bytes. -/
theorem evalInstr_memset4 (sub : Calls) (s : State) (n : BitVec 64)
    {p : String} {a : Nat} (hp : lookupName s.env p = some (.ptr a)) :
    evalInstr (walkCalls sub) s
      (.callVoid "llvm.memset.p0.i64"
        [(.ptr, .reg p), (.int 8, .imm (.int 8 (0x00#8))),
         (.int 64, .imm (.int 64 n)), (.int 1, .imm (.int 1 (0x0#1)))]) =
      some { s with mem := writeBytes s.mem a (List.replicate n.toNat (0 : UInt8)) } := by
  simp only [evalInstr]
  have hargs : evalOperands s
      [(.ptr, .reg p), (.int 8, .imm (.int 8 (0x00#8))),
       (.int 64, .imm (.int 64 n)), (.int 1, .imm (.int 1 (0x0#1)))] =
      some [.ptr a, .int 8 (0x00#8), .int 64 n, .int 1 (0x0#1)] := by
    simp [evalOperands, LeanLLVM.evalOperand_reg_of hp, evalOperand_lit_of]
  rw [hargs]
  simp [walkCalls]

theorem denoteCode_memset4 (sub : Calls) (env : Env) (s : State)
    (n : BitVec 64) {p : String} {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode (walkCalls sub)
        (.callVoid "llvm.memset.p0.i64"
          [(.ptr, .reg p), (.int 8, .imm (.int 8 (0x00#8))),
           (.int 64, .imm (.int 64 n)), (.int 1, .imm (.int 1 (0x0#1)))] :: is)
        (stateAt env s) =
      denoteCode (walkCalls sub) is
        (stateAt env { s with mem := writeBytes s.mem a (List.replicate n.toNat (0 : UInt8)) }) := by
  rw [denoteCode_cons_of (walkCalls sub) _ _ (stateAt env s) _
    (evalInstr_memset4 sub (stateAt env s) n (by simpa [stateAt] using hp))]
  rfl

/-- An integer store of a literal, at the width's own byte count. -/
theorem denoteCode_store_int_imm (calls : Calls) (env : Env) (s : State)
    (w : Nat) {x : BitVec w} {p : String} {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int w) (.imm (.int w x)) (.reg p) :: is)
        (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat ((w + 7) / 8)) }) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_store (vv := .int w x) (a := a)
      (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat ((w + 7) / 8)) })
      (hv := evalOperand_lit_of (stateAt env s) w x)
      (hp := evalOperand_reg_of env s p (.ptr a) hp)
      (hs := by simp [storeValue, stateAt]))]

/-- A pointer store of a register. -/
theorem denoteCode_store_ptr_reg (calls : Calls) (env : Env) (s : State)
    {v : String} {x a : Nat} {p : String}
    (hv : lookupName env v = some (.ptr x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store .ptr (.reg v) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x 8) }) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_store (vv := .ptr x) (a := a)
      (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x 8) })
      (hv := evalOperand_reg_of env s v (.ptr x) hv)
      (hp := evalOperand_reg_of env s p (.ptr a) hp)
      (hs := by simp [storeValue, stateAt]))]

/-- A pointer store of a global symbol's address. -/
theorem denoteCode_store_ptr_global (calls : Calls) (env : Env) (s : State)
    {g : String} {x a : Nat} {p : String}
    (hg : lookupName env g = some (.ptr x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store .ptr (.global g) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x 8) }) := by
  have hgv : evalOperand (stateAt env s) (.global g) = some (.ptr x) := by
    simp only [evalOperand, stateAt]
    rw [hg]
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_store (vv := .ptr x) (a := a)
      (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x 8) })
      (hv := hgv)
      (hp := evalOperand_reg_of env s p (.ptr a) hp)
      (hs := by simp [storeValue, stateAt]))]

/-- A 32-bit load at the four bytes the width occupies. -/
theorem loadValue_i32_of_readBytes {m : Mem} {a : Nat} {x : BitVec 32}
    (hr : readBytes m a 4 = some (natToBytes x.toNat 4)) :
    loadValue m (.int 32) a = some (.int 32 x) := by
  simp only [loadValue, show (32 + 7) / 8 = 4 from rfl]
  rw [if_neg (by decide)]
  simp only [hr, natToBytes_toNat]
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 from by decide, Nat.mod_eq_of_lt x.isLt]
  have hx : BitVec.ofNat 32 x.toNat = x := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  rw [hx]

theorem denoteCode_load32 (calls : Calls) (env : Env) (s : State)
    (d p : String) {a : Nat} {x : BitVec 32}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some (natToBytes x.toNat 4)) (is : List Instr) :
    denoteCode calls (.load d (.int 32) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 32 x) :: env) s) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_load (hp := evalOperand_reg_of env s p (.ptr a) hp)
      (hv := by simpa only [stateAt] using loadValue_i32_of_readBytes hv))]
  simp [stateAt, State.bind]

/-- `%d = icmp ugt i64 %a, %b`. -/
theorem denoteCode_icmp_ugt_reg (calls : Calls) (env : Env) (s : State)
    (d a b : String) {x y : BitVec 64}
    (ha : lookupName env a = some (.int 64 x))
    (hb : lookupName env b = some (.int 64 y)) (is : List Instr) :
    denoteCode calls (.icmp d .ugt 64 (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_icmp (ha := evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := evalOperand_reg_of env s b (.int 64 y) hb))]
  simp [stateAt, State.bind]

/-- The `ugt` reading is the `ult` reading with the operands exchanged. -/
theorem evalICmp_ugt_eq_ult (a b : BitVec 64) :
    evalICmp .ugt a b = evalICmp .ult b a := rfl

/-! ### The prologue's memory chain -/

/-- Reading the cursor slot after the prologue's ten writes: the slot's own
store is read back, and every later write is outside it. -/
theorem read_entryChain_cursor (m : Mem) (N errA : Nat) (c : List UInt8)
    (b3 b4 b5 b7 b8 b9 b10 : List UInt8) (hc : c.length = 8)
    (herr : errA + 16 ≤ N + 24 ∨ N + 32 ≤ errA) :
    readBytes
      (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes
        (writeBytes (writeBytes (writeBytes (writeBytes m (N + 24) c)
          errA (List.replicate 16 0)) (N + 1744) b3) (N + 1752) b4)
        (N + 1760) b5) (N + 552) (List.replicate 1192 0))
        (N + 560) b7) (N + 568) b8) (N + 576) b9) (N + 1664) b10)
      (N + 24) 8 = some c := by
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 1664) (by omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 576) (by omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 568) (by omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 560) (by omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 552)
    (by simp only [List.length_replicate]; omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 1760) (by omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 1752) (by omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) (N + 1744) (by omega)]
  rw [readBytes_writeBytes_outside _ _ 8 (N + 24) errA (by
    simp only [List.length_replicate]
    rcases herr with h | h
    · right; exact h
    · left; omega)]
  rw [show 8 = c.length from hc.symm, readBytes_writeBytes_same m c]

/-- Reading any tail beyond the prologue's wiped ranges: the ten writes are
outside it, so the read is the incoming memory's. -/
theorem read_entryChain_above (m : Mem) (N errA : Nat) (c : List UInt8)
    (b3 b4 b5 b7 b8 b9 b10 : List UInt8) (addr len : Nat) (hc : c.length = 8)
    (z16 z1192 : List UInt8) (hz16 : z16.length = 16) (hz1192 : z1192.length = 1192)
    (hcur : addr + len ≤ N + 24 ∨ N + 32 ≤ addr)
    (herr : errA + 16 ≤ addr ∨ addr + len ≤ errA)
    (h552 : addr + len ≤ N + 552) :
    readBytes
      (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes
        (writeBytes (writeBytes (writeBytes (writeBytes m (N + 24) c)
          errA z16) (N + 1744) b3) (N + 1752) b4)
        (N + 1760) b5) (N + 552) z1192)
        (N + 560) b7) (N + 568) b8) (N + 576) b9) (N + 1664) b10)
      addr len = readBytes m addr len := by
  rw [readBytes_writeBytes_outside _ _ len addr (N + 1664) (by omega)]
  rw [readBytes_writeBytes_outside _ _ len addr (N + 576) (by omega)]
  rw [readBytes_writeBytes_outside _ _ len addr (N + 568) (by omega)]
  rw [readBytes_writeBytes_outside _ _ len addr (N + 560) (by omega)]
  rw [readBytes_writeBytes_outside _ _ len addr (N + 552)
    (by rw [hz1192]; omega)]
  rw [readBytes_writeBytes_outside _ _ len addr (N + 1760) (by omega)]
  rw [readBytes_writeBytes_outside _ _ len addr (N + 1752) (by omega)]
  rw [readBytes_writeBytes_outside _ _ len addr (N + 1744) (by omega)]
  rw [readBytes_writeBytes_outside _ _ len addr errA (by
    rw [hz16]
    rcases herr with h | h
    · right; exact h
    · left; exact h)]
  rw [readBytes_writeBytes_outside m c len addr (N + 24) (by
    rcases hcur with h | h
    · left; exact h
    · right; rw [hc]; exact h)]

/-! ### The prologue's cutpoints

The prologue is proved in seven declarations, one per run of consecutive
instructions, instead of one chain over the whole block.  Each is stated over an
abstract environment and state and a remaining instruction list `is`, so its
proof never carries more than its own instructions' state; the composition in
`blockEntry_run` then costs one rewrite per cutpoint.  The addresses a later
cutpoint needs are hypotheses: the environment cells were fixed by an earlier
step while the allocator cursor has already moved. -/

/-- The eight allocations: the cursor advances by the entry record's 1768 bytes
and the eight cells are `%15`–`%22` at the offsets the prologue reads. -/
theorem blockEntry_alloc_run (sub : Calls) (env : Env) (s : State) (is : List Instr) :
    denoteCode (walkCalls sub)
      (.alloca "%15" (.int 32) 4 :: .alloca "%16" (.int 64) 8 ::
       .alloca "%17" (.int 32) 4 :: .alloca "%18" (.int 64) 8 ::
       .alloca "%19" (.int 64) 8 :: .alloca "%20" (.array 520 (.int 8)) 16 ::
       .alloca "%21" (.struct "OdCur" 1192) 8 ::
       .alloca "%22" (.struct "Err" 24) 8 :: is) (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (("%22", .ptr (s.next + 1744)) :: ("%21", .ptr (s.next + 552)) ::
         ("%20", .ptr (s.next + 32)) :: ("%19", .ptr (s.next + 24)) ::
         ("%18", .ptr (s.next + 16)) :: ("%17", .ptr (s.next + 12)) ::
         ("%16", .ptr (s.next + 4)) :: ("%15", .ptr s.next) :: env)
        { s with next := s.next + 1768 }) := by
  rw [denoteCode_alloca (d := "%15") (ty := .int 32) (al := 4)]
  rw [denoteCode_alloca (d := "%16") (ty := .int 64) (al := 8)]
  rw [denoteCode_alloca (d := "%17") (ty := .int 32) (al := 4)]
  rw [denoteCode_alloca (d := "%18") (ty := .int 64) (al := 8)]
  rw [denoteCode_alloca (d := "%19") (ty := .int 64) (al := 8)]
  rw [denoteCode_alloca (d := "%20") (ty := .array 520 (.int 8)) (al := 16)]
  rw [denoteCode_alloca (d := "%21") (ty := .struct "OdCur" 1192) (al := 8)]
  rw [denoteCode_alloca (d := "%22") (ty := .struct "Err" 24) (al := 8)]
  rfl

/-- The four lifetime markers and the cursor slot's zero store: no cell is bound
and the slot at `%19` receives its eight zero bytes. -/
theorem blockEntry_init_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a19 a20 a21 a22 : Nat}
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h20 : lookupName env "%20" = some (.ptr a20))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22)) :
    denoteCode (walkCalls sub)
      (.callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 8#64)), (.ptr, .reg "%19")] ::
       .store (.int 64) (.imm (.int 64 0#64)) (.reg "%19") ::
       .callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 520#64)), (.ptr, .reg "%20")] ::
       .callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 1192#64)), (.ptr, .reg "%21")] ::
       .callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 24#64)), (.ptr, .reg "%22")] :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt env { s with mem := writeBytes s.mem a19 (natToBytes 0 8) }) := by
  rw [denoteCode_lifetime_start (n := 8#64) (p := "%19") (hp := h19)]
  rw [denoteCode_store_int_imm (w := 64) (x := 0#64) (p := "%19") (hp := h19)]
  rw [denoteCode_lifetime_start (n := 520#64) (p := "%20") (hp := h20)]
  rw [denoteCode_lifetime_start (n := 1192#64) (p := "%21") (hp := h21)]
  rw [denoteCode_lifetime_start (n := 24#64) (p := "%22") (hp := h22)]
  rfl

/-- The two error-record addresses and the buffer address, the error record's
sixteen zero bytes, and the window word's load out of the buffer at `%8 + 8`. -/
theorem blockEntry_guard_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    (w8 : BitVec 64) {a13 a8 : Nat}
    (h13 : lookupName env "%13" = some (.ptr a13))
    (h8 : lookupName env "%8" = some (.ptr a8))
    (hread : readBytes s.mem (a8 + 8) 8 = some (natToBytes w8.toNat 8))
    (herr : a13 + 16 ≤ a8 + 8 ∨ a8 + 16 ≤ a13) :
    denoteCode (walkCalls sub)
      (.gep "%23" (.int 8) (.reg "%13") (.imm (.int 64 4#64)) ::
       .gep "%24" (.int 8) (.reg "%13") (.imm (.int 64 8#64)) ::
       .gep "%25" (.int 8) (.reg "%8") (.imm (.int 64 8#64)) ::
       .callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%13"), (.int 8, .imm (.int 8 0#8)),
          (.int 64, .imm (.int 64 16#64)), (.int 1, .imm (.int 1 0#1))] ::
       .load "%26" (.int 64) (.reg "%25") :: is) (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (("%26", .int 64 w8) :: ("%25", .ptr (a8 + 8)) ::
         ("%24", .ptr (a13 + 8)) :: ("%23", .ptr (a13 + 4)) :: env)
        { s with mem := writeBytes s.mem a13 (List.replicate 16 0) }) := by
  rw [denoteCode_gep8_imm (d := "%23") (base := "%13") (k := 4#64) (a := a13)
    (hb := h13) (hpos := by decide)]
  rw [denoteCode_gep8_imm (d := "%24") (base := "%13") (k := 8#64) (a := a13)
    (hb := by simp [lookupName, h13]) (hpos := by decide)]
  rw [denoteCode_gep8_imm (d := "%25") (base := "%8") (k := 8#64) (a := a8)
    (hb := by simp [lookupName, h8]) (hpos := by decide)]
  rw [denoteCode_memset4 (sub := sub) (n := 16#64) (p := "%13")
    (a := a13) (hp := by simp [lookupName, h13])]
  rw [denoteCode_load64 (d := "%26") (p := "%25") (v := w8) (a := a8 + 8)
    (hp := by simp [lookupName])
    (hv := by
      show readBytes (writeBytes s.mem a13 (List.replicate (16#64).toNat 0))
        (a8 + 8) 8 = some (natToBytes w8.toNat 8)
      rw [readBytes_writeBytes_outside s.mem (List.replicate (16#64).toNat 0) 8
        (a8 + 8) a13 (by
          rcases herr with h | h
          · right; simpa using h
          · left; omega)]
      exact hread)]
  simp only [Ty.sizeBytes, BitVec.signExtend_eq, BitVec.toNat_ofNat]

/-- The error record's three writes, the last storing its own pointer. -/
theorem blockEntry_err_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a22 strA : Nat}
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hstr : lookupName env "@.str" = some (.ptr strA)) :
    denoteCode (walkCalls sub)
      (.store (.int 32) (.imm (.int 32 1#32)) (.reg "%22") ::
       .gep "%27" (.int 8) (.reg "%22") (.imm (.int 64 8#64)) ::
       .store (.int 64) (.imm (.int 64 0#64)) (.reg "%27") ::
       .gep "%28" (.int 8) (.reg "%22") (.imm (.int 64 16#64)) ::
       .store .ptr (.global "@.str") (.reg "%28") :: is) (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt (("%28", .ptr (a22 + 16)) :: ("%27", .ptr (a22 + 8)) :: env)
        { s with mem :=
            (writeBytes (writeBytes (writeBytes s.mem a22 (natToBytes 1 4))
              (a22 + 8) (natToBytes 0 8)) (a22 + 16) (natToBytes strA 8)) }) := by
  rw [denoteCode_store_int_imm (w := 32) (x := 1#32) (p := "%22") (a := a22) (hp := h22)]
  rw [denoteCode_gep8_imm (d := "%27") (base := "%22") (k := 8#64) (a := a22)
    (hb := h22) (hpos := by decide)]
  rw [denoteCode_store_int_imm (w := 64) (x := 0#64) (p := "%27") (a := a22 + 8)
    (hp := by simp [lookupName])]
  rw [denoteCode_gep8_imm (d := "%28") (base := "%22") (k := 16#64) (a := a22)
    (hb := by simp [lookupName, h22]) (hpos := by decide)]
  rw [denoteCode_store_ptr_global (g := "@.str") (x := strA) (p := "%28") (a := a22 + 16)
    (hg := by simp [lookupName, hstr]) (hp := by simp [lookupName])]
  simp only [Ty.sizeBytes, BitVec.signExtend_eq, BitVec.toNat_ofNat]

/-- The container frame's memset and the two cursor words the walk reads. -/
theorem blockEntry_frame_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a21 epA : Nat} {n : Nat}
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA)) :
    denoteCode (walkCalls sub)
      (.callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%21"), (.int 8, .imm (.int 8 0#8)),
          (.int 64, .imm (.int 64 1192#64)), (.int 1, .imm (.int 1 0#1))] ::
       .gep "%29" (.int 8) (.reg "%21") (.imm (.int 64 8#64)) ::
       .store (.int 64) (.reg "%2") (.reg "%29") ::
       .gep "%30" (.int 8) (.reg "%21") (.imm (.int 64 16#64)) ::
       .store .ptr (.reg "%3") (.reg "%30") :: is) (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt (("%30", .ptr (a21 + 16)) :: ("%29", .ptr (a21 + 8)) :: env)
        { s with mem :=
            (writeBytes (writeBytes (writeBytes s.mem a21 (List.replicate 1192 0))
              (a21 + 8) (natToBytes (BitVec.ofNat 64 n).toNat 8))
              (a21 + 16) (natToBytes epA 8)) }) := by
  rw [denoteCode_memset4 (sub := sub) (n := 1192#64) (p := "%21") (a := a21) (hp := h21)]
  rw [denoteCode_gep8_imm (d := "%29") (base := "%21") (k := 8#64) (a := a21)
    (hb := h21) (hpos := by decide)]
  rw [denoteCode_store64 (v := "%2") (p := "%29") (x := BitVec.ofNat 64 n)
    (a := a21 + 8) (hv := by simp [lookupName, h2]) (hp := by simp [lookupName])]
  rw [denoteCode_gep8_imm (d := "%30") (base := "%21") (k := 16#64) (a := a21)
    (hb := by simp [lookupName, h21]) (hpos := by decide)]
  rw [denoteCode_store_ptr_reg (v := "%3") (p := "%30") (x := epA)
    (a := a21 + 16) (hv := by simp [lookupName, h3]) (hp := by simp [lookupName])]
  simp only [Ty.sizeBytes, BitVec.signExtend_eq, BitVec.toNat_ofNat]

/-- The two container-stack stores and the five pointer cells `%31`–`%35`. -/
theorem blockEntry_window_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a21 a22 winA o : Nat}
    (h1 : lookupName env "%1" = some (.ptr winA))
    (h9 : lookupName env "%9" = some (.ptr o))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hwin : 1 ≤ winA) :
    denoteCode (walkCalls sub)
      (.gep "%31" (.int 8) (.reg "%21") (.imm (.int 64 24#64)) ::
       .store (.int 64) (.imm (.int 64 0xffffffffffffffff#64)) (.reg "%31") ::
       .gep "%32" (.int 8) (.reg "%21") (.imm (.int 64 1112#64)) ::
       .store .ptr (.reg "%22") (.reg "%32") ::
       .gep "%33" (.int 8) (.reg "%1") (.imm (.int 64 0xffffffffffffffff#64)) ::
       .gep "%34" (.int 8) (.reg "%1") (.imm (.int 64 1#64)) ::
       .gep "%35" (.int 8) (.reg "%9") (.imm (.int 64 8#64)) :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (("%35", .ptr (o + 8)) :: ("%34", .ptr (winA + 1)) ::
         ("%33", .ptr (winA - 1)) :: ("%32", .ptr (a21 + 1112)) ::
         ("%31", .ptr (a21 + 24)) :: env)
        { s with mem :=
            (writeBytes (writeBytes s.mem (a21 + 24)
              (natToBytes (0xffffffffffffffff#64).toNat 8)) (a21 + 1112) (natToBytes a22 8)) }) := by
  rw [denoteCode_gep8_imm (d := "%31") (base := "%21") (k := 24#64) (a := a21)
    (hb := h21) (hpos := by decide)]
  rw [denoteCode_store_int_imm (w := 64) (x := 0xffffffffffffffff#64) (p := "%31")
    (a := a21 + 24) (hp := by simp [lookupName])]
  rw [denoteCode_gep8_imm (d := "%32") (base := "%21") (k := 1112#64) (a := a21)
    (hb := by simp [lookupName, h21]) (hpos := by decide)]
  rw [denoteCode_store_ptr_reg (v := "%22") (p := "%32") (x := a22) (a := a21 + 1112)
    (hv := by simp [lookupName, h22]) (hp := by simp [lookupName])]
  rw [denoteCode_gep8_imm_neg_one (d := "%33") (base := "%1") (a := winA)
    (hb := by simp [lookupName, h1]) (ha := hwin)]
  rw [denoteCode_gep8_imm_one (d := "%34") (base := "%1") (a := winA)
    (hb := by simp [lookupName, h1])]
  rw [denoteCode_gep8_imm (d := "%35") (base := "%9") (k := 8#64) (a := o)
    (hb := by simp [lookupName, h9]) (hpos := by decide)]
  simp only [Ty.sizeBytes, BitVec.signExtend_eq, BitVec.toNat_ofNat]

/-- The guard word's own load, zero extension and comparison: the three cells the
prologue's condition reads. -/
theorem blockEntry_guard32_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    (ep : List Nat) (n : Nat) {epA : Nat}
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (hread : readBytes s.mem epA 4 =
      some (natToBytes (BitVec.ofNat 32 (epAt ep n 0)).toNat 4)) :
    denoteCode (walkCalls sub)
      (.load "%36" (.int 32) (.reg "%3") ::
       .zext "%37" 32 64 (.reg "%36") ::
       .icmp "%38" .ugt 64 (.reg "%2") (.reg "%37") :: is) (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (("%38", .int 1 (evalICmp .ugt (BitVec.ofNat 64 n)
            (BitVec.ofNat 64 (BitVec.ofNat 32 (epAt ep n 0)).toNat))) ::
         ("%37", .int 64 (BitVec.ofNat 64 (BitVec.ofNat 32 (epAt ep n 0)).toNat)) ::
         ("%36", .int 32 (BitVec.ofNat 32 (epAt ep n 0))) :: env) s) := by
  rw [denoteCode_load32 (d := "%36") (p := "%3") (x := BitVec.ofNat 32 (epAt ep n 0))
    (a := epA) (hp := h3) (hv := hread)]
  rw [denoteCode_zext (d := "%37") (v := "%36") (wIn := 32) (wOut := 64)
    (x := BitVec.ofNat 32 (epAt ep n 0)) (hv := by simp [lookupName])]
  rw [denoteCode_icmp_ugt_reg (d := "%38") (a := "%2") (b := "%37")
    (x := BitVec.ofNat 64 n)
    (y := BitVec.ofNat 64 (BitVec.ofNat 32 (epAt ep n 0)).toNat)
    (ha := by simp [lookupName, h2]) (hb := by simp [lookupName])]

/-! ### The prologue's run -/

theorem blockEntry_run (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n epA errA a8 o winA strA next0 : Nat) (w8 : BitVec 64)
    (hpc : s0.pc = walkEntryLabel) (hpre : s0.pre = some walkEntryLabel)
    (hnext : s0.next = next0)
    (h1 : lookupName env "%1" = some (.ptr winA))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h8 : lookupName env "%8" = some (.ptr a8))
    (h9 : lookupName env "%9" = some (.ptr o))
    (h13 : lookupName env "%13" = some (.ptr errA))
    (hstr : lookupName env "@.str" = some (.ptr strA))
    (hwin : 1 ≤ winA)
    (hn : n < 2 ^ 64)
    (hep0_32 : epAt ep n 0 < 2 ^ 32)
    (hread26 : readBytes s0.mem (a8 + 8) 8 = some (natToBytes w8.toNat 8))
    (hepMem : ∀ j, j ≤ ep.length →
      readBytes s0.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4))
    (hepA_end : epA + (ep.length + 1) * 4 ≤ s0.next + 552)
    (hcurEp : s0.next + 32 ≤ epA)
    (herrataEp : errA + 16 ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ errA)
    (ha8cur : s0.next + 32 ≤ a8 + 8)
    (ha8err : errA + 16 ≤ a8 + 8 ∨ a8 + 16 ≤ errA)
    (hcurErr : errA + 16 ≤ s0.next + 24 ∨ s0.next + 32 ≤ errA) :
    ∃ s1, denoteCode (walkCalls sub) blockEntry.instrs (stateAt env s0) = some s1 ∧
      EntryRun ep n epA errA a8 w8 next0 s1 s1 ∧
      s1.pc = s0.pc ∧ s1.pre = s0.pre ∧ s1.next = s0.next + 1768 := by
  exact ⟨_, by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the prologue's run
    simp only [blockEntry]
    rw [blockEntry_alloc_run]
    rw [blockEntry_init_run (a19 := s0.next + 24) (a20 := s0.next + 32)
      (a21 := s0.next + 552) (a22 := s0.next + 1744)
      (h19 := by simp [lookupName]) (h20 := by simp [lookupName])
      (h21 := by simp [lookupName]) (h22 := by simp [lookupName])]
    rw [blockEntry_guard_run (w8 := w8) (a13 := errA) (a8 := a8)
      (h13 := by simp [lookupName, h13]) (h8 := by simp [lookupName, h8])
      (hread := by
        show readBytes (writeBytes s0.mem (s0.next + 24) (natToBytes 0 8)) (a8 + 8) 8 =
          some (natToBytes w8.toNat 8)
        rw [readBytes_writeBytes_outside s0.mem (natToBytes 0 8) 8 (a8 + 8) (s0.next + 24) (by
          right; rw [natToBytes_length]; omega)]
        exact hread26)
      (herr := ha8err)]
    rw [blockEntry_err_run (a22 := s0.next + 1744) (strA := strA)
      (h22 := by simp [lookupName]) (hstr := by simp [lookupName, hstr])]
    rw [blockEntry_frame_run (a21 := s0.next + 552) (epA := epA) (n := n)
      (h21 := by simp [lookupName]) (h2 := by simp [lookupName, h2])
      (h3 := by simp [lookupName, h3])]
    rw [blockEntry_window_run (a21 := s0.next + 552) (a22 := s0.next + 1744)
      (winA := winA) (o := o)
      (h1 := by simp [lookupName, h1]) (h9 := by simp [lookupName, h9])
      (h21 := by simp [lookupName]) (h22 := by simp [lookupName]) (hwin := hwin)]
    -- the prologue's writes in the address form the memory-chain lemmas state
    rw [show (s0.next + 1744) + 8 = s0.next + 1752 from by omega]
    rw [show (s0.next + 1744) + 16 = s0.next + 1760 from by omega]
    rw [show (s0.next + 552) + 8 = s0.next + 560 from by omega]
    rw [show (s0.next + 552) + 16 = s0.next + 568 from by omega]
    rw [show (s0.next + 552) + 24 = s0.next + 576 from by omega]
    rw [show (s0.next + 552) + 1112 = s0.next + 1664 from by omega]
    rw [blockEntry_guard32_run (ep := ep) (n := n) (epA := epA)
      (h2 := by simp [lookupName, h2]) (h3 := by simp [lookupName, h3])
      (hread := by
        have hherr : errA + 16 ≤ epA ∨ epA + 4 ≤ errA := by
          rcases herrataEp with h | h
          · left; exact h
          · right; omega
        -- reduce the state builder's memory projection so the chain rewrite matches
        dsimp only []
        rw [read_entryChain_above (m := s0.mem) (N := s0.next) (errA := errA)
          (addr := epA) (len := 4)
          (z16 := List.replicate 16 0) (z1192 := List.replicate 1192 0)
          (hc := by simp only [natToBytes_length])
          (hz16 := by simp) (hz1192 := by simp)
          (hcur := by right; exact hcurEp)
          (herr := hherr)
          (h552 := by omega)]
        rw [show (BitVec.ofNat 32 (epAt ep n 0)).toNat = epAt ep n 0 from by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep0_32]]
        simpa using hepMem 0 (by omega))]
    rfl
  · -- the structure's fields at the run's last state
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- next
      simp only [stateAt, State.bindAll]
      rw [hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · simp [stateAt, State.bindAll, lookupName, hnext]
    · -- %25
      simp [stateAt, State.bindAll, lookupName]
    · -- %26
      simp [stateAt, State.bindAll, lookupName]
    · -- %36
      simp [stateAt, State.bindAll, lookupName]
    · -- %37
      have hy : (BitVec.ofNat 32 (epAt ep n 0)).toNat = epAt ep n 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep0_32]
      simp [stateAt, State.bindAll, lookupName, hy]
    · -- %38
      have hy : (BitVec.ofNat 32 (epAt ep n 0)).toNat = epAt ep n 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep0_32]
      have hy64 : epAt ep n 0 < 2 ^ 64 := by omega
      simp [stateAt, State.bindAll, lookupName, hy]
      by_cases hg : epAt ep n 0 < n
      · rw [if_pos hg]
        exact evalICmp_ugt_ofNat hn hy64 hg
      · rw [if_neg hg, evalICmp_ugt_eq_ult]
        exact evalICmp_ult_ofNat_false hy64 hn hg
    · -- the cursor slot
      have hz : (0#64 : BitVec 64).toNat = 0 := by decide
      simp only [stateAt, State.bindAll, hz]
      rw [← hnext]
      exact read_entryChain_cursor s0.mem s0.next errA _ _ _ _ _ _ _ _
        (by simp [natToBytes_length]) hcurErr
    · -- the entry array
      intro j hj
      simp only [stateAt, State.bindAll]
      have hherr : errA + 16 ≤ epA + j * 4 ∨ epA + j * 4 + 4 ≤ errA := by
        rcases herrataEp with h | h
        · left; omega
        · right; omega
      rw [read_entryChain_above (m := s0.mem) (N := s0.next) (errA := errA)
        (addr := epA + j * 4) (len := 4)
        (z16 := List.replicate 16 0) (z1192 := List.replicate 1192 0)
        (hc := by simp [natToBytes_length])
        (hz16 := by simp) (hz1192 := by simp)
        (hcur := by right; omega)
        (herr := hherr)
        (h552 := by omega)]
      exact hepMem j hj
  · rfl
  · rfl
  · rfl⟩

/-! ### The guard step -/

theorem blockEntry_step_guarded (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n epA errA a8 o winA strA next0 : Nat) (w8 : BitVec 64)
    (hpc : s0.pc = walkEntryLabel) (hpre : s0.pre = some walkEntryLabel)
    (hnext : s0.next = next0)
    (h1 : lookupName env "%1" = some (.ptr winA))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h8 : lookupName env "%8" = some (.ptr a8))
    (h9 : lookupName env "%9" = some (.ptr o))
    (h13 : lookupName env "%13" = some (.ptr errA))
    (hstr : lookupName env "@.str" = some (.ptr strA))
    (hwin : 1 ≤ winA)
    (hn : n < 2 ^ 64)
    (hep0_32 : epAt ep n 0 < 2 ^ 32)
    (hguard : epAt ep n 0 < n)
    (hread26 : readBytes s0.mem (a8 + 8) 8 = some (natToBytes w8.toNat 8))
    (hepMem : ∀ j, j ≤ ep.length →
      readBytes s0.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4))
    (hepA_end : epA + (ep.length + 1) * 4 ≤ s0.next + 552)
    (hcurEp : s0.next + 32 ≤ epA)
    (herrataEp : errA + 16 ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ errA)
    (ha8cur : s0.next + 32 ≤ a8 + 8)
    (ha8err : errA + 16 ≤ a8 + 8 ∨ a8 + 16 ≤ errA)
    (hcurErr : errA + 16 ≤ s0.next + 24 ∨ s0.next + 32 ≤ errA) :
    ∃ s1, LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s0) = .jump s1 ∧
      s1.pc = "39" ∧ s1.pre = some walkEntryLabel ∧
      EntryRun ep n epA errA a8 w8 next0 s1 s1 := by
  obtain ⟨sB, hbody, hentry, hpcB, hpreB, _⟩ :=
    blockEntry_run sub env s0 ep n epA errA a8 o winA strA next0 w8 hpc hpre hnext
      h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hread26 hepMem hepA_end hcurEp
      herrataEp ha8cur ha8err hcurErr
  have hb38 : lookupName sB.env "%38" = some (.int 1 1) := by
    rw [hentry.h38, if_pos hguard]
  have hpc0 : sB.pc = walkEntryLabel := by rw [hpcB, hpc]
  have hfind : walkRealFunction.findBlock walkEntryLabel = some blockEntry := by decide
  refine ⟨{ sB with pc := "39", pre := some sB.pc }, ?_, rfl, ?_, ?_⟩
  · have hpcst : (stateAt env s0).pc = walkEntryLabel := by simpa [stateAt] using hpc
    simp only [LeanLLVM.step, hpcst, hfind, hbody]
    simp [blockEntry, execTerm, evalOperand, hb38]
  · rw [hpc0]
  · exact { hentry with hpc := rfl, hpre := rfl }

/-- The guard-false control step from the exported entry to block `43`. -/
theorem blockEntry_step_unguarded (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n epA errA a8 o winA strA next0 : Nat) (w8 : BitVec 64)
    (hpc : s0.pc = walkEntryLabel) (hpre : s0.pre = some walkEntryLabel)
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
    ∃ s1, LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s0) = .jump s1 ∧
      s1.pc = "43" ∧ s1.pre = some walkEntryLabel ∧
      EntryRun ep n epA errA a8 w8 next0 s1 s1 := by
  obtain ⟨sB, hbody, hentry, hpcB, hpreB, _⟩ :=
    blockEntry_run sub env s0 ep n epA errA a8 o winA strA next0 w8 hpc hpre hnext
      h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hread26 hepMem hepA_end hcurEp
      herrataEp ha8cur ha8err hcurErr
  have hb38 : lookupName sB.env "%38" = some (.int 1 0) := by
    rw [hentry.h38, if_neg hge]
  have hpc0 : sB.pc = walkEntryLabel := by rw [hpcB, hpc]
  have hfind : walkRealFunction.findBlock walkEntryLabel = some blockEntry := by decide
  refine ⟨{ sB with pc := "43", pre := some sB.pc }, ?_, rfl, ?_, ?_⟩
  · have hpcst : (stateAt env s0).pc = walkEntryLabel := by simpa [stateAt] using hpc
    simp only [LeanLLVM.step, hpcst, hfind, hbody]
    simp [blockEntry, execTerm, evalOperand, hb38]
  · rw [hpc0]
  · exact { hentry with hpc := rfl, hpre := rfl }

/-! ### The entry phases -/

/-- A jump at one block is the state one fuel step later. -/
theorem runFuel_jump (calls : Calls) (f : Function) (s s' : State)
    (h : LeanLLVM.step calls f s = .jump s') :
    ∀ k, runFuel calls (k + 1) f s = runFuel calls k f s' := by
  intro k
  cases k with
  | zero => simp [runFuel, h]
  | succ k => simp [runFuel, h]

/-- The prologue's postcondition gives the memory half of `WalkSim` at the
guard, with the empty walk state: the empty record list and the empty stack are
vacuously held. -/
theorem entryRun_walkFrame {ep : List Nat} {n epA errA a8 : Nat} {w8 : BitVec 64}
    {next0 o : Nat} {s : State}
    (h : EntryRun ep n epA errA a8 w8 next0 s s) :
    WalkFrame s.mem n ep epA (next0 + 24) 0 o (next0 + 552) ⟨0, 0, 0, [], 0, []⟩ where
  hepMem := h.hepMem
  hxjMem := h.hmem19
  hbuf := by intro j hj; simp at hj
  hstk := by intro j hj; simp at hj

/-- One control step from the exported entry reaches the guard state `39` and
holds the frame there: the prologue phase. -/
noncomputable def entry_phase (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n epA errA a8 o winA strA next0 : Nat) (w8 : BitVec 64)
    (hpc : s0.pc = walkEntryLabel) (hpre : s0.pre = some walkEntryLabel)
    (hnext : s0.next = next0)
    (h1 : lookupName env "%1" = some (.ptr winA))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h8 : lookupName env "%8" = some (.ptr a8))
    (h9 : lookupName env "%9" = some (.ptr o))
    (h13 : lookupName env "%13" = some (.ptr errA))
    (hstr : lookupName env "@.str" = some (.ptr strA))
    (hwin : 1 ≤ winA)
    (hn : n < 2 ^ 64)
    (hep0_32 : epAt ep n 0 < 2 ^ 32)
    (hguard : epAt ep n 0 < n)
    (hread26 : readBytes s0.mem (a8 + 8) 8 = some (natToBytes w8.toNat 8))
    (hepMem : ∀ j, j ≤ ep.length →
      readBytes s0.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4))
    (hepA_end : epA + (ep.length + 1) * 4 ≤ s0.next + 552)
    (hcurEp : s0.next + 32 ≤ epA)
    (herrataEp : errA + 16 ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ errA)
    (ha8cur : s0.next + 32 ≤ a8 + 8)
    (ha8err : errA + 16 ≤ a8 + 8 ∨ a8 + 16 ≤ errA)
    (hcurErr : errA + 16 ≤ s0.next + 24 ∨ s0.next + 32 ≤ errA) :
    WalkPhase (walkCalls sub) walkRealFunction (stateAt env s0)
      n ep epA (next0 + 24) 0 o (next0 + 552) 1 1 := by
  classical
  let s2 := Classical.choose
    (blockEntry_step_guarded sub env s0 ep n epA errA a8 o winA strA next0 w8
      hpc hpre hnext h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hguard hread26
      hepMem hepA_end hcurEp herrataEp ha8cur ha8err hcurErr)
  have h2 := Classical.choose_spec
    (blockEntry_step_guarded sub env s0 ep n epA errA a8 o winA strA next0 w8
      hpc hpre hnext h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hguard hread26
      hepMem hepA_end hcurEp herrataEp ha8cur ha8err hcurErr)
  refine ⟨s2, ⟨0, 0, 0, [], 0, []⟩, ?_, entryRun_walkFrame h2.2.2.2, by decide⟩
  intro k
  rw [Nat.add_comm 1 k]
  exact runFuel_jump (walkCalls sub) walkRealFunction (stateAt env s0) s2 h2.1 k

/-- The guard block's own step: from the guard state `39` the frame survives to
the dispatch state `45`, so it is a phase. -/
noncomputable def guard_phase (sub : Calls) (s1 : State)
    (n : Nat) (ep : List Nat) (epA xslot xj o stkA next0 : Nat) (w26 : BitVec 64)
    (hpc : s1.pc = "39")
    (h21 : lookupName s1.env "%21" = some (.ptr (next0 + 552)))
    (h26 : lookupName s1.env "%26" = some (.int 64 w26))
    (hframe : WalkFrame s1.mem n ep epA xslot xj o stkA ⟨0, 0, 0, [], 0, []⟩) :
    WalkPhase (walkCalls sub) walkRealFunction s1 n ep epA xslot xj o stkA 1 1 := by
  classical
  let s' := Classical.choose
    (block39_run sub s1.env s1 n next0 o (next0 + 552) w26 hpc h21 h26)
  have h := Classical.choose_spec
    (block39_run sub s1.env s1 n next0 o (next0 + 552) w26 hpc h21 h26)
  have hbody : denoteCode (walkCalls sub) block39.instrs s1 = some s' := by
    simpa only [stateAt_self, s'] using h.1
  have hmem : s'.mem = s1.mem := h.2.1
  have hfind : walkRealFunction.findBlock "39" = some block39 := by decide
  have hstep : LeanLLVM.step (walkCalls sub) walkRealFunction s1 =
      .jump { s' with pc := "45", pre := some s'.pc } := by
    simp only [LeanLLVM.step, hpc, hfind, hbody]
    simp only [block39, execTerm]
  refine ⟨{ s' with pc := "45", pre := some s'.pc }, ⟨0, 0, 0, [], 0, []⟩, ?_, ?_,
    by decide⟩
  · intro k
    rw [Nat.add_comm 1 k]
    exact runFuel_jump (walkCalls sub) walkRealFunction s1 _ hstep k
  · have hm : ({ s' with pc := "45", pre := some s'.pc } : State).mem = s1.mem := hmem
    rw [hm]
    exact hframe

/-- The entry and guard phases compose to one two-block phase. -/
noncomputable def entry_guard_phase (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n epA errA a8 o winA strA next0 : Nat) (w8 : BitVec 64)
    (hpc : s0.pc = walkEntryLabel) (hpre : s0.pre = some walkEntryLabel)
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
    (hguard : epAt ep n 0 < n) :
    WalkPhase (walkCalls sub) walkRealFunction (stateAt env s0)
      n ep epA (next0 + 24) 0 o (next0 + 552) 2 2 := by
  classical
  let s2 := Classical.choose
    (blockEntry_step_guarded sub env s0 ep n epA errA a8 o winA strA next0 w8
      hpc hpre hnext h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hguard hread26
      hepMem hepA_end hcurEp herrataEp ha8cur ha8err hcurErr)
  have h2s := Classical.choose_spec
    (blockEntry_step_guarded sub env s0 ep n epA errA a8 o winA strA next0 w8
      hpc hpre hnext h1 h2 h3 h8 h9 h13 hstr hwin hn hep0_32 hguard hread26
      hepMem hepA_end hcurEp herrataEp ha8cur ha8err hcurErr)
  let s' := Classical.choose
    (block39_run sub s2.env s2 n next0 o (next0 + 552) w8
      h2s.2.1 h2s.2.2.2.h21 h2s.2.2.2.h26)
  have h3s := Classical.choose_spec
    (block39_run sub s2.env s2 n next0 o (next0 + 552) w8
      h2s.2.1 h2s.2.2.2.h21 h2s.2.2.2.h26)
  have hpc39 : s'.pc = "39" := by rw [h3s.2.2.1, h2s.2.1]
  have hbody : denoteCode (walkCalls sub) block39.instrs s2 = some s' := by
    simpa only [stateAt_self, s'] using h3s.1
  have hfind : walkRealFunction.findBlock "39" = some block39 := by decide
  have hpc2 : s2.pc = "39" := h2s.2.1
  have hstep : LeanLLVM.step (walkCalls sub) walkRealFunction s2 =
      .jump ({ s' with pc := "45", pre := some "39" } : State) := by
    simp only [LeanLLVM.step, hpc2, hfind, hbody]
    simp only [block39, execTerm]
    rw [hpc39]
  have hframe : WalkFrame s2.mem n ep epA (next0 + 24) 0 o (next0 + 552)
      ⟨0, 0, 0, [], 0, []⟩ := entryRun_walkFrame h2s.2.2.2
  refine ⟨{ s' with pc := "45", pre := some "39" }, ⟨0, 0, 0, [], 0, []⟩, ?_, ?_,
    by decide⟩
  · intro k
    rw [show 2 + k = (k + 1) + 1 from by omega]
    rw [runFuel_jump (walkCalls sub) walkRealFunction (stateAt env s0) s2 h2s.1 (k + 1)]
    rw [runFuel_jump (walkCalls sub) walkRealFunction s2 _ hstep k]
  · have hm : ({ s' with pc := "45", pre := some "39" } : State).mem = s2.mem := h3s.2.1
    rw [hm]
    exact hframe

/-! ### The entry instances -/

/-- The guarded entry witness's register file: a three-byte `[0, 2]` document and
a window register above the allocation base. -/
def entryPreEnv : Env :=
  [("%13", .ptr 200), ("%9", .ptr 40), ("%8", .ptr 100), ("%3", .ptr 32),
   ("%2", .int 64 3#64), ("%1", .ptr 1), ("@.str", .ptr 0)]

/-- The guarded entry witness's memory: the entry array `[0, 2, 3]` at `32` and
the zero guard word at `108`. -/
def entryPreMem : Mem :=
  [(32, 0), (33, 0), (34, 0), (35, 0), (36, 2), (37, 0), (38, 0), (39, 0),
   (40, 3), (41, 0), (42, 0), (43, 0),
   (108, 0), (109, 0), (110, 0), (111, 0),
   (112, 0), (113, 0), (114, 0), (115, 0)]

/-- The guarded entry witness's state at the exported entry, with `next0 = 0`. -/
def entryPreState : State :=
  { env := entryPreEnv, mem := entryPreMem, next := 0, pc := walkEntryLabel,
    pre := some walkEntryLabel }

/-- The unguarded entry witness's register file: the empty document's length is
zero. -/
def entryEmptyEnv : Env :=
  [("%13", .ptr 200), ("%9", .ptr 40), ("%8", .ptr 100), ("%3", .ptr 32),
   ("%2", .int 64 0#64), ("%1", .ptr 1), ("@.str", .ptr 0)]

/-- The unguarded entry witness's memory: the empty document's first entry word
is zero, and the guard word at `108` is zero. -/
def entryEmptyMem : Mem :=
  [(32, 0), (33, 0), (34, 0), (35, 0),
   (108, 0), (109, 0), (110, 0), (111, 0),
   (112, 0), (113, 0), (114, 0), (115, 0)]

/-- The unguarded entry witness's state at the exported entry, with `next0 = 0`. -/
def entryEmptyState : State :=
  { env := entryEmptyEnv, mem := entryEmptyMem, next := 0, pc := walkEntryLabel,
    pre := some walkEntryLabel }

/-! ### The entry witnesses -/

/-- The unguarded exported entry steps to block `43`, where the block's
`phi` list names no predecessor from the entry and the step is undefined. -/
example : ∃ s1, LeanLLVM.step (walkCalls noCalls) walkRealFunction
    (stateAt entryEmptyEnv entryEmptyState) = .jump s1 ∧
    s1.pc = "43" ∧ s1.pre = some walkEntryLabel ∧
    LeanLLVM.step (walkCalls noCalls) walkRealFunction (stateAt s1.env s1) = .ub := by
  obtain ⟨s1, hstep, hpc1, hpre1, -⟩ :=
    blockEntry_step_unguarded noCalls entryEmptyEnv entryEmptyState
      [] 0 32 200 100 40 1 0 0 0#64 rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro j hj; rcases j with _ | j <;> simp at * <;> decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  exact ⟨s1, hstep, hpc1, hpre1,
    walk_entry_unguarded_from_43 noCalls s1.env s1 hpc1 hpre1⟩

/-- The guarded exported entry composes to a two-block phase ending at the
dispatch state `45`, entered from `39`. -/
example : ∃ p : WalkPhase (walkCalls noCalls) walkRealFunction
    (stateAt entryPreEnv entryPreState) 3 [0, 2] 32 24 0 40 552 2 2,
    p.s'.pc = "45" ∧ p.s'.pre = some "39" :=
  ⟨entry_guard_phase noCalls entryPreEnv entryPreState [0, 2] 3 32 200 100 40
    1 0 0 0#64 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro j hj; rcases j with _ | _ | _ | j <;> simp at * <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide),
   ⟨rfl, rfl⟩⟩

/-- Two phases in series are a phase. -/
def WalkPhase.cons {calls : Calls} {f : Function} {s : State}
    {n : Nat} {ep : List Nat} {epA xslot xj o stkA : Nat}
    {pb pp : Nat} (p : WalkPhase calls f s n ep epA xslot xj o stkA pb pp)
    {qb qp : Nat} (q : WalkPhase calls f p.s' n ep epA xslot xj o stkA qb qp) :
    WalkPhase calls f s n ep epA xslot xj o stkA (pb + qb) (pp + qp) where
  s' := q.s'
  w' := q.w'
  hrun := by
    intro k
    rw [show pb + qb + k = pb + (qb + k) from by omega]
    rw [p.hrun (qb + k), q.hrun k]
  hframe := q.hframe
  hbound := by
    have hp := p.hbound
    have hq := q.hbound
    omega

/-- A summary's own block count bounds the run at the fuel `16 * phases + 8`, a
bound computed from the summary rather than supplied. -/
theorem walkSummary_fuel_nat {calls : Calls} {f : Function} {s : State}
    {n : Nat} {ep : List Nat} {epA xslot xj o stkA : Nat}
    {status : Nat} {w' : WSt} {blocks phases : Nat}
    (h : WalkSummary calls f s n ep epA xslot xj o stkA status w' blocks phases) :
    runFuel calls (16 * phases + 8) f s =
      some (.ret (some (.int 32 (BitVec.ofNat 32 status))) h.s'.mem) :=
  runFuel_mono_le (by have := h.hbound; omega) h.hrun

/-- The fuel bound at the exported entry: the prologue phase composes with a
tail summary, and the count is the phase count's own, so the prologue's control
step is inside the budget rather than outside it. -/
theorem entry_fuel_bound {sub : Calls} {s0 : State} {env : Env}
    {n : Nat} {ep : List Nat} {epA xslot xj o stkA status pb pp tb tp : Nat}
    {w' : WSt}
    (p : WalkPhase (walkCalls sub) walkRealFunction (stateAt env s0)
      n ep epA xslot xj o stkA pb pp)
    (t : WalkSummary (walkCalls sub) walkRealFunction p.s'
      n ep epA xslot xj o stkA status w' tb tp) :
    runFuel (walkCalls sub) (16 * (pp + tp) + 8) walkRealFunction
      (stateAt env s0) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 status))) t.s'.mem) := by
  have h : WalkSummary (walkCalls sub) walkRealFunction (stateAt env s0)
      n ep epA xslot xj o stkA status w' (pb + tb) (pp + tp) :=
    WalkSummary.cons_phase p t
  exact walkSummary_fuel_nat (WalkSummary.cons_phase p t)

/-! ### The validator call at block 189

Block `189` is the walk's value-returning call: the two lifetime markers, the
byte pointer into the window, the `flat_validate_body` call, and the `%192`
result test.  The walk's call environment delegates the validator to the
selected `sub`, so the block executes one call and adopts its outcome.  The
validator returns one on acceptance and zero on refusal, and `%192` tests the
status against zero: its true edge is `193` (the refusal exit), its false edge
is `196` (the continuing acceptance).  Each variant is one control step from
the block's entry. -/

/-- The eight operands block `189` passes to `flat_validate_body`. -/
abbrev validatorCallOperands : List (Ty × Operand) :=
  [(.ptr, .reg "%190"), (.int 64, .reg "%169"), (.ptr, .reg "%4"),
   (.ptr, .reg "%19"), (.int 64, .reg "%5"), (.int 64, .reg "%170"),
   (.ptr, .reg "%15"), (.ptr, .reg "%16")]

/-- `walkCalls` delegates every callee except the lifetime markers and the
`memset`, so the validator is the selected environment's. -/
theorem walkCalls_flat_validate (sub : Calls) (vs : List Value) (mem : Mem)
    (next : Nat) :
    walkCalls sub "flat_validate_body" vs mem next =
      sub "flat_validate_body" vs mem next := rfl

/-- The one-instruction call step: the destination names the outcome's return
value and the state adopts the outcome's memory and allocator cursor. -/
theorem denoteCode_validator_call (sub : Calls) (env : Env) (s : State)
    {vs : List Value} {x : BitVec 32} {mem : Mem} {next : Nat}
    (ha : evalOperands (stateAt env s) validatorCallOperands = some vs)
    (hc : sub "flat_validate_body" vs (stateAt env s).mem (stateAt env s).next =
      some ⟨.int 32 x, mem, next⟩) (is : List Instr) :
    denoteCode (walkCalls sub)
        (.call "%191" (.int 32) "flat_validate_body" validatorCallOperands :: is)
        (stateAt env s) =
      denoteCode (walkCalls sub) is
        (stateAt (("%191", .int 32 x) :: env)
          { stateAt env s with mem := mem, next := next }) := by
  rw [denoteCode_cons_of (walkCalls sub) _ _ (stateAt env s) _
    (evalInstr_call (calls := walkCalls sub) (ha := ha)
      (hc := by rw [walkCalls_flat_validate]; exact hc))]
  rfl

/-- The same instruction at an unresolved validator makes the suffix undefined:
the local control's own step. -/
theorem denoteCode_validator_none (sub : Calls) (env : Env) (s : State)
    {vs : List Value}
    (ha : evalOperands (stateAt env s) validatorCallOperands = some vs)
    (hc : sub "flat_validate_body" vs (stateAt env s).mem (stateAt env s).next = none)
    (is : List Instr) :
    denoteCode (walkCalls sub)
        (.call "%191" (.int 32) "flat_validate_body" validatorCallOperands :: is)
        (stateAt env s) = none := by
  have hcall : evalInstr (walkCalls sub) (stateAt env s)
      (.call "%191" (.int 32) "flat_validate_body" validatorCallOperands) = none := by
    simp only [evalInstr]
    rw [ha]
    simp only [walkCalls_flat_validate, hc]
  exact denoteCode_cons_none (walkCalls sub) _ _ (stateAt env s) hcall

/-- The `%192` test: `eq` at 32 bits, the validator's status against zero. -/
theorem denoteCode_icmp_eq32_imm (calls : Calls) (env : Env) (s : State)
    (d v : String) {x c : BitVec 32}
    (hv : lookupName env v = some (.int 32 x)) (is : List Instr) :
    denoteCode calls (.icmp d .eq 32 (.reg v) (.imm (.int 32 c)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_icmp (ha := evalOperand_reg_of env s v (.int 32 x) hv)
      (hb := evalOperand_lit_of (stateAt env s) 32 c))]
  simp [stateAt, State.bind]

/-- A register read at the record the state builder produces, in the shape the
unfolded list walk matches. -/
theorem evalOperand_reg_at (env : Env) (s : State) (n : String) (v : Value)
    (h : lookupName env n = some v) (hv : v ≠ .poison := by intro hh; cases hh) :
    evalOperand (stateAt env s) (.reg n) = some v :=
  evalOperand_reg_of env s n v h hv

/-- The argument list of the validator call, read one operand at a time. -/
theorem evalOperands_validatorCall (env : Env) (s : State)
    (a15 a16 a53 a4 a19 : Nat) (x169 x5 x170 : BitVec 64)
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h4 : lookupName env "%4" = some (.ptr a4))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h169 : lookupName env "%169" = some (.int 64 x169))
    (h5 : lookupName env "%5" = some (.int 64 x5))
    (h170 : lookupName env "%170" = some (.int 64 x170)) :
    evalOperands (stateAt (("%190", .ptr (a53 + 1)) :: env) s)
        validatorCallOperands =
      some [.ptr (a53 + 1), .int 64 x169, .ptr a4, .ptr a19, .int 64 x5,
        .int 64 x170, .ptr a15, .ptr a16] := by
  simp only [validatorCallOperands, evalOperands]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%190"
    (.ptr (a53 + 1)) (by simp [lookupName])]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%169"
    (.int 64 x169) (by simp [lookupName, h169])]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%4"
    (.ptr a4) (by simp [lookupName, h4])]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%19"
    (.ptr a19) (by simp [lookupName, h19])]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%5"
    (.int 64 x5) (by simp [lookupName, h5])]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%170"
    (.int 64 x170) (by simp [lookupName, h170])]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%15"
    (.ptr a15) (by simp [lookupName, h15])]
  rw [evalOperand_reg_at (("%190", .ptr (a53 + 1)) :: env) s "%16"
    (.ptr a16) (by simp [lookupName, h16])]

/-- Block `189`, executed: the two lifetime markers leave the state, the byte
pointer is bound, the call binds `%191` to the validator's status and adopts
its memory and cursor, and the `%192` test is the status against zero. -/
theorem block189_run (sub : Calls) (env : Env) (s : State)
    (a15 a16 a53 a4 a19 : Nat) (x169 x5 x170 : BitVec 64) (x : BitVec 32)
    (mem : Mem) (next : Nat)
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h4 : lookupName env "%4" = some (.ptr a4))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h169 : lookupName env "%169" = some (.int 64 x169))
    (h5 : lookupName env "%5" = some (.int 64 x5))
    (h170 : lookupName env "%170" = some (.int 64 x170))
    (hr : sub "flat_validate_body"
      [.ptr (a53 + 1), .int 64 x169, .ptr a4, .ptr a19, .int 64 x5,
       .int 64 x170, .ptr a15, .ptr a16] s.mem s.next =
      some ⟨.int 32 x, mem, next⟩) :
    ∃ s', denoteCode (walkCalls sub) block189.instrs (stateAt env s) = some s' ∧
      s'.pc = s.pc ∧ s'.pre = s.pre ∧ s'.mem = mem ∧ s'.next = next ∧
      lookupName s'.env "%190" = some (.ptr (a53 + 1)) ∧
      lookupName s'.env "%191" = some (.int 32 x) ∧
      lookupName s'.env "%192" = some (.int 1 (evalICmp .eq x (0#32))) := by
  have hargs := evalOperands_validatorCall env s a15 a16 a53 a4 a19 x169 x5 x170
    h15 h16 h53 h4 h19 h169 h5 h170
  have hbody : denoteCode (walkCalls sub) block189.instrs (stateAt env s) =
      some (stateAt (("%192", .int 1 (evalICmp .eq x (0#32))) ::
        ("%191", .int 32 x) :: ("%190", .ptr (a53 + 1)) :: env)
        { stateAt (("%190", .ptr (a53 + 1)) :: env) s with
          mem := mem, next := next }) := by
    unfold block189
    rw [denoteCode_lifetime_start (sub := sub) (n := 4#64) (p := "%15") (hp := h15)]
    rw [denoteCode_lifetime_start (sub := sub) (n := 8#64) (p := "%16") (hp := h16)]
    rw [denoteCode_gep8_imm_one (d := "%190") (base := "%53") (hb := h53)]
    rw [denoteCode_validator_call (sub := sub)
      (env := ("%190", .ptr (a53 + 1)) :: env) (s := s) (x := x) (mem := mem)
      (next := next) hargs hr]
    rw [denoteCode_icmp_eq32_imm (d := "%192") (v := "%191") (x := x) (c := 0#32)
      (hv := by simp [lookupName])]
    rfl
  refine ⟨_, hbody, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [stateAt, lookupName]
  · simp [stateAt, lookupName]
  · simp [stateAt, lookupName]

/-- The refusing variant: a zero status is `%192` true and the block jumps to
`193`, the invalid exit. -/
theorem block189_step_refuse (sub : Calls) (env : Env) (s : State)
    (a15 a16 a53 a4 a19 : Nat) (x169 x5 x170 : BitVec 64) (x : BitVec 32)
    (mem : Mem) (next : Nat)
    (hpc : s.pc = "189")
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h4 : lookupName env "%4" = some (.ptr a4))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h169 : lookupName env "%169" = some (.int 64 x169))
    (h5 : lookupName env "%5" = some (.int 64 x5))
    (h170 : lookupName env "%170" = some (.int 64 x170))
    (hr : sub "flat_validate_body"
      [.ptr (a53 + 1), .int 64 x169, .ptr a4, .ptr a19, .int 64 x5,
       .int 64 x170, .ptr a15, .ptr a16] s.mem s.next =
      some ⟨.int 32 x, mem, next⟩)
    (hx : x = 0#32) :
    ∃ s', LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s) = .jump s' ∧
      s'.pc = "193" ∧ s'.pre = some "189" ∧ s'.mem = mem := by
  obtain ⟨sB, hbody, hpcB, hpreB, hmemB, -, -, -, h192⟩ :=
    block189_run sub env s a15 a16 a53 a4 a19 x169 x5 x170 x mem next
      h15 h16 h53 h4 h19 h169 h5 h170 hr
  have hbit : evalICmp .eq x (0#32) = 1 := by rw [hx]; rfl
  have hb1 : lookupName sB.env "%192" = some (.int 1 1) := by rw [h192, hbit]
  have hsBpc : sB.pc = "189" := by rw [hpcB, hpc]
  have hfind : walkRealFunction.findBlock "189" = some block189 := by decide
  have hpcst : (stateAt env s).pc = "189" := by simpa [stateAt] using hpc
  refine ⟨{ sB with pc := "193", pre := some sB.pc }, ?_, rfl, ?_, hmemB⟩
  · simp only [LeanLLVM.step, hpcst, hfind, hbody]
    simp only [block189, execTerm, evalOperand, hb1]
    rfl
  · rw [hsBpc]

/-- The accepting variant: a nonzero status is `%192` false and the block jumps
to `196`, the continuing exit. -/
theorem block189_step_accept (sub : Calls) (env : Env) (s : State)
    (a15 a16 a53 a4 a19 : Nat) (x169 x5 x170 : BitVec 64) (x : BitVec 32)
    (mem : Mem) (next : Nat)
    (hpc : s.pc = "189")
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h4 : lookupName env "%4" = some (.ptr a4))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h169 : lookupName env "%169" = some (.int 64 x169))
    (h5 : lookupName env "%5" = some (.int 64 x5))
    (h170 : lookupName env "%170" = some (.int 64 x170))
    (hr : sub "flat_validate_body"
      [.ptr (a53 + 1), .int 64 x169, .ptr a4, .ptr a19, .int 64 x5,
       .int 64 x170, .ptr a15, .ptr a16] s.mem s.next =
      some ⟨.int 32 x, mem, next⟩)
    (hx : x ≠ 0#32) :
    ∃ s', LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s) = .jump s' ∧
      s'.pc = "196" ∧ s'.pre = some "189" ∧ s'.mem = mem := by
  obtain ⟨sB, hbody, hpcB, hpreB, hmemB, -, -, -, h192⟩ :=
    block189_run sub env s a15 a16 a53 a4 a19 x169 x5 x170 x mem next
      h15 h16 h53 h4 h19 h169 h5 h170 hr
  have hbit : evalICmp .eq x (0#32) = 0 := by simp [evalICmp, hx]
  have hb0 : lookupName sB.env "%192" = some (.int 1 0) := by rw [h192, hbit]
  have hsBpc : sB.pc = "189" := by rw [hpcB, hpc]
  have hfind : walkRealFunction.findBlock "189" = some block189 := by decide
  have hpcst : (stateAt env s).pc = "189" := by simpa [stateAt] using hpc
  refine ⟨{ sB with pc := "196", pre := some sB.pc }, ?_, rfl, ?_, hmemB⟩
  · simp only [LeanLLVM.step, hpcst, hfind, hbody]
    simp only [block189, execTerm, evalOperand, hb0]
    rfl
  · rw [hsBpc]

/-- The refusing variant as a phase: one control step from the block's entry to
the `193` cutpoint, with the validator's memory effect carried as the caller's
frame premise. -/
noncomputable def block189_refuse_phase (sub : Calls) (env : Env) (s : State)
    (n : Nat) (ep : List Nat) (epA xslot xj o stkA : Nat) (w : WSt)
    (a15 a16 a53 a4 a19 : Nat) (x169 x5 x170 : BitVec 64) (x : BitVec 32)
    (mem : Mem) (next : Nat)
    (hpc : s.pc = "189")
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h4 : lookupName env "%4" = some (.ptr a4))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h169 : lookupName env "%169" = some (.int 64 x169))
    (h5 : lookupName env "%5" = some (.int 64 x5))
    (h170 : lookupName env "%170" = some (.int 64 x170))
    (hr : sub "flat_validate_body"
      [.ptr (a53 + 1), .int 64 x169, .ptr a4, .ptr a19, .int 64 x5,
       .int 64 x170, .ptr a15, .ptr a16] s.mem s.next =
      some ⟨.int 32 x, mem, next⟩)
    (hx : x = 0#32)
    (hframe : WalkFrame mem n ep epA xslot xj o stkA w) :
    WalkPhase (walkCalls sub) walkRealFunction (stateAt env s)
      n ep epA xslot xj o stkA 1 1 := by
  classical
  let s' := Classical.choose
    (block189_step_refuse sub env s a15 a16 a53 a4 a19 x169 x5 x170 x mem next
      hpc h15 h16 h53 h4 h19 h169 h5 h170 hr hx)
  have h := Classical.choose_spec
    (block189_step_refuse sub env s a15 a16 a53 a4 a19 x169 x5 x170 x mem next
      hpc h15 h16 h53 h4 h19 h169 h5 h170 hr hx)
  refine ⟨s', w, ?_, ?_, by decide⟩
  · intro k
    rw [Nat.add_comm 1 k]
    exact runFuel_jump (walkCalls sub) walkRealFunction (stateAt env s) s' (by simpa only [s'] using h.1) k
  · simpa only [s', h.2.2.2] using hframe

/-- The accepting variant as a phase. -/
noncomputable def block189_accept_phase (sub : Calls) (env : Env) (s : State)
    (n : Nat) (ep : List Nat) (epA xslot xj o stkA : Nat) (w : WSt)
    (a15 a16 a53 a4 a19 : Nat) (x169 x5 x170 : BitVec 64) (x : BitVec 32)
    (mem : Mem) (next : Nat)
    (hpc : s.pc = "189")
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h4 : lookupName env "%4" = some (.ptr a4))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h169 : lookupName env "%169" = some (.int 64 x169))
    (h5 : lookupName env "%5" = some (.int 64 x5))
    (h170 : lookupName env "%170" = some (.int 64 x170))
    (hr : sub "flat_validate_body"
      [.ptr (a53 + 1), .int 64 x169, .ptr a4, .ptr a19, .int 64 x5,
       .int 64 x170, .ptr a15, .ptr a16] s.mem s.next =
      some ⟨.int 32 x, mem, next⟩)
    (hx : x ≠ 0#32)
    (hframe : WalkFrame mem n ep epA xslot xj o stkA w) :
    WalkPhase (walkCalls sub) walkRealFunction (stateAt env s)
      n ep epA xslot xj o stkA 1 1 := by
  classical
  let s' := Classical.choose
    (block189_step_accept sub env s a15 a16 a53 a4 a19 x169 x5 x170 x mem next
      hpc h15 h16 h53 h4 h19 h169 h5 h170 hr hx)
  have h := Classical.choose_spec
    (block189_step_accept sub env s a15 a16 a53 a4 a19 x169 x5 x170 x mem next
      hpc h15 h16 h53 h4 h19 h169 h5 h170 hr hx)
  refine ⟨s', w, ?_, ?_, by decide⟩
  · intro k
    rw [Nat.add_comm 1 k]
    exact runFuel_jump (walkCalls sub) walkRealFunction (stateAt env s) s' (by simpa only [s'] using h.1) k
  · simpa only [s', h.2.2.2] using hframe

/-- The local negative control: an unresolved validator at block `189` makes the
step undefined, so the block cannot reach either `%192` cutpoint by skipping the
call. -/
theorem skipped_validator_rejected (sub : Calls) (env : Env) (s : State)
    (a15 a16 a53 a4 a19 : Nat) (x169 x5 x170 : BitVec 64)
    (hpc : s.pc = "189")
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h4 : lookupName env "%4" = some (.ptr a4))
    (h19 : lookupName env "%19" = some (.ptr a19))
    (h169 : lookupName env "%169" = some (.int 64 x169))
    (h5 : lookupName env "%5" = some (.int 64 x5))
    (h170 : lookupName env "%170" = some (.int 64 x170))
    (hno : sub "flat_validate_body"
      [.ptr (a53 + 1), .int 64 x169, .ptr a4, .ptr a19, .int 64 x5,
       .int 64 x170, .ptr a15, .ptr a16] s.mem s.next = none) :
    LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s) = .ub := by
  have hargs := evalOperands_validatorCall env s a15 a16 a53 a4 a19 x169 x5 x170
    h15 h16 h53 h4 h19 h169 h5 h170
  have hbody : denoteCode (walkCalls sub) block189.instrs (stateAt env s) = none := by
    unfold block189
    rw [denoteCode_lifetime_start (sub := sub) (n := 4#64) (p := "%15") (hp := h15)]
    rw [denoteCode_lifetime_start (sub := sub) (n := 8#64) (p := "%16") (hp := h16)]
    rw [denoteCode_gep8_imm_one (d := "%190") (base := "%53") (hb := h53)]
    exact denoteCode_validator_none (sub := sub)
      (env := ("%190", .ptr (a53 + 1)) :: env) (s := s) hargs hno _
  have hfind : walkRealFunction.findBlock "189" = some block189 := by decide
  have hpcst : (stateAt env s).pc = "189" := by simpa [stateAt] using hpc
  simp only [LeanLLVM.step, hpcst, hfind, hbody]

/-- The fuel bound at a document length rather than a supplied phase count: a
one-phase entry prefix composes with a tail summary whose phases are bounded by
the entry array, and the budget is `16 * (2 * ep.length + 2) + 8`. -/
theorem entry_fuel_bound_document {sub : Calls} {s0 : State} {env : Env}
    {n : Nat} {ep : List Nat} {epA xslot xj o stkA status tb tp : Nat}
    {w' : WSt}
    (p : WalkPhase (walkCalls sub) walkRealFunction (stateAt env s0)
      n ep epA xslot xj o stkA 1 1)
    (t : WalkSummary (walkCalls sub) walkRealFunction p.s'
      n ep epA xslot xj o stkA status w' tb tp)
    (htp : tp ≤ 2 * ep.length + 1) :
    runFuel (walkCalls sub) (16 * (2 * ep.length + 2) + 8) walkRealFunction
      (stateAt env s0) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 status))) t.s'.mem) := by
  have hb : 1 + tb ≤ 16 * (2 * ep.length + 2) + 8 := by
    have := (WalkSummary.cons_phase p t).hbound
    omega
  exact runFuel_mono_le hb (WalkSummary.cons_phase p t).hrun

/-! ### Axiom pins

Each declaration below is pinned to the refinement ceiling
`[propext, Classical.choice, Quot.sound]`; each docstring is the observed
`#print axioms` message, so a proof that grows one axiom fails its guard. -/

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.walkCalls_flat_validate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkCalls_flat_validate

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.denoteCode_validator_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms denoteCode_validator_call

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.denoteCode_validator_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms denoteCode_validator_none

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.denoteCode_icmp_eq32_imm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms denoteCode_icmp_eq32_imm

/--
info: 'LeanLLVM.Refinement.JsonTapeEntrySim.evalOperands_validatorCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalOperands_validatorCall

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.block189_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block189_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.block189_step_refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block189_step_refuse

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.block189_step_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block189_step_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.block189_refuse_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block189_refuse_phase

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.block189_accept_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block189_accept_phase

/--
info: 'LeanLLVM.Refinement.JsonTapeEntrySim.skipped_validator_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms skipped_validator_rejected

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entry_fuel_bound_document' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms entry_fuel_bound_document

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entry_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entry_phase

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_alloc_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_alloc_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_init_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_init_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_guard_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_guard_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_err_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_err_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_frame_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_frame_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_window_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_window_run

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_guard32_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockEntry_guard32_run

/--
info: 'LeanLLVM.Refinement.JsonTapeEntrySim.blockEntry_step_unguarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blockEntry_step_unguarded

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entry_guard_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entry_guard_phase

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entryPreEnv' does not depend on any axioms -/
#guard_msgs in
#print axioms entryPreEnv

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entryPreMem' does not depend on any axioms -/
#guard_msgs in
#print axioms entryPreMem

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entryPreState' does not depend on any axioms -/
#guard_msgs in
#print axioms entryPreState

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entryEmptyEnv' does not depend on any axioms -/
#guard_msgs in
#print axioms entryEmptyEnv

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entryEmptyMem' does not depend on any axioms -/
#guard_msgs in
#print axioms entryEmptyMem

/-- info: 'LeanLLVM.Refinement.JsonTapeEntrySim.entryEmptyState' does not depend on any axioms -/
#guard_msgs in
#print axioms entryEmptyState

end LeanLLVM.Refinement.JsonTapeEntrySim
