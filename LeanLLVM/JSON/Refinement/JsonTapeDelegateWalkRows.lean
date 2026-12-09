/-
The delegate walk's first cutpoint: the entry, the guard block `36`, and the
dispatch head `46`.

`JsonTapeDelegateWalkIR` pins the delegate walk's body and states its entry
contract as the axiom `delegateWalkEntry`.  This module starts the cutpoint
family that discharges it.  The rows are stated at `delegateRowFunction`, the
literal function built from the pin's three blocks, in the shape the flat walk's
`walkCutFunction`/`walkRealFunction` pair established: the pin's guards tie each
literal to the committed text, and the kernel proofs are about the literals.
(`delegateFunction` itself is the parsed fixture behind `Option.getD`, which the
kernel cannot reduce — `delegateFunction.findBlock delegateEntryLabel` is stuck
by `decide` — so a row stated at it could not run its own `findBlock`.)

This module carries the first cutpoint's verified pieces: the literal function,
the guard block `36`'s run, the dispatch head `46`'s whole body from the `36`
edge's boundary state, the entry stream's lane lemmas, and the entry block's
instruction-by-instruction runs (the five allocations, the lifetime markers, the
memsets, the frame stores, the two limit loads and the sink load, the guard's
comparison).  `delegate_walk_straight` composes the entry block's nine
straight-line segments from the walk's entry state into a `DelegateWalkStraight`
at the boundary state, carrying the three caller reads.  The row
`delegate_entry_to_dispatch` runs that composition, takes the guard's
nonempty-entry edge to block `36`, and lands at the dispatch head with
`pc = "46"` and `pre = some "36"`, with the `2 + k` fuel equation and the
staged streams, document and caller words preserved, inside
`16 + 2 ≤ delegateWalkFuel bs`.

The guard `%35 = icmp eq i64 %4, 0` sends an empty entry stream to the refusal
exit `42`, so the row is the nonempty arm and takes `kEntryPositions bs ≠ []`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeDelegateWalkIR
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSupply
import LeanLLVM.Refinement.BlockEval

set_option autoImplicit false
set_option maxRecDepth 16000
set_option linter.unusedVariables false

namespace LeanLLVM.Refinement.JsonTapeDelegateWalkRows

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockEvalVector
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.JsonTapeWalkIR
open LeanLLVM.Refinement.JsonTapeDelegateWalkIR

/-! ### The literal function -/

/-- The pin's three blocks as a function, in the emission's order: the entry
block, the guard block `36`, and the dispatch head `46`.  A row that stops at
`46` consults no other block, so nothing beyond these three is needed; the
later cutpoints extend the list as the flat walk's `walkCutBlocks` does. -/
def delegateRowFunction : Function :=
  { name := "leanllvm_json_walk", retTy := .int 32, params := delegateParams,
    blocks := delegateRowBlocks }

theorem delegateRowFunction_findEntry :
    delegateRowFunction.findBlock delegateEntryLabel = some blockDelegateEntry := by
  decide

theorem delegateRowFunction_find36 :
    delegateRowFunction.findBlock "36" = some blockDelegate36 := by
  decide

theorem delegateRowFunction_find46 :
    delegateRowFunction.findBlock "46" = some blockDelegate46 := by
  decide

theorem delegateRowFunction_entry :
    delegateRowFunction.entry? = some delegateEntryLabel := by
  decide

/-- The entry state the rows start from: the twelve `walkArgs` cells, with the
`@.str` symbol's address consed ahead of them.  `EntryState` binds no global, and
block `%28` stores `@.str` into the error record, so the bare `EntryState` would
make the entry block `ub` at that store. -/
def delegateRowStartState {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) (next : Nat) (strA : Nat) : State :=
  { EntryState delegateRowFunction (walkArgs fr) mem next with
    env := ("@.str", .ptr strA) ::
      (EntryState delegateRowFunction (walkArgs fr) mem next).env }

theorem delegateRowStartState_pc {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) (next : Nat) (strA : Nat) :
    (delegateRowStartState fr mem next strA).pc = delegateEntryLabel := by
  simp only [delegateRowStartState, EntryState, delegateRowFunction_entry, Option.getD_some]

/-! ### A jump is one fuel step -/

/-- A jump at one block is the state one fuel step later. -/
theorem runFuel_jump (calls : Calls) (f : Function) (s s' : State)
    (h : LeanLLVM.step calls f s = .jump s') :
    ∀ k, runFuel calls (k + 1) f s = runFuel calls k f s' := by
  intro k
  cases k with
  | zero => simp [runFuel, h]
  | succ k => simp [runFuel, h]

/-! ### Instruction vocabulary the entry prologue needs

One tail-generic step per instruction shape in the entry block beyond
`BlockEval`'s: the five allocations, the lifetime markers, the `memset`, the
literal and pointer stores, the 32-bit and 8-bit loads, and the backward `i8`
`getelementptr`.  Each is `denoteCode_cons_of` at one `evalInstr` unfolding.
-/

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
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_alloca calls (stateAt env s) d ty al)]
  rfl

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

/-- An integer store of a register's 64-bit word. -/
theorem denoteCode_store_int_reg (calls : Calls) (env : Env) (s : State)
    {v : String} {x : BitVec 64} {p : String} {a : Nat}
    (hv : lookupName env v = some (.int 64 x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (.reg v) (.reg p) :: is)
        (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_store (vv := .int 64 x) (a := a)
      (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) })
      (hv := evalOperand_reg_of env s v (.int 64 x) hv)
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
theorem loadValue_i32_of_readBytes {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 4 = some bs) :
    loadValue m (.int 32) a = some (.int 32 (BitVec.ofNat 32 (bytesToNat bs))) := by
  simp only [loadValue, show (32 + 7) / 8 = 4 from rfl,
    show (32 = 0) = False from by decide, ite_false, hr]

theorem denoteCode_load32 (calls : Calls) (env : Env) (s : State)
    (d p : String) {a : Nat} {bs : List UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 4 = some bs) (is : List Instr) :
    denoteCode calls (.load d (.int 32) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .int 32 (BitVec.ofNat 32 (bytesToNat bs))) :: env) s) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_load (ty := .int 32) (hp := evalOperand_reg_of env s p (.ptr a) hp)
      (hv := by simpa only [stateAt] using
        show loadValue s.mem (.int 32) a = _
          from loadValue_i32_of_readBytes (m := s.mem) (a := a) hv))]
  simp [stateAt, State.bind]

/-- A one-byte load: the byte the range holds. -/
theorem loadValue_i8_of_readByte {m : Mem} {a : Nat} {b : UInt8}
    (hr : readByte m a = some b) :
    loadValue m (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
  have hbs : readBytes m a 1 = some [b] := by
    simp only [readBytes, hr]
  simp only [loadValue, show (8 + 7) / 8 = 1 from rfl,
    show (8 = 0) = False from by decide, ite_false, hbs, bytesToNat, Nat.mul_zero,
    Nat.add_zero]

theorem denoteCode_load8 (calls : Calls) (env : Env) (s : State)
    (d p : String) {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hv : readByte s.mem a = some b) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_load (ty := .int 8) (hp := evalOperand_reg_of env s p (.ptr a) hp)
      (hv := by simpa only [stateAt] using
        show loadValue s.mem (.int 8) a = _
          from loadValue_i8_of_readByte (m := s.mem) (a := a) hv))]
  simp [stateAt, State.bind]

/-- `%d = getelementptr i32, ptr %base, i64 %off` at a zero index: the scaled
offset is zero, so the destination is the base. -/
theorem denoteCode_gep32_reg_zero (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 0#64)) (is : List Instr) :
    denoteCode calls (.gep d (.int 32) (.reg base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr a) :: env) s) := by
  have hpos : ((0#64 : BitVec 64).signExtend 64).toNat < 2 ^ 63 := by decide
  rw [denoteCode_cons_of calls _ _ (stateAt env s) _
    (evalInstr_gep (elemTy := .int 32)
      (hb := evalOperand_reg_of env s base (.ptr a) hb)
      (ho := evalOperand_reg_of env s off (.int 64 0#64) ho) hpos)]
  simp [stateAt, State.bind, Ty.sizeBytes]


/-! ### The guard block `36` -/

/-- Block `36`'s four instructions: the lowered `umin(%26, 520)`, the container
frame's stack pointer and the truncation the depth test reads. -/
theorem blockDelegate36_run (sub : Calls) (env : Env) (s : State)
    (w26 : BitVec 64) {a15 : Nat}
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h26 : lookupName env "%26" = some (.int 64 w26)) :
    ∃ s', denoteCode (walkCalls sub) blockDelegate36.instrs (stateAt env s) = some s' ∧
      s'.pc = s.pc ∧ s'.pre = s.pre ∧ s'.mem = s.mem ∧
      lookupName s'.env "%37c" = some (.int 1 (evalICmp .ult w26 520#64)) ∧
      lookupName s'.env "%37" =
        some (.int 64 (if evalICmp .ult w26 520#64 = 1 then w26 else 520#64)) ∧
      lookupName s'.env "%38" = some (.ptr (a15 + 32)) ∧
      lookupName s'.env "%39" = some (.int 32 (BitVec.ofNat 32
        (((if evalICmp .ult w26 520#64 = 1 then w26 else 520#64).toNat) % 2 ^ 32))) := by
  let env1 : Env := ("%37c", .int 1 (evalICmp .ult w26 520#64)) :: env
  let env2 : Env :=
    ("%37", .int 64 (if evalICmp .ult w26 520#64 = 1 then w26 else 520#64)) :: env1
  let env3 : Env := ("%38", .ptr (a15 + 32)) :: env2
  let env4 : Env := ("%39", .int 32 (BitVec.ofNat 32
    (((if evalICmp .ult w26 520#64 = 1 then w26 else 520#64).toNat) % 2 ^ 32))) :: env3
  refine ⟨stateAt env4 s, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [blockDelegate36]
    rw [denoteCode_icmp_ult_imm (c := 520#64) (x := w26) (ha := h26)]
    rw [denoteCode_select_bit_imm (c := "%37c") (a := "%26") (y := 520#64)
      (bb := evalICmp .ult w26 520#64) (x := w26)
      (hc := by simp [lookupName]) (ha := by simp [lookupName, h26])]
    rw [denoteCode_gep8_imm (d := "%38") (base := "%15") (c := 32#64) (a := a15)
      (hb := by simp [lookupName, h15]) (hpos := by decide)]
    rw [show ((32#64 : BitVec 64).signExtend 64).toNat = 32 from by decide]
    rw [denoteCode_trunc (wIn := 64) (wOut := 32) (v := "%37")
      (x := (if evalICmp .ult w26 520#64 = 1 then w26 else 520#64))
      (hv := by simp [lookupName])]
    simp only [denoteCode_nil, env1, env2, env3, env4, stateAt]
  · show lookupName env4 "%37c" = _
    simp only [env1, env2, env3, env4]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · show lookupName env4 "%37" = _
    simp only [env1, env2, env3, env4]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · show lookupName env4 "%38" = _
    simp only [env1, env2, env3, env4]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  · show lookupName env4 "%39" = _
    simp only [env1, env2, env3, env4]
    rw [lookupName_cons_self]

/-! ### The entry word's lane -/

/-- The first lane of a lane array: `readLanes32` peels its head word. -/
theorem readLanes32_head {m : Mem} {addr n : Nat} {l : List Nat}
    (h : readLanes32 m addr (n + 1) = some l) :
    ∃ (bs : List UInt8) (rest : List Nat),
      l = bytesToNat bs :: rest ∧ readBytes m addr 4 = some bs := by
  simp only [readLanes32] at h
  cases hb : readBytes m addr 4 with
  | none => rw [hb] at h; cases h
  | some bs =>
      rw [hb] at h
      simp only [Option.bind_some] at h
      cases hr : readLanes32 m (addr + 4) n with
      | none => rw [hr] at h; cases h
      | some rest =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq] at h
          exact ⟨bs, rest, h.symm, rfl⟩

/-- Every lane of a lane array is a four-byte word, so it is below `2 ^ 32`. -/
theorem readLanes32_getD_lt (m : Mem) (addr : Nat) :
    ∀ (n : Nat) {l : List Nat}, readLanes32 m addr n = some l →
      ∀ j, l.getD j 0 < 2 ^ 32
  | 0, l, h => by
      simp only [readLanes32, Option.some.injEq] at h
      subst h
      intro j
      simp
  | n + 1, l, h => by
      obtain ⟨bs, rest, hl, hb⟩ := readLanes32_head h
      subst hl
      have hr : readLanes32 m (addr + 4) n = some rest := by
        rw [readLanes32, hb] at h
        simpa using h
      intro j
      cases j with
      | zero =>
          simp only [List.getD_cons_zero]
          have hlt := bytesToNat_lt bs
          rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_length m addr 4 hb] at hlt
          simpa [show (256 : Nat) ^ 4 = 2 ^ 32 from by decide] using hlt
      | succ j =>
          simp only [List.getD_cons_succ]
          exact readLanes32_getD_lt m (addr + 4) n hr j


/-! ### The dispatch head's `phi` run -/

/-- The three `phi`s block `46` leads with. -/
def dispatchPhis : List PhiSpec :=
  [{ dst := "%47", ty := .int 64,
     incoming := [("36", .imm (.int 64 0#64)), ("345", .reg "%348")] },
   { dst := "%48", ty := .int 32,
     incoming := [("36", .imm (.int 32 0#32)), ("345", .reg "%347")] },
   { dst := "%49", ty := .int 8,
     incoming := [("36", .imm (.int 8 0#8)), ("345", .reg "%346")] }]

/-- The bindings the `36` edge selects: the three carried registers at zero. -/
def dispatchCells : List (String × Value) :=
  [("%47", .int 64 0#64), ("%48", .int 32 0#32), ("%49", .int 8 0#8)]

/-- The block after its leading `phi` run. -/
def dispatchRest : List Instr :=
  [.binop "%50" .add 64 (.reg "%47") (.imm (.int 64 1#64)),
   .gep "%51" (.int 32) (.reg "%3") (.reg "%47"),
   .load "%52" (.int 32) (.reg "%51"),
   .zext "%53" 32 64 (.reg "%52"),
   .gep "%54" (.int 8) (.reg "%0") (.reg "%53"),
   .load "%55" (.int 8) (.reg "%54")]

/-- The `36` edge selects the three carried registers at zero. -/
theorem blockDelegate46_phi_run (env : Env) (s : State) :
    PhiSelects (stateAt env s) "36" dispatchPhis dispatchCells := by
  unfold dispatchPhis dispatchCells
  refine PhiSelects.cons (sp := _) (op := .imm (.int 64 0#64))
    (v := .int 64 0#64) ?_ ?_ ?_
  · simp [phiIncoming]
  · rfl
  · refine PhiSelects.cons (sp := _) (op := .imm (.int 32 0#32))
      (v := .int 32 0#32) ?_ ?_ ?_
    · simp [phiIncoming]
    · rfl
    · refine PhiSelects.cons (sp := _) (op := .imm (.int 8 0#8))
        (v := .int 8 0#8) ?_ ?_ ?_
      · simp [phiIncoming]
      · rfl
      · exact PhiSelects.nil

/-- Block `46`'s instruction list, as the `phi` run plus the rest. -/
theorem blockDelegate46_instrs :
    blockDelegate46.instrs = List.map PhiSpec.instr dispatchPhis ++ dispatchRest := rfl

/-- A register read against the dispatch builder: the entry stream's three
carried registers, then the caller's cells. -/
macro "reg_lk" : tactic => `(tactic|
  (first
   | assumption
   | (simp (config := { failIfUnchanged := false }) only [cells, runCells, dispatchCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      first
       | rw [lookupName_cons_self]
       | assumption
       | rfl)))

/-- Block `46`'s whole body from the `36` edge's boundary state: the three phis
at zero, the index increment, the entry word read out of the staged `ep` array,
its zero extension, the document pointer, and the byte the `switch` reads. -/
theorem blockDelegate46_run (sub : Calls) (env : Env) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (hpre : s.pre = some "36")
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h3 : lookupName env "%3" = some (.ptr fr.arena.ep))
    (hstaged : WalkStaged fr s.mem)
    (hdata : readBytes s.mem fr.data bs.length = some bs)
    (hne : kEntryPositions bs ≠ [])
    (hposlt : (kEntryPositions bs).getD 0 0 < bs.length) :
    ∃ s', denoteCode (walkCalls sub) blockDelegate46.instrs (stateAt env s) = some s' ∧
      s'.pc = s.pc ∧ s'.pre = s.pre ∧ s'.mem = s.mem ∧
      s'.env = cells
        [("%55", .int 8 (BitVec.ofNat 8 (bs.getD ((kEntryPositions bs).getD 0 0) 0).toNat)),
         ("%54", .ptr (fr.data + (kEntryPositions bs).getD 0 0)),
         ("%53", .int 64 (BitVec.ofNat 64 ((kEntryPositions bs).getD 0 0))),
         ("%52", .int 32 (BitVec.ofNat 32 ((kEntryPositions bs).getD 0 0))),
         ("%51", .ptr fr.arena.ep),
         ("%50", .int 64 1#64),
         ("%49", .int 8 0#8), ("%48", .int 32 0#32), ("%47", .int 64 0#64)] env := by
  have hlen : 0 < (kEntryPositions bs).length := by
    cases h : kEntryPositions bs with
    | nil => exact absurd h hne
    | cons q qs => simp
  have hk : (kEntryPositions bs).length = ((kEntryPositions bs).length - 1) + 1 := by omega
  have hreadEp : readLanes32 s.mem fr.arena.ep (kEntryPositions bs).length =
      some (kEntryPositions bs) := hstaged.1
  have hread : readLanes32 s.mem fr.arena.ep (((kEntryPositions bs).length - 1) + 1) =
      some (kEntryPositions bs) := by rw [← hk]; exact hreadEp
  obtain ⟨bs0, rest, hl, hb⟩ := readLanes32_head hread
  have hq : bytesToNat bs0 = (kEntryPositions bs).getD 0 0 := by
    rw [hl]
    simp
  have hq32 : (kEntryPositions bs).getD 0 0 < 2 ^ 32 :=
    readLanes32_getD_lt s.mem fr.arena.ep (kEntryPositions bs).length hreadEp 0
  have hreadb : readByte s.mem (fr.data + (kEntryPositions bs).getD 0 0) =
      some (bs.getD ((kEntryPositions bs).getD 0 0) 0) :=
    readByte_of_readBytes hdata hposlt
  refine ⟨stateAt (cells
      [("%55", .int 8 (BitVec.ofNat 8 (bs.getD ((kEntryPositions bs).getD 0 0) 0).toNat)),
       ("%54", .ptr (fr.data + (kEntryPositions bs).getD 0 0)),
       ("%53", .int 64 (BitVec.ofNat 64 ((kEntryPositions bs).getD 0 0))),
       ("%52", .int 32 (BitVec.ofNat 32 ((kEntryPositions bs).getD 0 0))),
       ("%51", .ptr fr.arena.ep),
       ("%50", .int 64 1#64),
       ("%49", .int 8 0#8), ("%48", .int 32 0#32), ("%47", .int 64 0#64)] env) s,
    ?_, rfl, rfl, rfl, rfl⟩
  rw [blockDelegate46_instrs]
  rw [denoteCode_phiRun (calls := walkCalls sub) (s := stateAt env s) (p := "36")
    (specs := dispatchPhis) (vs := dispatchCells) (rest := dispatchRest)
    (by simpa only [stateAt] using hpre) (blockDelegate46_phi_run env s) (by rfl)]
  rw [stateAt_bindAll_runCells]
  simp only [dispatchRest]
  rw [denoteCode_add_imm (d := "%50") (a := "%47") (c := 1#64) (x := 0#64)
    (ha := by reg_lk)]
  rw [show (0#64 : BitVec 64) + 1#64 = 1#64 from by decide]
  rw [denoteCode_gep32_reg_zero (d := "%51") (base := "%3") (off := "%47")
    (a := fr.arena.ep) (hb := by reg_lk) (ho := by reg_lk)]
  rw [denoteCode_load32 (d := "%52") (p := "%51") (a := fr.arena.ep) (bs := bs0)
    (hp := by reg_lk) (hv := hb)]
  rw [hq]
  rw [denoteCode_zext (d := "%53") (v := "%52") (wIn := 32) (wOut := 64)
    (x := BitVec.ofNat 32 ((kEntryPositions bs).getD 0 0))
    (hv := by reg_lk)]
  rw [show (BitVec.ofNat 32 ((kEntryPositions bs).getD 0 0)).toNat =
    (kEntryPositions bs).getD 0 0 from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq32]]
  rw [denoteCode_gep8_reg (d := "%54") (base := "%0") (off := "%53")
    (a := fr.data) (idx := BitVec.ofNat 64 ((kEntryPositions bs).getD 0 0))
    (hb := by reg_lk) (ho := by reg_lk)
    (hpos := by
      rw [show ((BitVec.ofNat 64 ((kEntryPositions bs).getD 0 0)).signExtend 64).toNat =
        (kEntryPositions bs).getD 0 0 from by
          simp only [BitVec.signExtend_eq]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
      omega)]
  rw [show ((BitVec.ofNat 64 ((kEntryPositions bs).getD 0 0)).signExtend 64).toNat =
    (kEntryPositions bs).getD 0 0 from by
      simp only [BitVec.signExtend_eq]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
  rw [denoteCode_load8 (d := "%55") (p := "%54")
    (a := fr.data + (kEntryPositions bs).getD 0 0)
    (b := bs.getD ((kEntryPositions bs).getD 0 0) 0)
    (hp := by reg_lk) (hv := hreadb)]
  simp only [denoteCode_nil, cells, dispatchCells, runCells]

/-! ### The entry block's cell steps -/

/-- A register read against the entry's builder. -/
macro "entry_lk" : tactic => `(tactic|
  (first
   | assumption
   | (simp (config := { failIfUnchanged := false }) only [cells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      first
       | rw [lookupName_cons_self]
       | assumption
       | rfl)))

/-- Peel a write whose byte list's length is a literal. -/
macro "peel_write" : tactic => `(tactic|
  (rw [readBytes_writeBytes_outside _ _ _ _ _ (by
    simp only [List.length_replicate, natToBytes_length]
    omega)]))

/-- A lane array is unchanged by a write outside its bytes. -/
theorem readLanes32_writeBytes_outside (m : Mem) (ws : List UInt8) (start addr : Nat) :
    ∀ (k : Nat), addr + 4 * k ≤ start ∨ start + ws.length ≤ addr →
      readLanes32 (writeBytes m start ws) addr k = readLanes32 m addr k
  | 0, _ => rfl
  | k + 1, h => by
      simp only [readLanes32]
      have h0 : addr + 4 ≤ start ∨ start + ws.length ≤ addr := by omega
      have hk : (addr + 4) + 4 * k ≤ start ∨ start + ws.length ≤ addr + 4 := by omega
      rw [readBytes_writeBytes_outside _ _ _ _ _ h0,
        readLanes32_writeBytes_outside m ws start (addr + 4) k hk]

/-- Peel a lane array's write outside its bytes. -/
macro "peel_lane" : tactic => `(tactic|
  (rw [readLanes32_writeBytes_outside _ _ _ _ _ (by
    simp only [List.length_replicate, natToBytes_length]
    omega)]))

/-- `%d = getelementptr i8, ptr %base, i64 k` for the positive offsets the entry
block uses, with the sign-extension reduced. -/
theorem denoteCode_gep8 (calls : Calls) (env : Env) (s : State) (d base : String)
    (k : Nat) {a : Nat} (hk : k < 2 ^ 63)
    (hb : lookupName env base = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.imm (.int 64 (BitVec.ofNat 64 k))) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + k)) :: env) s) := by
  have hpos : ((BitVec.ofNat 64 k).signExtend 64).toNat < 2 ^ 63 := by
    rw [show ((BitVec.ofNat 64 k).signExtend 64).toNat = k from by
      simp only [BitVec.signExtend_eq]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
    exact hk
  rw [denoteCode_gep8_imm (c := BitVec.ofNat 64 k) (a := a) (base := base)
    (hb := hb) (hpos := hpos)]
  rw [show ((BitVec.ofNat 64 k).signExtend 64).toNat = k from by
    simp only [BitVec.signExtend_eq]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]

/-! #### The entry's seven runs -/

/-- The five allocations: the cursor advances by 1784 bytes. -/
theorem entry_alloc_run (sub : Calls) (env : Env) (s : State) (is : List Instr) :
    denoteCode (walkCalls sub)
      (.alloca "%13" (.int 64) 8 :: .alloca "%14" (.array 520 (.int 8)) 16 ::
       .alloca "%15" (.struct "OdCur" 1192) 8 ::
       .alloca "%16" (.struct "Err" 24) 8 ::
       .alloca "%17" (.struct "Walk" 40) 8 :: is) (stateAt env s) =
      denoteCode (walkCalls sub) is
        (stateAt
          (cells [("%17", .ptr (s.next + 1744)), ("%16", .ptr (s.next + 1720)),
                  ("%15", .ptr (s.next + 528)), ("%14", .ptr (s.next + 8)),
                  ("%13", .ptr s.next)] env)
          { s with next := s.next + 1784 }) := by
  have h8 : (Ty.int 64).sizeBytes = 8 := by decide
  have h520 : (Ty.array 520 (.int 8)).sizeBytes = 520 := by decide
  have h1192 : (Ty.struct "OdCur" 1192).sizeBytes = 1192 := by decide
  have h24 : (Ty.struct "Err" 24).sizeBytes = 24 := by decide
  have h40 : (Ty.struct "Walk" 40).sizeBytes = 40 := by decide
  rw [denoteCode_alloca (d := "%13") (ty := .int 64) (al := 8)]
  rw [h8]
  rw [denoteCode_alloca (d := "%14") (ty := .array 520 (.int 8)) (al := 16)]
  rw [h520]
  rw [denoteCode_alloca (d := "%15") (ty := .struct "OdCur" 1192) (al := 8)]
  rw [h1192]
  rw [denoteCode_alloca (d := "%16") (ty := .struct "Err" 24) (al := 8)]
  rw [h24]
  rw [denoteCode_alloca (d := "%17") (ty := .struct "Walk" 40) (al := 8)]
  rw [h40]
  rw [show (s.next + 8) + 520 = s.next + 528 from by omega]
  rw [show ((s.next + 8) + 520) + 1192 = s.next + 1720 from by omega]
  rw [show ((s.next + 8 + 520) + 1192) + 24 = s.next + 1744 from by omega]
  rw [show ((s.next + 8 + 520 + 1192) + 24) + 40 = s.next + 1784 from by omega]
  rfl

/-- The five lifetime markers and the cursor slot's zero word. -/
theorem entry_init_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a13 a14 a15 a16 a17 : Nat}
    (h13 : lookupName env "%13" = some (.ptr a13))
    (h14 : lookupName env "%14" = some (.ptr a14))
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (h17 : lookupName env "%17" = some (.ptr a17)) :
    denoteCode (walkCalls sub)
      (.callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 8#64)), (.ptr, .reg "%13")] ::
       .store (.int 64) (.imm (.int 64 0#64)) (.reg "%13") ::
       .callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 520#64)), (.ptr, .reg "%14")] ::
       .callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 1192#64)), (.ptr, .reg "%15")] ::
       .callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 24#64)), (.ptr, .reg "%16")] ::
       .callVoid "llvm.lifetime.start.p0"
         [(.int 64, .imm (.int 64 40#64)), (.ptr, .reg "%17")] :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt env { s with mem := writeBytes s.mem a13 (natToBytes 0 8) }) := by
  rw [denoteCode_lifetime_start (n := 8#64) (p := "%13") (hp := by entry_lk)]
  rw [denoteCode_store_int_imm (w := 64) (x := 0#64) (p := "%13") (hp := by entry_lk)]
  rw [denoteCode_lifetime_start (n := 520#64) (p := "%14") (hp := by entry_lk)]
  rw [denoteCode_lifetime_start (n := 1192#64) (p := "%15") (hp := by entry_lk)]
  rw [denoteCode_lifetime_start (n := 24#64) (p := "%16") (hp := by entry_lk)]
  rw [denoteCode_lifetime_start (n := 40#64) (p := "%17") (hp := by entry_lk)]
  rw [show (0#64 : BitVec 64).toNat = 0 from by decide]

/-- The error record's sixteen zero bytes, the `Walk` frame's first three words,
and the two addresses the next run's store needs. -/
theorem entry_frame_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a11 a17 a10 : Nat}
    (h11 : lookupName env "%11" = some (.ptr a11))
    (h17 : lookupName env "%17" = some (.ptr a17))
    (h10 : lookupName env "%10" = some (.ptr a10)) :
    denoteCode (walkCalls sub)
      (.callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%11"), (.int 8, .imm (.int 8 0#8)),
          (.int 64, .imm (.int 64 16#64)), (.int 1, .imm (.int 1 0#1))] ::
       .store .ptr (.reg "%11") (.reg "%17") ::
       .gep "%18" (.int 8) (.reg "%17") (.imm (.int 64 8#64)) ::
       .store .ptr (.reg "%10") (.reg "%18") :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt (cells [("%18", .ptr (a17 + 8))] env)
        { s with mem :=
            (writeBytes (writeBytes (writeBytes s.mem a11 (List.replicate 16 0))
              a17 (natToBytes a11 8)) (a17 + 8) (natToBytes a10 8)) }) := by
  rw [denoteCode_memset4 (sub := sub) (n := 16#64) (p := "%11") (a := a11) (hp := by entry_lk)]
  rw [denoteCode_store_ptr_reg (v := "%11") (x := a11) (p := "%17") (a := a17)
    (hv := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 8) (d := "%18") (base := "%17") (a := a17)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_ptr_reg (v := "%10") (x := a10) (p := "%18") (a := a17 + 8)
    (hv := by entry_lk) (hp := by entry_lk)]
  rw [show (16#64 : BitVec 64).toNat = 16 from by decide]
  simp only [cells, stateAt]

/-- The sink slot's load: the walk's writer pointer. -/
theorem entry_load19_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a10 tw : Nat}
    (h10 : lookupName env "%10" = some (.ptr a10))
    (htw : tw < 2 ^ 64)
    (hr : readBytes s.mem a10 8 = some (natToBytes tw 8)) :
    denoteCode (walkCalls sub) (.load "%19" .ptr (.reg "%10") :: is) (stateAt env s) =
      denoteCode (walkCalls sub) is (stateAt (cells [("%19", .ptr tw)] env) s) := by
  have hb : bytesToNat (natToBytes tw 8) = tw := by
    rw [natToBytes_toNat, show (256 : Nat) ^ 8 = 2 ^ 64 from by decide,
      Nat.mod_eq_of_lt htw]
  rw [denoteCode_cons_of (walkCalls sub) _ _ (stateAt env s) _
    (evalInstr_load (ty := .ptr)
      (hp := evalOperand_reg_of env s "%10" (.ptr a10) h10)
      (hv := by
        show loadValue s.mem .ptr a10 = some (.ptr tw)
        simp only [loadValue, hr, hb]))]
  simp only [cells, stateAt, State.bind]

/-- The `Walk` frame's last two words, past the load. -/
theorem entry_frame_tail_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a17 : Nat} {tw : Nat}
    (h17 : lookupName env "%17" = some (.ptr a17))
    (h19 : lookupName env "%19" = some (.ptr tw)) :
    denoteCode (walkCalls sub)
      (.gep "%20" (.int 8) (.reg "%17") (.imm (.int 64 16#64)) ::
       .store .ptr (.reg "%19") (.reg "%20") ::
       .gep "%21" (.int 8) (.reg "%17") (.imm (.int 64 24#64)) ::
       .store (.int 64) (.imm (.int 64 0#64)) (.reg "%21") :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (cells [("%21", .ptr (a17 + 24)), ("%20", .ptr (a17 + 16))] env)
        { s with mem :=
            (writeBytes (writeBytes s.mem (a17 + 16) (natToBytes tw 8))
              (a17 + 24) (natToBytes 0 8)) }) := by
  rw [denoteCode_gep8 (k := 16) (d := "%20") (base := "%17") (a := a17)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_ptr_reg (v := "%19") (x := tw) (p := "%20") (a := a17 + 16)
    (hv := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 24) (d := "%21") (base := "%17") (a := a17)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_int_imm (w := 64) (x := 0#64) (p := "%21") (a := a17 + 24)
    (hp := by entry_lk)]
  rw [show (0#64 : BitVec 64).toNat = 0 from by decide,
      show ((64 + 7) / 8) = 8 from by decide]
  simp only [cells, stateAt]

/-- The two limit words the walk reads out of the caller's record. -/
theorem entry_loads_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a9 a17 : Nat} {v96 v88 : BitVec 64}
    (h9 : lookupName env "%9" = some (.ptr a9))
    (h17 : lookupName env "%17" = some (.ptr a17))
    (hsep : a9 + 16 ≤ a17)
    (hr96 : readBytes s.mem (a9 + 16) 8 = some (natToBytes v96.toNat 8))
    (hr88 : readBytes s.mem (a9 + 8) 8 = some (natToBytes v88.toNat 8)) :
    denoteCode (walkCalls sub)
      (.gep "%22" (.int 8) (.reg "%9") (.imm (.int 64 16#64)) ::
       .load "%23" (.int 64) (.reg "%22") ::
       .gep "%24" (.int 8) (.reg "%17") (.imm (.int 64 32#64)) ::
       .store (.int 64) (.reg "%23") (.reg "%24") ::
       .gep "%25" (.int 8) (.reg "%9") (.imm (.int 64 8#64)) ::
       .load "%26" (.int 64) (.reg "%25") :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (cells [("%26", .int 64 v88), ("%25", .ptr (a9 + 8)),
                ("%24", .ptr (a17 + 32)), ("%23", .int 64 v96),
                ("%22", .ptr (a9 + 16))] env)
        { s with mem := writeBytes s.mem (a17 + 32) (natToBytes v96.toNat 8) }) := by
  rw [denoteCode_gep8 (k := 16) (d := "%22") (base := "%9") (a := a9)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_load64 (d := "%23") (p := "%22") (v := v96) (a := a9 + 16)
    (hp := by entry_lk) (hv := by entry_lk)]
  rw [denoteCode_gep8 (k := 32) (d := "%24") (base := "%17") (a := a17)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_int_reg (v := "%23") (x := v96) (p := "%24") (a := a17 + 32)
    (hv := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 8) (d := "%25") (base := "%9") (a := a9)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_load64 (d := "%26") (p := "%25") (v := v88) (a := a9 + 8)
    (hp := by entry_lk)
    (hv := by
      show readBytes (writeBytes s.mem (a17 + 32) (natToBytes v96.toNat 8)) (a9 + 8) 8 =
        some (natToBytes v88.toNat 8)
      rw [readBytes_writeBytes_outside _ _ _ _ _ (by
        simp only [natToBytes_length]; omega)]
      exact hr88)]
  simp only [cells, stateAt]

/-- The `Err` record's word and the global pointer, then the `OdCur` frame's
1160 zeroed bytes. -/
theorem entry_err_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {a15 a16 : Nat} {strA : Nat}
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16))
    (hstr : lookupName env "@.str" = some (.ptr strA)) :
    denoteCode (walkCalls sub)
      (.store (.int 32) (.imm (.int 32 1#32)) (.reg "%16") ::
       .gep "%27" (.int 8) (.reg "%16") (.imm (.int 64 8#64)) ::
       .store (.int 64) (.imm (.int 64 0#64)) (.reg "%27") ::
       .gep "%28" (.int 8) (.reg "%16") (.imm (.int 64 16#64)) ::
       .store .ptr (.global "@.str") (.reg "%28") ::
       .gep "%29" (.int 8) (.reg "%15") (.imm (.int 64 32#64)) ::
       .callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%29"), (.int 8, .imm (.int 8 0#8)),
          (.int 64, .imm (.int 64 1160#64)), (.int 1, .imm (.int 1 0#1))] :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (cells [("%29", .ptr (a15 + 32)), ("%28", .ptr (a16 + 16)),
                ("%27", .ptr (a16 + 8))] env)
        { s with mem :=
            (writeBytes (writeBytes (writeBytes
              (writeBytes s.mem a16 (natToBytes 1 4)) (a16 + 8) (natToBytes 0 8))
              (a16 + 16) (natToBytes strA 8))
              (a15 + 32) (List.replicate 1160 0)) }) := by
  rw [denoteCode_store_int_imm (w := 32) (x := 1#32) (p := "%16") (a := a16) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 8) (d := "%27") (base := "%16") (a := a16)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_int_imm (w := 64) (x := 0#64) (p := "%27") (a := a16 + 8)
    (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 16) (d := "%28") (base := "%16") (a := a16)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_ptr_global (g := "@.str") (x := strA) (p := "%28") (a := a16 + 16)
    (hg := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 32) (d := "%29") (base := "%15") (a := a15)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_memset4 (sub := sub) (n := 1160#64) (p := "%29") (a := a15 + 32)
    (hp := by entry_lk)]
  rw [show (1#32 : BitVec 32).toNat = 1 from by decide,
      show ((32 + 7) / 8) = 4 from by decide,
      show (1160#64 : BitVec 64).toNat = 1160 from by decide,
      show (0#64 : BitVec 64).toNat = 0 from by decide]
  simp only [cells, stateAt]

/-- The `OdCur` frame's five words, the last one past the memset it follows. -/
theorem entry_cur_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    {a15 a16 : Nat}
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h3 : lookupName env "%3" = some (.ptr fr.arena.ep))
    (h4 : lookupName env "%4" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)))
    (h15 : lookupName env "%15" = some (.ptr a15))
    (h16 : lookupName env "%16" = some (.ptr a16)) :
    denoteCode (walkCalls sub)
      (.store .ptr (.reg "%0") (.reg "%15") ::
       .gep "%30" (.int 8) (.reg "%15") (.imm (.int 64 8#64)) ::
       .store (.int 64) (.reg "%2") (.reg "%30") ::
       .gep "%31" (.int 8) (.reg "%15") (.imm (.int 64 16#64)) ::
       .store .ptr (.reg "%3") (.reg "%31") ::
       .gep "%32" (.int 8) (.reg "%15") (.imm (.int 64 24#64)) ::
       .store (.int 64) (.reg "%4") (.reg "%32") ::
       .gep "%33" (.int 8) (.reg "%15") (.imm (.int 64 1112#64)) ::
       .store .ptr (.reg "%16") (.reg "%33") :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (cells [("%33", .ptr (a15 + 1112)), ("%32", .ptr (a15 + 24)),
                ("%31", .ptr (a15 + 16)), ("%30", .ptr (a15 + 8))] env)
        { s with mem :=
            (writeBytes (writeBytes (writeBytes (writeBytes
              (writeBytes s.mem a15 (natToBytes fr.data 8))
              (a15 + 8) (natToBytes (BitVec.ofNat 64 bs.length).toNat 8))
              (a15 + 16) (natToBytes fr.arena.ep 8))
              (a15 + 24) (natToBytes (BitVec.ofNat 64 (kEntryPositions bs).length).toNat 8))
              (a15 + 1112) (natToBytes a16 8)) }) := by
  rw [denoteCode_store_ptr_reg (v := "%0") (x := fr.data) (p := "%15") (a := a15)
    (hv := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 8) (d := "%30") (base := "%15") (a := a15)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_int_reg (v := "%2") (x := BitVec.ofNat 64 bs.length) (p := "%30")
    (a := a15 + 8) (hv := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 16) (d := "%31") (base := "%15") (a := a15)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_ptr_reg (v := "%3") (x := fr.arena.ep) (p := "%31") (a := a15 + 16)
    (hv := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 24) (d := "%32") (base := "%15") (a := a15)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_int_reg (v := "%4") (x := BitVec.ofNat 64 (kEntryPositions bs).length)
    (p := "%32") (a := a15 + 24) (hv := by entry_lk) (hp := by entry_lk)]
  rw [denoteCode_gep8 (k := 1112) (d := "%33") (base := "%15") (a := a15)
    (hk := by decide) (hb := by entry_lk)]
  rw [denoteCode_store_ptr_reg (v := "%16") (x := a16) (p := "%33") (a := a15 + 1112)
    (hv := by entry_lk) (hp := by entry_lk)]
  simp only [cells, stateAt]

/-- The cursor's backward offset and the entry-stream guard. -/
theorem entry_guard_run (sub : Calls) (env : Env) (s : State) (is : List Instr)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h4 : lookupName env "%4" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)))
    (hdata0 : 1 ≤ fr.data) :
    denoteCode (walkCalls sub)
      (.gep "%34" (.int 8) (.reg "%0") (.imm (.int 64 0xffffffffffffffff#64)) ::
       .icmp "%35" .eq 64 (.reg "%4") (.imm (.int 64 0#64)) :: is)
      (stateAt env s) =
    denoteCode (walkCalls sub) is
      (stateAt
        (cells [("%35", .int 1 (evalICmp .eq (BitVec.ofNat 64 (kEntryPositions bs).length)
                     (0#64 : BitVec 64))),
                ("%34", .ptr (fr.data - 1))] env) s) := by
  rw [denoteCode_gep8_imm_neg_one (d := "%34") (base := "%0") (a := fr.data)
    (hb := by entry_lk) (ha := by entry_lk)]
  rw [denoteCode_icmp_eq_imm (d := "%35") (a := "%4") (c := 0#64)
    (x := BitVec.ofNat 64 (kEntryPositions bs).length) (ha := by entry_lk)]
  simp only [cells, stateAt]

/-- The entry block's register cells, newest first.  `N` is the allocation
cursor's value at the block's entry, so the frame's addresses are `N + k`. -/
def entryCells {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (N : Nat) : List (String × Value) :=
  [("%35", .int 1 (evalICmp .eq (BitVec.ofNat 64 (kEntryPositions bs).length)
      (0#64 : BitVec 64))),
   ("%34", .ptr (fr.data - 1)),
   ("%33", .ptr ((N + 528) + 1112)),
   ("%32", .ptr ((N + 528) + 24)),
   ("%31", .ptr ((N + 528) + 16)),
   ("%30", .ptr ((N + 528) + 8)),
   ("%29", .ptr ((N + 528) + 32)),
   ("%28", .ptr ((N + 1720) + 16)),
   ("%27", .ptr ((N + 1720) + 8)),
   ("%26", .int 64 (BitVec.ofNat 64 l.maxDepth)),
   ("%25", .ptr ((fr.alloc + 80) + 8)),
   ("%24", .ptr ((N + 1744) + 32)),
   ("%23", .int 64 (BitVec.ofNat 64 l.maxTokens)),
   ("%22", .ptr ((fr.alloc + 80) + 16)),
   ("%21", .ptr ((N + 1744) + 24)),
   ("%20", .ptr ((N + 1744) + 16)),
   ("%19", .ptr fr.tw),
   ("%18", .ptr ((N + 1744) + 8)),
   ("%17", .ptr (N + 1744)), ("%16", .ptr (N + 1720)),
   ("%15", .ptr (N + 528)), ("%14", .ptr (N + 8)),
   ("%13", .ptr N)]



/-! ### The phase relation -/

/-- The state the rows start from: the twelve `walkArgs` cells under the
`@.str` binding. -/
def delegateRowStartEnv {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (strA : Nat) : Env :=
  ("@.str", .ptr strA) ::
    (delegateRowFunction.params.zip (walkArgs fr)).map (fun p => (p.1.1, p.2))

/-- A phase of the delegate walk's cutpoint family: from `s` the walk reaches
`s'`, which sits at the block-`46` boundary with the entry's register file, the
staged streams and the document, in `blocks` control steps, with the flat walk's
`16 * phases` price bound. -/
structure DelegateWalkPhase {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (strA : Nat) (next0 : Nat) (s : State) (blocks phases : Nat) where
  s' : State
  hrun : ∀ k, runFuel delegateWalkCalls (blocks + k) delegateRowFunction s =
    runFuel delegateWalkCalls k delegateRowFunction s'
  hbound : blocks ≤ 16 * phases
  hpc : s'.pc = "46"
  hpre : s'.pre = some "36"
  henv : s'.env = cells (entryCells fr strA next0) (delegateRowStartEnv fr strA)
  staged : WalkStaged fr s'.mem
  doc : readBytes s'.mem fr.data bs.length = some bs


/-! ### The nine straight-line groups as literal lists -/

theorem stateAt_env_self (s : State) : stateAt s.env s = s := rfl

abbrev entryGroup1 : List Instr :=
  [ .alloca "%13" (.int 64) 8,
     .alloca "%14" (.array 520 (.int 8)) 16,
     .alloca "%15" (.struct "OdCur" 1192) 8,
     .alloca "%16" (.struct "Err" 24) 8,
     .alloca "%17" (.struct "Walk" 40) 8 ]

abbrev entryGroup2 : List Instr :=
  [ .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 8#64)), (.ptr, .reg "%13")],
     .store (.int 64) (.imm (.int 64 0#64)) (.reg "%13"),
     .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 520#64)), (.ptr, .reg "%14")],
     .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 1192#64)), (.ptr, .reg "%15")],
     .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 24#64)), (.ptr, .reg "%16")],
     .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 40#64)), (.ptr, .reg "%17")] ]

abbrev entryGroup3 : List Instr :=
  [ .callVoid "llvm.memset.p0.i64"
          [(.ptr, .reg "%11"), (.int 8, .imm (.int 8 0#8)),
           (.int 64, .imm (.int 64 16#64)), (.int 1, .imm (.int 1 0#1))],
     .store .ptr (.reg "%11") (.reg "%17"),
     .gep "%18" (.int 8) (.reg "%17") (.imm (.int 64 8#64)),
     .store .ptr (.reg "%10") (.reg "%18") ]

abbrev entryGroup4 : List Instr :=
  [ .load "%19" .ptr (.reg "%10") ]

abbrev entryGroup5 : List Instr :=
  [ .gep "%20" (.int 8) (.reg "%17") (.imm (.int 64 16#64)),
     .store .ptr (.reg "%19") (.reg "%20"),
     .gep "%21" (.int 8) (.reg "%17") (.imm (.int 64 24#64)),
     .store (.int 64) (.imm (.int 64 0#64)) (.reg "%21") ]

abbrev entryGroup6 : List Instr :=
  [ .gep "%22" (.int 8) (.reg "%9") (.imm (.int 64 16#64)),
     .load "%23" (.int 64) (.reg "%22"),
     .gep "%24" (.int 8) (.reg "%17") (.imm (.int 64 32#64)),
     .store (.int 64) (.reg "%23") (.reg "%24"),
     .gep "%25" (.int 8) (.reg "%9") (.imm (.int 64 8#64)),
     .load "%26" (.int 64) (.reg "%25") ]

abbrev entryGroup7 : List Instr :=
  [ .store (.int 32) (.imm (.int 32 1#32)) (.reg "%16"),
     .gep "%27" (.int 8) (.reg "%16") (.imm (.int 64 8#64)),
     .store (.int 64) (.imm (.int 64 0#64)) (.reg "%27"),
     .gep "%28" (.int 8) (.reg "%16") (.imm (.int 64 16#64)),
     .store .ptr (.global "@.str") (.reg "%28"),
     .gep "%29" (.int 8) (.reg "%15") (.imm (.int 64 32#64)),
     .callVoid "llvm.memset.p0.i64"
          [(.ptr, .reg "%29"), (.int 8, .imm (.int 8 0#8)),
           (.int 64, .imm (.int 64 1160#64)), (.int 1, .imm (.int 1 0#1))] ]

abbrev entryGroup8 : List Instr :=
  [ .store .ptr (.reg "%0") (.reg "%15"),
     .gep "%30" (.int 8) (.reg "%15") (.imm (.int 64 8#64)),
     .store (.int 64) (.reg "%2") (.reg "%30"),
     .gep "%31" (.int 8) (.reg "%15") (.imm (.int 64 16#64)),
     .store .ptr (.reg "%3") (.reg "%31"),
     .gep "%32" (.int 8) (.reg "%15") (.imm (.int 64 24#64)),
     .store (.int 64) (.reg "%4") (.reg "%32"),
     .gep "%33" (.int 8) (.reg "%15") (.imm (.int 64 1112#64)),
     .store .ptr (.reg "%16") (.reg "%33") ]

abbrev entryGroup9 : List Instr :=
  [ .gep "%34" (.int 8) (.reg "%0") (.imm (.int 64 0xffffffffffffffff#64)),
     .icmp "%35" .eq 64 (.reg "%4") (.imm (.int 64 0#64)) ]

theorem entryGroup1_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    :
    denoteCode (walkCalls sub) entryGroup1 s = some (stateAt (cells [("%17", .ptr (s.next + 1744)), ("%16", .ptr (s.next + 1720)), ("%15", .ptr (s.next + 528)), ("%14", .ptr (s.next + 8)), ("%13", .ptr s.next)] s.env) { s with next := s.next + 1784 }) := by
  have hl := entry_alloc_run (sub := sub) (env := s.env) (s := s) (is := [])
  simpa only [denoteCode_nil, entryGroup1, stateAt_env_self, List.append_nil] using hl

theorem entryGroup2_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (a13 a14 a15 a16 a17 : Nat)
    (h13 : lookupName s.env "%13" = some (.ptr a13))
    (h14 : lookupName s.env "%14" = some (.ptr a14))
    (h15 : lookupName s.env "%15" = some (.ptr a15))
    (h16 : lookupName s.env "%16" = some (.ptr a16))
    (h17 : lookupName s.env "%17" = some (.ptr a17))
    :
    denoteCode (walkCalls sub) entryGroup2 s = some (stateAt s.env { s with mem := writeBytes s.mem a13 (natToBytes 0 8) }) := by
  have hl := entry_init_run (sub := sub) (env := s.env) (s := s) (is := []) (h13 := h13) (h14 := h14) (h15 := h15) (h16 := h16) (h17 := h17)
  simpa only [denoteCode_nil, entryGroup2, stateAt_env_self, List.append_nil] using hl

theorem entryGroup3_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (a11 a17 a10 : Nat)
    (h11 : lookupName s.env "%11" = some (.ptr a11))
    (h17 : lookupName s.env "%17" = some (.ptr a17))
    (h10 : lookupName s.env "%10" = some (.ptr a10))
    :
    denoteCode (walkCalls sub) entryGroup3 s = some (stateAt (cells [("%18", .ptr (a17 + 8))] s.env) { s with mem := (writeBytes (writeBytes (writeBytes s.mem a11 (List.replicate 16 0)) a17 (natToBytes a11 8)) (a17 + 8) (natToBytes a10 8)) }) := by
  have hl := entry_frame_run (sub := sub) (env := s.env) (s := s) (is := []) (a11 := a11) (a17 := a17) (a10 := a10) (h11 := h11) (h17 := h17) (h10 := h10)
  simpa only [denoteCode_nil, entryGroup3, stateAt_env_self, List.append_nil] using hl

theorem entryGroup4_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (a10 : Nat)
    (h10 : lookupName s.env "%10" = some (.ptr a10))
    (htw : fr.tw < 2 ^ 64)
    (hr : readBytes s.mem a10 8 = some (natToBytes fr.tw 8))
    :
    denoteCode (walkCalls sub) entryGroup4 s = some (stateAt (cells [("%19", .ptr fr.tw)] s.env) s) := by
  have hl := entry_load19_run (sub := sub) (env := s.env) (s := s) (is := []) (a10 := a10) (tw := fr.tw) (h10 := h10) (htw := htw) (hr := hr)
  simpa only [denoteCode_nil, entryGroup4, stateAt_env_self, List.append_nil] using hl

theorem entryGroup5_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (a17 : Nat)
    (h17 : lookupName s.env "%17" = some (.ptr a17))
    (h19 : lookupName s.env "%19" = some (.ptr fr.tw))
    :
    denoteCode (walkCalls sub) entryGroup5 s = some (stateAt (cells [("%21", .ptr (a17 + 24)), ("%20", .ptr (a17 + 16))] s.env) { s with mem := (writeBytes (writeBytes s.mem (a17 + 16) (natToBytes fr.tw 8)) (a17 + 24) (natToBytes 0 8)) }) := by
  have hl := entry_frame_tail_run (sub := sub) (env := s.env) (s := s) (is := []) (a17 := a17) (tw := fr.tw) (h17 := h17) (h19 := h19)
  simpa only [denoteCode_nil, entryGroup5, stateAt_env_self, List.append_nil] using hl

theorem entryGroup6_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (a9 a17 : Nat)
    (h9 : lookupName s.env "%9" = some (.ptr a9))
    (h17 : lookupName s.env "%17" = some (.ptr a17))
    (hsep : a9 + 16 ≤ a17)
    (hr96 : readBytes s.mem (a9 + 16) 8 = some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8))
    (hr88 : readBytes s.mem (a9 + 8) 8 = some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8))
    :
    denoteCode (walkCalls sub) entryGroup6 s = some (stateAt (cells [("%26", .int 64 (BitVec.ofNat 64 l.maxDepth)), ("%25", .ptr (a9 + 8)), ("%24", .ptr (a17 + 32)), ("%23", .int 64 (BitVec.ofNat 64 l.maxTokens)), ("%22", .ptr (a9 + 16))] s.env) { s with mem := (writeBytes s.mem (a17 + 32) (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)) }) := by
  have hl := entry_loads_run (sub := sub) (env := s.env) (s := s) (is := []) (a9 := a9) (a17 := a17) (v96 := BitVec.ofNat 64 l.maxTokens) (v88 := BitVec.ofNat 64 l.maxDepth) (h9 := h9) (h17 := h17) (hsep := hsep) (hr96 := hr96) (hr88 := hr88)
  simpa only [denoteCode_nil, entryGroup6, stateAt_env_self, List.append_nil] using hl

theorem entryGroup7_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (a15 a16 : Nat)
    (h15 : lookupName s.env "%15" = some (.ptr a15))
    (h16 : lookupName s.env "%16" = some (.ptr a16))
    (hstr : lookupName s.env "@.str" = some (.ptr strA))
    :
    denoteCode (walkCalls sub) entryGroup7 s = some (stateAt (cells [("%29", .ptr (a15 + 32)), ("%28", .ptr (a16 + 16)), ("%27", .ptr (a16 + 8))] s.env) { s with mem := (writeBytes (writeBytes (writeBytes (writeBytes s.mem a16 (natToBytes 1 4)) (a16 + 8) (natToBytes 0 8)) (a16 + 16) (natToBytes strA 8)) (a15 + 32) (List.replicate 1160 0)) }) := by
  have hl := entry_err_run (sub := sub) (env := s.env) (s := s) (is := []) (a15 := a15) (a16 := a16) (strA := strA) (h15 := h15) (h16 := h16) (hstr := hstr)
  simpa only [denoteCode_nil, entryGroup7, stateAt_env_self, List.append_nil] using hl

theorem entryGroup8_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (a15 a16 : Nat)
    (h0 : lookupName s.env "%0" = some (.ptr fr.data))
    (h2 : lookupName s.env "%2" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h3 : lookupName s.env "%3" = some (.ptr fr.arena.ep))
    (h4 : lookupName s.env "%4" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)))
    (h15 : lookupName s.env "%15" = some (.ptr a15))
    (h16 : lookupName s.env "%16" = some (.ptr a16))
    :
    denoteCode (walkCalls sub) entryGroup8 s = some (stateAt (cells [("%33", .ptr (a15 + 1112)), ("%32", .ptr (a15 + 24)), ("%31", .ptr (a15 + 16)), ("%30", .ptr (a15 + 8))] s.env) { s with mem := (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes s.mem a15 (natToBytes fr.data 8)) (a15 + 8) (natToBytes (BitVec.ofNat 64 bs.length).toNat 8)) (a15 + 16) (natToBytes fr.arena.ep 8)) (a15 + 24) (natToBytes (BitVec.ofNat 64 (kEntryPositions bs).length).toNat 8)) (a15 + 1112) (natToBytes a16 8)) }) := by
  have hl := entry_cur_run (sub := sub) (env := s.env) (s := s) (is := []) (a15 := a15) (a16 := a16) (h0 := h0) (h2 := h2) (h3 := h3) (h4 := h4) (h15 := h15) (h16 := h16)
  simpa only [denoteCode_nil, entryGroup8, stateAt_env_self, List.append_nil] using hl

theorem entryGroup9_run (sub : Calls) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (h0 : lookupName s.env "%0" = some (.ptr fr.data))
    (h4 : lookupName s.env "%4" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)))
    (hdata0 : 1 ≤ fr.data)
    :
    denoteCode (walkCalls sub) entryGroup9 s = some (stateAt (cells [("%35", .int 1 (evalICmp .eq (BitVec.ofNat 64 (kEntryPositions bs).length) (0#64 : BitVec 64))), ("%34", .ptr (fr.data - 1))] s.env) s) := by
  have hl := entry_guard_run (sub := sub) (env := s.env) (s := s) (is := []) (h0 := h0) (h4 := h4) (hdata0 := hdata0)
  simpa only [denoteCode_nil, entryGroup9, stateAt_env_self, List.append_nil] using hl


/-! ### The segment memories and the read-preservation lemmas -/

def m3 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N : Nat) : Mem :=
  writeBytes (writeBytes (writeBytes (writeBytes m N (natToBytes 0 8))
    (fr.alloc + 104) (List.replicate 16 0)) (N + 1744) (natToBytes (fr.alloc + 104) 8))
    ((N + 1744) + 8) (natToBytes (fr.alloc + 216) 8)

def m5 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N : Nat) : Mem :=
  writeBytes (writeBytes (m3 fr m N) ((N + 1744) + 16) (natToBytes fr.tw 8))
    ((N + 1744) + 24) (natToBytes 0 8)

def m6 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N : Nat) : Mem :=
  writeBytes (m5 fr m N) ((N + 1744) + 32)
    (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)

def m7 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N strA : Nat) : Mem :=
  writeBytes (writeBytes (writeBytes (writeBytes (m6 fr m N) (N + 1720) (natToBytes 1 4))
    ((N + 1720) + 8) (natToBytes 0 8)) ((N + 1720) + 16) (natToBytes strA 8))
    ((N + 528) + 32) (List.replicate 1160 0)

def m8 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N strA : Nat) : Mem :=
  writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (m7 fr m N strA) (N + 528) (natToBytes fr.data 8))
    ((N + 528) + 8) (natToBytes (BitVec.ofNat 64 bs.length).toNat 8))
    ((N + 528) + 16) (natToBytes fr.arena.ep 8))
    ((N + 528) + 24) (natToBytes (BitVec.ofNat 64 (kEntryPositions bs).length).toNat 8))
    ((N + 528) + 1112) (natToBytes (N + 1720) 8)

theorem read216_after3 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N : Nat)
    (hN : fr.alloc + 296 ≤ N)
    (h : readBytes m (fr.alloc + 216) 8 = some (natToBytes fr.tw 8)) :
    readBytes (m3 fr m N) (fr.alloc + 216) 8 = some (natToBytes fr.tw 8) := by
  simp only [m3]
  repeat peel_write
  exact h

theorem read96_after5 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N : Nat)
    (hN : fr.alloc + 296 ≤ N)
    (h : readBytes m (fr.alloc + 96) 8 = some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)) :
    readBytes (m5 fr m N) (fr.alloc + 96) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8) := by
  simp only [m5, m3]
  repeat peel_write
  exact h

theorem read88_after5 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem) (N : Nat)
    (hN : fr.alloc + 296 ≤ N)
    (h : readBytes m (fr.alloc + 88) 8 = some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8)) :
    readBytes (m5 fr m N) (fr.alloc + 88) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8) := by
  simp only [m5, m3]
  repeat peel_write
  exact h

theorem read216_final {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem)
    (N strA : Nat) (hN : fr.alloc + 296 ≤ N)
    (h : readBytes m (fr.alloc + 216) 8 = some (natToBytes fr.tw 8)) :
    readBytes (m8 fr m N strA) (fr.alloc + 216) 8 = some (natToBytes fr.tw 8) := by
  simp only [m8, m7, m6, m5, m3]
  repeat peel_write
  exact h

theorem read96_final {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem)
    (N strA : Nat) (hN : fr.alloc + 296 ≤ N)
    (h : readBytes m (fr.alloc + 96) 8 = some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)) :
    readBytes (m8 fr m N strA) (fr.alloc + 96) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8) := by
  simp only [m8, m7, m6, m5, m3]
  repeat peel_write
  exact h

theorem read88_final {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem)
    (N strA : Nat) (hN : fr.alloc + 296 ≤ N)
    (h : readBytes m (fr.alloc + 88) 8 = some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8)) :
    readBytes (m8 fr m N strA) (fr.alloc + 88) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8) := by
  simp only [m8, m7, m6, m5, m3]
  repeat peel_write
  exact h


/-- The entry block's nine straight-line segments in emission order. -/
abbrev entryStraightInstrs : List Instr :=
  entryGroup1 ++ (entryGroup2 ++ (entryGroup3 ++ (entryGroup4 ++ (entryGroup5 ++
    (entryGroup6 ++ (entryGroup7 ++ (entryGroup8 ++ entryGroup9)))))))

macro "start_lk" : tactic => `(tactic|
  (simp only [delegateRowStartEnv, delegateRowFunction, delegateParams, walkArgs,
      List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
   repeat rw [lookupName_cons_ne _ _ (by decide)]
   first
    | rw [lookupName_cons_self]
    | rfl))

/-- The entry block's straight-line run: its nine segments, the register file and
the caller reads at the state it reaches. -/
structure DelegateWalkStraight {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (strA : Nat) (s : State) (steps : Nat) where
  s' : State
  hcode : denoteCode delegateWalkCalls entryStraightInstrs s = some s'
  henv : s'.env = cells (entryCells fr strA s.next) s.env
  hread216 : readBytes s'.mem (fr.alloc + 216) 8 = some (natToBytes fr.tw 8)
  hread96 : readBytes s'.mem (fr.alloc + 96) 8 =
    some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)
  hread88 : readBytes s'.mem (fr.alloc + 88) 8 =
    some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8)
  hmem : s'.mem = m8 fr s.mem s.next strA
  hsteps : steps = 16
  hbound : steps ≤ 16


def entry_straight_hcode (sub : Calls) (env : Env) (s : State)
    {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (strA : Nat)
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h3 : lookupName env "%3" = some (.ptr fr.arena.ep))
    (h4 : lookupName env "%4" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)))
    (h9 : lookupName env "%9" = some (.ptr (fr.alloc + 80)))
    (h10 : lookupName env "%10" = some (.ptr (fr.alloc + 216)))
    (h11 : lookupName env "%11" = some (.ptr (fr.alloc + 104)))
    (hstr : lookupName env "@.str" = some (.ptr strA))
    (htw : fr.tw < 2 ^ 64)
    (hread216 : readBytes s.mem (fr.alloc + 216) 8 = some (natToBytes fr.tw 8))
    (hread96 : readBytes s.mem (fr.alloc + 96) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8))
    (hread88 : readBytes s.mem (fr.alloc + 88) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8))
    (hdata0 : 1 ≤ fr.data)
    (hallocNext : fr.alloc + 296 ≤ s.next) :
    DelegateWalkStraight fr strA (stateAt env s) 16 := by
  let e1 : State := stateAt (cells [("%17", .ptr (s.next + 1744)), ("%16", .ptr (s.next + 1720)),
            ("%15", .ptr (s.next + 528)), ("%14", .ptr (s.next + 8)),
            ("%13", .ptr s.next)] env) { s with next := s.next + 1784 }
  let e2 : State := stateAt e1.env { e1 with mem := writeBytes e1.mem s.next (natToBytes 0 8) }
  let e3 : State := stateAt (cells [("%18", .ptr ((s.next + 1744) + 8))] e2.env)
    { e2 with mem :=
        (writeBytes (writeBytes (writeBytes e2.mem (fr.alloc + 104) (List.replicate 16 0))
          (s.next + 1744) (natToBytes (fr.alloc + 104) 8))
          ((s.next + 1744) + 8) (natToBytes (fr.alloc + 216) 8)) }
  let e4 : State := stateAt (cells [("%19", .ptr fr.tw)] e3.env) e3
  let e5 : State := stateAt (cells [("%21", .ptr ((s.next + 1744) + 24)),
            ("%20", .ptr ((s.next + 1744) + 16))] e4.env)
    { e4 with mem :=
        (writeBytes (writeBytes e4.mem ((s.next + 1744) + 16) (natToBytes fr.tw 8))
          ((s.next + 1744) + 24) (natToBytes 0 8)) }
  let e6 : State := stateAt (cells [("%26", .int 64 (BitVec.ofNat 64 l.maxDepth)),
            ("%25", .ptr ((fr.alloc + 80) + 8)), ("%24", .ptr ((s.next + 1744) + 32)),
            ("%23", .int 64 (BitVec.ofNat 64 l.maxTokens)),
            ("%22", .ptr ((fr.alloc + 80) + 16))] e5.env)
    { e5 with mem :=
        (writeBytes e5.mem ((s.next + 1744) + 32)
          (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)) }
  let e7 : State := stateAt (cells [("%29", .ptr ((s.next + 528) + 32)),
            ("%28", .ptr ((s.next + 1720) + 16)), ("%27", .ptr ((s.next + 1720) + 8))] e6.env)
    { e6 with mem :=
        (writeBytes (writeBytes (writeBytes (writeBytes e6.mem (s.next + 1720) (natToBytes 1 4))
          ((s.next + 1720) + 8) (natToBytes 0 8)) ((s.next + 1720) + 16) (natToBytes strA 8))
          ((s.next + 528) + 32) (List.replicate 1160 0)) }
  let e8 : State := stateAt (cells [("%33", .ptr ((s.next + 528) + 1112)),
            ("%32", .ptr ((s.next + 528) + 24)), ("%31", .ptr ((s.next + 528) + 16)),
            ("%30", .ptr ((s.next + 528) + 8))] e7.env)
    { e7 with mem :=
        (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes e7.mem (s.next + 528) (natToBytes fr.data 8))
          ((s.next + 528) + 8) (natToBytes (BitVec.ofNat 64 bs.length).toNat 8))
          ((s.next + 528) + 16) (natToBytes fr.arena.ep 8))
          ((s.next + 528) + 24) (natToBytes (BitVec.ofNat 64 (kEntryPositions bs).length).toNat 8))
          ((s.next + 528) + 1112) (natToBytes (s.next + 1720) 8)) }
  let e9 : State := stateAt (cells
    [("%35", .int 1 (evalICmp .eq (BitVec.ofNat 64 (kEntryPositions bs).length) (0#64 : BitVec 64))),
     ("%34", .ptr (fr.data - 1))] e8.env) e8
  have h1 := entryGroup1_run (sub := sub) (s := stateAt env s) (fr := fr) (strA := strA)
  have h2 := entryGroup2_run (sub := sub) (s := e1) (a13 := s.next) (a14 := s.next + 8)
    (a15 := s.next + 528) (a16 := s.next + 1720) (a17 := s.next + 1744) (fr := fr) (strA := strA)
    (h13 := by dsimp only [e1, stateAt]; entry_lk) (h14 := by dsimp only [e1, stateAt]; entry_lk)
    (h15 := by dsimp only [e1, stateAt]; entry_lk) (h16 := by dsimp only [e1, stateAt]; entry_lk)
    (h17 := by dsimp only [e1, stateAt]; entry_lk)
  have h3 := entryGroup3_run (sub := sub) (s := e2) (a11 := fr.alloc + 104) (a17 := s.next + 1744)
    (a10 := fr.alloc + 216) (fr := fr) (strA := strA)
    (h11 := by dsimp only [e2, e1, stateAt]; entry_lk) (h17 := by dsimp only [e2, e1, stateAt]; entry_lk)
    (h10 := by dsimp only [e2, e1, stateAt]; entry_lk)
  have h4 := entryGroup4_run (sub := sub) (s := e3) (a10 := fr.alloc + 216) (fr := fr) (strA := strA)
    (h10 := by dsimp only [e3, e2, e1, stateAt]; entry_lk) (htw := htw)
    (hr := by dsimp only [e3, e2, e1, stateAt]; exact read216_after3 fr s.mem s.next hallocNext hread216)
  have h5 := entryGroup5_run (sub := sub) (s := e4) (a17 := s.next + 1744) (fr := fr) (strA := strA)
    (h17 := by dsimp only [e4, e3, e2, e1, stateAt]; entry_lk)
    (h19 := by dsimp only [e4, e3, e2, e1, stateAt]; entry_lk)
  have h6 := entryGroup6_run (sub := sub) (s := e5) (a9 := fr.alloc + 80) (a17 := s.next + 1744)
    (fr := fr) (strA := strA)
    (h9 := by dsimp only [e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h17 := by dsimp only [e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (hsep := by omega)
    (hr96 := by dsimp only [e5, e4, e3, e2, e1, stateAt]; exact read96_after5 fr s.mem s.next hallocNext hread96)
    (hr88 := by dsimp only [e5, e4, e3, e2, e1, stateAt]; exact read88_after5 fr s.mem s.next hallocNext hread88)
  have h7 := entryGroup7_run (sub := sub) (s := e6) (a15 := s.next + 528) (a16 := s.next + 1720)
    (fr := fr) (strA := strA)
    (h15 := by dsimp only [e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h16 := by dsimp only [e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (hstr := by dsimp only [e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
  have h8 := entryGroup8_run (sub := sub) (s := e7) (a15 := s.next + 528) (a16 := s.next + 1720)
    (fr := fr) (strA := strA)
    (h0 := by dsimp only [e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h2 := by dsimp only [e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h3 := by dsimp only [e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h4 := by dsimp only [e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h15 := by dsimp only [e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h16 := by dsimp only [e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
  have h9 := entryGroup9_run (sub := sub) (s := e8) (fr := fr) (strA := strA)
    (h0 := by dsimp only [e8, e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (h4 := by dsimp only [e8, e7, e6, e5, e4, e3, e2, e1, stateAt]; entry_lk)
    (hdata0 := hdata0)
  have hc1 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup1)
    (b := entryGroup2 ++ (entryGroup3 ++ (entryGroup4 ++ (entryGroup5 ++
      (entryGroup6 ++ (entryGroup7 ++ (entryGroup8 ++ entryGroup9))))))) (h := h1) (hb := by rfl)
  have hc2 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup2)
    (b := entryGroup3 ++ (entryGroup4 ++ (entryGroup5 ++
      (entryGroup6 ++ (entryGroup7 ++ (entryGroup8 ++ entryGroup9)))))) (h := h2) (hb := by rfl)
  have hc3 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup3)
    (b := entryGroup4 ++ (entryGroup5 ++ (entryGroup6 ++ (entryGroup7 ++ (entryGroup8 ++ entryGroup9)))))
    (h := h3) (hb := by rfl)
  have hc4 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup4)
    (b := entryGroup5 ++ (entryGroup6 ++ (entryGroup7 ++ (entryGroup8 ++ entryGroup9))))
    (h := h4) (hb := by rfl)
  have hc5 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup5)
    (b := entryGroup6 ++ (entryGroup7 ++ (entryGroup8 ++ entryGroup9))) (h := h5) (hb := by rfl)
  have hc6 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup6) (b := entryGroup7 ++ (entryGroup8 ++ entryGroup9))
    (h := h6) (hb := by rfl)
  have hc7 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup7) (b := entryGroup8 ++ entryGroup9)
    (h := h7) (hb := by rfl)
  have hc8 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup8) (b := entryGroup9) (h := h8) (hb := by rfl)
  have hc9 := LeanLLVM.Refinement.JsonB8Steps.denoteCode_append_apply
    (calls := walkCalls sub) (a := entryGroup9) (b := []) (h := h9) (hb := by rfl)
  refine ⟨e9, hc1.trans (hc2.trans (hc3.trans (hc4.trans (hc5.trans (hc6.trans (hc7.trans (hc8.trans (hc9.trans (by rfl))))))))), ?_, ?_, ?_, ?_, ?_, rfl, by decide⟩
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, stateAt, denoteCode_nil, cells, entryCells]
  · dsimp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, stateAt]
    exact read216_final fr s.mem s.next strA hallocNext hread216
  · dsimp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, stateAt]
    exact read96_final fr s.mem s.next strA hallocNext hread96
  · dsimp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, stateAt]
    exact read88_final fr s.mem s.next strA hallocNext hread88
  · dsimp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, stateAt]
    simp only [m8, m7, m6, m5, m3]

/-- The entry block's nine segments partition the pinned block's instruction
list. -/
theorem entryStraightInstrs_eq :
    entryStraightInstrs = blockDelegateEntry.instrs := rfl

/-- The straight-line object at the walk's start state. -/
def delegate_walk_straight (l : Limits) (bs : List UInt8)
    (fr : StageFrame l bs) (st : State) (strA : Nat)
    (htw : fr.tw < 2 ^ 64)
    (hread216 : readBytes st.mem (fr.alloc + 216) 8 = some (natToBytes fr.tw 8))
    (hread96 : readBytes st.mem (fr.alloc + 96) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8))
    (hread88 : readBytes st.mem (fr.alloc + 88) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8))
    (hdata0 : 1 ≤ fr.data)
    (hallocNext : fr.alloc + 296 ≤ st.next) :
    DelegateWalkStraight fr strA
      (stateAt (delegateRowStartEnv fr strA) (delegateRowStartState fr st.mem st.next strA)) 16 := by
  exact entry_straight_hcode (sub := delegateSub)
      (env := delegateRowStartEnv fr strA) (s := delegateRowStartState fr st.mem st.next strA)
      fr strA
      (h0 := by start_lk) (h2 := by start_lk) (h3 := by start_lk) (h4 := by start_lk)
      (h9 := by start_lk) (h10 := by start_lk) (h11 := by start_lk) (hstr := by start_lk)
      (htw := htw)
      (hread216 := hread216) (hread96 := hread96) (hread88 := hread88)
      (hdata0 := hdata0) (hallocNext := hallocNext)

theorem staged_final {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem)
    (N strA : Nat) (h : WalkStaged fr m)
    (hfreshEp : fr.arena.ep + 4 * (kEntryPositions bs).length ≤ N)
    (hfreshXp : fr.arena.xp + 4 * (kEscapePositions bs).length ≤ N)
    (hallocEp : fr.alloc + 296 ≤ fr.arena.ep ∨
      fr.arena.ep + 4 * (kEntryPositions bs).length ≤ fr.alloc)
    (hallocXp : fr.alloc + 296 ≤ fr.arena.xp ∨
      fr.arena.xp + 4 * (kEscapePositions bs).length ≤ fr.alloc) :
    WalkStaged fr (m8 fr m N strA) := by
  obtain ⟨hep, hxp⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [m8, m7, m6, m5, m3]
    repeat rw [readLanes32_writeBytes_outside _ _ _ _ _ (by
      simp only [List.length_replicate, natToBytes_length]; omega)]
    exact hep
  · simp only [m8, m7, m6, m5, m3]
    repeat rw [readLanes32_writeBytes_outside _ _ _ _ _ (by
      simp only [List.length_replicate, natToBytes_length]; omega)]
    exact hxp

theorem doc_final {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (m : Mem)
    (N strA : Nat) (hdata : readBytes m fr.data bs.length = some bs)
    (hfreshData : fr.data + bs.length ≤ N)
    (hallocData : fr.alloc + 296 ≤ fr.data ∨ fr.data + bs.length ≤ fr.alloc) :
    readBytes (m8 fr m N strA) fr.data bs.length = some bs := by
  simp only [m8, m7, m6, m5, m3]
  repeat peel_write
  exact hdata


/-- **The entry row.**  From the walk's start state, the entry block's nine
straight-line segments run to the boundary state, the block's terminator takes
its nonempty-entry edge to block `36`, and block `36`'s step lands at the `46`
cutpoint with `pc = "46"` and `pre = some "36"`.  The straight-line price is the
sixteen writes (`steps ≤ 16`); the two control steps are `runFuel`'s, and the
total is inside `delegateWalkFuel bs`. -/
theorem delegate_entry_to_dispatch (l : Limits) (bs : List UInt8) (fr : StageFrame l bs)
    (st : State) (strA : Nat)
    (hEntry : WalkEntrySupply l bs fr st)
    (hdata : readBytes st.mem fr.data bs.length = some bs)
    (htw : fr.tw < 2 ^ 64)
    (hread216 : readBytes st.mem (fr.alloc + 216) 8 = some (natToBytes fr.tw 8))
    (hread96 : readBytes st.mem (fr.alloc + 96) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8))
    (hread88 : readBytes st.mem (fr.alloc + 88) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8))
    (hne : (BitVec.ofNat 64 (kEntryPositions bs).length) ≠ 0)
    (hdata0 : 1 ≤ fr.data)
    (hallocNext : fr.alloc + 296 ≤ st.next)
    (hfreshEp : fr.arena.ep + 4 * (kEntryPositions bs).length ≤ st.next)
    (hfreshXp : fr.arena.xp + 4 * (kEscapePositions bs).length ≤ st.next)
    (hallocEp : fr.alloc + 296 ≤ fr.arena.ep ∨
      fr.arena.ep + 4 * (kEntryPositions bs).length ≤ fr.alloc)
    (hallocXp : fr.alloc + 296 ≤ fr.arena.xp ∨
      fr.arena.xp + 4 * (kEscapePositions bs).length ≤ fr.alloc)
    (hfreshData : fr.data + bs.length ≤ st.next)
    (hallocData : fr.alloc + 296 ≤ fr.data ∨ fr.data + bs.length ≤ fr.alloc) :
    ∃ (w : DelegateWalkStraight fr strA
        (stateAt (delegateRowStartEnv fr strA) (delegateRowStartState fr st.mem st.next strA)) 16)
      (s2 s3 : State),
      LeanLLVM.step delegateWalkCalls delegateRowFunction
          (stateAt (delegateRowStartEnv fr strA) (delegateRowStartState fr st.mem st.next strA))
        = .jump s2 ∧
      s2.pc = "36" ∧
      LeanLLVM.step delegateWalkCalls delegateRowFunction s2 = .jump s3 ∧
      s3.pc = "46" ∧ s3.pre = some "36" ∧
      (∀ k, runFuel delegateWalkCalls (2 + k) delegateRowFunction
          (stateAt (delegateRowStartEnv fr strA) (delegateRowStartState fr st.mem st.next strA))
        = runFuel delegateWalkCalls k delegateRowFunction s3) ∧
      WalkStaged fr s3.mem ∧
      readBytes s3.mem fr.data bs.length = some bs ∧
      readBytes s3.mem (fr.alloc + 216) 8 = some (natToBytes fr.tw 8) ∧
      readBytes s3.mem (fr.alloc + 96) 8 =
        some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8) ∧
      readBytes s3.mem (fr.alloc + 88) 8 =
        some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8) ∧
      16 + 2 ≤ delegateWalkFuel bs := by
  let w := delegate_walk_straight l bs fr st strA htw hread216 hread96 hread88 hdata0 hallocNext
  let s2 : State := { w.s' with pc := "36", pre := some w.s'.pc }
  have hpc0 : (stateAt (delegateRowStartEnv fr strA)
      (delegateRowStartState fr st.mem st.next strA)).pc = delegateEntryLabel := by
    simp [delegateRowStartState, EntryState, delegateRowFunction_entry, delegateEntryLabel, stateAt]
  have hbody : denoteCode delegateWalkCalls blockDelegateEntry.instrs
      (stateAt (delegateRowStartEnv fr strA) (delegateRowStartState fr st.mem st.next strA))
      = some w.s' := by
    rw [← entryStraightInstrs_eq]; exact w.hcode
  have h35 : lookupName w.s'.env "%35" = some (.int 1
      (evalICmp .eq (BitVec.ofNat 64 (kEntryPositions bs).length) (0#64))) := by
    rw [w.henv]; simp only [cells, entryCells]; rw [lookupName_cons_self]
  have hbit : evalICmp .eq (BitVec.ofNat 64 (kEntryPositions bs).length) (0#64)
      = (0 : BitVec 1) := by
    simp only [evalICmp]
    rw [show decide (BitVec.ofNat 64 (kEntryPositions bs).length = 0#64) = false from by
      simpa [decide_eq_false_iff_not] using hne]
    rfl
  have hstep1 : LeanLLVM.step delegateWalkCalls delegateRowFunction
      (stateAt (delegateRowStartEnv fr strA) (delegateRowStartState fr st.mem st.next strA))
      = .jump s2 := by
    simp only [LeanLLVM.step, hpc0, delegateRowFunction_findEntry, hbody, s2]
    simp only [blockDelegateEntry, execTerm]
    rw [show evalOperand w.s' (.reg "%35") = some (.int 1
        (evalICmp .eq (BitVec.ofNat 64 (kEntryPositions bs).length) (0#64))) from by
      simp [evalOperand, h35]]
    simp only [hbit]
    rfl
  have hs2pc : s2.pc = "36" := rfl
  have h26 : lookupName s2.env "%26" = some (.int 64 (BitVec.ofNat 64 l.maxDepth)) := by
    rw [show s2.env = w.s'.env from rfl, w.henv]
    simp only [cells, entryCells, stateAt, delegateRowStartState, EntryState]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have h15 : lookupName s2.env "%15" = some (.ptr (st.next + 528)) := by
    rw [show s2.env = w.s'.env from rfl, w.henv]
    simp only [cells, entryCells, stateAt, delegateRowStartState, EntryState]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  obtain ⟨s3', h36body, h36pc, h36pre, h36mem, -, -, -, -⟩ :=
    blockDelegate36_run (sub := delegateSub) (env := s2.env) (s := s2)
      (BitVec.ofNat 64 l.maxDepth) (a15 := st.next + 528) h15 h26
  let s3 : State := { s3' with pc := "46", pre := some s3'.pc }
  have hbody36 : denoteCode delegateWalkCalls blockDelegate36.instrs s2 = some s3' := by
    simpa only [stateAt_env_self, delegateWalkCalls] using h36body
  have hs3mem : s3.mem = w.s'.mem := by
    show s3'.mem = w.s'.mem
    rw [h36mem]
  have hs3pc : s3.pc = "46" := rfl
  have hpre36 : s3.pre = some "36" := by
    show some s3'.pc = some "36"
    rw [h36pc, hs2pc]
  have hstep2 : LeanLLVM.step delegateWalkCalls delegateRowFunction s2 = .jump s3 := by
    show (match delegateRowFunction.findBlock s2.pc with
      | none => Ctrl.ub
      | some b => match denoteCode delegateWalkCalls b.instrs s2 with
        | none => Ctrl.ub
        | some s' => execTerm s' b.term) = Ctrl.jump s3
    simp only [hs2pc, delegateRowFunction_find36, hbody36]
    rw [show blockDelegate36.term = .br "46" from rfl]
    rfl
  have hrun : ∀ k, runFuel delegateWalkCalls (2 + k) delegateRowFunction
      (stateAt (delegateRowStartEnv fr strA) (delegateRowStartState fr st.mem st.next strA))
      = runFuel delegateWalkCalls k delegateRowFunction s3 := by
    intro k
    rw [show 2 + k = (1 + k) + 1 from by omega]
    rw [runFuel_jump delegateWalkCalls delegateRowFunction _ s2 hstep1 (1 + k)]
    rw [show 1 + k = k + 1 from by omega]
    rw [runFuel_jump delegateWalkCalls delegateRowFunction s2 s3 hstep2 k]
  refine ⟨w, s2, s3, hstep1, hs2pc, hstep2, hs3pc, hpre36, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs3mem, w.hmem]
    exact staged_final fr st.mem st.next strA hEntry.staged hfreshEp hfreshXp hallocEp hallocXp
  · rw [hs3mem, w.hmem]
    exact doc_final fr st.mem st.next strA hdata hfreshData hallocData
  · rw [hs3mem, w.hmem]
    exact read216_final fr st.mem st.next strA hallocNext hread216
  · rw [hs3mem, w.hmem]
    exact read96_final fr st.mem st.next strA hallocNext hread96
  · rw [hs3mem, w.hmem]
    exact read88_final fr st.mem st.next strA hallocNext hread88
  · unfold delegateWalkFuel; omega

end LeanLLVM.Refinement.JsonTapeDelegateWalkRows
