/-
The staging dispatch: block 202's `any_hi` store, the sink record, and the
twelve walk argument cells.

`probes/install/ir/tape-flat-staging.ll`'s block `202` is the delegate body's
last block before the walk call.  It computes `%203` by the phi over the
prefilter's six exits, writes it at `%10 + 64` (the `TapeWriter`'s `any_hi`
word), copies the 80-byte `loads_sink` initializer into `%17`, overwrites the
record's first field with `%10`, and loads the escape count for the walk's
seventh argument.

The store is not contracted away.  The block's own `store i32 %203` is executed
through `denoteCode`, and the word's address and width are read back out of the
resulting memory.  The phi is a path fact keyed by the entering edge
(`phiSelect` reads `s.pre`), so this module fixes the selected word as `v` from
the predecessor fact and does not identify it with a data predicate: which edge
the run takes under the gate's verdict is a separate branch row's obligation.
The walk call itself is left to the walk's own module; `stage202_prefix_denote` stops at
the call and reports the state after the seven instructions before it.

The sink initializer is a global whose initializer the parser drops: the nine
callback slots' values are not in the parsed body and are not numeric
information the text fixes.  The record's bytes are consequently stated against
an explicit 72-byte `tail`, the bytes the caller's memory holds at the global's
address past the first field.  The pinned initializer's first word is `null`
(fixture `:134`), so the global's bytes are `sinkSource tail = wordBytes 8 0 ++
tail`; the destination after the block's `store ptr %10` is `sinkBytes fr tail =
wordBytes 8 fr.tw ++ tail`.  The first word is written by the block, not copied
from the global.

The document-level instances of this row consume the branch row that reaches a
`pc = "202"` state; the witnesses carried here are the phi's edge classes and
the model's `anyHi` values for those shapes.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapePolicyDispatch

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 0

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.BlockEval

/-- The argument environment block 202's walk call reads, as the environment's
holds them at the block's entry.  `%205` is loaded inside block 202 and so is
not part of the entry supply; the prefix row adds it. -/
structure WalkCells {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (s : State) : Prop where
  tw : lookupName s.env "%10" = some (.ptr fr.tw)
  xcount : lookupName s.env "%9" = some (.ptr fr.xcount)
  data0 : lookupName s.env "%0" = some (.ptr fr.data)
  win : lookupName s.env "%70" = some (.ptr fr.arena.win)
  n : lookupName s.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))
  ep : lookupName s.env "%60" = some (.ptr fr.arena.ep)
  epLen : lookupName s.env "%111" =
    some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))
  epArg : lookupName s.env "%170" =
    some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))
  xp : lookupName s.env "%64" = some (.ptr fr.arena.xp)
  scratch : lookupName s.env "%67" = some (.ptr fr.arena.scratch)
  scratchBytes : lookupName s.env "%47" =
    some (.int 64 (BitVec.ofNat 64 (bs.length + 64)))
  slot80 : lookupName s.env "%11" = some (.ptr (fr.alloc + 80))
  slot216 : lookupName s.env "%17" = some (.ptr (fr.alloc + 216))
  slot104 : lookupName s.env "%12" = some (.ptr (fr.alloc + 104))

/-! ### The sink record -/

/-- The 80-byte `loads_sink` record after block `202` has written `%10` into its
first field.  The parser drops the global's initializer, so the nine callback
slots are the caller's `tail` and nothing else is claimed about them. -/
def sinkBytes {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (tail : List UInt8) : List UInt8 :=
  wordBytes 8 fr.tw ++ tail

theorem sinkBytes_length {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (tail : List UInt8) (htail : tail.length = 72) : (sinkBytes fr tail).length = 80 := by
  simp [sinkBytes, wordBytes, natToBytes_length, htail]

/-- The record's first field is the `TapeWriter` pointer, little-endian. -/
theorem sinkBytes_tw {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (tail : List UInt8) :
    (sinkBytes fr tail).take 8 = wordBytes 8 fr.tw := by
  simp [sinkBytes, wordBytes, natToBytes_length]

/-- The record's callback fields are the caller's bytes from offset eight. -/
theorem sinkBytes_drop {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (tail : List UInt8) :
    (sinkBytes fr tail).drop 8 = tail := by
  simp [sinkBytes, wordBytes, natToBytes_length]

/-- The sink global's initializer as the caller's memory holds it.  The pinned
initializer's first word is `null` (`fixture :134`); the nine callback pointers
follow, as the caller's `tail`.  The `memcpy` copies these 80 bytes, and the
block's `store ptr %10` replaces the first eight with the writer pointer. -/
def sinkSource (tail : List UInt8) : List UInt8 :=
  wordBytes 8 0 ++ tail

theorem sinkSource_length (tail : List UInt8) (htail : tail.length = 72) :
    (sinkSource tail).length = 80 := by
  simp [sinkSource, wordBytes, natToBytes_length, htail]

/-! ### Block 202's instructions -/

/-- The phi's incoming list: zero from the prefilter's early exits (`168`, `186`,
`199`), one from its hits (`188`, and the two `195` arms). -/
def stage202Phi : List (String × Operand) :=
  [("168", lit 32 0), ("186", lit 32 0), ("199", lit 32 0),
   ("195", lit 32 1), ("195", lit 32 1), ("188", lit 32 1)]

/-- Block 202's instructions before the walk call, as the parsed fixture carries
them.  The prefix row executes these seven and stops. -/
def stage202Instrs : List Instr :=
  [.phi "%203" (.int 32) stage202Phi,
   .gep "%204" (.int 8) (.reg "%10") (lit 64 64),
   .store (.int 32) (.reg "%203") (.reg "%204"),
   .callVoid "llvm.lifetime.start.p0"
     [(.int 64, lit 64 80), (.ptr, .reg "%17")],
   .callVoid "llvm.memcpy.p0.p0.i64"
     [(.ptr, .reg "%17"), (.ptr, .global "@__const.leanllvm_json_tape.sink"),
      (.int 64, lit 64 80), (.int 1, lit 1 0)],
   .store (.ptr) (.reg "%10") (.reg "%17"),
   .load "%205" (.int 64) (.reg "%9")]

/-- The live instruction after block 202's prefix. -/
def stage202WalkCall : Instr :=
  .call "%206" (.int 32) "leanllvm_json_walk"
    [(.ptr, .reg "%0"), (.ptr, .reg "%70"), (.int 64, .reg "%1"),
     (.ptr, .reg "%60"), (.int 64, .reg "%170"), (.ptr, .reg "%64"),
     (.int 64, .reg "%205"), (.ptr, .reg "%67"), (.int 64, .reg "%47"),
     (.ptr, .reg "%11"), (.ptr, .reg "%17"), (.ptr, .reg "%12")]

/-- Block 202 as the fixture carries it, terminator included. -/
def stage202Block : Block :=
  { name := "202", instrs := stage202Instrs ++ [stage202WalkCall],
    term := .ret (.int 64) (some (lit 64 0)) }

/-- The fixture's block 202 is the literal above. -/
theorem stage202_findBlock :
    tapeStagingFunction.findBlock "202" = some stage202Block := by
  decide

/-- The block's instruction list is the prefix followed by the walk call. -/
theorem stage202Block_instrs :
    stage202Block.instrs = stage202Instrs ++ [stage202WalkCall] := rfl

/-! ### Instruction steps at the shapes block 202 uses -/

/-- `store i32 %v, ptr %p`. -/
theorem step_store32 (calls : Calls) (env : Env) (s : State) (v p : String)
    {x : BitVec 32} {a : Nat}
    (hv : lookupName env v = some (.int 32 x))
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.store (.int 32) (.reg v) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) }) := by
  have h := BlockSemantics.evalInstr_store (calls := calls) (s := stateAt env s)
    (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) })
    (ty := .int 32) (v := .reg v) (p := .reg p) (vv := .int 32 x) (a := a)
    (BlockEval.evalOperand_reg_of env s v (.int 32 x) hv)
    (BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (by simp [storeValue, stateAt])
  simpa using h

/-- `%d = getelementptr i8, ptr %base, 64`. -/
theorem step_gep8_imm64 (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} (hb : lookupName env base = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.gep d (.int 8) (.reg base) (lit 64 64)) =
      some (stateAt ((d, .ptr (a + 64)) :: env) s) := by
  have h := evalInstr_gep_i8 (calls := calls) (s := stateAt env s) (d := d)
    (base := .reg base) (off := lit 64 64) (a := a) (w := 64)
    (n := BitVec.ofInt 64 64)
    (BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
    (BlockEval.evalOperand_lit_of (stateAt env s) 64 (BitVec.ofInt 64 64))
    (by decide)
  simpa [lit, stateAt, State.bind,
    show ((BitVec.ofInt 64 64).signExtend 64).toNat = 64 from by decide] using h

/-- A `denoteCode` step for the 32-bit store. -/
theorem denoteCode_store32 (calls : Calls) (env : Env) (s : State) (v p : String)
    {x : BitVec 32} {a : Nat}
    (hv : lookupName env v = some (.int 32 x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 32) (.reg v) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_store32 calls env s v p hv hp)]

/-- A `denoteCode` step for the immediate byte `gep`. -/
theorem denoteCode_gep8_imm64 (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} (hb : lookupName env base = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (lit 64 64) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + 64)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_gep8_imm64 calls env s d base hb)]

/-- `store ptr %v, ptr %p`. -/
theorem step_storePtr (calls : Calls) (env : Env) (s : State) (v p : String)
    {x a : Nat}
    (hv : lookupName env v = some (.ptr x))
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.store (.ptr) (.reg v) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes x 8) }) := by
  have h := BlockSemantics.evalInstr_store (calls := calls) (s := stateAt env s)
    (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x 8) })
    (ty := .ptr) (v := .reg v) (p := .reg p) (vv := .ptr x) (a := a)
    (BlockEval.evalOperand_reg_of env s v (.ptr x) hv)
    (BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
    (by simp [storeValue, stateAt])
  simpa using h

/-- A `denoteCode` step for the pointer store. -/
theorem denoteCode_storePtr (calls : Calls) (env : Env) (s : State) (v p : String)
    {x a : Nat}
    (hv : lookupName env v = some (.ptr x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.ptr) (.reg v) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := writeBytes s.mem a (natToBytes x 8) }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_storePtr calls env s v p hv hp)]

/-- `%d = load i64, ptr %p`. -/
theorem denoteCode_load64' (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {v : BitVec 64}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 8 = some (natToBytes v.toNat 8)) (is : List Instr) :
    denoteCode calls (.load d (.int 64) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 64 v) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (BlockEval.step_load64 calls env s d p hp hv)]

/-- The phi step at a selected incoming operand, with the tail not beginning
with another phi. -/
theorem denoteCode_phi202 (calls : Calls) (env : Env) (s : State)
    {p : String} {v : BitVec 32}
    (hpre : s.pre = some p)
    (hinc : phiIncoming p stage202Phi = some (.imm (.int 32 v)))
    (is : List Instr) (hst : startsWithPhi is = false) :
    denoteCode calls (.phi "%203" (.int 32) stage202Phi :: is) (stateAt env s) =
      denoteCode calls is (stateAt (("%203", .int 32 v) :: env) s) := by
  rw [BlockEval.denoteCode_phi (calls := calls) (env := env) (s := s) (d := "%203")
    (ty := .int 32) (inc := stage202Phi) (p := p) (op := .imm (.int 32 v))
    (v := .int 32 v) hpre hinc (BlockEval.evalOperand_lit_of (stateAt env s) 32 v)
    is hst]

/-! ### The two call steps -/

/-- The lifetime marker's block step: it leaves the memory and allocator state. -/
theorem denoteCode_lifetime_start (calls : Calls) (env : Env) (s : State)
    {sink : Nat} (h17 : lookupName env "%17" = some (.ptr sink))
    (hc : calls "llvm.lifetime.start.p0" [.int 64 80, .ptr sink] s.mem s.next =
      some ⟨voidRet, s.mem, s.next⟩) (is : List Instr) :
    denoteCode calls
        (.callVoid "llvm.lifetime.start.p0"
          [(.int 64, lit 64 80), (.ptr, .reg "%17")] :: is) (stateAt env s) =
      denoteCode calls is (stateAt env s) := by
  have h1 : evalOperand (stateAt env s) (lit 64 80) = some (.int 64 (BitVec.ofInt 64 80)) :=
    BlockEval.evalOperand_lit_of (stateAt env s) 64 (BitVec.ofInt 64 80)
  have h2 : evalOperand (stateAt env s) (.reg "%17") = some (.ptr sink) :=
    BlockEval.evalOperand_reg_of env s "%17" (.ptr sink) h17
  have h3 : evalOperands (stateAt env s) [] = some [] := rfl
  have ha : evalOperands (stateAt env s)
      [(.int 64, lit 64 80), (.ptr, .reg "%17")] =
      some [.int 64 (BitVec.ofInt 64 80), .ptr sink] :=
    BlockSemantics.evalOperands_cons h1 (BlockSemantics.evalOperands_cons h2 h3)
  rw [denoteCode_callVoid calls env s "llvm.lifetime.start.p0" _
    (vs := [.int 64 (BitVec.ofInt 64 80), .ptr sink])
    (r := ⟨voidRet, s.mem, s.next⟩) ha hc]

/-- The sink's `memcpy` block step: the 80 bytes at the global's address are
written at the record. -/
theorem denoteCode_memcpy_sink (calls : Calls) (env : Env) (s : State)
    {sink g : Nat} {bytes : List UInt8}
    (h17 : lookupName env "%17" = some (.ptr sink))
    (hglob : lookupName env "@__const.leanllvm_json_tape.sink" = some (.ptr g))
    (hread : readBytes s.mem g 80 = some bytes)
    (hbytes : bytes.length = 80)
    (hc : calls "llvm.memcpy.p0.p0.i64" [.ptr sink, .ptr g, .int 64 80, .int 1 0]
      s.mem s.next = some ⟨voidRet, writeBytes s.mem sink bytes, s.next⟩)
    (is : List Instr) :
    denoteCode calls
        (.callVoid "llvm.memcpy.p0.p0.i64"
          [(.ptr, .reg "%17"),
           (.ptr, .global "@__const.leanllvm_json_tape.sink"),
           (.int 64, lit 64 80), (.int 1, lit 1 0)] :: is) (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := writeBytes s.mem sink bytes }) := by
  have h1 : evalOperand (stateAt env s) (.reg "%17") = some (.ptr sink) :=
    BlockEval.evalOperand_reg_of env s "%17" (.ptr sink) h17
  have h2 : evalOperand (stateAt env s) (.global "@__const.leanllvm_json_tape.sink") =
      some (.ptr g) := by
    simp [evalOperand, stateAt, hglob]
  have h3 : evalOperand (stateAt env s) (lit 64 80) = some (.int 64 (BitVec.ofInt 64 80)) :=
    BlockEval.evalOperand_lit_of (stateAt env s) 64 (BitVec.ofInt 64 80)
  have h4 : evalOperand (stateAt env s) (lit 1 0) = some (.int 1 (BitVec.ofInt 1 0)) :=
    BlockEval.evalOperand_lit_of (stateAt env s) 1 (BitVec.ofInt 1 0)
  have h5 : evalOperands (stateAt env s) [] = some [] := rfl
  have ha : evalOperands (stateAt env s)
      [(.ptr, .reg "%17"), (.ptr, .global "@__const.leanllvm_json_tape.sink"),
       (.int 64, lit 64 80), (.int 1, lit 1 0)] =
      some [.ptr sink, .ptr g, .int 64 (BitVec.ofInt 64 80), .int 1 (BitVec.ofInt 1 0)] :=
    BlockSemantics.evalOperands_cons h1 (BlockSemantics.evalOperands_cons h2 (BlockSemantics.evalOperands_cons h3 (BlockSemantics.evalOperands_cons h4 h5)))
  rw [denoteCode_callVoid calls env s "llvm.memcpy.p0.p0.i64" _
    (vs := [.ptr sink, .ptr g, .int 64 (BitVec.ofInt 64 80), .int 1 (BitVec.ofInt 1 0)])
    (r := ⟨voidRet, writeBytes s.mem sink bytes, s.next⟩) ha hc]

/-! ### The prefix execution

From a state at block 202's entry, the seven instructions before the walk call
are executed.  The `%203` word is the phi's selected literal, its store and the
sink's first word are read out of the resulting memory, and the escape count is
bound for the walk. -/

abbrev stage202Mem1 (s : State) (tw : Nat) (v : BitVec 32) : Mem :=
  writeBytes s.mem (tw + 64) (natToBytes v.toNat 4)

abbrev stage202Mem2 (s : State) (tw : Nat) (v : BitVec 32) (sink : Nat)
    (tail : List UInt8) : Mem :=
  writeBytes (stage202Mem1 s tw v) sink (sinkSource tail)

abbrev stage202Mem3 (s : State) (tw : Nat) (v : BitVec 32) (sink : Nat)
    (tail : List UInt8) : Mem :=
  writeBytes (stage202Mem2 s tw v sink tail) sink (wordBytes 8 tw)

abbrev stage202Env1 (v : BitVec 32) (env : Env) : Env :=
  ("%203", .int 32 v) :: env

abbrev stage202Env2 (tw : Nat) (v : BitVec 32) (env : Env) : Env :=
  ("%204", .ptr (tw + 64)) :: stage202Env1 v env

abbrev stage202Env3 (e : Nat) (tw : Nat) (v : BitVec 32) (env : Env) : Env :=
  ("%205", .int 64 (BitVec.ofNat 64 e)) :: stage202Env2 tw v env

theorem lookup_stage202Env1_203 (v : BitVec 32) (env : Env) :
    lookupName (stage202Env1 v env) "%203" = some (.int 32 v) := by
  show lookupName (("%203", .int 32 v) :: env) "%203" = some (.int 32 v)
  simp

theorem lookup_stage202Env1_other {v : BitVec 32} {env : Env} {n : String}
    (h : n ≠ "%203") :
    lookupName (stage202Env1 v env) n = lookupName env n := by
  show lookupName (("%203", .int 32 v) :: env) n = lookupName env n
  rw [lookupName_cons_ne (k := "%203") (n := n) _ _ (fun hh => h hh.symm)]

theorem lookup_stage202Env2_203 (tw : Nat) (v : BitVec 32) (env : Env) :
    lookupName (stage202Env2 tw v env) "%203" = some (.int 32 v) := by
  show lookupName (("%204", .ptr (tw + 64)) :: ("%203", .int 32 v) :: env) "%203"
      = some (.int 32 v)
  rw [lookupName_cons_ne (k := "%204") (n := "%203") _ _ (by decide)]
  simp

theorem lookup_stage202Env2_204 (tw : Nat) (v : BitVec 32) (env : Env) :
    lookupName (stage202Env2 tw v env) "%204" = some (.ptr (tw + 64)) := by
  show lookupName (("%204", .ptr (tw + 64)) :: ("%203", .int 32 v) :: env) "%204"
      = some (.ptr (tw + 64))
  simp

theorem lookup_stage202Env2_other {tw : Nat} {v : BitVec 32} {env : Env} {n : String}
    (h1 : n ≠ "%204") (h2 : n ≠ "%203") :
    lookupName (stage202Env2 tw v env) n = lookupName env n := by
  show lookupName (("%204", .ptr (tw + 64)) :: ("%203", .int 32 v) :: env) n
      = lookupName env n
  rw [lookupName_cons_ne (k := "%204") (n := n) _ _ (fun hh => h1 hh.symm),
      lookupName_cons_ne (k := "%203") (n := n) _ _ (fun hh => h2 hh.symm)]

theorem lookup_stage202Env3_203 (e tw : Nat) (v : BitVec 32) (env : Env) :
    lookupName (stage202Env3 e tw v env) "%203" = some (.int 32 v) := by
  show lookupName (("%205", .int 64 (BitVec.ofNat 64 e)) ::
      ("%204", .ptr (tw + 64)) :: ("%203", .int 32 v) :: env) "%203" = some (.int 32 v)
  rw [lookupName_cons_ne (k := "%205") (n := "%203") _ _ (by decide),
      lookupName_cons_ne (k := "%204") (n := "%203") _ _ (by decide)]
  simp

theorem lookup_stage202Env3_204 (e tw : Nat) (v : BitVec 32) (env : Env) :
    lookupName (stage202Env3 e tw v env) "%204" = some (.ptr (tw + 64)) := by
  show lookupName (("%205", .int 64 (BitVec.ofNat 64 e)) ::
      ("%204", .ptr (tw + 64)) :: ("%203", .int 32 v) :: env) "%204"
      = some (.ptr (tw + 64))
  rw [lookupName_cons_ne (k := "%205") (n := "%204") _ _ (by decide)]
  simp

theorem lookup_stage202Env3_205 (e tw : Nat) (v : BitVec 32) (env : Env) :
    lookupName (stage202Env3 e tw v env) "%205" =
      some (.int 64 (BitVec.ofNat 64 e)) := by
  show lookupName (("%205", .int 64 (BitVec.ofNat 64 e)) ::
      ("%204", .ptr (tw + 64)) :: ("%203", .int 32 v) :: env) "%205"
      = some (.int 64 (BitVec.ofNat 64 e))
  simp

theorem lookup_stage202Env3_other {e tw : Nat} {v : BitVec 32} {env : Env} {n : String}
    (h1 : n ≠ "%205") (h2 : n ≠ "%204") (h3 : n ≠ "%203") :
    lookupName (stage202Env3 e tw v env) n = lookupName env n := by
  show lookupName (("%205", .int 64 (BitVec.ofNat 64 e)) ::
      ("%204", .ptr (tw + 64)) :: ("%203", .int 32 v) :: env) n = lookupName env n
  rw [lookupName_cons_ne (k := "%205") (n := n) _ _ (fun hh => h1 hh.symm),
      lookupName_cons_ne (k := "%204") (n := n) _ _ (fun hh => h2 hh.symm),
      lookupName_cons_ne (k := "%203") (n := n) _ _ (fun hh => h3 hh.symm)]

/-- **The instructions after the walk's `gep` leave the memory `%203`, the sink
and the escape count as stated.** -/
theorem stage202_prefix_denote
    (calls : Calls) (env : Env) (s : State)
    {l : Limits} {bs : List UInt8} {fr : StageFrame l bs}
    {pred : String} {v : BitVec 32} {e g : Nat} {tail : List UInt8}
    (hpre : s.pre = some pred)
    (hinc : phiIncoming pred stage202Phi = some (.imm (.int 32 v)))
    (htw : lookupName env "%10" = some (.ptr fr.tw))
    (hsink : lookupName env "%17" = some (.ptr (fr.alloc + 216)))
    (hglob : lookupName env "@__const.leanllvm_json_tape.sink" = some (.ptr g))
    (hxcount : lookupName env "%9" = some (.ptr fr.xcount))
    (htail : tail.length = 72)
    (hsinkBytes : readBytes s.mem g 80 = some (sinkSource tail))
    (hx0 : readBytes s.mem fr.xcount 8 = some (wordBytes 8 e))
    (he : e < 2 ^ 64)
    (hlife : calls "llvm.lifetime.start.p0" [.int 64 80, .ptr (fr.alloc + 216)]
      (stage202Mem1 s fr.tw v) s.next =
      some ⟨voidRet, stage202Mem1 s fr.tw v, s.next⟩)
    (hmem : calls "llvm.memcpy.p0.p0.i64"
      [.ptr (fr.alloc + 216), .ptr g, .int 64 80, .int 1 0]
      (stage202Mem1 s fr.tw v) s.next =
      some ⟨voidRet, stage202Mem2 s fr.tw v (fr.alloc + 216) tail, s.next⟩)
    (hgl : RegionsApart (fr.tw + 64) 4 g 80)
    (hsl : RegionsApart (fr.tw + 64) 4 (fr.alloc + 216) 80)
    (hsx : RegionsApart fr.xcount 8 (fr.alloc + 216) 80)
    (hstx : RegionsApart fr.xcount 8 (fr.tw + 64) 4) :
    ∃ st : State,
      denoteCode calls stage202Instrs (stateAt env s) = some st ∧
      st.pc = s.pc ∧
      lookupName st.env "%203" = some (.int 32 v) ∧
      lookupName st.env "%204" = some (.ptr (fr.tw + 64)) ∧
      lookupName st.env "%205" = some (.int 64 (BitVec.ofNat 64 e)) ∧
      readBytes st.mem (fr.tw + 64) 4 = some (natToBytes v.toNat 4) ∧
      readBytes st.mem (fr.alloc + 216) 80 = some (sinkBytes fr tail) ∧
      readBytes st.mem (fr.alloc + 216) 8 = some (wordBytes 8 fr.tw) ∧
      st.env = stage202Env3 e fr.tw v env ∧
      st.mem = stage202Mem3 s fr.tw v (fr.alloc + 216) tail := by
  -- the `%203` store misses the memcpy source
  have hbytes1 : readBytes (stage202Mem1 s fr.tw v) g 80 =
      some (sinkSource tail) := by
    rw [JsonEntrySteps.readBytes_writeBytes_frame s.mem (natToBytes v.toNat 4)
      (fr.tw + 64) g 80 ?_]
    · simpa [sinkSource] using hsinkBytes
    · rcases hgl with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa [natToBytes_length] using h)
  have hlen : (sinkSource tail).length = 80 :=
    sinkSource_length tail htail
  -- the regions the later reads frame past
  have hsl8 : (fr.tw + 64) + 4 ≤ fr.alloc + 216 ∨ (fr.alloc + 216) + 8 ≤ fr.tw + 64 := by
    rcases hsl with h | h <;> omega
  have hsx8 : fr.xcount + 8 ≤ fr.alloc + 216 ∨ (fr.alloc + 216) + 8 ≤ fr.xcount := by
    rcases hsx with h | h <;> omega
  -- `%203`'s store
  have hstore : readBytes (stage202Mem3 s fr.tw v (fr.alloc + 216) tail)
      (fr.tw + 64) 4 = some (natToBytes v.toNat 4) := by
    rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.alloc + 216) (fr.tw + 64) 4
      (by rcases hsl8 with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [wordBytes, natToBytes_length] using h))]
    rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.alloc + 216) (fr.tw + 64) 4
      (by rcases hsl with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [sinkSource, wordBytes, natToBytes_length, htail] using h))]
    rw [JsonEntrySteps.readBytes_writeBytes_seg s.mem (natToBytes v.toNat 4)
      (fr.tw + 64) (fr.tw + 64) 4 (le_refl _) (by simp [natToBytes_length])]
    rw [Nat.sub_self, List.drop_zero, List.take_of_length_le (by simp [natToBytes_length])]
  -- the record's first word, written last
  have hsink8 : readBytes (stage202Mem3 s fr.tw v (fr.alloc + 216) tail)
      (fr.alloc + 216) 8 = some (wordBytes 8 fr.tw) := by
    rw [JsonEntrySteps.readBytes_writeBytes_seg _ (wordBytes 8 fr.tw)
      (fr.alloc + 216) (fr.alloc + 216) 8 (le_refl _) (by simp [wordBytes, natToBytes_length])]
    simp [List.take_of_length_le, wordBytes, natToBytes_length]
  -- the callbacks, from the memcpy
  have hsinkTail : readBytes (stage202Mem3 s fr.tw v (fr.alloc + 216) tail)
      ((fr.alloc + 216) + 8) 72 = some tail := by
    rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.alloc + 216)
      ((fr.alloc + 216) + 8) 72 (Or.inr (by simp [wordBytes, natToBytes_length]))]
    rw [JsonEntrySteps.readBytes_writeBytes_seg _ (sinkSource tail)
      (fr.alloc + 216) ((fr.alloc + 216) + 8) 72 (by omega)
      (by simp [sinkSource, wordBytes, natToBytes_length, htail])]
    rw [show fr.alloc + 216 + 8 - (fr.alloc + 216) = 8 from by omega]
    rw [show (sinkSource tail).drop 8 = tail from by
      simp [sinkSource, wordBytes, natToBytes_length]]
    simp [List.take_of_length_le, htail]
  have hsink80 : readBytes (stage202Mem3 s fr.tw v (fr.alloc + 216) tail)
      (fr.alloc + 216) 80 = some (wordBytes 8 fr.tw ++ tail) := by
    have hsplit := JsonEntrySteps.readBytes_append
      (stage202Mem3 s fr.tw v (fr.alloc + 216) tail) 8 (fr.alloc + 216)
      (wordBytes 8 fr.tw) 72 tail hsink8 hsinkTail
    simpa using hsplit
  -- the escape count through the three writes
  have hx : readBytes (stage202Mem3 s fr.tw v (fr.alloc + 216) tail)
      fr.xcount 8 = some (wordBytes 8 e) := by
    rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.alloc + 216) fr.xcount 8
      (by rcases hsx8 with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [wordBytes, natToBytes_length] using h))]
    rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.alloc + 216) fr.xcount 8
      (by rcases hsx with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [sinkSource, wordBytes, natToBytes_length, htail] using h))]
    rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.tw + 64) fr.xcount 8
      (by rcases hstx with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [natToBytes_length] using h))]
    exact hx0
  -- the chain, from the phi to the escape-count load
  refine ⟨stateAt (stage202Env3 e fr.tw v env)
      { s with mem := stage202Mem3 s fr.tw v (fr.alloc + 216) tail }, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stage202Instrs]
    rw [denoteCode_phi202 calls env s hpre hinc _
      (by decide : startsWithPhi
        [.gep "%204" (.int 8) (.reg "%10") (lit 64 64),
         .store (.int 32) (.reg "%203") (.reg "%204"),
         .callVoid "llvm.lifetime.start.p0"
           [(.int 64, lit 64 80), (.ptr, .reg "%17")],
         .callVoid "llvm.memcpy.p0.p0.i64"
           [(.ptr, .reg "%17"), (.ptr, .global "@__const.leanllvm_json_tape.sink"),
            (.int 64, lit 64 80), (.int 1, lit 1 0)],
         .store (.ptr) (.reg "%10") (.reg "%17"),
         .load "%205" (.int 64) (.reg "%9")] = false)]
    rw [denoteCode_gep8_imm64 calls (stage202Env1 v env) s "%204" "%10"
      (by rw [lookup_stage202Env1_other (n := "%10") (by decide)]; exact htw)]
    rw [denoteCode_store32 calls (stage202Env2 fr.tw v env) s "%203" "%204"
      (lookup_stage202Env2_203 fr.tw v env) (lookup_stage202Env2_204 fr.tw v env)]
    rw [denoteCode_lifetime_start calls (stage202Env2 fr.tw v env)
      { s with mem := writeBytes s.mem (fr.tw + 64) (natToBytes v.toNat 4) }
      (sink := fr.alloc + 216)
      (by rw [lookup_stage202Env2_other (n := "%17") (by decide) (by decide)]; exact hsink)
      hlife]
    rw [denoteCode_memcpy_sink calls (stage202Env2 fr.tw v env)
      { s with mem := writeBytes s.mem (fr.tw + 64) (natToBytes v.toNat 4) }
      (sink := fr.alloc + 216) (g := g) (bytes := sinkSource tail)
      (by rw [lookup_stage202Env2_other (n := "%17") (by decide) (by decide)]; exact hsink)
      (by rw [lookup_stage202Env2_other (n := "@__const.leanllvm_json_tape.sink") (by decide) (by decide)]; exact hglob)
      hbytes1 hlen hmem]
    rw [denoteCode_storePtr calls (stage202Env2 fr.tw v env) _ "%10" "%17"
      (by rw [lookup_stage202Env2_other (n := "%10") (by decide) (by decide)]; exact htw)
      (by rw [lookup_stage202Env2_other (n := "%17") (by decide) (by decide)]; exact hsink)]
    rw [denoteCode_load64' (v := BitVec.ofNat 64 e)]
    · simp [stateAt, stage202Mem3, stage202Mem2, stage202Mem1, sinkBytes, wordBytes]
    · rw [lookup_stage202Env2_other (n := "%9") (by decide) (by decide)]
      exact hxcount
    · have hvv : (BitVec.ofNat 64 e).toNat = e := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]
      simpa [stage202Mem3, stage202Mem2, stage202Mem1, sinkBytes, wordBytes, hvv] using hx
  · simp [stateAt]
  · simpa [stateAt] using lookup_stage202Env3_203 e fr.tw v env
  · simpa [stateAt] using lookup_stage202Env3_204 e fr.tw v env
  · simpa [stateAt] using lookup_stage202Env3_205 e fr.tw v env
  · simpa [stateAt, stage202Mem3, wordBytes] using hstore
  · simpa [stateAt, stage202Mem3, stage202Mem2, stage202Mem1, sinkBytes, wordBytes] using hsink80
  · simpa [stateAt, stage202Mem3, wordBytes] using hsink8
  · simp [stateAt]
  · simp [stateAt, stage202Mem3]

/-- **Block 202's `any_hi` store and the sink.**
From a state the branch row has carried to block 202's entry — with the phi's
selected word `v` fixed by the entering edge, the walk cells bound, and the sink
global's 80 bytes in memory — the block's own instructions write `%203` at
`%10 + 64`, copy the sink record, overwrite its first field with `%10`, and bind
the escape count.  The walk call is not run: `stage202Instrs` ends at the load,
and the block's call is the walk's.

The `Path` to the entry state and the gate's verdict are the branch row's
premises; this theorem consumes the state they deliver and does not restate the
prefilter's edge selection as a data predicate. -/
theorem staging_anyhi_store
    (l : Limits) (bs : List UInt8) {fr : StageFrame l bs} {mem : Mem}
    (calls : Calls) (s : State) (pred : String) (v : BitVec 32)
    (p : Path calls tapeStagingFunction (fun _ => True)
      (EntryState tapeStagingFunction fr.args mem fr.alloc) s)
    (hpre : StagePre fr mem) (hpos : 0 < bs.length)
    (hpc : s.pc = "202") (hpred : s.pre = some pred)
    (hinc : phiIncoming pred stage202Phi = some (.imm (.int 32 v)))
    (hcells : WalkCells fr s)
    {g e : Nat} {tail : List UInt8}
    (hglob : lookupName s.env "@__const.leanllvm_json_tape.sink" = some (.ptr g))
    (hsinkBytes : readBytes s.mem g 80 = some (sinkSource tail))
    (htail : tail.length = 72)
    (hx0 : readBytes s.mem fr.xcount 8 = some (wordBytes 8 e))
    (he : e < 2 ^ 64)
    (hlife : calls "llvm.lifetime.start.p0" [.int 64 80, .ptr (fr.alloc + 216)]
      (stage202Mem1 s fr.tw v) s.next =
      some ⟨voidRet, stage202Mem1 s fr.tw v, s.next⟩)
    (hmem : calls "llvm.memcpy.p0.p0.i64"
      [.ptr (fr.alloc + 216), .ptr g, .int 64 80, .int 1 0]
      (stage202Mem1 s fr.tw v) s.next =
      some ⟨voidRet, stage202Mem2 s fr.tw v (fr.alloc + 216) tail, s.next⟩)
    (hgl : RegionsApart (fr.tw + 64) 4 g 80)
    (hsl : RegionsApart (fr.tw + 64) 4 (fr.alloc + 216) 80)
    (hsx : RegionsApart fr.xcount 8 (fr.alloc + 216) 80)
    (hstx : RegionsApart fr.xcount 8 (fr.tw + 64) 4) :
    ∃ st : State,
      denoteCode calls stage202Instrs s = some st ∧
      st.pc = "202" ∧
      lookupName st.env "%203" = some (.int 32 v) ∧
      lookupName st.env "%204" = some (.ptr (fr.tw + 64)) ∧
      lookupName st.env "%205" = some (.int 64 (BitVec.ofNat 64 e)) ∧
      readBytes st.mem (fr.tw + 64) 4 = some (natToBytes v.toNat 4) ∧
      readBytes st.mem (fr.alloc + 216) 80 = some (sinkBytes fr tail) ∧
      readBytes st.mem (fr.alloc + 216) 8 = some (wordBytes 8 fr.tw) ∧
      WalkCells fr st := by
  obtain ⟨st, hden, hpc', h203, h204, h205, hstore, hs80, hs8, hstenv, hstmem⟩ :=
    stage202_prefix_denote calls s.env s hpred hinc hcells.tw hcells.slot216
      hglob hcells.xcount htail hsinkBytes hx0 he hlife hmem hgl hsl hsx hstx
  refine ⟨st, ?_, hpc'.trans hpc, h203, h204, h205, hstore, hs80, hs8, ?_⟩
  · simpa [stateAt] using hden
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstenv, lookup_stage202Env3_other (n := "%10") (by decide) (by decide) (by decide)]
      exact hcells.tw
    · rw [hstenv, lookup_stage202Env3_other (n := "%9") (by decide) (by decide) (by decide)]
      exact hcells.xcount
    · rw [hstenv, lookup_stage202Env3_other (n := "%0") (by decide) (by decide) (by decide)]
      exact hcells.data0
    · rw [hstenv, lookup_stage202Env3_other (n := "%70") (by decide) (by decide) (by decide)]
      exact hcells.win
    · rw [hstenv, lookup_stage202Env3_other (n := "%1") (by decide) (by decide) (by decide)]
      exact hcells.n
    · rw [hstenv, lookup_stage202Env3_other (n := "%60") (by decide) (by decide) (by decide)]
      exact hcells.ep
    · rw [hstenv, lookup_stage202Env3_other (n := "%111") (by decide) (by decide) (by decide)]
      exact hcells.epLen
    · rw [hstenv, lookup_stage202Env3_other (n := "%170") (by decide) (by decide) (by decide)]
      exact hcells.epArg
    · rw [hstenv, lookup_stage202Env3_other (n := "%64") (by decide) (by decide) (by decide)]
      exact hcells.xp
    · rw [hstenv, lookup_stage202Env3_other (n := "%67") (by decide) (by decide) (by decide)]
      exact hcells.scratch
    · rw [hstenv, lookup_stage202Env3_other (n := "%47") (by decide) (by decide) (by decide)]
      exact hcells.scratchBytes
    · rw [hstenv, lookup_stage202Env3_other (n := "%11") (by decide) (by decide) (by decide)]
      exact hcells.slot80
    · rw [hstenv, lookup_stage202Env3_other (n := "%17") (by decide) (by decide) (by decide)]
      exact hcells.slot216
    · rw [hstenv, lookup_stage202Env3_other (n := "%12") (by decide) (by decide) (by decide)]
      exact hcells.slot104

/-! ### Store-value witnesses

The phi's two edge classes are decidable on the fixture's literal: the
prefilter's hit edges select `1`, the early exits select `0`.  The documents the
policy module carries both hold a `0xB7`/`0xBF` byte and a quote lane, so
`anyHi` is true for each; the store-`0` shape is a document with neither. -/

example : phiIncoming "188" stage202Phi = some (.imm (.int 32 1)) := by decide

example : phiIncoming "195" stage202Phi = some (.imm (.int 32 1)) := by decide

example : phiIncoming "168" stage202Phi = some (.imm (.int 32 0)) := by decide

example : phiIncoming "199" stage202Phi = some (.imm (.int 32 0)) := by decide

#guard anyHi docRaw = true
#guard anyHi docPrefilter = true
#guard anyHi [0x5B, 0x22, 0x41, 0x22, 0x5D] = false

/-- **The store at the model's `anyHi`.**  The branch row supplies the edge's
identification `v = if anyHi bs then 1 else 0`; the store's address and width
are the block's, and the word is the model's flag. -/
theorem staging_anyhi_store_anyHi
    (l : Limits) (bs : List UInt8) {fr : StageFrame l bs} {mem : Mem}
    (calls : Calls) (s : State) (pred : String) (v : BitVec 32)
    (p : Path calls tapeStagingFunction (fun _ => True)
      (EntryState tapeStagingFunction fr.args mem fr.alloc) s)
    (hpre : StagePre fr mem) (hpos : 0 < bs.length)
    (hpc : s.pc = "202") (hpred : s.pre = some pred)
    (hinc : phiIncoming pred stage202Phi = some (.imm (.int 32 v)))
    (hcells : WalkCells fr s)
    {g e : Nat} {tail : List UInt8}
    (hglob : lookupName s.env "@__const.leanllvm_json_tape.sink" = some (.ptr g))
    (hsinkBytes : readBytes s.mem g 80 = some (sinkSource tail))
    (htail : tail.length = 72)
    (hx0 : readBytes s.mem fr.xcount 8 = some (wordBytes 8 e))
    (he : e < 2 ^ 64)
    (hlife : calls "llvm.lifetime.start.p0" [.int 64 80, .ptr (fr.alloc + 216)]
      (stage202Mem1 s fr.tw v) s.next =
      some ⟨voidRet, stage202Mem1 s fr.tw v, s.next⟩)
    (hmem : calls "llvm.memcpy.p0.p0.i64"
      [.ptr (fr.alloc + 216), .ptr g, .int 64 80, .int 1 0]
      (stage202Mem1 s fr.tw v) s.next =
      some ⟨voidRet, stage202Mem2 s fr.tw v (fr.alloc + 216) tail, s.next⟩)
    (hgl : RegionsApart (fr.tw + 64) 4 g 80)
    (hsl : RegionsApart (fr.tw + 64) 4 (fr.alloc + 216) 80)
    (hsx : RegionsApart fr.xcount 8 (fr.alloc + 216) 80)
    (hstx : RegionsApart fr.xcount 8 (fr.tw + 64) 4)
    (hv : v = if anyHi bs then 1 else 0) :
    ∃ st : State,
      denoteCode calls stage202Instrs s = some st ∧
      st.pc = "202" ∧
      lookupName st.env "%203" = some (.int 32 (if anyHi bs then 1 else 0)) ∧
      readBytes st.mem (fr.tw + 64) 4 =
        some (natToBytes (if anyHi bs then 1 else 0) 4) ∧
      readBytes st.mem (fr.alloc + 216) 80 = some (sinkBytes fr tail) ∧
      readBytes st.mem (fr.alloc + 216) 8 = some (wordBytes 8 fr.tw) ∧
      WalkCells fr st := by
  obtain ⟨st, hden, hpc', h203, h204, h205, hstore, hs80, hs8, hcells'⟩ :=
    staging_anyhi_store l bs calls s pred v p hpre hpos hpc hpred hinc hcells
      hglob hsinkBytes htail hx0 he hlife hmem hgl hsl hsx hstx
  refine ⟨st, hden, hpc', ?_, ?_, hs80, hs8, hcells'⟩
  · by_cases ha : anyHi bs
    · simpa [hv, ha] using h203
    · simpa [hv, ha] using h203
  · by_cases ha : anyHi bs
    · simpa [hv, ha] using hstore
    · simpa [hv, ha] using hstore

#print axioms staging_anyhi_store_anyHi

#print axioms staging_anyhi_store

#print axioms stage202_prefix_denote

end LeanLLVM.Refinement.JsonTapeStaging
