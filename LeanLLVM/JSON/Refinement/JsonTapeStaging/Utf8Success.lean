/-
The staging slice's UTF-8 success row at the delegate body `@leanllvm_json_tape`.

The gate and loop rows are over `stageCalls`, and the post-loop rows over
`stageCallsUtf8`; the call-environment transport between them is proved
separately.

This module delivers block `168`'s control effect, `block168_control`.  It
denotes the block from the tail's landing at `pre = some "163"` to its branch:
the two phis bind the prefilter's skip test `%169` and the walk's entry-stream
argument `%170`, the eight stores write the three limits and the `TapeWriter`'s
five words, the three lifetime ends are no-ops, the `memset` zeroes the writer's
last twenty-four bytes (`prev_stop`, `refuse_reason`, `refuse_offset`), and the
terminator selects `"202"` (clean) or `"180"` (scan) on `%169`.  The composed
success row is not delivered here.

**What `%169` is.**  It is *not* `anyHi`: the phi is `[%121, %163], [true, %117]`
and `%121` is `icmp eq %88 0` at the quote accumulator, so on the nonempty path
`%169` is the negation of the model's `kQuoteAny`.  The model's `anyHi` is block
`202`'s `%203`; the dispatch row owns it.  The witnesses `[0xC2,0xB7]`
(`%169 = 1`, `anyHi = false`) and `[0x22,0xC2,0xB7,0x22]` (`%169 = 0`,
`anyHi = true`) separate the two.

**Conditional shape.**  The loop's `pc = "120"` Path is `stageLoop_run` and
block 120's own row is `staging_utf8_call_branch`, both delivered, while this
module is conditioned on the entry cells at `pc = "168"` with
`pre = some "163"`, `%121`/`%111`, and the `lifetime.end` and `memset` call
facts; the `%69`/window frame is not carried past the loop head, the
exit-through-124-to-168 composition is not assembled here, and the inline fast
lane `@leanllvm_json_tape_flat` is not refined.

**Axiom expectations.**  Each theorem is pinned at the end of the module; the
observed lines are at or below `[propext, Classical.choice, Quot.sound]`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Block168Mem
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Dispatch
import LeanLLVM.JSON.Refinement.BlockEvalVector

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics

/-! ### Block 168

The writer block as the pinned fixture carries it. -/

/-- Block `168`: the two phis, the three lifetime ends, the three limits and the
`TapeWriter`'s five written words, the `prev_stop`/`refuse_reason`/`refuse_offset`
zeros, and the terminator on `%169`. -/
def p168 : Block :=
  { name := "168",
    instrs :=
      [Instr.phi "%169" (.int 1) [("163", Operand.reg "%121"), ("117", lit 1 (-1))],
       Instr.phi "%170" (.int 64) [("163", Operand.reg "%111"), ("117", lit 64 0)],
       Instr.callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 16), (.ptr, Operand.reg "%15")],
       Instr.callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 48), (.ptr, Operand.reg "%14")],
       Instr.callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 24), (.ptr, Operand.reg "%13")],
       Instr.store (.int 64) (Operand.reg "%2") (Operand.reg "%11"),
       Instr.gep "%171" (.int 8) (Operand.reg "%11") (lit 64 8),
       Instr.store (.int 64) (Operand.reg "%3") (Operand.reg "%171"),
       Instr.gep "%172" (.int 8) (Operand.reg "%11") (lit 64 16),
       Instr.store (.int 64) (Operand.reg "%4") (Operand.reg "%172"),
       Instr.store (.ptr) (Operand.reg "%5") (Operand.reg "%10"),
       Instr.gep "%173" (.int 8) (Operand.reg "%10") (lit 64 8),
       Instr.store (.int 64) (Operand.reg "%6") (Operand.reg "%173"),
       Instr.gep "%174" (.int 8) (Operand.reg "%10") (lit 64 16),
       Instr.store (.int 64) (lit 64 0) (Operand.reg "%174"),
       Instr.gep "%175" (.int 8) (Operand.reg "%10") (lit 64 24),
       Instr.store (.ptr) (Operand.reg "%0") (Operand.reg "%175"),
       Instr.gep "%176" (.int 8) (Operand.reg "%10") (lit 64 32),
       Instr.store (.int 64) (Operand.reg "%1") (Operand.reg "%176"),
       Instr.gep "%177" (.int 8) (Operand.reg "%10") (lit 64 40),
       Instr.gep "%178" (.int 8) (Operand.reg "%10") (lit 64 48),
       Instr.gep "%179" (.int 8) (Operand.reg "%10") (lit 64 56),
       Instr.callVoid "llvm.memset.p0.i64"
         [(.ptr, Operand.reg "%177"), (.int 8, lit 8 0), (.int 64, lit 64 24),
          (.int 1, lit 1 0)]],
    term := Term.condbr (Operand.reg "%169") "202" "180" }

theorem findBlock_168 : tapeStagingFunction.findBlock "168" = some p168 := by
  decide

/-- The block's non-`phi` tail: the lifetime ends, the stores and the memset. -/
def p168Rest : List Instr :=
  [Instr.callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 16), (.ptr, Operand.reg "%15")],
   Instr.callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 48), (.ptr, Operand.reg "%14")],
   Instr.callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 24), (.ptr, Operand.reg "%13")],
   Instr.store (.int 64) (Operand.reg "%2") (Operand.reg "%11"),
   Instr.gep "%171" (.int 8) (Operand.reg "%11") (lit 64 8),
   Instr.store (.int 64) (Operand.reg "%3") (Operand.reg "%171"),
   Instr.gep "%172" (.int 8) (Operand.reg "%11") (lit 64 16),
   Instr.store (.int 64) (Operand.reg "%4") (Operand.reg "%172"),
   Instr.store (.ptr) (Operand.reg "%5") (Operand.reg "%10"),
   Instr.gep "%173" (.int 8) (Operand.reg "%10") (lit 64 8),
   Instr.store (.int 64) (Operand.reg "%6") (Operand.reg "%173"),
   Instr.gep "%174" (.int 8) (Operand.reg "%10") (lit 64 16),
   Instr.store (.int 64) (lit 64 0) (Operand.reg "%174"),
   Instr.gep "%175" (.int 8) (Operand.reg "%10") (lit 64 24),
   Instr.store (.ptr) (Operand.reg "%0") (Operand.reg "%175"),
   Instr.gep "%176" (.int 8) (Operand.reg "%10") (lit 64 32),
   Instr.store (.int 64) (Operand.reg "%1") (Operand.reg "%176"),
   Instr.gep "%177" (.int 8) (Operand.reg "%10") (lit 64 40),
   Instr.gep "%178" (.int 8) (Operand.reg "%10") (lit 64 48),
   Instr.gep "%179" (.int 8) (Operand.reg "%10") (lit 64 56),
   Instr.callVoid "llvm.memset.p0.i64"
     [(.ptr, Operand.reg "%177"), (.int 8, lit 8 0), (.int 64, lit 64 24),
      (.int 1, lit 1 0)]]

/-- The phi specs of block `168`. -/
def p168Specs : List PhiSpec :=
  [{ dst := "%169", ty := .int 1,
     incoming := [("163", Operand.reg "%121"), ("117", lit 1 (-1))] },
   { dst := "%170", ty := .int 64,
     incoming := [("163", Operand.reg "%111"), ("117", lit 64 0)] }]

theorem p168_split : p168.instrs = p168Specs.map PhiSpec.instr ++ p168Rest := rfl


/-- **The phi run.**  From the tail's landing the two phis bind the skip test
and the entry-stream length; the bindings land together after the run. -/
theorem block168_phi_run (calls : Calls) (s : State) {v121 : BitVec 1} {n111 : Nat}
    (hpre : s.pre = some "163")
    (h121 : lookupName s.env "%121" = some (.int 1 v121))
    (h111 : lookupName s.env "%111" = some (.int 64 (BitVec.ofNat 64 n111))) :
    denoteCode calls p168.instrs s
      = denoteCode calls p168Rest
          (stateAt (("%170", .int 64 (BitVec.ofNat 64 n111)) ::
            ("%169", .int 1 v121) :: s.env) s) := by
  have hsel : PhiSelects s "163" p168Specs
      [("%169", .int 1 v121), ("%170", .int 64 (BitVec.ofNat 64 n111))] :=
    PhiSelects.cons
      (sp := { dst := "%169", ty := .int 1,
               incoming := [("163", Operand.reg "%121"), ("117", lit 1 (-1))] })
      (specs := [{ dst := "%170", ty := .int 64,
                   incoming := [("163", Operand.reg "%111"), ("117", lit 64 0)] }])
      (vs := [("%170", .int 64 (BitVec.ofNat 64 n111))])
      (op := Operand.reg "%121") (v := .int 1 v121)
      (by decide)
      (evalOperand_reg_of s.env s "%121" (.int 1 v121) h121)
      (PhiSelects.cons
        (sp := { dst := "%170", ty := .int 64,
                 incoming := [("163", Operand.reg "%111"), ("117", lit 64 0)] })
        (specs := []) (vs := [])
        (op := Operand.reg "%111") (v := .int 64 (BitVec.ofNat 64 n111))
        (by decide)
        (evalOperand_reg_of s.env s "%111" (.int 64 (BitVec.ofNat 64 n111)) h111)
        PhiSelects.nil)
  rw [p168_split]
  rw [denoteCode_phiRun (calls := calls) (s := s) (p := "163")
    (specs := p168Specs)
    (vs := [("%169", .int 1 v121), ("%170", .int 64 (BitVec.ofNat 64 n111))])
    (rest := p168Rest) hpre hsel (by decide)]
  rfl


/-! ### The effect of block 168 -/

/-- `store i64 <const>, ptr %p` at a pointer cell. -/
theorem denoteCode_store64_imm (calls : Calls) (env : Env) (s : State) (p : String)
    {x : BitVec 64} {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (.imm (.int 64 x)) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
  have hstep : evalInstr calls (stateAt env s)
      (.store (.int 64) (.imm (.int 64 x)) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
    rw [BlockSemantics.evalInstr_store (vv := .int 64 x) (a := a)
      (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) })
      (evalOperand_lit_of (stateAt env s) 64 x)
      (evalOperand_reg_of env s p (.ptr a) hp)]
    simp [storeValue, stateAt]
  rw [denoteCode_cons_of _ _ _ _ _ hstep]

local macro "b168_lk" : tactic => `(tactic|
  (repeat rw [lookupName_cons_ne _ _ (by decide)]
   first | rw [lookupName_cons_self] | assumption | rfl))

/-- The lifetime marker's block step for block 168: a no-op that leaves the
state's registers and memory where they were. -/
theorem denoteCode_lifetime_end (calls : Calls) (env : Env) (s : State)
    (ptr : String) (w : Int) {a : Nat}
    (hp : lookupName env ptr = some (.ptr a))
    (hc : calls "llvm.lifetime.end.p0"
      [.int 64 (BitVec.ofInt 64 w), .ptr a] s.mem s.next =
      some ⟨voidRet, s.mem, s.next⟩)
    (is : List Instr) :
    denoteCode calls
      (.callVoid "llvm.lifetime.end.p0"
        [(.int 64, lit 64 w), (.ptr, .reg ptr)] :: is)
      (stateAt env s) =
      denoteCode calls is (stateAt env s) := by
  have h1 : evalOperand (stateAt env s) (lit 64 w) =
      some (.int 64 (BitVec.ofInt 64 w)) :=
    BlockEval.evalOperand_lit_of (stateAt env s) 64 (BitVec.ofInt 64 w)
  have h2 : evalOperand (stateAt env s) (.reg ptr) = some (.ptr a) :=
    BlockEval.evalOperand_reg_of env s ptr (.ptr a) hp
  have h3 : evalOperands (stateAt env s) [] = some [] := rfl
  have ha : evalOperands (stateAt env s)
      [(.int 64, lit 64 w), (.ptr, .reg ptr)] =
      some [.int 64 (BitVec.ofInt 64 w), .ptr a] :=
    BlockSemantics.evalOperands_cons h1
      (BlockSemantics.evalOperands_cons h2 h3)
  rw [denoteCode_callVoid calls env s "llvm.lifetime.end.p0" _
    (vs := [.int 64 (BitVec.ofInt 64 w), .ptr a])
    (r := ⟨voidRet, s.mem, s.next⟩) ha hc]

/-- The `memset` step that zeroes block 168's twenty-four writer bytes, at
whatever memory the call leaves. -/
theorem denoteCode_memset24 (calls : Calls) (env : Env) (s : State)
    (ptr : String) {a : Nat} {m m' : Mem}
    (hp : lookupName env ptr = some (.ptr a))
    (hc : calls "llvm.memset.p0.i64"
      [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 24),
       .int 1 (BitVec.ofInt 1 0)] m s.next =
      some ⟨voidRet, m', s.next⟩)
    (is : List Instr) :
    denoteCode calls
      (.callVoid "llvm.memset.p0.i64"
        [(.ptr, .reg ptr), (.int 8, lit 8 0), (.int 64, lit 64 24),
         (.int 1, lit 1 0)] :: is) (stateAt env { s with mem := m }) =
      denoteCode calls is (stateAt env { s with mem := m' }) := by
  have h1 : evalOperand (stateAt env { s with mem := m }) (.reg ptr) = some (.ptr a) :=
    BlockEval.evalOperand_reg_of env { s with mem := m } ptr (.ptr a) hp
  have h2 : evalOperand (stateAt env { s with mem := m }) (lit 8 0) =
      some (.int 8 (BitVec.ofInt 8 0)) :=
    BlockEval.evalOperand_lit_of (stateAt env { s with mem := m }) 8 (BitVec.ofInt 8 0)
  have h3 : evalOperand (stateAt env { s with mem := m }) (lit 64 24) =
      some (.int 64 (BitVec.ofInt 64 24)) :=
    BlockEval.evalOperand_lit_of (stateAt env { s with mem := m }) 64 (BitVec.ofInt 64 24)
  have h4 : evalOperand (stateAt env { s with mem := m }) (lit 1 0) =
      some (.int 1 (BitVec.ofInt 1 0)) :=
    BlockEval.evalOperand_lit_of (stateAt env { s with mem := m }) 1 (BitVec.ofInt 1 0)
  have h5 : evalOperands (stateAt env { s with mem := m }) [] = some [] := rfl
  have ha : evalOperands (stateAt env { s with mem := m })
      [(.ptr, .reg ptr), (.int 8, lit 8 0), (.int 64, lit 64 24),
       (.int 1, lit 1 0)] =
      some [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 24),
        .int 1 (BitVec.ofInt 1 0)] :=
    BlockSemantics.evalOperands_cons h1
      (BlockSemantics.evalOperands_cons h2
        (BlockSemantics.evalOperands_cons h3
          (BlockSemantics.evalOperands_cons h4 h5)))
  have hc' : calls "llvm.memset.p0.i64"
      [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 24),
       .int 1 (BitVec.ofInt 1 0)] ({ s with mem := m }).mem ({ s with mem := m }).next =
      some ⟨voidRet, m', ({ s with mem := m }).next⟩ := hc
  rw [denoteCode_callVoid calls env { s with mem := m } "llvm.memset.p0.i64" _
    (vs := [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 24),
      .int 1 (BitVec.ofInt 1 0)])
    (r := ⟨voidRet, m', s.next⟩) ha hc']

/-- A `gep` step at the fixture's immediate `lit` spelling, with the offset's
address reduction carried as a hypothesis. -/
theorem denoteCode_gep8_lit (calls : Calls) (env : Env) (s : State) (d base : String)
    (k : Int) {a : Nat}
    (hb : lookupName env base = some (.ptr a))
    (hpos : ((BitVec.ofInt 64 k).signExtend 64).toNat < 2 ^ 63)
    (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (lit 64 k) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .ptr (a + ((BitVec.ofInt 64 k).signExtend 64).toNat)) :: env) s) := by
  have hlit : (lit 64 k : Operand) = .imm (.int 64 (BitVec.ofInt 64 k)) := rfl
  rw [hlit]
  rw [BlockEvalVector.denoteCode_gep8_imm calls env s d base (BitVec.ofInt 64 k) hb hpos]

/-- A `store i64 <literal>, ptr %p` step at the fixture's immediate spelling. -/
theorem denoteCode_store64_lit (calls : Calls) (env : Env) (s : State) (p : String)
    (k : Int) {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (lit 64 k) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env
          { s with mem := writeBytes s.mem a (natToBytes (BitVec.ofInt 64 k).toNat 8) }) := by
  have hlit : (lit 64 k : Operand) = .imm (.int 64 (BitVec.ofInt 64 k)) := rfl
  rw [hlit]
  rw [denoteCode_store64_imm calls env s p (x := BitVec.ofInt 64 k) hp]

/-- **Block 168's control effect.**  From the tail's landing at
`pre = some "163"` the block's two phis bind the prefilter's skip test and the
walk's entry-stream argument, its eight stores and `memset` are `block168Mem`,
and its terminator branches to the prefilter (`"180"`) or the walk (`"202"`).
The `s.pc = "168"` entry fact is carried into the conclusion as `st.pc` and as
the successor's `pre`, which block `202`'s `%203` phi keys on. -/
theorem block168_control (calls : Calls) (s : State) {l : Limits} {bs : List UInt8}
    {fr : StageFrame l bs} {n111 : Nat}
    (hpc : s.pc = "168")
    (hpre : s.pre = some "163")
    (h121 : lookupName s.env "%121" =
      some (.int 1 (if kQuotePrefix bs (blocksOf bs.length) = 0 then 1 else 0)))
    (h111 : lookupName s.env "%111" = some (.int 64 (BitVec.ofNat 64 n111)))
    (h2 : lookupName s.env "%2" = some (.int 64 (BitVec.ofNat 64 l.maxInput)))
    (h3 : lookupName s.env "%3" = some (.int 64 (BitVec.ofNat 64 l.maxDepth)))
    (h4 : lookupName s.env "%4" = some (.int 64 (BitVec.ofNat 64 l.maxTokens)))
    (h5 : lookupName s.env "%5" = some (.ptr fr.recv))
    (h6 : lookupName s.env "%6" = some (.int 64 (BitVec.ofNat 64 fr.cap)))
    (h0 : lookupName s.env "%0" = some (.ptr fr.data))
    (h1 : lookupName s.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h11 : lookupName s.env "%11" = some (.ptr (fr.alloc + 80)))
    (h10 : lookupName s.env "%10" = some (.ptr fr.tw))
    (h13 : lookupName s.env "%13" = some (.ptr fr.carry))
    (h14 : lookupName s.env "%14" = some (.ptr fr.masks))
    (h15 : lookupName s.env "%15" = some (.ptr fr.xcarry))
    (hlife : ∀ (w : Int) (a : Nat), calls "llvm.lifetime.end.p0"
      [.int 64 (BitVec.ofInt 64 w), .ptr a] s.mem s.next =
      some ⟨voidRet, s.mem, s.next⟩)
    (hmemset : calls "llvm.memset.p0.i64"
      [.ptr (fr.tw + 40), .int 8 (BitVec.ofInt 8 0),
       .int 64 (BitVec.ofInt 64 24), .int 1 (BitVec.ofInt 1 0)]
      (block168MemPre s.mem fr) s.next =
      some ⟨voidRet, block168Mem s.mem fr, s.next⟩) :
    ∃ st : State,
      denoteCode calls p168.instrs s = some st ∧
      st.pc = "168" ∧
      lookupName st.env "%169" =
        some (.int 1 (if kQuotePrefix bs (blocksOf bs.length) = 0 then 1 else 0)) ∧
      lookupName st.env "%170" = some (.int 64 (BitVec.ofNat 64 n111)) ∧
      st.mem = block168Mem s.mem fr ∧
      ∃ st' : State, execTerm st p168.term = .jump st' ∧
        st'.pre = some "168" ∧
        (st'.pc = "180" ∨ st'.pc = "202") := by
  let v121 : BitVec 1 := if kQuotePrefix bs (blocksOf bs.length) = 0 then 1 else 0
  let a11 : Nat := fr.alloc + 80
  let atw : Nat := fr.tw
  let env0 : Env :=
    ("%170", .int 64 (BitVec.ofNat 64 n111)) :: ("%169", .int 1 v121) :: s.env
  let env1 : Env := ("%171", .ptr (a11 + 8)) :: env0
  let env2 : Env := ("%172", .ptr (a11 + 16)) :: env1
  let env3 : Env := ("%173", .ptr (atw + 8)) :: env2
  let env4 : Env := ("%174", .ptr (atw + 16)) :: env3
  let env5 : Env := ("%175", .ptr (atw + 24)) :: env4
  let env6 : Env := ("%176", .ptr (atw + 32)) :: env5
  let env7 : Env := ("%177", .ptr (atw + 40)) :: env6
  let env8 : Env := ("%178", .ptr (atw + 48)) :: env7
  let env9 : Env := ("%179", .ptr (atw + 56)) :: env8
  let m1 : Mem := writeBytes s.mem a11 (natToBytes (BitVec.ofNat 64 l.maxInput).toNat 8)
  let m2 : Mem := writeBytes m1 (a11 + 8) (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8)
  let m3 : Mem := writeBytes m2 (a11 + 16) (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)
  let m4 : Mem := writeBytes m3 atw (natToBytes fr.recv 8)
  let m5 : Mem := writeBytes m4 (atw + 8) (natToBytes (BitVec.ofNat 64 fr.cap).toNat 8)
  let m6 : Mem := writeBytes m5 (atw + 16) (natToBytes (BitVec.ofInt 64 0).toNat 8)
  let m7 : Mem := writeBytes m6 (atw + 24) (natToBytes fr.data 8)
  let m8 : Mem := writeBytes m7 (atw + 32) (natToBytes (BitVec.ofNat 64 bs.length).toNat 8)
  let m9 : Mem := block168Mem s.mem fr
  let s1 : State := stateAt env0 s
  let s2 : State := stateAt env1 { s with mem := m1 }
  let s3 : State := stateAt env2 { s with mem := m2 }
  let s4 : State := stateAt env2 { s with mem := m3 }
  let s5 : State := stateAt env3 { s with mem := m4 }
  let s6 : State := stateAt env4 { s with mem := m5 }
  let s7 : State := stateAt env5 { s with mem := m6 }
  let s8 : State := stateAt env6 { s with mem := m7 }
  let s9 : State := stateAt env9 { s with mem := m8 }
  have h121' : lookupName s.env "%121" = some (.int 1 v121) := h121
  have hphi : denoteCode calls p168.instrs s =
      denoteCode calls p168Rest (stateAt env0 s) :=
    block168_phi_run calls s hpre h121' h111
  have hchain : denoteCode calls p168Rest (stateAt env0 s) =
      some (stateAt env9 { s with mem := m9 }) := by
    unfold p168Rest
    -- the three lifetime ends
    rw [denoteCode_lifetime_end calls env0 s "%15" 16
      (by dsimp only [env0]; b168_lk) (hlife 16 fr.xcarry)]
    rw [denoteCode_lifetime_end calls env0 s "%14" 48
      (by dsimp only [env0]; b168_lk) (hlife 48 fr.masks)]
    rw [denoteCode_lifetime_end calls env0 s "%13" 24
      (by dsimp only [env0]; b168_lk) (hlife 24 fr.carry)]
    conv_lhs => arg 3; change s1
    dsimp only [s1]
    -- the three `loads_limits` words
    rw [denoteCode_store64 calls env0 s "%2" "%11"
      (by dsimp only [env0]; b168_lk) (by dsimp only [env0]; b168_lk)]
    conv_lhs => arg 3; change stateAt env0 { s with mem := m1 }
    rw [denoteCode_gep8_lit calls env0 { s with mem := m1 }
      "%171" "%11" 8
      (by dsimp only [env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s2
    dsimp only [s2]
    rw [denoteCode_store64 calls env1 { s with mem := m1 } "%3" "%171"
      (by dsimp only [env1, env0]; b168_lk)
      (by dsimp only [env1]; b168_lk)]
    conv_lhs => arg 3; change stateAt env1 { s with mem := m2 }
    rw [denoteCode_gep8_lit calls env1 { s with mem := m2 }
      "%172" "%11" 16
      (by dsimp only [env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s3
    dsimp only [s3]
    rw [denoteCode_store64 calls env2 { s with mem := m2 } "%4" "%172"
      (by dsimp only [env2, env1, env0]; b168_lk)
      (by dsimp only [env2]; b168_lk)]
    conv_lhs => arg 3; change s4
    dsimp only [s4]
    -- the `TapeWriter`'s five words
    rw [denoteCode_storePtr calls env2 { s with mem := m3 } "%5" "%10"
      (by dsimp only [env2, env1, env0]; b168_lk)
      (by dsimp only [env2, env1, env0]; b168_lk)]
    rw [denoteCode_gep8_lit calls env2 { s with mem := m4 }
      "%173" "%10" 8
      (by dsimp only [env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s5
    dsimp only [s5]
    rw [denoteCode_store64 calls env3 { s with mem := m4 } "%6" "%173"
      (by dsimp only [env3, env2, env1, env0]; b168_lk)
      (by dsimp only [env3]; b168_lk)]
    rw [denoteCode_gep8_lit calls env3 { s with mem := m5 }
      "%174" "%10" 16
      (by dsimp only [env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s6
    dsimp only [s6]
    rw [denoteCode_store64_lit calls env4 { s with mem := m5 } "%174" 0
      (by dsimp only [env4]; b168_lk)]
    rw [denoteCode_gep8_lit calls env4 { s with mem := m6 }
      "%175" "%10" 24
      (by dsimp only [env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s7
    dsimp only [s7]
    rw [denoteCode_storePtr calls env5 { s with mem := m6 } "%0" "%175"
      (by dsimp only [env5, env4, env3, env2, env1, env0]; b168_lk)
      (by dsimp only [env5]; b168_lk)]
    rw [denoteCode_gep8_lit calls env5 { s with mem := m7 }
      "%176" "%10" 32
      (by dsimp only [env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s8
    dsimp only [s8]
    rw [denoteCode_store64 calls env6 { s with mem := m7 } "%1" "%176"
      (by dsimp only [env6, env5, env4, env3, env2, env1, env0]; b168_lk)
      (by dsimp only [env6]; b168_lk)]
    -- the three `gep`s that name the zeroed slots
    rw [denoteCode_gep8_lit calls env6 { s with mem := m8 }
      "%177" "%10" 40
      (by dsimp only [env6, env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change stateAt env7 { s with mem := m8 }
    rw [denoteCode_gep8_lit calls env7 { s with mem := m8 }
      "%178" "%10" 48
      (by dsimp only [env7, env6, env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change stateAt env8 { s with mem := m8 }
    rw [denoteCode_gep8_lit calls env8 { s with mem := m8 }
      "%179" "%10" 56
      (by dsimp only [env8, env7, env6, env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s9
    dsimp only [s9]
    -- the eight stores are `block168MemPre`
    have hm8 : m8 = block168MemPre s.mem fr := by
      dsimp only [m8, m7, m6, m5, m4, m3, m2, m1]
      rw [block168MemPre, limitBytes, writerFields]
      repeat' rw [JsonSeam.writeBytes_append]
      rfl
    rw [hm8]
    have hm177 : lookupName env9 "%177" = some (.ptr (atw + 40)) := by
      dsimp only [env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
      b168_lk
    rw [denoteCode_memset24 calls env9 { s with mem := block168MemPre s.mem fr } "%177"
      hm177 hmemset]
    rw [denoteCode_nil]
  refine ⟨stateAt env9 { s with mem := m9 }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hphi, hchain]
  · simpa [stateAt] using hpc
  · dsimp only [stateAt, env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
    b168_lk
  · dsimp only [stateAt, env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
    b168_lk
  · dsimp only [stateAt]
  · have hlook : lookupName (stateAt env9 { s with mem := m9 }).env "%169" =
        some (.int 1 v121) := by
      dsimp only [stateAt, env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
      b168_lk
    have heval : evalOperand (stateAt env9 { s with mem := m9 }) (.reg "%169") =
        some (.int 1 v121) :=
      BlockEval.evalOperand_reg_of _ _ _ _ hlook
    rcases BlockEval.bitVec1_eq_zero_or_one v121 with hz | ho
    · let st0 : State := stateAt env9 { s with mem := m9 }
      let st' : State := { st0 with pc := "180", pre := some st0.pc }
      refine ⟨st', ?_, ?_, Or.inl rfl⟩
      · rw [show p168.term = .condbr (.reg "%169") "202" "180" from rfl,
          JsonEntrySteps.execTerm_condbr_false heval hz]
      · simp [st', st0, stateAt, hpc]
    · let st0 : State := stateAt env9 { s with mem := m9 }
      let st' : State := { st0 with pc := "202", pre := some st0.pc }
      refine ⟨st', ?_, ?_, Or.inr rfl⟩
      · rw [show p168.term = .condbr (.reg "%169") "202" "180" from rfl,
          JsonEntrySteps.execTerm_condbr_true heval ho]
      · simp [st', st0, stateAt, hpc]

#print axioms findBlock_168 -- expected: [propext]
#print axioms p168_split -- expected: [propext]
#print axioms block168_phi_run -- expected: [propext, Quot.sound]
#print axioms denoteCode_store64_imm -- expected: [propext, Quot.sound]
#print axioms denoteCode_lifetime_end -- expected: [propext, Quot.sound]
#print axioms denoteCode_gep8_lit -- expected: [propext, Quot.sound]
#print axioms denoteCode_store64_lit -- expected: [propext, Quot.sound]
#print axioms denoteCode_memset24 -- expected: [propext, Quot.sound]
#print axioms block168_control -- expected: [propext, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
