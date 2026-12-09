import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace LeanLLVM.Refinement.JsonTapeStaging

open LeanLLVM
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonEntrySteps
open LeanLLVM.Refinement.JsonS1BlocksRefine
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.JsonS1MasksSteps
open LeanLLVM.Refinement.JsonB8Steps
open LeanLLVM.Refinement.JsonEscapeIR
open LeanLLVM.Refinement.BlockEvalVector

/-! ### Block 80's instruction inventory -/

private def stageLoopPhis : List Instr :=
  [.phi "%81" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%115")],
   .phi "%82" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%111")],
   .phi "%83" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%104")],
   .phi "%84" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%88")]]

private def stageLoopRest1 : List Instr :=
  [.binop "%85" .shl 64 (.reg "%81") (.imm (.int 64 (BitVec.ofInt 64 6))),
   .gep "%86" (.int 8) (.reg "%70") (.reg "%85")]

private def stageLoopRest1b : List Instr :=
  [.callVoid "llvm.lifetime.start.p0" [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))),
     (.ptr, .reg "%16")],
   .callVoid "leanllvm_json_s1_masks" [(.ptr, .reg "%86"), (.ptr, .reg "%13"),
     (.ptr, .reg "%14")]]

private def stageLoopRest2 : List Instr :=
  [.load "%87" (.int 64) (.reg "%14"),
   .binop "%88" .or 64 (.reg "%87") (.reg "%84"),
   .load "%89" (.int 64) (.reg "%74"),
   .load "%90" (.int 64) (.reg "%75"),
   .load "%91" (.int 64) (.reg "%76"),
   .binop "%92" .or 64 (.reg "%87") (.reg "%91"),
   .binop "%93" .or 64 (.reg "%92") (.reg "%89"),
   .binop "%94" .or 64 (.reg "%93") (.reg "%90"),
   .binop "%95" .xor 64 (.reg "%94") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%96" .xor 64 (.reg "%90") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%97" .and 64 (.reg "%89") (.reg "%96"),
   .binop "%98" .shl 64 (.reg "%95") (.imm (.int 64 (BitVec.ofInt 64 1))),
   .binop "%99" .or 64 (.reg "%98") (.reg "%83"),
   .binop "%100" .xor 64 (.reg "%99") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%101" .and 64 (.reg "%100") (.reg "%95"),
   .binop "%102" .or 64 (.reg "%97") (.reg "%101"),
   .binop "%103" .or 64 (.reg "%102") (.reg "%87"),
   .binop "%104" .lshr 64 (.reg "%95") (.imm (.int 64 (BitVec.ofInt 64 63))),
   .binop "%105" .sub 64 (.reg "%1") (.reg "%85"),
   .icmp "%106" .ult 64 (.reg "%105") (.imm (.int 64 (BitVec.ofInt 64 64))),
   .binop "%107" .shl 64 (.imm (.int 64 (BitVec.ofInt 64 (-1)))) (.reg "%105"),
   .binop "%108" .xor 64 (.reg "%107") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .select "%109" (.int 64) (.reg "%106") (.reg "%108")
     (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%110" .and 64 (.reg "%103") (.reg "%109")]

private def stageLoopStore : List Instr :=
  [.store (.int 64) (.reg "%110") (.reg "%16")]

private def stageLoopRest3 : List Instr :=
  [.call "%111" (.int 64) "leanllvm_json_entry_b8"
     [(.ptr, .reg "%16"), (.int 64, .reg "%81"),
      (.int 64, .imm (.int 64 (BitVec.ofInt 64 1))),
      (.ptr, .reg "%60"), (.int 64, .reg "%82")],
   .load "%112" (.int 64) (.reg "%77"),
   .load "%113" (.int 64) (.reg "%78"),
   .load "%114" (.int 64) (.reg "%75")]

private def stageLoopRest4 : List Instr :=
  [.callVoid "leanllvm_json_escape_list"
     [(.int 64, .reg "%112"), (.int 64, .reg "%113"), (.int 64, .reg "%114"),
      (.int 64, .reg "%81"), (.ptr, .reg "%64"), (.ptr, .reg "%9"),
      (.ptr, .reg "%15")]]

private def stageLoopRest4b : List Instr :=
  [.callVoid "llvm.lifetime.end.p0" [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))),
     (.ptr, .reg "%16")],
   .binop "%115" .add 64 (.reg "%81") (.imm (.int 64 (BitVec.ofInt 64 1))),
   .icmp "%116" .eq 64 (.reg "%115") (.reg "%79")]

private def stageLoopTail1 : List Instr :=
  stageLoopRest1 ++ (stageLoopRest1b ++ (stageLoopRest2 ++ (stageLoopStore ++
    (stageLoopRest3 ++ (stageLoopRest4 ++ stageLoopRest4b)))))

private def stageLoopInstrs : List Instr := stageLoopPhis ++ stageLoopTail1

private def stageLoopTerm : Term := .condbr (.reg "%116") "120" "80"

private def stageLoopBlock : Block :=
  { name := "80", instrs := stageLoopInstrs, term := stageLoopTerm }

/-- The transcription pin: block 80 of the pinned fixture is this module's literal. -/
private theorem findBlock_stageLoop :
    tapeStagingFunction.findBlock "80" = some stageLoopBlock := by decide

/-- Close a hand-chained chunk: the register reads, the semantic facts, then the
statement's own equation.  No tactic here assigns a value metavariable from a
foreign hypothesis: the reads are resolved against the environment's own cells. -/
macro "stage_finish" : tactic => `(tactic|
  (all_goals (try (first
     | (simp only [cells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        first | rw [lookupName_cons_self] | assumption | rfl)
     | exact evalOperand_reg_of _ _ _ _ (by assumption)
     | exact evalOperand_lit_of _ _ _
     | assumption
     | rfl
     | decide))
   all_goals (try (first
     | assumption
     | exact evalOperand_reg_of _ _ _ _ (by assumption)
     | rfl))
   all_goals (try rfl)
   all_goals (try (simp only [cells, State.bindAll] <;> rfl))))

/-! ### The lifetime markers -/

private theorem stageLoop_lifetime_start (base win : Nat) (env : Env) (s : State) (entw : Nat)
    (he : lookupName env "%16" = some (.ptr entw)) (is : List Instr) :
    denoteCode (stageCalls base win)
      (.callVoid "llvm.lifetime.start.p0"
        [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))), (.ptr, .reg "%16")] :: is)
      (stateAt env s) = denoteCode (stageCalls base win) is (stateAt env s) := by
  have h1 : evalOperand (stateAt env s) (.imm (.int 64 (BitVec.ofInt 64 8))) =
      some (.int 64 (BitVec.ofInt 64 8)) := rfl
  have h2 : evalOperand (stateAt env s) (.reg "%16") = some (.ptr entw) := by
    simp [evalOperand, stateAt, he]
  have hr : evalOperands (stateAt env s) [(.ptr, .reg "%16")] = some [.ptr entw] := by
    simpa using evalOperands_cons (s := stateAt env s) (t := .ptr) (op := .reg "%16")
      (rest := []) (v := .ptr entw) (vs := []) h2 rfl
  have ha : evalOperands (stateAt env s)
      [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))), (.ptr, .reg "%16")] =
      some [.int 64 (BitVec.ofInt 64 8), .ptr entw] := by
    simpa using evalOperands_cons (s := stateAt env s) (t := .int 64)
      (op := .imm (.int 64 (BitVec.ofInt 64 8))) (rest := [(.ptr, .reg "%16")])
      (v := .int 64 (BitVec.ofInt 64 8)) (vs := [.ptr entw]) h1 hr
  have hc : stageCalls base win "llvm.lifetime.start.p0"
      [.int 64 (BitVec.ofInt 64 8), .ptr entw] s.mem s.next =
      some { ret := voidRet, mem := s.mem, next := s.next } := by
    simp [stageCalls]
  rw [denoteCode_callVoid (calls := stageCalls base win) (env := env) (s := s)
    (callee := "llvm.lifetime.start.p0")
    (args := [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))), (.ptr, .reg "%16")])
    (vs := [.int 64 (BitVec.ofInt 64 8), .ptr entw])
    (r := { ret := voidRet, mem := s.mem, next := s.next }) ha hc is]

private theorem stageLoop_lifetime_end (base win : Nat) (env : Env) (s : State) (entw : Nat)
    (he : lookupName env "%16" = some (.ptr entw)) (is : List Instr) :
    denoteCode (stageCalls base win)
      (.callVoid "llvm.lifetime.end.p0"
        [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))), (.ptr, .reg "%16")] :: is)
      (stateAt env s) = denoteCode (stageCalls base win) is (stateAt env s) := by
  have h1 : evalOperand (stateAt env s) (.imm (.int 64 (BitVec.ofInt 64 8))) =
      some (.int 64 (BitVec.ofInt 64 8)) := rfl
  have h2 : evalOperand (stateAt env s) (.reg "%16") = some (.ptr entw) := by
    simp [evalOperand, stateAt, he]
  have hr : evalOperands (stateAt env s) [(.ptr, .reg "%16")] = some [.ptr entw] := by
    simpa using evalOperands_cons (s := stateAt env s) (t := .ptr) (op := .reg "%16")
      (rest := []) (v := .ptr entw) (vs := []) h2 rfl
  have ha : evalOperands (stateAt env s)
      [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))), (.ptr, .reg "%16")] =
      some [.int 64 (BitVec.ofInt 64 8), .ptr entw] := by
    simpa using evalOperands_cons (s := stateAt env s) (t := .int 64)
      (op := .imm (.int 64 (BitVec.ofInt 64 8))) (rest := [(.ptr, .reg "%16")])
      (v := .int 64 (BitVec.ofInt 64 8)) (vs := [.ptr entw]) h1 hr
  have hc : stageCalls base win "llvm.lifetime.end.p0"
      [.int 64 (BitVec.ofInt 64 8), .ptr entw] s.mem s.next =
      some { ret := voidRet, mem := s.mem, next := s.next } := by
    simp [stageCalls]
  rw [denoteCode_callVoid (calls := stageCalls base win) (env := env) (s := s)
    (callee := "llvm.lifetime.end.p0")
    (args := [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))), (.ptr, .reg "%16")])
    (vs := [.int 64 (BitVec.ofInt 64 8), .ptr entw])
    (r := { ret := voidRet, mem := s.mem, next := s.next }) ha hc is]

/-! ### The phi run -/

private theorem stageLoop_phis (calls : Calls) (env : Env) (s : State)
    (hpre : s.pre = some "73") :
    denoteCode calls stageLoopPhis (stateAt env s) =
      some (stateAt (cells
        [("%84", .int 64 (BitVec.ofInt 64 0)),
         ("%83", .int 64 (BitVec.ofInt 64 0)),
         ("%82", .int 64 (BitVec.ofInt 64 0)),
         ("%81", .int 64 (BitVec.ofInt 64 0))] env) s) := by
  unfold stageLoopPhis
  block_eval_b

/-! ### The shift, the block pointer, the mask call -/

private theorem stageLoop_rest1 (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (env : Env) (s : State)
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofInt 64 0)))
    (h70 : lookupName env "%70" = some (.ptr ar.win))
    (hgep : (BitVec.signExtend 64
        (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat)).toNat < 2 ^ 63) :
    denoteCode (stageCalls base ar.win) stageLoopRest1 (stateAt env s) =
      some (stateAt (cells
        [("%86", .ptr (ar.win +
            (BitVec.signExtend 64 (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat)).toNat)),
         ("%85", .int 64 (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat))] env) s) := by
  unfold stageLoopRest1
  rw [denoteCode_shl_imm _ _ _ "%85" "%81"
    (x := (BitVec.ofInt 64 0)) (c := (BitVec.ofInt 64 6)) ?_ _]
  rw [denoteCode_gep8_reg _ _ _ "%86" "%70" "%85" (a := ar.win)
    (idx := BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat) ?_ ?_ hgep _]
  stage_finish

private theorem stageLoop_rest1b (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (env : Env) (s : State) (entw carry masks : Nat) (mem₁ : Mem)
    (h86 : lookupName env "%86" = some (.ptr ar.win))
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h13 : lookupName env "%13" = some (.ptr carry))
    (h14 : lookupName env "%14" = some (.ptr masks))
    (hc : stageCalls base ar.win "leanllvm_json_s1_masks"
      [.ptr ar.win, .ptr carry, .ptr masks] s.mem s.next =
      some { ret := voidRet, mem := mem₁, next := s.next }) :
    denoteCode (stageCalls base ar.win) stageLoopRest1b (stateAt env s) =
      some (stateAt env { s with mem := mem₁ }) := by
  unfold stageLoopRest1b
  rw [stageLoop_lifetime_start base ar.win env s entw h16 _]
  block_eval_b

/-! ### The block's arithmetic: `%87`–`%110` -/

/-- The scalar word's term as block 80 builds it: `S = ~(qm | sm | im | ws)`. -/
private def stageLoopScalar (q d im w : BitVec 64) : BitVec 64 :=
  ((q ||| w) ||| d) ||| im

/-- `%110`'s term, the entry word `block 80` stores. -/
private def stageLoopWord (bs : List UInt8) (q d im w : BitVec 64) : BitVec 64 :=
  let s := stageLoopScalar q d im w
  let lim := BitVec.ofNat 64 bs.length - (BitVec.ofInt 64 0 <<< 6)
  let notS := s ^^^ BitVec.ofInt 64 (-1)
  let sm := d &&& (im ^^^ BitVec.ofInt 64 (-1))
  let starts := ((notS <<< (BitVec.ofInt 64 1).toNat) ||| BitVec.ofInt 64 0) ^^^
    BitVec.ofInt 64 (-1)
  let body := (sm ||| (starts &&& notS)) ||| q
  body &&&
    (if evalICmp .ult lim (BitVec.ofInt 64 64) = 1 then
       (BitVec.ofInt 64 (-1) <<< lim.toNat) ^^^ BitVec.ofInt 64 (-1)
     else BitVec.ofInt 64 (-1))

/-- The 24 cells the load/arithmetic run adds, newest first. -/
private def stageLoopArithCells (bs : List UInt8) (q d im w : BitVec 64) :
    List (String × Value) :=
  let s := stageLoopScalar q d im w
  let lim := BitVec.ofNat 64 bs.length - (BitVec.ofInt 64 0 <<< 6)
  let notS := s ^^^ BitVec.ofInt 64 (-1)
  let notIm := im ^^^ BitVec.ofInt 64 (-1)
  let sm := d &&& notIm
  let sh1 := notS <<< (BitVec.ofInt 64 1).toNat
  let or0 := sh1 ||| BitVec.ofInt 64 0
  let notOr0 := or0 ^^^ BitVec.ofInt 64 (-1)
  let a101 := notOr0 &&& notS
  let a102 := sm ||| a101
  let a103 := a102 ||| q
  let m107 := BitVec.ofInt 64 (-1) <<< lim.toNat
  let m108 := m107 ^^^ BitVec.ofInt 64 (-1)
  let m109 := if evalICmp .ult lim (BitVec.ofInt 64 64) = 1 then m108
    else BitVec.ofInt 64 (-1)
  [("%110", .int 64 (stageLoopWord bs q d im w)),
   ("%109", .int 64 m109),
   ("%108", .int 64 m108),
   ("%107", .int 64 m107),
   ("%106", .int 1 (evalICmp .ult lim (BitVec.ofInt 64 64))),
   ("%105", .int 64 lim),
   ("%104", .int 64 (notS >>> (BitVec.ofInt 64 63).toNat)),
   ("%103", .int 64 a103),
   ("%102", .int 64 a102),
   ("%101", .int 64 a101),
   ("%100", .int 64 notOr0),
   ("%99", .int 64 or0),
   ("%98", .int 64 sh1),
   ("%97", .int 64 sm),
   ("%96", .int 64 notIm),
   ("%95", .int 64 notS),
   ("%94", .int 64 s),
   ("%93", .int 64 ((q ||| w) ||| d)),
   ("%92", .int 64 (q ||| w)),
   ("%91", .int 64 w),
   ("%90", .int 64 im),
   ("%89", .int 64 d),
   ("%88", .int 64 (q ||| BitVec.ofInt 64 0)),
   ("%87", .int 64 q)]

private theorem stageLoop_rest2 (calls : Calls) (bs : List UInt8) (env : Env) (s : State)
    (masks : Nat) (q d im w : BitVec 64)
    (h14 : lookupName env "%14" = some (.ptr masks))
    (h74 : lookupName env "%74" = some (.ptr (masks + 8)))
    (h75 : lookupName env "%75" = some (.ptr (masks + 16)))
    (h76 : lookupName env "%76" = some (.ptr (masks + 24)))
    (h83 : lookupName env "%83" = some (.int 64 (BitVec.ofInt 64 0)))
    (h84 : lookupName env "%84" = some (.int 64 (BitVec.ofInt 64 0)))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h85 : lookupName env "%85" = some (.int 64 (BitVec.ofInt 64 0 <<< 6)))
    (h87 : readBytes s.mem masks 8 = some (wordBytes 8 q.toNat))
    (h89 : readBytes s.mem (masks + 8) 8 = some (wordBytes 8 d.toNat))
    (h90 : readBytes s.mem (masks + 16) 8 = some (wordBytes 8 im.toNat))
    (h91 : readBytes s.mem (masks + 24) 8 = some (wordBytes 8 w.toNat)) :
    denoteCode calls stageLoopRest2 (stateAt env s) =
      some (stateAt (cells (stageLoopArithCells bs q d im w) env) s) := by
  unfold stageLoopRest2 stageLoopArithCells
  rw [denoteCode_load64 _ _ _ (d := "%87") (p := "%14") (a := masks) (v := q) ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%88" "%87" "%84" ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%89") (p := "%74") (a := masks + 8) (v := d) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%90") (p := "%75") (a := masks + 16) (v := im) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%91") (p := "%76") (a := masks + 24) (v := w) ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%92" "%87" "%91" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%93" "%92" "%89" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%94" "%93" "%90" ?_ ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%95" "%94" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%96" "%90" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_and_reg _ _ _ "%97" "%89" "%96" ?_ ?_ _]
  rw [denoteCode_shl_imm _ _ _ "%98" "%95" (c := (BitVec.ofInt 64 1)) ?_ _]
  rw [denoteCode_or_reg _ _ _ "%99" "%98" "%83" ?_ ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%100" "%99" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_and_reg _ _ _ "%101" "%100" "%95" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%102" "%97" "%101" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%103" "%102" "%87" ?_ ?_ _]
  rw [denoteCode_lshr_imm _ _ _ "%104" "%95" (c := (BitVec.ofInt 64 63)) ?_ _]
  rw [denoteCode_sub_reg _ _ _ "%105" "%1" "%85" ?_ ?_ _]
  rw [denoteCode_icmp_ult_imm _ _ _ "%106" "%105" (c := (BitVec.ofInt 64 64)) ?_ _]
  rw [denoteCode_shl_lit _ _ _ "%107" "%105" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%108" "%107" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_select_bit_imm _ _ _ "%109" "%106" "%108"
    (y := (BitVec.ofInt 64 (-1))) ?_ ?_ _]
  rw [denoteCode_and_reg _ _ _ "%110" "%103" "%109" ?_ ?_ _]
  stage_finish

/-! ### The store, the entry emitter, the escape call and the backedge update -/

private theorem stageLoop_store (calls : Calls) (env : Env) (s : State)
    (entw : Nat) (v110 : BitVec 64)
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h110 : lookupName env "%110" = some (.int 64 v110)) :
    denoteCode calls stageLoopStore (stateAt env s) =
      some (stateAt env
        { s with mem := writeBytes s.mem entw (natToBytes v110.toNat 8) }) := by
  unfold stageLoopStore
  rw [denoteCode_store64 _ _ _ "%110" "%16" (x := v110) ?_ ?_ _]
  stage_finish

private theorem stageLoop_rest3 (bs : List UInt8) (calls : Calls) (env : Env) (s : State)
    (mem₂ : Mem) (k' : Nat) (bsx ctl im : BitVec 64) (entw : Nat) (masks next : Nat)
    {base : Nat} (ar : StageArena bs base)
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofInt 64 0)))
    (h82 : lookupName env "%82" = some (.int 64 (BitVec.ofInt 64 0)))
    (h60 : lookupName env "%60" = some (.ptr ar.ep))
    (h77 : lookupName env "%77" = some (.ptr (masks + 32)))
    (h78 : lookupName env "%78" = some (.ptr (masks + 40)))
    (h75 : lookupName env "%75" = some (.ptr (masks + 16)))
    (hc : calls "leanllvm_json_entry_b8"
      [.ptr entw, .int 64 (BitVec.ofInt 64 0), .int 64 (BitVec.ofInt 64 1),
       .ptr ar.ep, .int 64 (BitVec.ofInt 64 0)] s.mem s.next =
      some { ret := .int 64 (BitVec.ofNat 64 k'), mem := mem₂, next := s.next })
    (h112 : readBytes mem₂ (masks + 32) 8 = some (wordBytes 8 bsx.toNat))
    (h113 : readBytes mem₂ (masks + 40) 8 = some (wordBytes 8 ctl.toNat))
    (h114 : readBytes mem₂ (masks + 16) 8 = some (wordBytes 8 im.toNat)) :
    denoteCode calls stageLoopRest3 (stateAt env s) =
      some (stateAt (cells
        [("%114", .int 64 im), ("%113", .int 64 ctl), ("%112", .int 64 bsx),
         ("%111", .int 64 (BitVec.ofNat 64 k'))] env)
        { s with mem := mem₂ }) := by
  unfold stageLoopRest3
  rw [denoteCode_call5 _ _ _ "%111" "leanllvm_json_entry_b8"
    (o1 := .reg "%16") (o2 := .reg "%81") (o4 := .reg "%60") (o5 := .reg "%82")
    (v1 := .ptr entw) (v2 := .int 64 (BitVec.ofInt 64 0))
    (v4 := .ptr ar.ep) (v5 := .int 64 (BitVec.ofInt 64 0))
    (c3 := (BitVec.ofInt 64 1)) ?_ ?_ ?_ ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%112") (p := "%77") (a := masks + 32) (v := bsx) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%113") (p := "%78") (a := masks + 40) (v := ctl) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%114") (p := "%75") (a := masks + 16) (v := im) ?_ ?_ _]
  stage_finish

private theorem stageLoop_rest4 (calls : Calls) (env : Env) (s : State) (mem₃ : Mem)
    (bsx ctl im : BitVec 64) (xp xcount xcarry : Nat)
    (h112 : lookupName env "%112" = some (.int 64 bsx))
    (h113 : lookupName env "%113" = some (.int 64 ctl))
    (h114 : lookupName env "%114" = some (.int 64 im))
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofInt 64 0)))
    (h64 : lookupName env "%64" = some (.ptr xp))
    (h9 : lookupName env "%9" = some (.ptr xcount))
    (h15 : lookupName env "%15" = some (.ptr xcarry))
    (hc : calls "leanllvm_json_escape_list"
      [.int 64 bsx, .int 64 ctl, .int 64 im, .int 64 (BitVec.ofInt 64 0),
       .ptr xp, .ptr xcount, .ptr xcarry] s.mem s.next =
      some { ret := voidRet, mem := mem₃, next := s.next }) :
    denoteCode calls stageLoopRest4 (stateAt env s) =
      some (stateAt env { s with mem := mem₃ }) := by
  unfold stageLoopRest4
  rw [denoteCode_callVoid7 _ _ _ "leanllvm_json_escape_list"
    (o1 := .reg "%112") (o2 := .reg "%113") (o3 := .reg "%114") (o4 := .reg "%81")
    (o5 := .reg "%64") (o6 := .reg "%9") (o7 := .reg "%15")
    (v1 := .int 64 bsx) (v2 := .int 64 ctl) (v3 := .int 64 im)
    (v4 := .int 64 (BitVec.ofInt 64 0)) (v5 := .ptr xp) (v6 := .ptr xcount)
    (v7 := .ptr xcarry) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _]
  stage_finish

private theorem stageLoop_rest4b (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (env : Env) (s : State) (entw : Nat)
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofInt 64 0)))
    (h79 : lookupName env "%79" = some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length)))) :
    denoteCode (stageCalls base ar.win) stageLoopRest4b (stateAt env s) =
      some (stateAt (cells
        [("%116", .int 1 (evalICmp .eq
            (BitVec.ofInt 64 0 + BitVec.ofInt 64 1)
            (BitVec.ofNat 64 (blocksOf bs.length)))),
         ("%115", .int 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64 1))] env) s) := by
  unfold stageLoopRest4b
  rw [stageLoop_lifetime_end base ar.win env s entw h16 _]
  rw [denoteCode_add_imm _ _ _ "%115" "%81" (c := (BitVec.ofInt 64 1)) ?_ _]
  rw [denoteCode_icmp_eq_reg _ _ _ "%116" "%115" "%79" ?_ ?_ _]
  stage_finish

/-! ### The model's identities at block 0 -/

private theorem stageLoop_not_neg (x : BitVec 64) :
    ~~~x = x ^^^ BitVec.ofInt 64 (-1) := by
  rw [BitVec.not_def, show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 from rfl,
    BitVec.xor_comm]

private theorem stageLoop_kEntryPrefix_one (bs : List UInt8) :
    kEntryPrefix bs 1 = kEntryBlock bs 0 := by
  rw [kEntryPrefix, kEntryBlock, List.range_one, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [show stage1PrevS bs 0 = false from rfl, ← kEntryWord_stage1]
  rfl

private theorem stageLoop_kEscapeBlockAt_zero (bs : List UInt8) :
    kEscapeBlockAt bs 0 = kEscapeBlock bs 0 := by
  simp [kEscapeBlockAt]

private theorem stageLoop_escape_len_le (bs : List UInt8) :
    (kEscapeBlock bs 0).length ≤ 64 := by
  have h := escapePositionsFrom_length_le_block
    (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)
  simpa [kEscapeBlock, kBlock, block64] using h

private theorem stageLoop_kEscapePrefix_one (bs : List UInt8) :
    kEscapePrefix bs 1 = kEscapeBlock bs 0 := by
  simp [kEscapePrefix, kEscapeGo, kEscapeBlockAt]

private theorem stageLoop_kQuotePrefix_one (bs : List UInt8) :
    kQuotePrefix bs 1 = quoteWord bs 0 := by
  simp [kQuotePrefix]

private theorem stageLoop_stage1PrevS_one (bs : List UInt8) :
    stage1PrevS bs 1 = (kScalarWord bs 0).getLsbD 63 := by
  rfl

private theorem stageLoop_streamPrefix_one (w : BitVec 64) :
    streamPrefix [w] 0 1 = positionsOf w 0 := by
  simp [streamPrefix]

private theorem stageLoop_positionsOf_length (w : BitVec 64) (b : Nat) :
    (positionsOf w b).length = BitLanes.ctpop w := by
  simp [positionsOf, BitLanes.ctpop_eq_setLanes_length]

private theorem stageLoop_kEntryBlock_zero (bs : List UInt8) :
    kEntryBlock bs 0 = positionsOf (kEntryWord bs 0 false) 0 := by
  simp [kEntryBlock, stage1PrevS]

private theorem stageLoop_lshr63 (x : BitVec 64) :
    (x >>> (BitVec.ofInt 64 63).toNat) =
      BitVec.ofNat 64 (if x.getLsbD 63 then 1 else 0) := by
  rw [show (BitVec.ofInt 64 63).toNat = 63 from rfl]
  apply BitVec.toNat_inj.mp
  rw [ushr63_toNat, BitVec.toNat_ofNat]
  by_cases h : x.getLsbD 63
  · simp only [h, if_true, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
  · simp only [h, if_false]
    decide

private theorem stageLoop_gt_sixtyfour (bs : List UInt8) (hpos : 1 < blocksOf bs.length) :
    64 ≤ bs.length := by
  unfold blocksOf at hpos
  have hq := Nat.div_add_mod (bs.length + 63) 64
  have hr := Nat.mod_lt (bs.length + 63) (by decide : 0 < 64)
  omega

private theorem stageLoop_icmp_ult_zero {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) :
    evalICmp .ult a b = 0 := by
  have hu : BitVec.ult a b = false := by
    rw [show BitVec.ult a b = decide (a.toNat < b.toNat) from rfl]
    exact decide_eq_false h
  simp [evalICmp, hu]

private theorem stageLoop_mask_select (bs : List UInt8) (hpos : 1 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1) :
    (if evalICmp .ult (BitVec.ofNat 64 bs.length - (BitVec.ofInt 64 0 <<< 6))
          (BitVec.ofInt 64 64) = 1 then
       (BitVec.ofInt 64 (-1) <<<
          (BitVec.ofNat 64 bs.length - (BitVec.ofInt 64 0 <<< 6)).toNat) ^^^
         BitVec.ofInt 64 (-1)
     else BitVec.ofInt 64 (-1)) = limMask (bs.length - 0) := by
  have h64 := stageLoop_gt_sixtyfour bs hpos
  have hzero : (BitVec.ofInt 64 0 <<< 6 : BitVec 64) = 0 := by decide
  have hx : (BitVec.ofNat 64 bs.length - (BitVec.ofInt 64 0 <<< 6) : BitVec 64)
      = BitVec.ofNat 64 bs.length := by rw [hzero]; exact BitVec.sub_zero _
  have hcond : evalICmp .ult (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 64) = 0 := by
    apply stageLoop_icmp_ult_zero
    rw [BitVec.toNat_ofNat, show (BitVec.ofInt 64 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hx, hcond, limMask, if_neg (by omega : ¬ bs.length - 0 < 64)]
  rfl

private theorem stageLoop_one_add (bs : List UInt8) (hpos : 1 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1) :
    (BitVec.ofInt 64 0 + BitVec.ofInt 64 1 : BitVec 64) = 1 := by decide

private theorem stageLoop_icmp_eq_ne (bs : List UInt8) (hpos : 1 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1) :
    evalICmp .eq (BitVec.ofInt 64 0 + BitVec.ofInt 64 1)
      (BitVec.ofNat 64 (blocksOf bs.length)) = 0 := by
  rw [stageLoop_one_add bs hpos hn]
  have hb2 : blocksOf bs.length < 2 ^ 64 := by
    have hlt := Nat.div_lt_self (show 0 < bs.length + 63 by omega) (by decide : 1 < 64)
    unfold blocksOf
    omega
  have hne : ¬ ((1 : BitVec 64) = BitVec.ofNat 64 (blocksOf bs.length)) := by
    intro h
    have h2 := congrArg BitVec.toNat h
    rw [show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb2] at h2
    have h3 : 2 ≤ blocksOf bs.length := hpos
    omega
  unfold evalICmp
  rw [show decide ((1 : BitVec 64) = BitVec.ofNat 64 (blocksOf bs.length)) = false from
    decide_eq_false hne]
  rfl

private theorem stageLoop_scalar_eq (bs : List UInt8) (q d im w : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (hd : d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (him : im = specInString64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (hw : w = specSpace64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)) :
    ~~~(stageLoopScalar q d im w) = kScalarWord bs 0 := by
  subst hq; subst hd; subst him; subst hw
  simp only [stageLoopScalar, kScalarWord, specScalar64]
  have hS : ((specQuote64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0) |||
      specSpace64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)) |||
      specDelimiter64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)) |||
      specInString64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)
      = specQuote64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0) |||
        specDelimiter64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0) |||
        specInString64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0) |||
        specSpace64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0) := by
    ac_rfl
  rw [hS]

private theorem stageLoop_104 (bs : List UInt8) (q d im w : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (hd : d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (him : im = specInString64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (hw : w = specSpace64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)) :
    (stageLoopScalar q d im w ^^^ BitVec.ofInt 64 (-1)) >>>
        (BitVec.ofInt 64 63).toNat =
      BitVec.ofNat 64 (if (kScalarWord bs 0).getLsbD 63 then 1 else 0) := by
  rw [← stageLoop_not_neg, stageLoop_scalar_eq bs q d im w hq hd him hw]
  exact stageLoop_lshr63 _

private theorem stageLoop_quote88 (bs : List UInt8) (q : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)) :
    q ||| BitVec.ofInt 64 0 = quoteWord bs 0 := by
  subst hq
  simp [quoteWord, kCarry, BitVec.or_zero]

private theorem stageLoop_word (bs : List UInt8) (hpos : 1 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1) (q d im w : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (hd : d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (him : im = specInString64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0))
    (hw : w = specSpace64 (JsonScanSpec.blockLo (padded bs) 0) (JsonScanSpec.blockHi (padded bs) 0) (kCarry bs 0)) :
    stageLoopWord bs q d im w = kEntryWord bs 0 false := by
  have hw' := (entryWord_at_block bs 0 false bs.length q d im w hq hd him hw
    (by simp [stage1PrevS]) rfl).1
  unfold stageLoopWord
  dsimp only
  rw [stageLoop_mask_select bs hpos hn, ← hw']
  rw [show (if false = true then (1 : BitVec 64) else 0) = (0 : BitVec 64) from rfl]
  rw [← stageLoop_not_neg]
  simp only [stageLoopScalar]
  have hS : ((q ||| w) ||| d) ||| im = q ||| d ||| im ||| w := by ac_rfl
  rw [hS]
  ac_rfl

private theorem stageLoop_kCarry_oddRun_one (bs : List UInt8) (hpos : 1 < blocksOf bs.length) :
    (kCarry bs 1).oddRun = (lastBackslash bs 1 && (kCarry bs 1).oddRun) := by
  rw [kCarry_succ_carry64 bs (by omega), lastBackslash_succ]
  exact carry64_oddRun_and_self _ _ _

private theorem stageLoop_readBytes_unchangedOutside {mem m : Mem} {R : List (Nat × Nat)}
    {a n : Nat} (h : UnchangedOutside mem m R)
    (hdisj : ∀ r ∈ R, a + n ≤ r.1 ∨ r.1 + r.2 ≤ a) :
    readBytes m a n = readBytes mem a n :=
  readBytes_congr_range (fun k hk => h (a + k) (fun r hr => by
    rcases hdisj r hr with h | h <;> omega))

/-! ### The entry emitter's call at block 0 -/

private theorem stageLoop_entry_b8 (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (entw next : Nat) (mem : Mem)
    (hpos : 1 < blocksOf bs.length)
    (hword : readBytes mem entw 8 = some (wordBytes 8 (kEntryWord bs 0 false).toNat))
    (hsep : RegionsApart entw 8 ar.ep (4 * ar.epWords)) :
    ∃ (k' : Nat) (mem' : Mem),
      k' = (kEntryBlock bs 0).length ∧
      stageCalls base ar.win "leanllvm_json_entry_b8"
        [.ptr entw, .int 64 (BitVec.ofInt 64 0), .int 64 (BitVec.ofInt 64 1),
         .ptr ar.ep, .int 64 (BitVec.ofInt 64 0)] mem next =
        some { ret := .int 64 (BitVec.ofNat 64 k'), mem := mem', next := next } ∧
      readLanes32 mem' ar.ep k' = some (kEntryPrefix bs 1) ∧
      (∀ a, a < ar.ep ∨ ar.ep + 4 * (k' + 7) ≤ a → readByte mem' a = readByte mem a) ∧
      k' ≤ 64 := by
  have hb2 : 2 ≤ blocksOf bs.length := hpos
  have hxw : ar.epWords = 64 * blocksOf bs.length + 8 := by
    simp [StageArena.epWords, epWordsOf]
  have hent : readBytes mem entw (8 * [kEntryWord bs 0 false].length) =
      some (wordsOf [kEntryWord bs 0 false]) := by
    simpa [wordsOf, wordBytes] using hword
  have hdisj : entw + 8 * [kEntryWord bs 0 false].length ≤ ar.ep ∨
      ar.ep + 4 * (0 + 64 * [kEntryWord bs 0 false].length + 8) ≤ entw := by
    rcases hsep with h | h
    · exact Or.inl (by simp; omega)
    · exact Or.inr (by simp; omega)
  obtain ⟨k0, mem0, hrun, hk0, hread, hframe⟩ :=
    entry_b8_refines [kEntryWord bs 0 false] 0 1 0 mem entw ar.ep rfl
      (by decide : 64 * (0 + 1) + 63 < 2 ^ 32) hent hdisj
      (by show 0 + 64 * 1 + 9 < 2 ^ 63; decide)
  have hk0' : k0 = BitLanes.ctpop (kEntryWord bs 0 false) := by
    simpa using hk0
  have hwa : wordsAt mem entw 1 = [kEntryWord bs 0 false] :=
    wordsAt_eq rfl hent
  have hbud : Γ_entry_b8.budget
      [.ptr entw, .int 64 (BitVec.ofInt 64 0), .int 64 (BitVec.ofInt 64 1),
       .ptr ar.ep, .int 64 (BitVec.ofInt 64 0)] mem =
      b8RunSteps [kEntryWord bs 0 false] + 1 + 2 := by
    simp [Γ_entry_b8, hwa, show (BitVec.ofInt 64 1).toNat = 1 from rfl]
  have hrun' : runFuel entryCalls
      (Γ_entry_b8.budget
        [.ptr entw, .int 64 (BitVec.ofInt 64 0), .int 64 (BitVec.ofInt 64 1),
         .ptr ar.ep, .int 64 (BitVec.ofInt 64 0)] mem)
      entryB8Function
      (EntryState entryB8Function
        [.ptr entw, .int 64 (BitVec.ofInt 64 0), .int 64 (BitVec.ofInt 64 1),
         .ptr ar.ep, .int 64 (BitVec.ofInt 64 0)] mem next) =
      some (.ret (some (.int 64 (BitVec.ofNat 64 k0))) mem0) := by
    rw [hbud, entry_b8_next_independent _ mem _ next 1]
    simpa [EntryState, initState] using hrun
  have hcall : stageCalls base ar.win "leanllvm_json_entry_b8"
      [.ptr entw, .int 64 (BitVec.ofInt 64 0), .int 64 (BitVec.ofInt 64 1),
       .ptr ar.ep, .int 64 (BitVec.ofInt 64 0)] mem next =
      some { ret := .int 64 (BitVec.ofNat 64 k0), mem := mem0, next := next } := by
    rw [show "leanllvm_json_entry_b8" = entryB8Symbol from rfl, stageCalls_entry_b8]
    unfold envForUnit
    rw [if_pos rfl, hrun']
    rfl
  refine ⟨k0, mem0, ?_, hcall, ?_, hframe, ?_⟩
  · rw [hk0', stageLoop_kEntryBlock_zero, stageLoop_positionsOf_length]
  · have h := hread
    rw [stageLoop_streamPrefix_one] at h
    rw [stageLoop_kEntryPrefix_one, stageLoop_kEntryBlock_zero]
    simpa using h
  · rw [hk0']
    have hle : BitLanes.ctpop (kEntryWord bs 0 false) ≤ 64 := by
      rw [BitLanes.ctpop_eq_setLanes_length]
      exact BitLanes.setLanes_length_le (w := 64) (kEntryWord bs 0 false)
    omega

/-! ### The frame plumbing -/

private theorem stageLoop_regionsApart_symm {a n b m : Nat}
    (h : RegionsApart a n b m) : RegionsApart b m a n := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem stageLoop_regionsApart_narrow {a n b m n' : Nat}
    (h : RegionsApart a n b m) (hn : n' ≤ n) : RegionsApart a n' b m := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

private theorem stageLoop_readBytes_transport {m m' : Mem} {R : List (Nat × Nat)}
    {a n : Nat} (hframe : UnchangedOutside m m' R)
    (hdisj : ∀ r ∈ R, a + n ≤ r.1 ∨ r.1 + r.2 ≤ a) {bs : List UInt8}
    (h : readBytes m a n = some bs) : readBytes m' a n = some bs := by
  rw [stageLoop_readBytes_unchangedOutside hframe hdisj, h]

private theorem stageLoop_readLanes32_congr {m m' : Mem} {a n : Nat}
    (h : ∀ k, k < 4 * n → readByte m' (a + k) = readByte m (a + k)) :
    readLanes32 m' a n = readLanes32 m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      have h4 : readBytes m' a 4 = readBytes m a 4 :=
        readBytes_congr_range (fun k hk => h k (by omega))
      have hrest := ih (a := a + 4) (fun k hk => by
        have e : a + 4 + k = a + (4 + k) := by omega
        rw [e]; exact h (4 + k) (by omega))
      simp only [readLanes32, h4, hrest]

private theorem stageLoop_readBytes_present {m : Mem} :
    ∀ {n : Nat} {bs : List UInt8} {a : Nat}, readBytes m a n = some bs →
      ∀ k, k < n → ∃ c, readByte m (a + k) = some c
  | 0, bs, a, h, k, hk => by omega
  | n + 1, bs, a, h, 0, hk => by
      simp only [readBytes] at h
      split at h
      · cases h
      · rename_i c hc
        exact ⟨c, by simpa using hc⟩
  | n + 1, bs, a, h, k + 1, hk => by
      simp only [readBytes] at h
      split at h
      · cases h
      · rename_i c hc
        split at h
        · cases h
        · rename_i rest hr
          obtain ⟨c', hc'⟩ := stageLoop_readBytes_present (n := n) hr k (by omega)
          exact ⟨c', by rw [show a + (k + 1) = (a + 1) + k from by omega]; exact hc'⟩

private theorem stageLoop_hasBytes_of_byte {m : Mem} {a n : Nat}
    (h : ∀ j, j < n → ∃ c, readByte m (a + j) = some c) :
    ∃ vs, readBytes m a n = some vs := by
  induction n generalizing a with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
      obtain ⟨c, hc⟩ := h 0 (by omega)
      have hc' : readByte m a = some c := by simpa using hc
      obtain ⟨vs, hvs⟩ := ih (a := a + 1) (fun j hj => by
        obtain ⟨c', hc''⟩ := h (j + 1) (by omega)
        exact ⟨c', by rw [show a + 1 + j = a + (j + 1) from by omega]; exact hc''⟩)
      refine ⟨c :: vs, ?_⟩
      simp only [readBytes]
      rw [hc', hvs]

/-- The computed block pointer `%86` at block 0 is the window. -/
private theorem stageLoop_hasBytes_present {m : Mem} {a k : Nat} (h : HasBytes m a k)
    (j : Nat) (hj : j < k) : ∃ c, readByte m (a + j) = some c := by
  obtain ⟨vs, hvs⟩ := h
  exact stageLoop_readBytes_present hvs j hj

private theorem stageLoop_blockMax_zero : blockMax 0 = 64 + batchReserve := by
  simp [blockMax]

private theorem stageLoop_batchReserve : batchReserve = 8 := rfl

private theorem stageLoop_frame_le {len : Nat} (hlen : len ≤ 64) :
    4 * ((0 + len) + batchReserve) ≤ 4 * blockMax 0 := by
  rw [stageLoop_blockMax_zero, stageLoop_batchReserve]; omega

private theorem stageLoop_blockMax_le_xpWords {bs : List UInt8} {base : Nat}
    (ar : StageArena bs base) (hpos : 1 < blocksOf bs.length) :
    4 * blockMax 0 ≤ 4 * ar.xpWords := by
  rw [stageLoop_blockMax_zero, stageLoop_batchReserve]
  simp only [StageArena.xpWords, xpWordsOf]
  have hb : 1 ≤ blocksOf bs.length := by omega
  omega

private theorem stageLoop_ptr86_eq {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    (ar.win + (BitVec.signExtend 64
      (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat)).toNat) = ar.win := by
  have h : (BitVec.signExtend 64
      (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat)).toNat = 0 := by decide
  rw [h, Nat.add_zero]

/-- A read across two single-region frames. -/
private theorem stageLoop_readBytes_two_frames {m0 m1 m2 : Mem} {R1 R2 : List (Nat × Nat)}
    {a n : Nat} {v : List UInt8}
    (h1 : UnchangedOutside m0 m1 R1) (h2 : UnchangedOutside m1 m2 R2)
    (hd1 : ∀ r ∈ R1, a + n ≤ r.1 ∨ r.1 + r.2 ≤ a)
    (hd2 : ∀ r ∈ R2, a + n ≤ r.1 ∨ r.1 + r.2 ≤ a)
    (h : readBytes m0 a n = some v) : readBytes m2 a n = some v :=
  stageLoop_readBytes_transport h2 hd2 (stageLoop_readBytes_transport h1 hd1 h)

/-- A stream read across one frame, at the extent the lanes cover. -/
private theorem stageLoop_readLanes32_transport {m m' : Mem} {R : List (Nat × Nat)}
    {a n : Nat} {ps : List Nat} (hframe : UnchangedOutside m m' R)
    (hdisj : ∀ r ∈ R, a + 4 * n ≤ r.1 ∨ r.1 + r.2 ≤ a)
    (h : readLanes32 m a n = some ps) : readLanes32 m' a n = some ps := by
  rw [stageLoop_readLanes32_congr (fun k hk => hframe (a + k) (fun r hr => by
    rcases hdisj r hr with hd | hd <;> omega))]
  exact h

/-- The first backedge iteration (at least two blocks): the gate's head is
`pre = some "73"` with none of the four sources, so the phis take the literals
and the step lands the invariant at `i = 1` on the backedge head. -/
theorem stageLoop_entry (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (mem : Mem) (env : Env) (next : Nat)
    (hpos : 1 < blocksOf bs.length)
    (hhead : StageLoopHead bs ar carry xcarry entw xcount masks 0 0 0 0 false mem env)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks) :
    ∃ (k' nxp' : Nat) (quote' : BitVec 64) (prevS' : Bool) (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
        { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
        { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
      StageLoopInv bs ar carry xcarry entw xcount masks 1 k' nxp' quote' prevS' mem' env' ∧
      p.length = 1 ∧
      k' = (kEntryBlock bs 0).length ∧
      nxp' = (kEscapeBlock bs 0).length ∧
      quote' = quoteWord bs 0 ∧
      prevS' = (kScalarWord bs 0).getLsbD 63
  := by
  obtain ⟨hle, hwin, hkz, hnxpz, hxcount, hcap, hcarry, hpair, hquote, hprev,
    h79, h70, h60, h64, h9, h13, h14, h15, h74, h75, h76, h77, h78, h16, h1⟩ := hhead
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14,
    hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27,
    hs28⟩ := hsep
  have hb2 : 2 ≤ blocksOf bs.length := hpos
  have hxw : ar.epWords = 64 * blocksOf bs.length + 8 := by
    simp [StageArena.epWords, epWordsOf]
  obtain ⟨mem₁, q, d, im, w, bsx, ctl, hc_masks, hq, hd, him, hw, hbsx, hctl,
    hqR, hdR, himR, hwR, hbsR, hctlR, hcarry1, hmaskFrame⟩ :=
    masks_at_block bs ar 0 mem carry masks next (by omega) hwin hcarry
      ⟨stageLoop_regionsApart_narrow hs15 (by omega),
       stageLoop_regionsApart_narrow (stageLoop_regionsApart_symm hs8) (by omega),
       stageLoop_regionsApart_symm hs12⟩
  have hword : stageLoopWord bs q d im w = kEntryWord bs 0 false :=
    stageLoop_word bs hpos hn q d im w hq hd him hw
  let memStore : Mem :=
    writeBytes mem₁ entw (natToBytes (stageLoopWord bs q d im w).toNat 8)
  have hmemStore : memStore =
      writeBytes mem₁ entw (natToBytes (stageLoopWord bs q d im w).toNat 8) := rfl
  have hwordStore : readBytes memStore entw 8 =
      some (wordBytes 8 (kEntryWord bs 0 false).toNat) := by
    rw [hmemStore, hword]
    rw [show 8 = (natToBytes (kEntryWord bs 0 false).toNat 8).length from
      (natToBytes_length _ _).symm]
    exact readBytes_writeBytes_same mem₁ _
  obtain ⟨k', mem₂, hk', hc_b8, hreads_ep, hframeB8raw, hkle⟩ :=
    stageLoop_entry_b8 bs ar entw next memStore hpos hwordStore hs4
  have hframeStore : UnchangedOutside mem₁ memStore [(entw, 8)] := by
    intro a ha
    refine readByte_writeBytes_outside mem₁ _ ?_
    rcases Nat.lt_or_ge a entw with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra hlt
      exact ha (entw, 8) (by simp) ⟨h, by
        have hlen : (natToBytes (stageLoopWord bs q d im w).toNat 8).length = 8 :=
          natToBytes_length _ _
        omega⟩
  have hframeB8 : UnchangedOutside memStore mem₂ [(ar.ep, 4 * (k' + 7))] := by
    intro a ha
    refine hframeB8raw a ?_
    by_contra hc
    exact ha (ar.ep, 4 * (k' + 7)) (by simp) (by omega)
  have hwin₁ : readBytes mem₁ ar.win (64 * blocksOf bs.length) = some (padded bs) :=
    stageLoop_readBytes_transport hmaskFrame (by
      intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        false_or] at hr
      rcases hr with rfl | rfl
      · dsimp only
        rcases hs8 with h | h
        · exact Or.inr h
        · exact Or.inl h
      · dsimp only
        rcases hs15 with h | h
        · exact Or.inl h
        · exact Or.inr h) hwin
  have hwinStore : readBytes memStore ar.win (64 * blocksOf bs.length) =
      some (padded bs) := by
    rw [hmemStore,
      readBytes_writeBytes_frame mem₁ _ entw ar.win (64 * blocksOf bs.length) (by
        rcases hs25 with h | h
        · exact Or.inr h
        · exact Or.inl h)]
    exact hwin₁
  have hwin₂ : readBytes mem₂ ar.win (64 * blocksOf bs.length) = some (padded bs) :=
    stageLoop_readBytes_transport hframeB8 (by
      intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        false_or] at hr
      rcases hr with rfl
      rcases hs1 with h | h
      · exact Or.inl h
      · exact Or.inr (by
          have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
          omega)) hwinStore
  have hxp₁ : readBytes mem₁ ar.xp (4 * ar.xpWords) =
      readBytes mem ar.xp (4 * ar.xpWords) :=
    stageLoop_readBytes_unchangedOutside hmaskFrame (by
      intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        false_or] at hr
      rcases hr with rfl | rfl
      · dsimp only
        rcases hs10 with h | h
        · exact Or.inr h
        · exact Or.inl h
      · dsimp only
        rcases hs16 with h | h
        · exact Or.inl h
        · exact Or.inr h)
  have hxpStore : readBytes memStore ar.xp (4 * ar.xpWords) =
      readBytes mem₁ ar.xp (4 * ar.xpWords) := by
    rw [hmemStore,
      readBytes_writeBytes_frame mem₁ _ entw ar.xp (4 * ar.xpWords) (by
        rcases hs26 with h | h
        · exact Or.inr h
        · exact Or.inl h)]
  have hxp₂ : readBytes mem₂ ar.xp (4 * ar.xpWords) =
      readBytes mem ar.xp (4 * ar.xpWords) := by
    rw [stageLoop_readBytes_unchangedOutside hframeB8 (by
      intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        false_or] at hr
      rcases hr with rfl
      rcases hs3 with h | h
      · exact Or.inr (by
          have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
          omega)
      · exact Or.inl h), hxpStore, hxp₁]
  have hcap₂ : HasBytes mem₂ ar.xp (4 * ar.xpWords) := by
    obtain ⟨vs, hvs⟩ := hcap
    exact ⟨vs, by rw [hxp₂]; exact hvs⟩
  have hcount₂ : readBytes mem₂ xcount 8 = some (wordBytes 8 0) := by
    have h0 := hxcount
    have h₁ : readBytes mem₁ xcount 8 = some (wordBytes 8 0) :=
      stageLoop_readBytes_transport hmaskFrame (by
        intro r hr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          false_or] at hr
        rcases hr with rfl | rfl
        · dsimp only
          rcases hs14 with h | h
          · exact Or.inr h
          · exact Or.inl h
        · dsimp only
          rcases hs22 with h | h
          · exact Or.inr h
          · exact Or.inl h) h0
    have h₂ : readBytes memStore xcount 8 = some (wordBytes 8 0) := by
      rw [hmemStore,
        readBytes_writeBytes_frame mem₁ _ entw xcount 8 (by
          rcases hs28 with h | h
          · exact Or.inr h
          · exact Or.inl h)]
      exact h₁
    exact stageLoop_readBytes_transport hframeB8 (by
      intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        false_or] at hr
      rcases hr with rfl
      rcases hs21 with h | h
      · exact Or.inr (by
          have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
          omega)
      · exact Or.inl h) h₂
  have hpair₂ : carryPair mem₂ xcarry (kCarry bs 0) (lastBackslash bs 0)
      (kCarry bs 0).oddRun := by
    obtain ⟨hp1, hp2⟩ := hpair
    refine ⟨?_, hp2⟩
    have h₁ : readBytes mem₁ xcarry 16 =
        some (flagBytes (lastBackslash bs 0) ++ flagBytes (kCarry bs 0).oddRun) :=
      stageLoop_readBytes_transport hmaskFrame (by
        intro r hr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          false_or] at hr
        rcases hr with rfl | rfl
        · dsimp only
          rcases hs13 with h | h
          · exact Or.inr h
          · exact Or.inl h
        · dsimp only
          rcases hs7 with h | h
          · exact Or.inr h
          · exact Or.inl h) hp1
    have h₂ : readBytes memStore xcarry 16 =
        some (flagBytes (lastBackslash bs 0) ++ flagBytes (kCarry bs 0).oddRun) := by
      rw [hmemStore,
        readBytes_writeBytes_frame mem₁ _ entw xcarry 16 (by
          rcases hs5 with h | h
          · exact Or.inr h
          · exact Or.inl h)]
      exact h₁
    exact stageLoop_readBytes_transport hframeB8 (by
      intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        false_or] at hr
      rcases hr with rfl
      rcases hs18 with h | h
      · exact Or.inr (by
          have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
          omega)
      · exact Or.inl h) h₂
  obtain ⟨ps, mem₃, hps, hc_esc, hxcount₃, hxp₃, hxprefix, hxcarry₃, hescFrame⟩ :=
    escape_at_block bs ar 0 0 mem₂ entw xcount xcarry next (by omega) hwin₂ hpair₂
      hcount₂ (by omega) (by omega) hcap₂ (by decide)
      ⟨stageLoop_regionsApart_symm hs6, hs24, hs23, hs26, hs28, hs5⟩ hn
  have hnxp' : ps.length = (kEscapeBlock bs 0).length := by
    rw [hps, stageLoop_kEscapeBlockAt_zero]
  have hc_esc' : stageCalls base ar.win "leanllvm_json_escape_list"
      [.int 64 bsx, .int 64 ctl, .int 64 im, .int 64 (BitVec.ofInt 64 0),
       .ptr ar.xp, .ptr xcount, .ptr xcarry] mem₂ next =
      some { ret := voidRet, mem := mem₃, next := next } := by
    simpa [← hbsx, ← hctl, ← him] using hc_esc


  -- the escape's own capacity and the whole-stream capacity
  have hlen : ps.length ≤ 64 := by
    rw [hnxp']; exact stageLoop_escape_len_le bs
  have hblk2 : readBytes mem₂ (ar.win + blockAddr (BitVec.ofNat 64 0)) 64 =
      some (block64 (JsonScanSpec.blockLo (padded bs) 0)
        (JsonScanSpec.blockHi (padded bs) 0)) := by
    rw [show blockAddr (BitVec.ofNat 64 0) = 0 from by decide, Nat.add_zero]
    exact readBytes_block64 bs (i := 0) (by omega) hwin₂
  have hkeep' : xcount + 8 ≤ ar.xp ∨ ar.xp + 4 * blockMax 0 ≤ xcount := by
    rcases hs6 with h | h
    · exact Or.inl h
    · exact Or.inr (by have := stageLoop_blockMax_le_xpWords ar hpos; omega)
  have hcarr' : xcarry + 16 ≤ xcount ∨ xcount + 8 ≤ xcarry := by
    rcases hs23 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hcx' : xcarry + 16 ≤ ar.xp ∨ ar.xp + 4 * blockMax 0 ≤ xcarry := by
    rcases hs24 with h | h
    · exact Or.inr (by have := stageLoop_blockMax_le_xpWords ar hpos; omega)
    · exact Or.inl h
  have hentXp : entw + 8 * 1 ≤ ar.xp ∨ ar.xp + 4 * blockMax 0 ≤ entw := by
    rcases hs26 with h | h
    · exact Or.inl h
    · exact Or.inr (by have := stageLoop_blockMax_le_xpWords ar hpos; omega)
  have hentXn : entw + 8 * 1 ≤ xcount ∨ xcount + 8 ≤ entw := hs28
  have hentCarry : entw + 8 * 1 ≤ xcarry ∨ xcarry + 16 ≤ entw := hs5
  have hhas288 : HasBytes mem₂ ar.xp (4 * blockMax 0) := by
    obtain ⟨vs, hvs⟩ := hcap₂
    have hK : 4 * blockMax 0 + (4 * ar.xpWords - 4 * blockMax 0) = 4 * ar.xpWords := by
      have := stageLoop_blockMax_le_xpWords ar hpos; omega
    exact ⟨vs.take (4 * blockMax 0),
      (readBytes_split mem₂ ar.xp (4 * blockMax 0)
        (4 * ar.xpWords - 4 * blockMax 0) (by rw [hK]; exact hvs)).1⟩
  obtain ⟨r, hcallu, -, -, -, hpres_r, -, -, -, -⟩ :=
    escape_call_at_unit (base := ar.win) (xp := ar.xp) (xn := xcount) (carry := xcarry)
      (ent := entw) (blocks := 1) (xn0 := 0) (blk0 := BitVec.ofNat 64 0)
      (bs := bsx) (ctl := ctl) (im := im)
      (lo := JsonScanSpec.blockLo (padded bs) 0)
      (hi := JsonScanSpec.blockHi (padded bs) 0) (st := kCarry bs 0)
      (prevb := lastBackslash bs 0) (prevs := (kCarry bs 0).oddRun)
      (position := BitLanes.setLanes (lxWord ctl im
        (specRunStarts bsx (lastBackslash bs 0 && (kCarry bs 0).oddRun))))
      hblk2 hbsx hctl him hpair₂ hcount₂ (by decide) hkeep' hcarr' hcx' hhas288
      (by decide) rfl hentXp hentXn hentCarry
  have hunit : ∀ (args : List Value) (mem : Mem) (next : Nat),
      escapeListUnitCalls ar.win escapeListFunction.name args mem next =
      stageCalls base ar.win "leanllvm_json_escape_list" args mem next := by
    intro args mem next
    rw [show "leanllvm_json_escape_list" = escapeListSymbol from rfl, stageCalls_escape]
    rfl
  have rm0 : r.mem = mem₃ := by
    have h1 := hcallu
    rw [hunit] at h1
    exact congrArg CallOutcome.mem (Option.some.inj (h1.symm.trans hc_esc'))
  have hpres₃ : HasBytes mem₃ ar.xp (4 * blockMax 0) := by
    rw [← rm0]; exact hpres_r
  have hcap₃ : HasBytes mem₃ ar.xp (4 * ar.xpWords) := by
    apply stageLoop_hasBytes_of_byte
    intro k hk
    by_cases hkb : k < 4 * blockMax 0
    · exact stageLoop_hasBytes_present hpres₃ k hkb
    · have hout : ∀ rr ∈ escapeCallWriteRegions entw 1 ar.xp xcount xcarry
            (0 + ps.length), ¬ (rr.1 ≤ ar.xp + k ∧ ar.xp + k < rr.1 + rr.2) := by
        intro rr hr
        simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
          List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · dsimp only
          rcases hs26 with h | h
          · omega
          · omega
        · dsimp only
          have hle := stageLoop_frame_le hlen
          omega
        · dsimp only
          rcases hs6 with h | h
          · omega
          · omega
        · dsimp only
          rcases hs24 with h | h
          · omega
          · omega
      obtain ⟨c, hc⟩ := stageLoop_hasBytes_present hcap₂ k (by omega)
      exact ⟨c, (hescFrame (ar.xp + k) hout).trans hc⟩
  have hwin₃ : readBytes mem₃ ar.win (64 * blocksOf bs.length) = some (padded bs) :=
    stageLoop_readBytes_transport hescFrame (by
      intro rr hr
      simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
        List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · dsimp only
        rcases hs25 with h | h
        · exact Or.inr h
        · exact Or.inl h
      · dsimp only
        have h1 := stageLoop_frame_le hlen
        have h2 := stageLoop_blockMax_le_xpWords ar hpos
        rcases hs2 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · dsimp only
        rcases hs19 with h | h
        · exact Or.inl h
        · exact Or.inr h
      · dsimp only
        rcases hs20 with h | h
        · exact Or.inl h
        · exact Or.inr h) hwin₂
  have hep₃ : readLanes32 mem₃ ar.ep k' = some (kEntryPrefix bs 1) :=
    stageLoop_readLanes32_transport hescFrame (by
      intro rr hr
      simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
        List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · dsimp only
        rcases hs4 with h | h
        · exact Or.inr h
        · exact Or.inl (by rw [hxw] at h; omega)
      · dsimp only
        have h1 := stageLoop_frame_le hlen
        have h2 := stageLoop_blockMax_le_xpWords ar hpos
        rcases hs3 with h | h
        · exact Or.inl (by rw [hxw] at h; omega)
        · exact Or.inr (by omega)
      · dsimp only
        rcases hs21 with h | h
        · exact Or.inl (by rw [hxw] at h; omega)
        · exact Or.inr (by omega)
      · dsimp only
        rcases hs18 with h | h
        · exact Or.inl (by rw [hxw] at h; omega)
        · exact Or.inr (by omega)) hreads_ep
  have hcarry₃ : readBytes mem₃ carry 24 = some (kCarrySlot bs 1) := by
    have h₃ : readBytes memStore carry 24 = some (kCarrySlot bs 1) := by
      rw [hmemStore,
        readBytes_writeBytes_frame mem₁ _ entw carry 24 (by
          rcases hs27 with h | h
          · exact Or.inr h
          · exact Or.inl h)]
      exact hcarry1
    have h₄ : readBytes mem₂ carry 24 = some (kCarrySlot bs 1) :=
      stageLoop_readBytes_transport hframeB8 (by
        intro rr hr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          false_or] at hr
        rcases hr with rfl
        dsimp only
        rcases hs17 with h | h
        · exact Or.inr (by
            have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
            omega)
        · exact Or.inl h) h₃
    exact stageLoop_readBytes_transport hescFrame (by
      intro rr hr
      simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
        List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · dsimp only
        rcases hs27 with h | h
        · exact Or.inr h
        · exact Or.inl h
      · dsimp only
        have h1 := stageLoop_frame_le hlen
        have h2 := stageLoop_blockMax_le_xpWords ar hpos
        rcases hs16 with h | h
        · exact Or.inr (by omega)
        · exact Or.inl h
      · dsimp only
        rcases hs22 with h | h
        · exact Or.inl h
        · exact Or.inr h
      · dsimp only
        rcases hs7 with h | h
        · exact Or.inl h
        · exact Or.inr h) h₄
  have hprefix₄ : readLanes32 mem₃ ar.xp ps.length = some (kEscapePrefix bs 1) := by
    rw [stageLoop_kEscapePrefix_one]
    simpa [hps, stageLoop_kEscapeBlockAt_zero] using hxp₃
  have hcount₅ : readBytes mem₃ xcount 8 = some (wordBytes 8 ps.length) := by
    simpa using hxcount₃
  -- The mask record's three loaded words at the memory the loads read.
  have hbs₂ : readBytes mem₂ (masks + 32) 8 = some (wordBytes 8 bsx.toNat) := by
    refine stageLoop_readBytes_two_frames hframeStore hframeB8 ?_ ?_ hbsR
    · intro rr hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      rcases hs11 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro rr hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      rcases hs9 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by
          have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
          omega)
  have hctl₂ : readBytes mem₂ (masks + 40) 8 = some (wordBytes 8 ctl.toNat) := by
    refine stageLoop_readBytes_two_frames hframeStore hframeB8 ?_ ?_ hctlR
    · intro rr hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      rcases hs11 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro rr hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      rcases hs9 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by
          have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
          omega)
  have him₂ : readBytes mem₂ (masks + 16) 8 = some (wordBytes 8 im.toNat) := by
    refine stageLoop_readBytes_two_frames hframeStore hframeB8 ?_ ?_ himR
    · intro rr hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      rcases hs11 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro rr hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      rcases hs9 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by
          have hk7 : 4 * (k' + 7) ≤ 4 * ar.epWords := by rw [hxw]; omega
          omega)
  -- The whole block's run, segment by segment.
  let s0 : State := { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
  let envP : Env := cells
    [("%84", .int 64 (BitVec.ofInt 64 0)), ("%83", .int 64 (BitVec.ofInt 64 0)),
     ("%82", .int 64 (BitVec.ofInt 64 0)), ("%81", .int 64 (BitVec.ofInt 64 0))] env
  let envR1 : Env := cells
    [("%86", .ptr (ar.win + (BitVec.signExtend 64
        (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat)).toNat)),
     ("%85", .int 64 (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat))] envP
  let env3 : Env := cells (stageLoopArithCells bs q d im w) envR1
  let env4 : Env := cells
    [("%114", .int 64 im), ("%113", .int 64 ctl), ("%112", .int 64 bsx),
     ("%111", .int 64 (BitVec.ofNat 64 k'))] env3
  let env' : Env := cells
    [("%116", .int 1 (evalICmp .eq (BitVec.ofInt 64 0 + BitVec.ofInt 64 1)
        (BitVec.ofNat 64 (blocksOf bs.length)))),
     ("%115", .int 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64 1))] env4
  have h81P : lookupName envP "%81" = some (.int 64 (BitVec.ofInt 64 0)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h70P : lookupName envP "%70" = some (.ptr ar.win) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h70
  have h86R1 : lookupName envR1 "%86" = some (.ptr ar.win) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); rw [stageLoop_ptr86_eq ar]
  have h16R1 : lookupName envR1 "%16" = some (.ptr entw) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h16
  have h13R1 : lookupName envR1 "%13" = some (.ptr carry) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h13
  have h14R1 : lookupName envR1 "%14" = some (.ptr masks) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h14
  have h74R1 : lookupName envR1 "%74" = some (.ptr (masks + 8)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h74
  have h75R1 : lookupName envR1 "%75" = some (.ptr (masks + 16)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h75
  have h76R1 : lookupName envR1 "%76" = some (.ptr (masks + 24)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h76
  have h83R1 : lookupName envR1 "%83" = some (.int 64 (BitVec.ofInt 64 0)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h84R1 : lookupName envR1 "%84" = some (.int 64 (BitVec.ofInt 64 0)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h85R1 : lookupName envR1 "%85" =
      some (.int 64 (BitVec.ofInt 64 0 <<< (BitVec.ofInt 64 6).toNat)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h1R1 : lookupName envR1 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h1
  have h16E3 : lookupName env3 "%16" = some (.ptr entw) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h16
  have h81E3 : lookupName env3 "%81" = some (.int 64 (BitVec.ofInt 64 0)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h82E3 : lookupName env3 "%82" = some (.int 64 (BitVec.ofInt 64 0)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h60E3 : lookupName env3 "%60" = some (.ptr ar.ep) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h60
  have h77E3 : lookupName env3 "%77" = some (.ptr (masks + 32)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h77
  have h78E3 : lookupName env3 "%78" = some (.ptr (masks + 40)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h78
  have h75E3 : lookupName env3 "%75" = some (.ptr (masks + 16)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h75
  have h112E4 : lookupName env4 "%112" = some (.int 64 bsx) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h113E4 : lookupName env4 "%113" = some (.int 64 ctl) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h114E4 : lookupName env4 "%114" = some (.int 64 im) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h81E4 : lookupName env4 "%81" = some (.int 64 (BitVec.ofInt 64 0)) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  have h64E4 : lookupName env4 "%64" = some (.ptr ar.xp) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h64
  have h9E4 : lookupName env4 "%9" = some (.ptr xcount) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h9
  have h15E4 : lookupName env4 "%15" = some (.ptr xcarry) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h15
  have h16E4 : lookupName env4 "%16" = some (.ptr entw) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h16
  have h79E4 : lookupName env4 "%79" =
      some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length))) := by
    (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h79
  have hc_masks' : stageCalls base ar.win "leanllvm_json_s1_masks"
      [.ptr ar.win, .ptr carry, .ptr masks] s0.mem s0.next =
      some { ret := voidRet, mem := mem₁, next := s0.next } := by
    simpa [s0] using hc_masks
  have hseg1 := stageLoop_phis (stageCalls base ar.win) env s0 (by rfl)
  have hseg2 := stageLoop_rest1 bs ar envP s0 h81P h70P (by decide)
  have hseg3 := stageLoop_rest1b bs ar envR1 s0 entw carry masks mem₁
    h86R1 h16R1 h13R1 h14R1 hc_masks'
  have hseg4 := stageLoop_rest2 (stageCalls base ar.win) bs envR1
    { s0 with mem := mem₁ } masks q d im w h14R1 h74R1 h75R1 h76R1 h83R1 h84R1
    h1R1 h85R1 hqR hdR himR hwR
  have hseg5 := stageLoop_store (stageCalls base ar.win) env3
    { s0 with mem := mem₁ } entw (stageLoopWord bs q d im w) h16E3
    (by (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip))
  have hseg6 := stageLoop_rest3 bs (stageCalls base ar.win) env3
    { s0 with mem := memStore } mem₂ k' bsx ctl im entw masks next ar
    h16E3 h81E3 h82E3 h60E3 h77E3 h78E3 h75E3 hc_b8 hbs₂ hctl₂ him₂
  have hseg7 := stageLoop_rest4 (stageCalls base ar.win) env4
    { s0 with mem := mem₂ } mem₃ bsx ctl im ar.xp xcount xcarry
    h112E4 h113E4 h114E4 h81E4 h64E4 h9E4 h15E4 hc_esc'
  have hseg8 := stageLoop_rest4b bs ar env4 { s0 with mem := mem₃ } entw
    h16E4 h81E4 h79E4
  have hden : denoteCode (stageCalls base ar.win) stageLoopInstrs (stateAt env s0) =
      some (stateAt env' { s0 with mem := mem₃ }) := by
    unfold stageLoopInstrs stageLoopTail1
    rw [JsonB8Steps.denoteCode_append_apply hseg1] <;> (first | rfl | decide | skip)
    rw [JsonB8Steps.denoteCode_append_apply hseg2] <;> (first | rfl | decide | skip)
    rw [JsonB8Steps.denoteCode_append_apply hseg3] <;> (first | rfl | decide | skip)
    rw [JsonB8Steps.denoteCode_append_apply hseg4] <;> (first | rfl | decide | skip)
    rw [JsonB8Steps.denoteCode_append_apply hseg5] <;> (first | rfl | decide | skip)
    rw [JsonB8Steps.denoteCode_append_apply hseg6] <;> (first | rfl | decide | skip)
    rw [JsonB8Steps.denoteCode_append_apply hseg7] <;> (first | rfl | decide | skip)
    exact hseg8
  have hstep : LeanLLVM.step (stageCalls base ar.win) tapeStagingFunction s0 =
      .jump { env := env', mem := mem₃, next := next, pc := "80", pre := some "80" } := by
    have hbody : denoteCode (stageCalls base ar.win) stageLoopBlock.instrs s0 =
        some (stateAt env' { s0 with mem := mem₃ }) := by
      show denoteCode (stageCalls base ar.win) stageLoopInstrs (stateAt env s0) =
        some (stateAt env' { s0 with mem := mem₃ })
      exact hden
    rw [step_at findBlock_stageLoop hbody]
    rw [show stageLoopBlock.term = stageLoopTerm from rfl]
    rw [show stageLoopTerm = .condbr (.reg "%116") "120" "80" from rfl]
    have h116 : lookupName env' "%116" = some (.int 1 (evalICmp .eq
        (BitVec.ofInt 64 0 + BitVec.ofInt 64 1)
        (BitVec.ofNat 64 (blocksOf bs.length)))) := by
      (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
    have hbit : evalOperand (stateAt env' { s0 with mem := mem₃ }) (.reg "%116") =
        some (.int 1 0) := by
      have h := JsonEntrySteps.evalOperand_reg_of env' { s0 with mem := mem₃ } "%116"
        (.int 1 (evalICmp .eq (BitVec.ofInt 64 0 + BitVec.ofInt 64 1)
          (BitVec.ofNat 64 (blocksOf bs.length)))) h116
      rw [stageLoop_icmp_eq_ne bs hpos hn] at h
      rw [show JsonEntrySteps.withEnv env' { s0 with mem := mem₃ } =
          stateAt env' { s0 with mem := mem₃ } from rfl] at h
      exact h
    rw [JsonS1BlocksRefine.execTerm_condbr_false hbit rfl]
    simp [stateAt, s0]
  -- The invariant at the backedge head.
  have hinv : StageLoopInv bs ar carry xcarry entw xcount masks 1 k' ps.length
      (quoteWord bs 0) ((kScalarWord bs 0).getLsbD 63) mem₃ env' := by
    refine ⟨⟨by omega, hwin₃, hep₃, hprefix₄, hcount₅, hcap₃, hcarry₃,
      ⟨hxcarry₃, stageLoop_kCarry_oddRun_one bs hpos⟩,
      (stageLoop_kQuotePrefix_one bs).symm, (stageLoop_stage1PrevS_one bs).symm,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h79
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h70
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h60
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h64
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h9
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h13
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h14
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h15
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h74
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h75
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h76
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h77
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h78
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h16
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); exact h1
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); rw [stageLoop_one_add bs hpos hn]; rfl
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); rw [stageLoop_104 bs q d im w hq hd him hw]
    · (simp only [envP, envR1, env3, env4, env', cells, stageLoopArithCells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip); rw [stageLoop_quote88 bs q hq]
  exact ⟨k', ps.length, quoteWord bs 0, (kScalarWord bs 0).getLsbD 63, mem₃, env',
    Path.single (ok := fun _ => True) trivial hstep, hinv, rfl, hk', hnxp', rfl, rfl⟩

example : stageLoop_entryStatement := stageLoop_entry

/-! ### The non-triviality witness

A 65-byte document at a concrete arena, the five staged writes, and the
fifteen-cell environment: every hypothesis of the entry theorem is inhabited.
The gate head is `pre = some "73"`, so block 80's four phis select their
literals and the step the theorem states is defined. -/

private def stageLoopWitnessBs : List UInt8 := List.replicate 65 0x41

private def stageLoopWitnessArena : StageArena stageLoopWitnessBs 1024 :=
  { ep := 1024, xp := 1568, scratch := 2368, window := 2497, win := 2500,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

private def stageLoopWitnessMem : Mem :=
  let m0 := writeBytes [] 0 (List.replicate 9000 0)
  let m1 := writeBytes m0 2500 (padded stageLoopWitnessBs)
  let m2 := writeBytes m1 4096 (wordBytes 8 0)
  let m3 := writeBytes m2 8192 (kCarrySlot stageLoopWitnessBs 0)
  writeBytes m3 8256 (flagBytes false ++ flagBytes false)

private def stageLoopWitnessEnv : Env := cells
  [("%79", .int 64 (BitVec.ofNat 64 (blocksOf stageLoopWitnessBs.length))),
   ("%70", .ptr 2500), ("%60", .ptr 1024), ("%64", .ptr 1568),
   ("%9", .ptr 4096), ("%13", .ptr 8192), ("%14", .ptr 8448),
   ("%15", .ptr 8256), ("%74", .ptr 8456), ("%75", .ptr 8464),
   ("%76", .ptr 8472), ("%77", .ptr 8480), ("%78", .ptr 8488),
   ("%16", .ptr 8384), ("%1", .int 64 (BitVec.ofNat 64 65))] []

private theorem stageLoopWitnessSeparated :
    StageLoopSeparated stageLoopWitnessBs stageLoopWitnessArena 8192 8256 8384 4096 8448 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (unfold RegionsApart; decide)

set_option maxRecDepth 400000 in
private theorem stageLoopWitnessHead :
    StageLoopHead stageLoopWitnessBs stageLoopWitnessArena 8192 8256 8384 4096 8448
      0 0 0 0 false stageLoopWitnessMem stageLoopWitnessEnv := by
  dsimp only [stageLoopWitnessArena, stageLoopWitnessMem, stageLoopWitnessEnv]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide
  · rw [readBytes_writeBytes_frame _ _ 8256 2500 (64 * blocksOf stageLoopWitnessBs.length) (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 2500 (64 * blocksOf stageLoopWitnessBs.length) (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 4096 2500 (64 * blocksOf stageLoopWitnessBs.length) (Or.inl (by decide))]
    rw [show 64 * blocksOf stageLoopWitnessBs.length = (padded stageLoopWitnessBs).length from (padded_length _).symm]
    exact readBytes_writeBytes_same _ _
  · rfl
  · rfl
  · rw [readBytes_writeBytes_frame _ _ 8256 4096 8 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 4096 8 (Or.inl (by decide))]
    rw [show 8 = (wordBytes 8 0).length from by simp [wordBytes, natToBytes_length]]
    exact readBytes_writeBytes_same _ _
  · have hxw : stageLoopWitnessArena.xpWords = 200 := by
      simp only [StageArena.xpWords, xpWordsOf]
      decide
    have hb2 : 1568 + 4 * stageLoopWitnessArena.xpWords ≤ 0 + 9000 := by
      rw [hxw]; decide
    refine hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes ?_)))
    exact ⟨_, readBytes_writeBytes_seg [] (List.replicate 9000 0) 0 1568
      (4 * stageLoopWitnessArena.xpWords) (by decide) hb2⟩
  · rw [readBytes_writeBytes_frame _ _ 8256 8192 24 (Or.inl (by decide))]
    rw [show 24 = (kCarrySlot stageLoopWitnessBs 0).length from by simp [kCarrySlot, carrySlot_length]]
    exact readBytes_writeBytes_same _ _
  · refine ⟨?_, rfl⟩
    rw [show 16 = (flagBytes false ++ flagBytes false).length from by simp [flagBytes, natToBytes_length]]
    exact readBytes_writeBytes_same _ _
  · rfl
  · rfl
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
  · (simp only [cells] <;> repeat rw [lookupName_cons_ne _ _ (by decide)]) <;> (first | rw [lookupName_cons_self] | skip)
    simp [stageLoopWitnessBs]

set_option maxRecDepth 400000 in
example :
    ∃ (k' nxp' : Nat) (quote' : BitVec 64) (prevS' : Bool) (mem' : Mem) (env' : Env)
      (p : Path (stageCalls 1024 stageLoopWitnessArena.win) tapeStagingFunction (fun _ => True)
        { env := stageLoopWitnessEnv, mem := stageLoopWitnessMem, next := 1, pc := "80",
          pre := some "73" }
        { env := env', mem := mem', next := 1, pc := "80", pre := some "80" }),
      StageLoopInv stageLoopWitnessBs stageLoopWitnessArena 8192 8256 8384 4096 8448 1
        k' nxp' quote' prevS' mem' env' ∧
      p.length = 1 ∧
      k' = (kEntryBlock stageLoopWitnessBs 0).length ∧
      nxp' = (kEscapeBlock stageLoopWitnessBs 0).length ∧
      quote' = quoteWord stageLoopWitnessBs 0 ∧
      prevS' = (kScalarWord stageLoopWitnessBs 0).getLsbD 63 :=
  stageLoop_entry stageLoopWitnessBs stageLoopWitnessArena 8192 8256 8384 4096 8448
    stageLoopWitnessMem stageLoopWitnessEnv 1 (by decide) stageLoopWitnessHead (by decide)
    stageLoopWitnessSeparated

#print axioms stageLoop_entry

end LeanLLVM.Refinement.JsonTapeStaging
