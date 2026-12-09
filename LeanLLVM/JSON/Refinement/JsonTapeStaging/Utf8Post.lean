/-
The staging slice's post-loop rows at the delegate body `@leanllvm_json_tape`:
the second `leanllvm_json_utf8` call and its branch.

This module delivers the UTF-8 caller's row: block `120`'s call to the pinned
unit, its `icmp eq` on the returned word, and its branch to `124` (the unit
accepted) or `167` (the unit refused), with the unit's observable and empty
frame taken from `JsonUtf8Steps.utf8_stage_refines`.  `stageCallsUtf8` is
`stageCalls` with the one unit symbol resolved at the caller's own memory and
the unit's own budget; the caller's allocator cursor is the caller's own, as the
unit's run is a pure read.

**Delivered.**  `staging_utf8_call_branch` (F1), with `stageCallsUtf8_utf8`
(the call selection at the unit's run), `utf8_unit_run` (the unit's observable
and frame at the staging window), and `denote_120`/`findBlock_120` (the block's
instruction effect and the fixture pin).  The witness is the three-byte document
`"A"` at its own frame, whose window the unit's pre admits.

**Not delivered here.**  The tail-completeness walk `124`-`163` (F2) and the
real-entry refusal and success rows (F3) are not assembled in this module.  The
UTF-8 caller's exit state is `124`, not `168`, because block `120`'s `icmp`
selects the tail walk first; `117` is the empty document's caller, and the
unit's pre requires a non-empty document.  The inline fast lane
`@leanllvm_json_tape_flat` is not refined.

**Axiom expectations.**  Each delivered theorem is pinned at the end of the
module; the observed lines are at or below `[propext, Classical.choice,
Quot.sound]`.

-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonUtf8Steps
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonUtf8Fused
import LeanLLVM.Refinement.BlockEval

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
open LeanLLVM.Refinement.JsonUtf8Steps
open LeanLLVM.Refinement.JsonUtf8Fused
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics

/-! ### The call environment

The one call site the post-loop adds to `stageCalls`. -/

/-- The UTF-8 unit's pinned symbol. -/
def utf8Symbol : String := "leanllvm_json_utf8"

/-- `stageCalls` with the UTF-8 unit resolved.  A call to the pinned symbol runs
the unit body at the caller's memory and the unit's own budget
(`Γ_utf8.budget`, the ABI's `fuelOf ((n + 63) / 64)`), and answers with the
body's returned value and memory.  The caller's allocator cursor is unchanged:
the unit's run is a pure read (`utf8_stage_refines`' frame is `mem' = mem`). -/
def stageCallsUtf8 (arena win : Nat) : Calls := fun callee args mem next =>
  if callee = utf8Symbol then
    (match args with
     | [.ptr b, .int 64 n, .int 32 g] =>
        (match runFuel utf8Calls (fuelOf ((n.toNat + 63) / 64)) utf8Function
            { (initState utf8Function [.ptr b, .int 64 n, .int 32 g]) with mem := mem } with
         | some (.ret (some v) m) => some { ret := v, mem := m, next := next }
         | some (.ret none m) => some { ret := voidRet, mem := m, next := next }
         | _ => none)
     | _ => none)
  else stageCalls arena win callee args mem next

/-- The caller's own step count around the unit call: the call block is one
control step of the caller, because the unit's budget is spent inside the call
selection rather than in the caller's `runFuel`. -/
def utf8Budget (_n : Nat) : Nat := 1

/-! ### The unit selection -/

/-- **The call selection at the staging window.**  The unit's run at the
caller's memory and the unit's own budget is the selection's answer. -/
theorem stageCallsUtf8_utf8 (arena win : Nat) (bs : List UInt8) (mem mem' : Mem)
    (next err' : Nat) (hlen : bs.length < 2 ^ 64)
    (hrun : runFuel utf8Calls (fuelOf (blocksOf bs.length)) utf8Function
        { (initState utf8Function
            [.ptr win, .int 64 (BitVec.ofNat 64 bs.length), .int 32 0]) with
          mem := mem } = some (.ret (some (.int 64 err')) mem')) :
    stageCallsUtf8 arena win "leanllvm_json_utf8"
        [.ptr win, .int 64 (BitVec.ofNat 64 bs.length), .int 32 0] mem next =
      some { ret := .int 64 err', mem := mem', next := next } := by
  have htoNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hrun' : runFuel utf8Calls (fuelOf ((bs.length + 63) / 64)) utf8Function
      { (initState utf8Function
          [.ptr win, .int 64 (BitVec.ofNat 64 bs.length), .int 32 0]) with
        mem := mem } = some (.ret (some (.int 64 err')) mem') := by
    simpa only [blocksOf] using hrun
  simp only [stageCallsUtf8, utf8Symbol, htoNat]
  rw [if_pos trivial]
  rw [hrun']

/-- **The unit's verdict at the staging window.**  At the caller's window, the
unit run the selection cites returns `0` or `1`, is `0` exactly on the window's
valid-prefix predicate, and leaves the caller's memory where it was. -/
theorem utf8_unit_run (bs : List UInt8) (mem : Mem) (win : Nat)
    (hwin : readBytes mem (win - 3) (3 + 64 * blocksOf bs.length)
      = some (utf8Window bs bs.length (blocksOf bs.length)))
    (hb : 3 ≤ win) (hlen : bs.length + 63 < 2 ^ 64)
    (haddr : bs.length < 2 ^ 63) (hpos : 0 < bs.length) :
    ∃ (err' : Nat) (mem' : Mem),
      runFuel utf8Calls (fuelOf (blocksOf bs.length)) utf8Function
        { (initState utf8Function
            [.ptr win, .int 64 (BitVec.ofNat 64 bs.length), .int 32 0]) with
          mem := mem } = some (.ret (some (.int 64 err')) mem') ∧
      (err' = 0 ∨ err' = 1) ∧
      (err' = 0 ↔ utf8WinPrefix (utf8Window bs bs.length (blocksOf bs.length))) ∧
      mem' = mem := by
  have hlitTo : (ByteString.literal bs).toList = bs :=
    ByteString.toList_literal bs
  have hlitLen : (ByteString.literal bs).length = bs.length := by
    rw [ByteString.length_eq_size, ByteString.size_literal]
  have hn : bs.length = (ByteString.literal bs).length := hlitLen.symm
  obtain ⟨err', mem', hrun, h01, hpost, hmem⟩ :=
    utf8_stage_refines (ByteString.literal bs) bs.length (blocksOf bs.length) mem win false
      hn rfl hb hlen haddr (by rw [hlitTo]; exact hwin) hpos
  exact ⟨err', mem', by simpa using hrun, h01, by rwa [hlitTo] at hpost, hmem⟩

/-! ### Block 120 -/

/-- Block `120`, the reachable UTF-8 caller: the `icmp` on the staged quote
accumulator, the unit call, and the branch test on its returned word. -/
def p120 : Block :=
  { name := "120",
    instrs :=
      [Instr.icmp "%121" .eq 64 (Operand.reg "%88") (lit 64 0),
       Instr.call "%122" (Ty.int 64) "leanllvm_json_utf8"
         [(Ty.ptr, Operand.reg "%70"), (Ty.int 64, Operand.reg "%1"),
          (Ty.int 32, lit 32 0)],
       Instr.icmp "%123" .eq 64 (Operand.reg "%122") (lit 64 0)],
    term := Term.condbr (Operand.reg "%123") "124" "167" }

theorem findBlock_120 : tapeStagingFunction.findBlock "120" = some p120 := by
  decide

/-- A three-argument value-returning call, the shape the unit's call sites use:
the two register arguments and the literal `gate` word. -/
theorem step_call3u (calls : Calls) (env : Env) (s : State) (d callee : String)
    {ty : Ty} (o1 o2 o3 : Operand) {v1 v2 v3 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (h3 : evalOperand (stateAt env s) o3 = some v3)
    (hc : calls callee [v1, v2, v3] s.mem s.next = some r) :
    evalInstr calls (stateAt env s)
        (.call d ty callee [(Ty.ptr, o1), (Ty.int 64, o2), (Ty.int 32, o3)]) =
      some (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env s)
      [(Ty.ptr, o1), (Ty.int 64, o2), (Ty.int 32, o3)] = some [v1, v2, v3] := by
    simp only [evalOperands, h1, h2, h3]
  have hc' : calls callee [v1, v2, v3] (stateAt env s).mem (stateAt env s).next = some r := hc
  simp only [evalInstr, hargs, hc']
  rfl

theorem denoteCode_call3u (calls : Calls) (env : Env) (s : State) (d callee : String)
    {ty : Ty} (o1 o2 o3 : Operand) {v1 v2 v3 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (h3 : evalOperand (stateAt env s) o3 = some v3)
    (hc : calls callee [v1, v2, v3] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls
        (.call d ty callee [(Ty.ptr, o1), (Ty.int 64, o2), (Ty.int 32, o3)] :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_call3u calls env s d callee o1 o2 o3 h1 h2 h3 hc)]

/-- **Block `120`'s instruction effect.**  The block computes `%121` from the
staged quote accumulator, stages and calls the unit, and computes `%123` from the
returned word.  The call's outcome is the caller's hypothesis, as at every call
site in this tree. -/
theorem denote_120 (calls : Calls) (env : Env) (s : State) (bs : List UInt8) (win : Nat)
    {q err : BitVec 64} {m : Mem} {nxt : Nat}
    (h88 : lookupName env "%88" = some (.int 64 q))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h70 : lookupName env "%70" = some (.ptr win))
    (hc : calls "leanllvm_json_utf8"
        [.ptr win, .int 64 (BitVec.ofNat 64 bs.length), .int 32 0] s.mem s.next =
      some { ret := .int 64 err, mem := m, next := nxt }) :
    denoteCode calls p120.instrs (stateAt env s) =
      some (stateAt
        (cells [("%123", .int 1 (evalICmp .eq err 0)),
                ("%122", .int 64 err),
                ("%121", .int 1 (evalICmp .eq q 0))] env)
        { s with mem := m, next := nxt }) := by
  show denoteCode calls
      [Instr.icmp "%121" .eq 64 (Operand.reg "%88")
         (Operand.imm (Const.int 64 (BitVec.ofInt 64 0))),
       Instr.call "%122" (Ty.int 64) "leanllvm_json_utf8"
         [(Ty.ptr, Operand.reg "%70"), (Ty.int 64, Operand.reg "%1"),
          (Ty.int 32, Operand.imm (Const.int 32 (BitVec.ofInt 32 0)))],
       Instr.icmp "%123" .eq 64 (Operand.reg "%122")
         (Operand.imm (Const.int 64 (BitVec.ofInt 64 0)))]
      (stateAt env s) = _
  rw [denoteCode_icmp_eq_imm (calls := calls) (env := env) (s := s) (d := "%121")
    (a := "%88") (x := q) (c := BitVec.ofInt 64 0) (ha := h88) (is := _)]
  rw [denoteCode_call3u (calls := calls) (d := "%122") (callee := "leanllvm_json_utf8")
    (ty := Ty.int 64) (o1 := Operand.reg "%70") (o2 := Operand.reg "%1")
    (o3 := Operand.imm (Const.int 32 (BitVec.ofInt 32 0)))
    (v1 := .ptr win) (v2 := .int 64 (BitVec.ofNat 64 bs.length)) (v3 := .int 32 0)
    (r := { ret := .int 64 err, mem := m, next := nxt })
    (is := [Instr.icmp "%123" .eq 64 (Operand.reg "%122")
      (Operand.imm (Const.int 64 (BitVec.ofInt 64 0)))])]
  · rw [denoteCode_icmp_eq_imm (calls := calls) (d := "%123") (a := "%122") (x := err)
      (c := BitVec.ofInt 64 0)
      (ha := lookupName_cons_self "%122" (Value.int 64 err) _) (is := [])]
    rfl
  · exact evalOperand_reg_of env s "%70" (.ptr win) h70
  · exact evalOperand_reg_of env s "%1" (.int 64 (BitVec.ofNat 64 bs.length)) h1
  · exact evalOperand_lit_of (stateAt _ s) 32 (BitVec.ofInt 32 0)
  · simpa using hc

/-- A general single-block step: a block's instruction effect and its
terminator's edge. -/
theorem step_of_block {calls : Calls} {f : Function} {s s' : State} {b : Block}
    (hfind : f.findBlock s.pc = some b)
    (hcode : denoteCode calls b.instrs s = some s') :
    LeanLLVM.step calls f s = execTerm s' b.term := by
  simp only [LeanLLVM.step, hfind, hcode]

/-- A conditional edge, taken on a `1` bit. -/
theorem step_condbr_true {calls : Calls} {f : Function} {s s' : State} {b : Block}
    {c : Operand} {t e : String} {bit : BitVec 1}
    (hfind : f.findBlock s.pc = some b)
    (hcode : denoteCode calls b.instrs s = some s')
    (hterm : b.term = .condbr c t e)
    (hc : evalOperand s' c = some (.int 1 bit)) (hbit : bit = 1) :
    LeanLLVM.step calls f s = .jump { s' with pc := t, pre := some s'.pc } := by
  rw [step_of_block hfind hcode, hterm]
  simp [execTerm, hc, hbit]

/-- A conditional edge, taken on a `0` bit. -/
theorem step_condbr_false {calls : Calls} {f : Function} {s s' : State} {b : Block}
    {c : Operand} {t e : String} {bit : BitVec 1}
    (hfind : f.findBlock s.pc = some b)
    (hcode : denoteCode calls b.instrs s = some s')
    (hterm : b.term = .condbr c t e)
    (hc : evalOperand s' c = some (.int 1 bit)) (hbit : bit = 0) :
    LeanLLVM.step calls f s = .jump { s' with pc := e, pre := some s'.pc } := by
  rw [step_of_block hfind hcode, hterm]
  simp [execTerm, hc, hbit]

/-- **F1: the UTF-8 caller's branch.**  From block `120` at a window the unit's
pre admits, the caller resolves the unit call at the unit's own run and branches
to `124` when the unit accepted (`err' = 0`) and to `167` when it refused.  The
run is one control step of the caller; the memory is the caller's, and the
returned word is the unit's observable. -/
theorem staging_utf8_call_branch (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem} (env : Env) (nxt : Nat) (q : BitVec 64)
    (hwin : readBytes mem (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
      = some (utf8Window bs bs.length (blocksOf bs.length)))
    (hb : 3 ≤ fr.arena.win) (hlen : bs.length + 63 < 2 ^ 64)
    (haddr : bs.length < 2 ^ 63) (hpos : 0 < bs.length)
    (h88 : lookupName env "%88" = some (.int 64 q))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h70 : lookupName env "%70" = some (.ptr fr.arena.win)) :
    ∃ (err' : Nat) (mem' : Mem) (st : State)
      (p : Path (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        { env := env, mem := mem, next := nxt, pc := "120", pre := some "80" } st),
      p.length ≤ utf8Budget bs.length ∧
      runFuel utf8Calls (fuelOf (blocksOf bs.length)) utf8Function
        { (initState utf8Function
            [.ptr fr.arena.win, .int 64 (BitVec.ofNat 64 bs.length), .int 32 0]) with
          mem := mem } = some (.ret (some (.int 64 err')) mem') ∧
      (err' = 0 ∨ err' = 1) ∧
      (err' = 0 ↔ utf8WinPrefix (utf8Window bs bs.length (blocksOf bs.length))) ∧
      mem' = mem ∧
      st.pc = (if err' = 0 then "124" else "167") ∧
      st.mem = mem ∧
      lookupName st.env "%121" = some (.int 1 (evalICmp .eq q 0)) ∧
      lookupName st.env "%122" = some (.int 64 err') ∧
      lookupName st.env "%123" = some (.int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)) := by
  obtain ⟨err', mem', hrun, h01, hpost, hmem⟩ :=
    utf8_unit_run bs mem fr.arena.win hwin hb hlen haddr hpos
  have hsel := stageCallsUtf8_utf8 fr.base fr.arena.win bs mem mem' nxt err' (by omega) hrun
  let S0 : State := { env := env, mem := mem, next := nxt, pc := "120", pre := some "80" }
  have hcode : denoteCode (stageCallsUtf8 fr.base fr.arena.win) p120.instrs S0 =
      some (stateAt
        (cells [("%123", .int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)),
                ("%122", .int 64 (BitVec.ofNat 64 err')),
                ("%121", .int 1 (evalICmp .eq q 0))] env)
        { S0 with mem := mem', next := nxt }) :=
    denote_120 _ env S0 bs fr.arena.win h88 h1 h70 (err := BitVec.ofNat 64 err')
      (m := mem') (nxt := nxt) (by simpa using hsel)
  have hmemS : mem' = mem := hmem
  have hbit : evalOperand
      (stateAt (cells [("%123", .int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)),
                ("%122", .int 64 (BitVec.ofNat 64 err')),
                ("%121", .int 1 (evalICmp .eq q 0))] env)
        { S0 with mem := mem', next := nxt })
      (.reg "%123") = some (.int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)) :=
    evalOperand_reg_of _ _ _ _
      (lookupName_cons_self "%123" (Value.int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)) _)
  by_cases hz : err' = 0
  · have hb1 : evalICmp .eq (BitVec.ofNat 64 err') (0 : BitVec 64) = 1 := by
      rw [hz]
      simp [evalICmp]
    have hstep : LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction S0 =
        .jump { stateAt (cells [("%123", .int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)),
                ("%122", .int 64 (BitVec.ofNat 64 err')),
                ("%121", .int 1 (evalICmp .eq q 0))] env)
          { S0 with mem := mem', next := nxt } with pc := "124", pre := some S0.pc } :=
      step_condbr_true findBlock_120 hcode rfl hbit (by rw [hb1])
    refine ⟨err', mem', _, Path.step trivial hstep (Path.nil _), ?_, hrun, h01, hpost,
      hmem, ?_, hmemS, ?_, ?_, ?_⟩
    · show (Path.nil _).length + 1 ≤ utf8Budget bs.length
      simp [Path.length, utf8Budget]
    · rw [if_pos hz]
    · block_lk
    · block_lk
    · rw [hb1]
      block_lk
  · have hnz : err' = 1 := by
      rcases h01 with h | h
      · exact absurd h hz
      · exact h
    have hb0 : evalICmp .eq (BitVec.ofNat 64 err') (0 : BitVec 64) = 0 := by
      rw [hnz]
      simp [evalICmp]
    have hstep : LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction S0 =
        .jump { stateAt (cells [("%123", .int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)),
                ("%122", .int 64 (BitVec.ofNat 64 err')),
                ("%121", .int 1 (evalICmp .eq q 0))] env)
          { S0 with mem := mem', next := nxt } with pc := "167", pre := some S0.pc } :=
      step_condbr_false findBlock_120 hcode rfl hbit (by rw [hb0])
    refine ⟨err', mem', _, Path.step trivial hstep (Path.nil _), ?_, hrun, h01, hpost,
      hmem, ?_, hmemS, ?_, ?_, ?_⟩
    · show (Path.nil _).length + 1 ≤ utf8Budget bs.length
      simp [Path.length, utf8Budget]
    · rw [if_neg hz]
    · block_lk
    · block_lk
    · rw [hb0]
      block_lk


/-! ### The witness

The three-byte document `"A"` at its own frame (the success arm) and the
three-byte document `0x22 0xFF 0x22` (the refusal arm).  The window predicate is
decided through the fused loop's verdict, which has the unit's zero set
(`fusedVerdict_zero_iff_unit_post`) and is a computation over the window, so no
unit body is run in the proofs below. -/

private def bytesFrom (a : Nat) (vs : List UInt8) : Mem :=
  (List.range vs.length).map (fun j => (a + j, vs.getD j 0))

private def wBs3 : List UInt8 := [0x22, 0x41, 0x22]

private def wUtf8 : List UInt8 := [0x22, 0xFF, 0x22]

private def wAr3 : StageArena wBs3 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def wFr3 : StageFrame Limits.default wBs3 :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := wAr3 }

private def wMem3 : Mem := bytesFrom 1923 (utf8Window wBs3 3 1)

private def wEnv3 : Env :=
  [("%88", Value.int 64 0), ("%1", Value.int 64 (BitVec.ofNat 64 3)),
   ("%70", Value.ptr 1926)]

private def wArU : StageArena wUtf8 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def wFrU : StageFrame Limits.default wUtf8 :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := wArU }

private def wMemU : Mem := bytesFrom 1923 (utf8Window wUtf8 3 1)

private def wEnvU : Env :=
  [("%88", Value.int 64 0), ("%1", Value.int 64 (BitVec.ofNat 64 3)),
   ("%70", Value.ptr 1926)]

/-- The fused loop's verdict is the unit's zero set at this window. -/
private theorem wPrefixTrue : utf8WinPrefix (utf8Window wBs3 3 1) := by
  have h := (fusedVerdict_zero_iff_unit_post wBs3 3 1 false rfl (by decide)).mp
    (by decide : fusedVerdict
      (fusedRun (0x00 :: 0x00 :: 0x00 :: wBs3) false 1 FusedState.init).u8k 3
      (JsonUtf8Spec.klByte wBs3 2) = 0)
  simpa using h

/-- The `0xFF` byte begins no character, so this window is not a prefix. -/
private theorem wPrefixFalse : ¬ utf8WinPrefix (utf8Window wUtf8 3 1) := by
  intro h
  have hf := (fusedVerdict_zero_iff_unit_post wUtf8 3 1 false rfl (by decide)).mpr h
  exact absurd hf (by decide)

/-- **The success arm**: the unit's row at `"A"` exits to `124` with `err' = 0`. -/
private theorem wBs3_success :
    ∃ (err' : Nat) (mem' : Mem) (st : State)
      (p : Path (stageCallsUtf8 wFr3.base wFr3.arena.win) tapeStagingFunction
        (fun _ => True)
        { env := wEnv3, mem := wMem3, next := 0, pc := "120", pre := some "80" } st),
      p.length ≤ utf8Budget wBs3.length ∧
      runFuel utf8Calls (fuelOf (blocksOf wBs3.length)) utf8Function
        { (initState utf8Function
            [.ptr wFr3.arena.win, .int 64 (BitVec.ofNat 64 wBs3.length), .int 32 0]) with
          mem := wMem3 } = some (.ret (some (.int 64 err')) mem') ∧
      (err' = 0 ∨ err' = 1) ∧
      (err' = 0 ↔ utf8WinPrefix (utf8Window wBs3 wBs3.length (blocksOf wBs3.length))) ∧
      mem' = wMem3 ∧
      st.pc = (if err' = 0 then "124" else "167") ∧
      st.mem = wMem3 ∧
      lookupName st.env "%121" = some (.int 1 (evalICmp .eq (0 : BitVec 64) 0)) ∧
      lookupName st.env "%122" = some (.int 64 err') ∧
      lookupName st.env "%123" =
        some (.int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)) ∧
      err' = 0 ∧ st.pc = "124" := by
  obtain ⟨err', mem', st, p, hlen, hrun, h01, hpost, hmem, hpc, hsm, h121, h122, h123⟩ :=
    staging_utf8_call_branch Limits.default wBs3 (fr := wFr3) (mem := wMem3) wEnv3 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have herr : err' = 0 := hpost.mpr wPrefixTrue
  refine ⟨err', mem', st, p, hlen, hrun, h01, hpost, hmem, hpc, hsm, h121, h122, h123,
    herr, ?_⟩
  have htmp := hpc
  rw [if_pos herr] at htmp
  exact htmp

/-- **The refusal arm**: the unit's row at `0x22 0xFF 0x22` exits to `167` with
`err' = 1`. -/
private theorem wUtf8_refusal :
    ∃ (err' : Nat) (mem' : Mem) (st : State)
      (p : Path (stageCallsUtf8 wFrU.base wFrU.arena.win) tapeStagingFunction
        (fun _ => True)
        { env := wEnvU, mem := wMemU, next := 0, pc := "120", pre := some "80" } st),
      p.length ≤ utf8Budget wUtf8.length ∧
      runFuel utf8Calls (fuelOf (blocksOf wUtf8.length)) utf8Function
        { (initState utf8Function
            [.ptr wFrU.arena.win, .int 64 (BitVec.ofNat 64 wUtf8.length), .int 32 0]) with
          mem := wMemU } = some (.ret (some (.int 64 err')) mem') ∧
      (err' = 0 ∨ err' = 1) ∧
      (err' = 0 ↔ utf8WinPrefix (utf8Window wUtf8 wUtf8.length (blocksOf wUtf8.length))) ∧
      mem' = wMemU ∧
      st.pc = (if err' = 0 then "124" else "167") ∧
      st.mem = wMemU ∧
      lookupName st.env "%121" = some (.int 1 (evalICmp .eq (0 : BitVec 64) 0)) ∧
      lookupName st.env "%122" = some (.int 64 err') ∧
      lookupName st.env "%123" =
        some (.int 1 (evalICmp .eq (BitVec.ofNat 64 err') 0)) ∧
      err' = 1 ∧ st.pc = "167" := by
  obtain ⟨err', mem', st, p, hlen, hrun, h01, hpost, hmem, hpc, hsm, h121, h122, h123⟩ :=
    staging_utf8_call_branch Limits.default wUtf8 (fr := wFrU) (mem := wMemU) wEnvU 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have herr0 : ¬ err' = 0 := fun h => wPrefixFalse (hpost.mp h)
  have herr1 : err' = 1 := by
    rcases h01 with h | h
    · exact absurd h herr0
    · exact h
  refine ⟨err', mem', st, p, hlen, hrun, h01, hpost, hmem, hpc, hsm, h121, h122, h123,
    herr1, ?_⟩
  have htmp := hpc
  rw [if_neg herr0] at htmp
  exact htmp

/-! ### Axiom pins -/

#print axioms staging_utf8_call_branch -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageCallsUtf8_utf8 -- expected: [propext, Quot.sound]
#print axioms utf8_unit_run -- expected: [propext, Classical.choice, Quot.sound]
#print axioms denote_120 -- expected: [propext, Quot.sound]
#print axioms findBlock_120 -- expected: [propext]

end LeanLLVM.Refinement.JsonTapeStaging
