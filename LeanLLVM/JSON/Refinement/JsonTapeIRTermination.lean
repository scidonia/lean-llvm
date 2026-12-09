/-
IR termination for the staged, walked and packed native tape.

This module states and proves that three runs reach a completed outcome within
a bound derived from the document (the adapter's is a constant): the staging
IR's gate and block loop, the walk model's state machine, and the adapter's
pinned body.  It also states both loop measures (`stageLoopMeasure` for the
block walk, `walkRank` for the walk machine), the seven sentinel transitions of
the walk machine at the end of the entry stream, and that a JSON refusal, the
arena allocation failure and the walk's out-of-fuel word are distinct.

Six sentinel states, named: `value`, `objFirst`, `objKey`, `expectColon`,
`arrFirst`, `afterValue`.  A seventh declaration (`walk_sentinel_body`) covers
the two body phases `keyBody`/`stringValue`, which halt with the unexpected-end
word at the same sentinel condition.

This module exports no statement the staging rows, the walk's fuel lemmas or
the adapter's result already export; it composes them to a completed `runFuel`
outcome at a named bound.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStagingIR
import LeanLLVM.JSON.Refinement.JsonTapeOutcome
import LeanLLVM.JSON.Refinement.JsonTapeAbiIR
import LeanLLVM.JSON.Refinement.JsonTapeStagingAlignment

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec (blocksOf padded)
open LeanLLVM.Refinement.JsonEntryIR (lit)
open LeanLLVM.Refinement.JsonS1BlocksRefine (step_at execTerm_ret_int64)
open LeanLLVM.Refinement.JsonTapeStaging

namespace LeanLLVM.Refinement

/-! ### The staged return blocks -/

/-- Block `"120"`'s text, as the fixture carries it: an empty body and a zero
return. -/
def stageBlock120 : Block :=
  { name := "120", instrs := [],
    term := .ret (.int 64) (some (JsonEntryIR.lit 64 0)) }

theorem findBlock_stage120 :
    tapeStagingFunction.findBlock "120" = some stageBlock120 := by decide

theorem stageBlock120_instrs : stageBlock120.instrs = [] := rfl

theorem stageBlock120_term :
    stageBlock120.term = .ret (.int 64) (some (JsonEntryIR.lit 64 0)) := rfl

/-- A run of one control step from `pc = "120"` returns the zero word and leaves
the memory. -/
theorem staging_ret_zero (calls : Calls) (s : State) (hpc : s.pc = "120") :
    runFuel calls 1 tapeStagingFunction s = some (.ret (some (.int 64 0)) s.mem) := by
  have hfind : tapeStagingFunction.findBlock s.pc = some stageBlock120 := by
    rw [hpc]
    exact findBlock_stage120
  have hbody : denoteCode calls stageBlock120.instrs s = some s := by
    rw [stageBlock120_instrs]
    exact denoteCode_nil calls s
  have hstep : LeanLLVM.step calls tapeStagingFunction s = execTerm s stageBlock120.term :=
    step_at (f := tapeStagingFunction) (b := stageBlock120) hfind hbody
  have hterm : execTerm s stageBlock120.term = .ret (some (.int 64 0)) s := by
    rw [stageBlock120_term]
    exact execTerm_ret_int64 (by rfl)
  simp [runFuel, hstep, hterm]

/-- Block `"117"`'s text, as the fixture carries it: an empty body and a zero
return. -/
def stageBlock117 : Block :=
  { name := "117", instrs := [],
    term := .ret (.int 64) (some (JsonEntryIR.lit 64 0)) }

theorem findBlock_stage117 :
    tapeStagingFunction.findBlock "117" = some stageBlock117 := by decide

theorem stageBlock117_instrs : stageBlock117.instrs = [] := rfl

theorem stageBlock117_term :
    stageBlock117.term = .ret (.int 64) (some (JsonEntryIR.lit 64 0)) := rfl

/-- A run of one control step from `pc = "117"` returns the zero word and leaves
the memory. -/
theorem staging_ret_zero_empty (calls : Calls) (s : State) (hpc : s.pc = "117") :
    runFuel calls 1 tapeStagingFunction s = some (.ret (some (.int 64 0)) s.mem) := by
  have hfind : tapeStagingFunction.findBlock s.pc = some stageBlock117 := by
    rw [hpc]
    exact findBlock_stage117
  have hbody : denoteCode calls stageBlock117.instrs s = some s := by
    rw [stageBlock117_instrs]
    exact denoteCode_nil calls s
  have hstep : LeanLLVM.step calls tapeStagingFunction s = execTerm s stageBlock117.term :=
    step_at (f := tapeStagingFunction) (b := stageBlock117) hfind hbody
  have hterm : execTerm s stageBlock117.term = .ret (some (.int 64 0)) s := by
    rw [stageBlock117_term]
    exact execTerm_ret_int64 (by rfl)
  simp [runFuel, hstep, hterm]

/-! ### Definitions -/

/-- The staged-document fuel: the landed `stageGateBudget + blocksOf bs.length
+ 2` path bound to `pc = "120"`, plus the return's own step. -/
def stageStagedFuel (bs : List UInt8) : Nat :=
  stageGateBudget + blocksOf bs.length + 3

/-- The empty-document fuel: the landed `stageGateBudget + 2` path bound to
`pc = "117"`, plus the return's own step. -/
def stageEmptyFuel : Nat :=
  stageGateBudget + 3

/-- The block walk's measure: the number of block iterations left after `i`. -/
def stageLoopMeasure (bs : List UInt8) (i : Nat) : Nat :=
  blocksOf bs.length - i

/-- The walk machine's measure: two per unconsumed entry, plus the phase's
weight. -/
def walkRank (ep : List Nat) (ph : Phase) (s : WSt) : Nat :=
  2 * (ep.length - s.k) + fuelRank ph

/-- The ABI's arena-allocation failure word, `status = 5`.  The producer model
never constructs it: it is the fixture's `malloc`-failure arm. -/
def statusAllocation : Nat := 5

/-- The `i64` a refusal returns: the ABI's status word. -/
def statusWord (r : PRefusal) : Value := .int 64 (BitVec.ofNat 64 r.status)

/-- `tape_outcome`'s six words for a refusal: status, reason, found, lit,
offset, count. -/
def refusalHeader (r : PRefusal) : List UInt8 :=
  headerBytes r.status r.reason r.found r.lit r.offset r.count

/-- `stageGate`'s over-long refusal: status 2, reason 0, offset `n`. -/
def inputTooLongRefusal (bs : List UInt8) : PRefusal :=
  { status := statusInputTooLong, reason := 0, offset := bs.length }

/-- `stageGate`'s byte-order-mark refusal: status 1, reason 16, offset 0. -/
def bomRefusal : PRefusal :=
  { status := statusInvalid, reason := rByteOrderMark, offset := 0 }

/-- `stageGate`'s UTF-8 refusal: status 1, reason 7, at the offset the gate
reports. -/
def badUtf8Refusal (offset : Nat) : PRefusal :=
  { status := statusInvalid, reason := rBadUtf8, offset := offset }

/-- The fixture's `malloc`-failure word: status 5, every other word zero. -/
def allocationRefusal : PRefusal :=
  { status := statusAllocation, reason := 0, offset := 0 }

/-- The walk's fuel-zero word, as a `PRefusal`. -/
def fuelRefusal : PRefusal :=
  { status := statusInvalid, reason := 0, offset := 0 }

/-! ### Loop measures -/

theorem stageLoopMeasure_zero (bs : List UInt8) :
    stageLoopMeasure bs 0 = blocksOf bs.length := by
  simp [stageLoopMeasure]

theorem stageLoopMeasure_step (bs : List UInt8) {i : Nat}
    (h : i + 1 ≤ blocksOf bs.length) :
    stageLoopMeasure bs (i + 1) + 1 = stageLoopMeasure bs i := by
  simp only [stageLoopMeasure]
  omega

theorem stageLoopMeasure_strict (bs : List UInt8) {i j : Nat}
    (hij : i < j) (hj : j ≤ blocksOf bs.length) :
    stageLoopMeasure bs j < stageLoopMeasure bs i := by
  simp only [stageLoopMeasure]
  omega

theorem stageLoopMeasure_eq_zero (bs : List UInt8) {i : Nat}
    (h : blocksOf bs.length ≤ i) : stageLoopMeasure bs i = 0 := by
  simp only [stageLoopMeasure]
  omega

theorem stageStagedFuel_eq_loop (bs : List UInt8) :
    stageStagedFuel bs = stageGateBudget + stageLoopMeasure bs 0 + 3 := by
  simp [stageStagedFuel, stageLoopMeasure]

theorem fuelFallback_eq_refused : fuelFallback = .refused fuelRefusal := by
  rfl

/-! ### Staging runs -/

theorem staging_run_terminates (l : Limits) (bs : List UInt8) (s : Staged)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hstage : stage l bs = .ok s)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ M : Mem,
      runFuel (stageCalls fr.base fr.arena.win) (stageStagedFuel bs)
        tapeStagingFunction (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (.int 64 0)) M) := by
  obtain ⟨st, p, hlen, hpc, -⟩ :=
    staging_staged_supply l bs s hpre hstage hn hpos hmax hmaxlt hbase0 halloc hbase
  refine ⟨st.mem, ?_⟩
  have hpath := Path.runFuel p 1
  have hret := staging_ret_zero (stageCalls fr.base fr.arena.win) st hpc
  have hjoin :
      runFuel (stageCalls fr.base fr.arena.win) (p.length + 1) tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (.int 64 0)) st.mem) := by
    rw [hpath, hret]
  exact runFuel_mono_le (n := p.length + 1) (m := stageStagedFuel bs)
    (by unfold stageStagedFuel; omega) hjoin

theorem staging_empty_terminates (l : Limits) (bs : List UInt8) (s : Staged)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hstage : stage l bs = .ok s)
    (hzero : bs.length = 0)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ M : Mem,
      runFuel (stageCalls fr.base fr.arena.win) stageEmptyFuel tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (.int 64 0)) M) := by
  obtain ⟨st, p, hlen, hpc, -⟩ :=
    staging_staged_empty l bs s hpre hstage hzero hbase0 halloc hbase
  refine ⟨st.mem, ?_⟩
  have hpath := Path.runFuel p 1
  have hret := staging_ret_zero_empty (stageCalls fr.base fr.arena.win) st hpc
  have hjoin :
      runFuel (stageCalls fr.base fr.arena.win) (p.length + 1) tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (.int 64 0)) st.mem) := by
    rw [hpath, hret]
  exact runFuel_mono_le (n := p.length + 1) (m := stageEmptyFuel)
    (by unfold stageEmptyFuel; omega) hjoin

theorem staging_refusal_input_too_long (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbslt : bs.length < 2 ^ 64)
    (hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) :
    ∃ M' : Mem,
      runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (statusWord (inputTooLongRefusal bs))) M') ∧
      readBytes M' fr.out 48 = some (refusalHeader (inputTooLongRefusal bs)) := by
  obtain ⟨M', hrun, hhdr, -⟩ :=
    (staging_gate_refusals l bs hpre hmaxlt hbslt).1 hlong
  exact ⟨M', by simpa [statusWord, inputTooLongRefusal, statusInputTooLong] using hrun,
    by simpa [refusalHeader, inputTooLongRefusal, statusInputTooLong] using hhdr⟩

theorem staging_refusal_bom (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbslt : bs.length < 2 ^ 64)
    (hlong : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (h3 : bs.length ≥ 3) (h0 : bs[0]? = some 0xEF)
    (h1 : bs[1]? = some 0xBB) (h2 : bs[2]? = some 0xBF) :
    ∃ M' : Mem,
      runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (statusWord bomRefusal)) M') ∧
      readBytes M' fr.out 48 = some (refusalHeader bomRefusal) := by
  obtain ⟨M', hrun, hhdr, -⟩ :=
    (staging_gate_refusals l bs hpre hmaxlt hbslt).2.1 hlong h3 h0 h1 h2
  exact ⟨M', by simpa [statusWord, bomRefusal, statusInvalid, rByteOrderMark] using hrun,
    by simpa [refusalHeader, bomRefusal, statusInvalid, rByteOrderMark] using hhdr⟩

theorem staging_allocation_terminates (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbslt : bs.length < 2 ^ 64)
    (hlong : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF)) :
    ∃ M' : Mem,
      runFuel (stageCallsNull fr.arena.win) stageGateBudget tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (statusWord allocationRefusal)) M') ∧
      readBytes M' fr.out 48 = some (refusalHeader allocationRefusal) := by
  obtain ⟨M', hrun, hhdr, -⟩ :=
    (staging_gate_refusals l bs hpre hmaxlt hbslt).2.2 hlong hnotBom
  exact ⟨M', by simpa [statusWord, allocationRefusal, statusAllocation] using hrun,
    by simpa [refusalHeader, allocationRefusal, statusAllocation] using hhdr⟩

/-! ### Walk machine -/

theorem walk_sentinel_value (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (s : WSt) (hn : bs.length ≤ n) (hk : ep.length ≤ s.k) :
    step l bs ep xp hi n .value s = .halt (refAt bs rUnexpectedByte n) := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  simp only [step, epAt_of_le hk, atB_of_le hn, scalarStep, keywordOf, refAt,
    IsDigitB, depthLimit]
  rfl

theorem walk_sentinel_objFirst (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (s : WSt) (hn : bs.length ≤ n) (hk : ep.length ≤ s.k) :
    step l bs ep xp hi n .objFirst s = .halt (refAt bs rUnexpectedByte n) := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  simp only [step, epAt_of_le hk, atB_of_le hn, refAt]
  rfl

theorem walk_sentinel_objKey (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (s : WSt) (hn : bs.length ≤ n) (hk : ep.length ≤ s.k) :
    step l bs ep xp hi n .objKey s = .halt (refAt bs rUnexpectedByte n) := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  simp only [step, epAt_of_le hk, atB_of_le hn, refAt]
  rfl

theorem walk_sentinel_expectColon (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (s : WSt) (hn : bs.length ≤ n) (hk : ep.length ≤ s.k) :
    step l bs ep xp hi n .expectColon s = .halt (refAt bs rExpectedColon n) := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  simp only [step, epAt_of_le hk, atB_of_le hn, refAt]
  rfl

theorem walk_sentinel_arrFirst (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (s : WSt) (hn : bs.length ≤ n) (hk : ep.length ≤ s.k) :
    step l bs ep xp hi n .arrFirst s =
      .cont .value ⟨s.k, s.sp, s.frame, s.stk, n, s.out⟩ := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  simp only [step, epAt_of_le hk, atB_of_le hn]
  rfl

set_option linter.unusedVariables false in
theorem walk_sentinel_afterValue (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (s : WSt) (hn : bs.length ≤ n) (hk : ep.length ≤ s.k)
    (hsp : s.sp = 0) :
    step l bs ep xp hi n .afterValue s = .halt (.ok s.out.reverse) := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  have hsp' : sp = 0 := hsp
  subst sp
  simp [step, epAt_of_le hk]

set_option linter.unusedVariables false in
theorem walk_sentinel_body (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (s : WSt) (hn : bs.length ≤ n) (hk : ep.length ≤ s.k) :
    step l bs ep xp hi n .keyBody s =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd,
                        offset := s.p }) ∧
    step l bs ep xp hi n .stringValue s =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd,
                        offset := s.p }) := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  constructor <;>
    simp [step, epAt_of_le hk]

/-- One `walkGo` step at a non-`accept` phase: the fuel decreases by one and the
next state is the step's continuation.  Stated separately so the induction in
`walkGo_succ_fuel_eq` never unfolds a `walkGo` whose phase is a variable. -/
private theorem walkGo_succ_step_eq (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f : Nat) (ph : Phase) (s : WSt) (h : ph ≠ .accept) :
    walkGo l bs ep xp hi n (f + 1) ph s =
      (match step l bs ep xp hi n ph s with
       | .cont ph' s' => walkGo l bs ep xp hi n f ph' s'
       | .halt o => o) := by
  cases ph <;> first | exact absurd rfl h | rfl

theorem walkGo_succ_fuel_eq (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (hn : bs.length ≤ n) :
    ∀ (f : Nat) (ph : Phase) (s : WSt), s.k ≤ ep.length →
      walkRank ep ph s < f →
      walkGo l bs ep xp hi n f ph s = walkGo l bs ep xp hi n (f + 1) ph s := by
  intro f
  induction f with
  | zero =>
      intro ph s hk hrank
      unfold walkRank at hrank
      omega
  | succ f ih =>
      intro ph s hk hrank
      by_cases hacc : ph = .accept
      · subst hacc
        simp [walkGo]
      · rw [walkGo_succ_step_eq l bs ep xp hi n f ph s hacc,
            walkGo_succ_step_eq l bs ep xp hi n (f + 1) ph s hacc]
        cases hstep : step l bs ep xp hi n ph s with
        | cont ph' s' =>
            have hk' := step_k_le l bs ep xp hi n _ _ ph' s' hk hn hstep
            refine ih ph' s' hk' ?_
            have hr := step_rank l bs ep xp hi n _ _ ph' s' hk hn hstep
            unfold walkRank at hrank ⊢
            omega
        | halt o => rfl

theorem walk_fuel_stable (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (hn : bs.length ≤ n) :
    ∀ (f d : Nat) (ph : Phase) (s : WSt), s.k ≤ ep.length →
      walkRank ep ph s < f →
      walkGo l bs ep xp hi n f ph s = walkGo l bs ep xp hi n (f + d) ph s := by
  intro f d
  induction d with
  | zero => intro ph s hk hrank; simp
  | succ d ih =>
      intro ph s hk hrank
      rw [Nat.add_succ, ih ph s hk hrank]
      exact walkGo_succ_fuel_eq l bs ep xp hi n hn (f + d) ph s hk (by omega)

theorem walk_run_fuel_independent (l : Limits) (bs : List UInt8) (st : Staged)
    (d : Nat) :
    walkRun l bs st =
      walkGo l bs st.ep st.xp st.hi bs.length (2 * st.ep.length + 1 + d) .value {} := by
  unfold walkRun
  exact walk_fuel_stable l bs st.ep st.xp st.hi bs.length (Nat.le_refl _)
    (2 * st.ep.length + 1) d .value {} (by simp) (by simp [walkRank, fuelRank])

theorem walk_run_halts (l : Limits) (bs : List UInt8) (st : Staged) (d : Nat) :
    walkGo l bs st.ep st.xp st.hi bs.length (2 * st.ep.length + 1 + d) .value {} ≠
      fuelFallback := by
  rw [← walk_run_fuel_independent l bs st d]
  exact walkRun_ne_fuelFallback l bs st

theorem stage_staged_components (l : Limits) (bs : List UInt8) {s : Staged}
    (hstage : stage l bs = .ok s) :
    s = { ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } := by
  have h' := hstage
  unfold stage at h'
  split at h'
  · cases h'
  · have hEq : ({ ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } :
        Staged) = s := by
      simpa only [Except.ok.injEq] using h'
    exact hEq.symm

theorem entryPositions_len_le (bs : List UInt8) :
    (entryPositions bs).length ≤ bs.length := by
  rw [entryPositions_eq_filter]
  simpa using List.length_filter_le (entryAt bs) (List.range bs.length)

theorem walk_fuel_input_bound (l : Limits) (bs : List UInt8) {s : Staged}
    (hstage : stage l bs = .ok s) :
    2 * s.ep.length + 1 ≤ 2 * bs.length + 1 := by
  rw [stage_staged_components l bs hstage]
  change 2 * (entryPositions bs).length + 1 ≤ 2 * bs.length + 1
  have := entryPositions_len_le bs
  omega

/-! ### Non-triviality witnesses -/

private def wBs : List UInt8 := [0x22, 0x41, 0x22]     -- "A"
private def bBs : List UInt8 := [0xEF, 0xBB, 0xBF]     -- the byte-order mark

private def bytesFrom (a : Nat) (vs : List UInt8) : Mem :=
  (List.range vs.length).map (fun j => (a + j, vs.getD j 0))

private def zerosFrom (a n : Nat) : Mem :=
  (List.range n).map (fun j => (a + j, (0 : UInt8)))

private def wAr : StageArena wBs 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

private def wFr (l : Limits) : StageFrame l wBs :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := wAr }

private def wMem : Mem :=
  bytesFrom 1926 (padded wBs) ++ zerosFrom 1024 1065 ++ bytesFrom 64 wBs ++
    zerosFrom 4096 48 ++ zerosFrom 8192 8 ++ zerosFrom 8312 24 ++ zerosFrom 8384 16

private theorem wPre (l : Limits) : StagePre (wFr l) wMem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [wFr]; decide
  · simp only [wFr]; decide
  · simp only [wFr, StageFrame.xcount]; decide
  · simp only [wFr, StageFrame.xcarry]; decide
  · simp only [wFr, StageFrame.carry]; decide
  · simp only [wFr, RegionsApart]; decide
  · simp only [wFr, RegionsApart]; decide
  · simp only [wFr, RegionsApart]; decide
  · simp only [wFr, RegionsApart]; decide
  · simp only [wFr, RegionsApart]; decide
  · simp only [wFr, RegionsApart]; decide
  · simp only [wFr]
    exact ⟨List.replicate 902 0 ++ padded wBs ++ List.replicate 99 0, by decide⟩

private def bAr : StageArena bBs 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

private def bFr (l : Limits) : StageFrame l bBs :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := bAr }

private def bMem : Mem :=
  bytesFrom 1926 (padded bBs) ++ zerosFrom 1024 1065 ++ bytesFrom 64 bBs ++
    zerosFrom 4096 48 ++ zerosFrom 8192 8 ++ zerosFrom 8312 24 ++ zerosFrom 8384 16

private theorem bPre (l : Limits) : StagePre (bFr l) bMem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bFr]; decide
  · simp only [bFr]; decide
  · simp only [bFr, StageFrame.xcount]; decide
  · simp only [bFr, StageFrame.xcarry]; decide
  · simp only [bFr, StageFrame.carry]; decide
  · simp only [bFr, RegionsApart]; decide
  · simp only [bFr, RegionsApart]; decide
  · simp only [bFr, RegionsApart]; decide
  · simp only [bFr, RegionsApart]; decide
  · simp only [bFr, RegionsApart]; decide
  · simp only [bFr, RegionsApart]; decide
  · simp only [bFr]
    exact ⟨List.replicate 902 0 ++ padded bBs ++ List.replicate 99 0, by decide⟩

private def eCapped : Limits :=
  { maxInput := 0, maxDepth := 128, maxTokens := 1048576 }

private def eAr : StageArena ([] : List UInt8) 1000 :=
  let ep := align16 (1000 + 15)
  let xp := align16 (1000 + 15 + 4 * epWordsOf ([] : List UInt8))
  let scratch := xp + 4 * xpWordsOf ([] : List UInt8)
  let window := scratch + scratchBytesOf ([] : List UInt8)
  let win := window + 3
  { ep := ep, xp := xp, scratch := scratch, window := window, win := win,
    hEp := rfl, hXp := rfl, hScratch := rfl, hWindow := rfl, hWin := rfl }

private def eFr (l : Limits) : StageFrame l [] :=
  { data := 0, recv := 0, cap := 0, out := 1, base := 1000, alloc := 64, arena := eAr }

private def eMem : Mem :=
  zerosFrom 1 48 ++ zerosFrom 64 296 ++ zerosFrom 1000 547

private theorem ePre (l : Limits) : StagePre (eFr l) eMem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eFr]; decide
  · simp only [eFr]; decide
  · simp only [eFr, StageFrame.xcount]; decide
  · simp only [eFr, StageFrame.xcarry]; decide
  · simp only [eFr, StageFrame.carry]; decide
  · simp only [eFr, RegionsApart]; decide
  · simp only [eFr, RegionsApart]; decide
  · simp only [eFr, RegionsApart]; decide
  · simp only [eFr, RegionsApart]; decide
  · simp only [eFr, RegionsApart]; decide
  · simp only [eFr, RegionsApart]; decide
  · simp only [eFr]
    exact ⟨List.replicate 547 0, by decide⟩

private theorem w_stage :
    stage Limits.default wBs =
      .ok { ep := entryPositions wBs, xp := stagedEscapes wBs, hi := anyHi wBs } := by
  have hg : stageGate Limits.default wBs = .ok () := by decide
  simp only [stage, hg]

private theorem e_stage :
    stage Limits.default [] =
      .ok { ep := entryPositions [], xp := stagedEscapes [], hi := anyHi [] } := by
  have hg : stageGate Limits.default [] = .ok () := by decide
  simp only [stage, hg]

/-! ### Witnesses -/

example : stageStagedFuel [0x22, 0x41, 0x22] = 12 := by decide

example : stageEmptyFuel = 11 := by decide

example : stageLoopMeasure [0x22, 0x41, 0x22] 0 = 1 := by decide

example : walkRank [] .value {} = 0 := by decide

example : statusAllocation = 5 := rfl

example : statusWord bomRefusal = .int 64 1 := by decide

example : refusalHeader bomRefusal = headerBytes 1 16 0 0 0 0 := rfl

example : (inputTooLongRefusal [0x31]).status = 2 := by decide

example : bomRefusal.reason = 16 := by decide

example : (badUtf8Refusal 0).reason = 7 := by decide

example : allocationRefusal.status = 5 := by decide

example : fuelRefusal.reason = 0 := rfl

example : stageLoopMeasure [0x22, 0x41, 0x22] 0 = blocksOf [0x22, 0x41, 0x22].length :=
  stageLoopMeasure_zero [0x22, 0x41, 0x22]

example : stageLoopMeasure [0x22, 0x41, 0x22] 1 + 1 =
    stageLoopMeasure [0x22, 0x41, 0x22] 0 := by decide

example : stageLoopMeasure [0x22, 0x41, 0x22] 1 <
    stageLoopMeasure [0x22, 0x41, 0x22] 0 := by decide

example : stageLoopMeasure [0x22, 0x41, 0x22] 1 = 0 := by decide

example : stageStagedFuel wBs = stageGateBudget + stageLoopMeasure wBs 0 + 3 := by
  decide

example : fuelFallback = .refused { status := 1, reason := 0, offset := 0 } := rfl

example : ∃ M, runFuel (stageCalls (wFr Limits.default).base (wFr Limits.default).arena.win)
    (stageStagedFuel wBs) tapeStagingFunction
    (EntryState tapeStagingFunction (wFr Limits.default).args wMem (wFr Limits.default).alloc) =
    some (.ret (some (.int 64 0)) M) :=
  staging_run_terminates Limits.default wBs _ (wPre Limits.default) w_stage
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example : ∃ M, runFuel (stageCalls (eFr Limits.default).base (eFr Limits.default).arena.win)
    stageEmptyFuel tapeStagingFunction
    (EntryState tapeStagingFunction (eFr Limits.default).args eMem (eFr Limits.default).alloc) =
    some (.ret (some (.int 64 0)) M) :=
  staging_empty_terminates Limits.default [] _ (ePre Limits.default) e_stage
    (by decide) (by decide) (by decide) (by decide)

example : ∃ M', runFuel (stageCalls (wFr eCapped).base (wFr eCapped).arena.win)
    stageGateBudget tapeStagingFunction
    (EntryState tapeStagingFunction (wFr eCapped).args wMem (wFr eCapped).alloc) =
    some (.ret (some (statusWord (inputTooLongRefusal wBs))) M') ∧
    readBytes M' (wFr eCapped).out 48 =
      some (refusalHeader (inputTooLongRefusal wBs)) :=
  staging_refusal_input_too_long eCapped wBs (wPre eCapped) (by decide) (by decide)
    (Or.inl (by decide))

example : ∃ M', runFuel (stageCalls (bFr Limits.default).base (bFr Limits.default).arena.win)
    stageGateBudget tapeStagingFunction
    (EntryState tapeStagingFunction (bFr Limits.default).args bMem (bFr Limits.default).alloc) =
    some (.ret (some (statusWord bomRefusal)) M') ∧
    readBytes M' (bFr Limits.default).out 48 = some (refusalHeader bomRefusal) :=
  staging_refusal_bom Limits.default bBs (bPre Limits.default) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : ∃ M', runFuel (stageCallsNull (eFr Limits.default).arena.win)
    stageGateBudget tapeStagingFunction
    (EntryState tapeStagingFunction (eFr Limits.default).args eMem (eFr Limits.default).alloc) =
    some (.ret (some (statusWord allocationRefusal)) M') ∧
    readBytes M' (eFr Limits.default).out 48 = some (refusalHeader allocationRefusal) :=
  staging_allocation_terminates Limits.default [] (ePre Limits.default) (by decide)
    (by decide) (by decide) (by decide)

example : step Limits.default [] [] [] false 0 .value {} =
    .halt (refAt [] rUnexpectedByte 0) :=
  walk_sentinel_value Limits.default [] [] [] false 0 {} (by decide) (by decide)

example : step Limits.default [] [] [] false 0 .objFirst {} =
    .halt (refAt [] rUnexpectedByte 0) :=
  walk_sentinel_objFirst Limits.default [] [] [] false 0 {} (by decide) (by decide)

example : step Limits.default [] [] [] false 0 .objKey {} =
    .halt (refAt [] rUnexpectedByte 0) :=
  walk_sentinel_objKey Limits.default [] [] [] false 0 {} (by decide) (by decide)

example : step Limits.default [] [] [] false 0 .expectColon {} =
    .halt (refAt [] rExpectedColon 0) :=
  walk_sentinel_expectColon Limits.default [] [] [] false 0 {} (by decide) (by decide)

example : step Limits.default [] [] [] false 0 .arrFirst {} =
    .cont .value { k := 0, sp := 0, frame := 0, stk := [], p := 0, out := [] } :=
  walk_sentinel_arrFirst Limits.default [] [] [] false 0 {} (by decide) (by decide)

example : step Limits.default [] [] [] false 0 .afterValue {} = .halt (.ok []) :=
  walk_sentinel_afterValue Limits.default [] [] [] false 0 {} (by decide) (by decide) (by decide)

example : step Limits.default [] [] [] false 0 .keyBody {} =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := 0 }) ∧
    step Limits.default [] [] [] false 0 .stringValue {} =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := 0 }) :=
  walk_sentinel_body Limits.default [] [] [] false 0 {} (by decide) (by decide)

example : walkGo Limits.default [] [] [] false 0 1 .value {} =
    walkGo Limits.default [] [] [] false 0 2 .value {} :=
  walkGo_succ_fuel_eq Limits.default [] [] [] false 0 (by decide) 1 .value {}
    (by decide) (by decide)

example : walkGo Limits.default [] [] [] false 0 1 .value {} =
    walkGo Limits.default [] [] [] false 0 (1 + 4) .value {} :=
  walk_fuel_stable Limits.default [] [] [] false 0 (by decide) 1 4 .value {}
    (by decide) (by decide)

example : walkRun Limits.default [] ⟨[], [], false⟩ =
    walkGo Limits.default [] [] [] false 0 1 .value {} :=
  walk_run_fuel_independent Limits.default [] ⟨[], [], false⟩ 0

example : walkGo Limits.default [] [] [] false 0 1 .value {} ≠ fuelFallback :=
  walk_run_halts Limits.default [] ⟨[], [], false⟩ 0

example : (entryPositions [0x22, 0x41, 0x22]).length ≤ 3 := by decide

example : 2 * (entryPositions wBs).length + 1 ≤ 2 * wBs.length + 1 :=
  walk_fuel_input_bound Limits.default wBs w_stage

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.Refinement.stageStagedFuel' does not depend on any axioms -/
#guard_msgs in
#print axioms stageStagedFuel
/-- info: 'LeanLLVM.Refinement.stageEmptyFuel' does not depend on any axioms -/
#guard_msgs in
#print axioms stageEmptyFuel
/-- info: 'LeanLLVM.Refinement.stageLoopMeasure' does not depend on any axioms -/
#guard_msgs in
#print axioms stageLoopMeasure
/-- info: 'LeanLLVM.Refinement.walkRank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkRank
/-- info: 'LeanLLVM.Refinement.statusAllocation' does not depend on any axioms -/
#guard_msgs in
#print axioms statusAllocation
/-- info: 'LeanLLVM.Refinement.statusWord' does not depend on any axioms -/
#guard_msgs in
#print axioms statusWord
/-- info: 'LeanLLVM.Refinement.refusalHeader' does not depend on any axioms -/
#guard_msgs in
#print axioms refusalHeader
/-- info: 'LeanLLVM.Refinement.inputTooLongRefusal' does not depend on any axioms -/
#guard_msgs in
#print axioms inputTooLongRefusal
/-- info: 'LeanLLVM.Refinement.bomRefusal' does not depend on any axioms -/
#guard_msgs in
#print axioms bomRefusal
/-- info: 'LeanLLVM.Refinement.badUtf8Refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms badUtf8Refusal
/-- info: 'LeanLLVM.Refinement.allocationRefusal' does not depend on any axioms -/
#guard_msgs in
#print axioms allocationRefusal
/-- info: 'LeanLLVM.Refinement.fuelRefusal' does not depend on any axioms -/
#guard_msgs in
#print axioms fuelRefusal
/-- info: 'LeanLLVM.Refinement.stageLoopMeasure_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms stageLoopMeasure_zero
/-- info: 'LeanLLVM.Refinement.stageLoopMeasure_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageLoopMeasure_step
/-- info: 'LeanLLVM.Refinement.stageLoopMeasure_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageLoopMeasure_strict
/-- info: 'LeanLLVM.Refinement.stageLoopMeasure_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageLoopMeasure_eq_zero
/-- info: 'LeanLLVM.Refinement.stageStagedFuel_eq_loop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms stageStagedFuel_eq_loop
/-- info: 'LeanLLVM.Refinement.fuelFallback_eq_refused' does not depend on any axioms -/
#guard_msgs in
#print axioms fuelFallback_eq_refused
/-- info: 'LeanLLVM.Refinement.staging_run_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staging_run_terminates
/-- info: 'LeanLLVM.Refinement.staging_empty_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staging_empty_terminates
/-- info: 'LeanLLVM.Refinement.staging_refusal_input_too_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staging_refusal_input_too_long
/-- info: 'LeanLLVM.Refinement.staging_refusal_bom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staging_refusal_bom
/-- info: 'LeanLLVM.Refinement.staging_allocation_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staging_allocation_terminates
/-- info: 'LeanLLVM.Refinement.walk_sentinel_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walk_sentinel_value
/-- info: 'LeanLLVM.Refinement.walk_sentinel_objFirst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walk_sentinel_objFirst
/-- info: 'LeanLLVM.Refinement.walk_sentinel_objKey' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walk_sentinel_objKey
/-- info: 'LeanLLVM.Refinement.walk_sentinel_expectColon' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walk_sentinel_expectColon
/-- info: 'LeanLLVM.Refinement.walk_sentinel_arrFirst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walk_sentinel_arrFirst
/-- info: 'LeanLLVM.Refinement.walk_sentinel_afterValue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walk_sentinel_afterValue
/-- info: 'LeanLLVM.Refinement.walk_sentinel_body' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walk_sentinel_body
/-- info: 'LeanLLVM.Refinement.walkGo_succ_fuel_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkGo_succ_fuel_eq
/-- info: 'LeanLLVM.Refinement.walk_fuel_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walk_fuel_stable
/-- info: 'LeanLLVM.Refinement.walk_run_fuel_independent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walk_run_fuel_independent
/-- info: 'LeanLLVM.Refinement.walk_run_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walk_run_halts
/-- info: 'LeanLLVM.Refinement.stage_staged_components' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stage_staged_components
/-- info: 'LeanLLVM.Refinement.entryPositions_len_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entryPositions_len_le
/-- info: 'LeanLLVM.Refinement.walk_fuel_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_fuel_input_bound
/-- info: '_private.LeanLLVM.JSON.Refinement.JsonTapeIRTermination.0.LeanLLVM.Refinement.wPre' depends on axioms: [propext] -/
#guard_msgs in
#print axioms wPre
/-- info: '_private.LeanLLVM.JSON.Refinement.JsonTapeIRTermination.0.LeanLLVM.Refinement.bPre' depends on axioms: [propext] -/
#guard_msgs in
#print axioms bPre
/-- info: '_private.LeanLLVM.JSON.Refinement.JsonTapeIRTermination.0.LeanLLVM.Refinement.ePre' does not depend on any axioms -/
#guard_msgs in
#print axioms ePre
/-- info: '_private.LeanLLVM.JSON.Refinement.JsonTapeIRTermination.0.LeanLLVM.Refinement.w_stage' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms w_stage
/-- info: '_private.LeanLLVM.JSON.Refinement.JsonTapeIRTermination.0.LeanLLVM.Refinement.e_stage' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms e_stage

end LeanLLVM.Refinement

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement

theorem adapter_accept_terminates (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 : Nat)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hmaxlt : maxInput < 2 ^ 64) (hptr : inPtr < 2 ^ 64)
    (hmax : n ≤ maxInput) (hbound : n ≤ 2 ^ 30 - 1)
    (hP : AbiProducerFits P n) :
    ∃ (m' : Mem) (p : Nat),
      AbiAcceptResult P m inPtr n maxInput maxDepth maxTokens a0 m' p ∧
      ∀ d : Nat,
        runFuel (abiCalls P) (64 + d) abiBody
          (abiState inPtr maxInput maxDepth maxTokens m a0) =
          some (.ret (some (.ptr p)) m') := by
  obtain ⟨m', p, h⟩ :=
    abi_accept_run P m inPtr n maxInput maxDepth maxTokens a0 hIn hframe hn hmaxlt hptr
      hmax hbound hP
  exact ⟨m', p, h, fun d => runFuel_mono_le (by omega) h.run⟩

theorem adapter_refusal_terminates (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 : Nat)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hmaxlt : maxInput < 2 ^ 64) (hptr : inPtr < 2 ^ 64)
    (hrefuse : maxInput < n ∨ 2 ^ 30 - 1 < n) :
    ∃ (m' : Mem) (p : Nat),
      AbiRefusalResult P m inPtr n maxInput maxDepth maxTokens a0 m' p ∧
      ∀ d : Nat,
        runFuel (abiCalls P) (64 + d) abiBody
          (abiState inPtr maxInput maxDepth maxTokens m a0) =
          some (.ret (some (.ptr p)) m') := by
  obtain ⟨m', p, h⟩ :=
    abi_refusal_run P m inPtr n maxInput maxDepth maxTokens a0 hIn hframe hn hmaxlt hptr
      hrefuse
  exact ⟨m', p, h, fun d => runFuel_mono_le (by omega) h.run⟩

theorem adapter_accept_trace (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 : Nat) (m' : Mem) (p : Nat)
    (h : AbiAcceptResult P m inPtr n maxInput maxDepth maxTokens a0 m' p) :
    (pcs (abiCalls P) 64 abiBody
        (abiState inPtr maxInput maxDepth maxTokens m a0)).length = 14 ∧
      14 ≤ 64 := by
  rw [h.pcs_eq]
  decide

theorem adapter_refusal_trace (P : AbiProducer) (m : Mem)
    (inPtr n maxInput maxDepth maxTokens a0 : Nat) (m' : Mem) (p : Nat)
    (h : AbiRefusalResult P m inPtr n maxInput maxDepth maxTokens a0 m' p) :
    (pcs (abiCalls P) 64 abiBody
        (abiState inPtr maxInput maxDepth maxTokens m a0)).length = 8 ∧
      8 ≤ 64 := by
  rw [h.pcs_eq]
  decide

/-! ### Witnesses -/

example : ∃ (m' : Mem) (p : Nat),
    AbiAcceptResult abiWitnessProducer
      (abiWitnessInput 0x1000 3 4 [0x31, 0x32, 0x33]) 0x1000 3 16 4 8 0x2000 m' p ∧
    ∀ d : Nat,
      runFuel (abiCalls abiWitnessProducer) (64 + d) abiBody
        (abiState 0x1000 16 4 8 (abiWitnessInput 0x1000 3 4 [0x31, 0x32, 0x33]) 0x2000) =
        some (.ret (some (.ptr p)) m') :=
  adapter_accept_terminates abiWitnessProducer _ 0x1000 3 16 4 8 0x2000
    abiWitnessInputOk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) abiWitnessProducerOk

example : ∃ (m' : Mem) (p : Nat),
    AbiRefusalResult abiWitnessProducer
      (abiWitnessInput 0x1000 5 6 [0x31, 0x32, 0x33, 0x34, 0x35]) 0x1000 5 4 4 8 0x2000 m' p ∧
    ∀ d : Nat,
      runFuel (abiCalls abiWitnessProducer) (64 + d) abiBody
        (abiState 0x1000 4 4 8
          (abiWitnessInput 0x1000 5 6 [0x31, 0x32, 0x33, 0x34, 0x35]) 0x2000) =
        some (.ret (some (.ptr p)) m') :=
  adapter_refusal_terminates abiWitnessProducer _ 0x1000 5 4 4 8 0x2000
    abiWitnessInput5Ok (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

example : (pcs (abiCalls abiWitnessProducer) 64 abiBody
      (abiState 0x1000 16 4 8
        (abiWitnessInput 0x1000 3 4 [0x31, 0x32, 0x33]) 0x2000)).length = 14 ∧
    14 ≤ 64 := by
  obtain ⟨m', p, h⟩ :=
    adapter_accept_terminates abiWitnessProducer _ 0x1000 3 16 4 8 0x2000
      abiWitnessInputOk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) abiWitnessProducerOk
  exact adapter_accept_trace _ _ _ _ _ _ _ _ m' p h.1

example : (pcs (abiCalls abiWitnessProducer) 64 abiBody
      (abiState 0x1000 4 4 8
        (abiWitnessInput 0x1000 5 6 [0x31, 0x32, 0x33, 0x34, 0x35]) 0x2000)).length = 8 ∧
    8 ≤ 64 := by
  obtain ⟨m', p, h⟩ :=
    adapter_refusal_terminates abiWitnessProducer _ 0x1000 5 4 4 8 0x2000
      abiWitnessInput5Ok (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  exact adapter_refusal_trace _ _ _ _ _ _ _ _ m' p h.1

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.JSON.Refinement.adapter_accept_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adapter_accept_terminates
/-- info: 'LeanLLVM.JSON.Refinement.adapter_refusal_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adapter_refusal_terminates
/-- info: 'LeanLLVM.JSON.Refinement.adapter_accept_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms adapter_accept_trace
/-- info: 'LeanLLVM.JSON.Refinement.adapter_refusal_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms adapter_refusal_trace

end LeanLLVM.JSON.Refinement

namespace LeanLLVM.Refinement

theorem outcome_words_distinct (bs : List UInt8) :
    inputTooLongRefusal bs ≠ bomRefusal ∧
    inputTooLongRefusal bs ≠ badUtf8Refusal 0 ∧
    inputTooLongRefusal bs ≠ allocationRefusal ∧
    inputTooLongRefusal bs ≠ fuelRefusal ∧
    bomRefusal ≠ badUtf8Refusal 0 ∧
    bomRefusal ≠ allocationRefusal ∧
    bomRefusal ≠ fuelRefusal ∧
    badUtf8Refusal 0 ≠ allocationRefusal ∧
    badUtf8Refusal 0 ≠ fuelRefusal ∧
    allocationRefusal ≠ fuelRefusal ∧
    statusOk ≠ statusInputTooLong ∧
    statusOk ≠ statusInvalid ∧
    statusOk ≠ statusAllocation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hs := congrArg PRefusal.status h
    simp only [inputTooLongRefusal, bomRefusal, statusInputTooLong, statusInvalid] at hs
    omega
  · intro h
    have hs := congrArg PRefusal.status h
    simp only [inputTooLongRefusal, badUtf8Refusal, statusInputTooLong, statusInvalid] at hs
    omega
  · intro h
    have hs := congrArg PRefusal.status h
    simp only [inputTooLongRefusal, allocationRefusal, statusInputTooLong, statusAllocation] at hs
    omega
  · intro h
    have hs := congrArg PRefusal.status h
    simp only [inputTooLongRefusal, fuelRefusal, statusInputTooLong, statusInvalid] at hs
    omega
  all_goals decide

theorem outcome_headers_distinct (bs : List UInt8) :
    refusalHeader (inputTooLongRefusal bs) ≠ refusalHeader bomRefusal ∧
    refusalHeader (inputTooLongRefusal bs) ≠ refusalHeader (badUtf8Refusal 0) ∧
    refusalHeader (inputTooLongRefusal bs) ≠ refusalHeader allocationRefusal ∧
    refusalHeader (inputTooLongRefusal bs) ≠ refusalHeader fuelRefusal ∧
    refusalHeader bomRefusal ≠ refusalHeader (badUtf8Refusal 0) ∧
    refusalHeader bomRefusal ≠ refusalHeader allocationRefusal ∧
    refusalHeader bomRefusal ≠ refusalHeader fuelRefusal ∧
    refusalHeader (badUtf8Refusal 0) ≠ refusalHeader allocationRefusal ∧
    refusalHeader (badUtf8Refusal 0) ≠ refusalHeader fuelRefusal ∧
    refusalHeader allocationRefusal ≠ refusalHeader fuelRefusal := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp only [refusalHeader, inputTooLongRefusal, bomRefusal, headerBytes, wordBytes,
      natToBytes, List.cons_append, List.nil_append] at h
    injection h with hhead _
    exact absurd hhead (by decide)
  · intro h
    simp only [refusalHeader, inputTooLongRefusal, badUtf8Refusal, headerBytes, wordBytes,
      natToBytes, List.cons_append, List.nil_append] at h
    injection h with hhead _
    exact absurd hhead (by decide)
  · intro h
    simp only [refusalHeader, inputTooLongRefusal, allocationRefusal, headerBytes, wordBytes,
      natToBytes, List.cons_append, List.nil_append] at h
    injection h with hhead _
    exact absurd hhead (by decide)
  · intro h
    simp only [refusalHeader, inputTooLongRefusal, fuelRefusal, headerBytes, wordBytes,
      natToBytes, List.cons_append, List.nil_append] at h
    injection h with hhead _
    exact absurd hhead (by decide)
  all_goals decide

/-! ### Witnesses -/

example :
    inputTooLongRefusal [0x22, 0x41, 0x22] ≠ bomRefusal ∧
    inputTooLongRefusal [0x22, 0x41, 0x22] ≠ badUtf8Refusal 0 ∧
    inputTooLongRefusal [0x22, 0x41, 0x22] ≠ allocationRefusal ∧
    inputTooLongRefusal [0x22, 0x41, 0x22] ≠ fuelRefusal ∧
    bomRefusal ≠ badUtf8Refusal 0 ∧
    bomRefusal ≠ allocationRefusal ∧
    bomRefusal ≠ fuelRefusal ∧
    badUtf8Refusal 0 ≠ allocationRefusal ∧
    badUtf8Refusal 0 ≠ fuelRefusal ∧
    allocationRefusal ≠ fuelRefusal ∧
    statusOk ≠ statusInputTooLong ∧
    statusOk ≠ statusInvalid ∧
    statusOk ≠ statusAllocation :=
  outcome_words_distinct [0x22, 0x41, 0x22]

example :
    refusalHeader (inputTooLongRefusal [0x22, 0x41, 0x22]) ≠ refusalHeader bomRefusal ∧
    refusalHeader (inputTooLongRefusal [0x22, 0x41, 0x22]) ≠
      refusalHeader (badUtf8Refusal 0) ∧
    refusalHeader (inputTooLongRefusal [0x22, 0x41, 0x22]) ≠ refusalHeader allocationRefusal ∧
    refusalHeader (inputTooLongRefusal [0x22, 0x41, 0x22]) ≠ refusalHeader fuelRefusal ∧
    refusalHeader bomRefusal ≠ refusalHeader (badUtf8Refusal 0) ∧
    refusalHeader bomRefusal ≠ refusalHeader allocationRefusal ∧
    refusalHeader bomRefusal ≠ refusalHeader fuelRefusal ∧
    refusalHeader (badUtf8Refusal 0) ≠ refusalHeader allocationRefusal ∧
    refusalHeader (badUtf8Refusal 0) ≠ refusalHeader fuelRefusal ∧
    refusalHeader allocationRefusal ≠ refusalHeader fuelRefusal :=
  outcome_headers_distinct [0x22, 0x41, 0x22]

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.Refinement.outcome_words_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms outcome_words_distinct
/-- info: 'LeanLLVM.Refinement.outcome_headers_distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms outcome_headers_distinct

end LeanLLVM.Refinement
