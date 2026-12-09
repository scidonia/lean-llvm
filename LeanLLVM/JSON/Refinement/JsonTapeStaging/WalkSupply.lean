/-
The staging walk's supply row.

This module proves `staging_walk_supply`, the walk's supply row of the staging
slice, by composing the landed document gate invocation with the landed block
walk assembly from `GateRun.lean` and `LoopWalk.lean`.
-/

import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeStaging.GateRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopWalk

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec

/-- What the staging run hands the walk: the staged streams, the escape count,
and the twelve argument cells the call site leaves in the caller's environment. -/
structure WalkEntrySupply (l : Limits) (bs : List UInt8) (fr : StageFrame l bs)
    (st : State) : Prop where
  staged : WalkStaged fr st.mem
  count : readBytes st.mem fr.xcount 8 = some (wordBytes 8 (kEscapePositions bs).length)
  data0 : lookupName st.env "%0" = some (.ptr fr.data)
  win : lookupName st.env "%70" = some (.ptr fr.arena.win)
  n : lookupName st.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))
  ep : lookupName st.env "%60" = some (.ptr fr.arena.ep)
  epLen : lookupName st.env "%111" =
    some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))
  xp : lookupName st.env "%64" = some (.ptr fr.arena.xp)
  scratch : lookupName st.env "%67" = some (.ptr fr.arena.scratch)
  scratchBytes : lookupName st.env "%47" =
    some (.int 64 (BitVec.ofNat 64 (bs.length + 64)))
  slot80 : lookupName st.env "%11" = some (.ptr (fr.alloc + 80))
  slot216 : lookupName st.env "%17" = some (.ptr (fr.alloc + 216))
  slot104 : lookupName st.env "%12" = some (.ptr (fr.alloc + 104))

/-! ### The document gate's byte-order-mark check -/

/-- Staging succeeds only after the gate. -/
private theorem stage_ok_gate (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : stageGate l bs = .ok () := by
  unfold stage at h
  split at h
  · cases h
  · rename_i u hu
    rw [hu]

/-- The gate's byte-order-mark check, inverted. -/
private theorem stageGate_ok_not_bom (l : Limits) (bs : List UInt8)
    (h : stageGate l bs = .ok ()) :
    ¬ ((decide (bs.length ≥ 3) && decide (bs[0]? = some 0xEF) &&
        decide (bs[1]? = some 0xBB) && decide (bs[2]? = some 0xBF)) = true) := by
  unfold stageGate at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      · exact hc

/-- A document the gate refuses for its byte-order mark is not staged. -/
private theorem stage_ok_not_bom {l : Limits} {bs : List UInt8}
    (hstage : ∃ s : Staged, stage l bs = .ok s) :
    ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF) := by
  intro hb
  obtain ⟨s, hs⟩ := hstage
  have hbom := stageGate_ok_not_bom l bs (stage_ok_gate l bs s hs)
  apply hbom
  obtain ⟨h3, h0, h1, h2⟩ := hb
  rw [decide_eq_true h3, decide_eq_true h0, decide_eq_true h1, decide_eq_true h2]
  rfl

theorem staging_walk_supply (l : Limits) (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hstage : ∃ s : Staged, stage l bs = .ok s)
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      WalkStaged fr st.mem ∧
      lookupName st.env "%0"   = some (.ptr fr.data) ∧
      lookupName st.env "%70"  = some (.ptr fr.arena.win) ∧
      lookupName st.env "%1"   = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName st.env "%60"  = some (.ptr fr.arena.ep) ∧
      lookupName st.env "%111" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      lookupName st.env "%64"  = some (.ptr fr.arena.xp) ∧
      readBytes st.mem fr.xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
      lookupName st.env "%67"  = some (.ptr fr.arena.scratch) ∧
      lookupName st.env "%47"  = some (.int 64 (BitVec.ofNat 64 (bs.length + 64))) ∧
      lookupName st.env "%11"  = some (.ptr (fr.alloc + 80)) ∧
      lookupName st.env "%17"  = some (.ptr (fr.alloc + 216)) ∧
      lookupName st.env "%12"  = some (.ptr (fr.alloc + 104)) := by
  have hnotBom := stage_ok_not_bom hstage
  obtain ⟨memg, envg, hhead, pg, hpg⟩ :=
    stageGate_run_head (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0
      halloc hbase
  have hsep := stageWalk_separated_of_pre bs fr mem hpre hbase0 hbase
  obtain ⟨st, pw, hpw, hpc, hnext, hwalk, hxc, h111, h0, h70, h1, h60, h64, h67, h47,
    h11, h17, h12⟩ :=
    stageWalk_run_head bs fr memg envg hhead hpos hn hsep
  refine ⟨st, Path.append pg pw, ?_, hpc, hwalk, h0, h70, h1, h60, h111, h64, hxc, h67,
    h47, h11, h17, h12⟩
  rw [Path.length_append]
  omega

/-! ### The witness

The row is inhabited: the three-byte document `"A"` at its own frame, with the
arena present and the five header reads in their own runs, satisfies `StagePre`
and stages. -/

private def wBs : List UInt8 := [0x22, 0x41, 0x22]

private def bytesFrom (a : Nat) (vs : List UInt8) : Mem :=
  (List.range vs.length).map (fun j => (a + j, vs.getD j 0))

private def zerosFrom (a n : Nat) : Mem :=
  (List.range n).map (fun j => (a + j, (0 : UInt8)))

private def wAr : StageArena wBs 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

private def wFr : StageFrame Limits.default wBs :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := wAr }

private def wMem : Mem :=
  bytesFrom 1926 (padded wBs) ++ zerosFrom 1024 1065 ++ bytesFrom 64 wBs ++
    zerosFrom 4096 48 ++ zerosFrom 8192 8 ++ zerosFrom 8312 24 ++ zerosFrom 8384 16

private theorem wPre : StagePre wFr wMem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · exact ⟨List.replicate 902 0 ++ padded wBs ++ List.replicate 99 0, by decide⟩

private theorem w_hn : wBs.length ≤ 2 ^ 30 - 1 := by decide

private theorem w_hpos : 0 < wBs.length := by decide

private theorem w_hmax : wBs.length ≤ Limits.default.maxInput := by decide

private theorem w_hmaxlt : Limits.default.maxInput < 2 ^ 64 := by decide

private theorem w_hbase0 : 0 < wFr.base := by decide

private theorem w_halloc : wFr.alloc + 296 < 2 ^ 64 := by decide

private theorem w_hbase : wFr.base + arenaBytes wBs < 2 ^ 64 := by decide

private theorem w_hstage : ∃ s : Staged, stage Limits.default wBs = .ok s := by
  have hg : stageGate Limits.default wBs = .ok () := by decide
  unfold stage
  rw [hg]
  exact ⟨_, rfl⟩

example : staging_walk_supplyStatement := staging_walk_supply

/-- The walk's supply row is inhabited at the three-byte document. -/
example : ∃ (st : State)
    (p : Path (stageCalls wFr.base wFr.arena.win) tapeStagingFunction (fun _ => True)
      (EntryState tapeStagingFunction wFr.args wMem wFr.alloc) st),
    p.length ≤ stageGateBudget + blocksOf wBs.length + 2 ∧
    st.pc = "120" ∧
    WalkStaged wFr st.mem ∧
    lookupName st.env "%0"   = some (.ptr wFr.data) ∧
    lookupName st.env "%70"  = some (.ptr wFr.arena.win) ∧
    lookupName st.env "%1"   = some (.int 64 (BitVec.ofNat 64 wBs.length)) ∧
    lookupName st.env "%60"  = some (.ptr wFr.arena.ep) ∧
    lookupName st.env "%111" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions wBs).length)) ∧
    lookupName st.env "%64"  = some (.ptr wFr.arena.xp) ∧
    readBytes st.mem wFr.xcount 8 = some (wordBytes 8 (kEscapePositions wBs).length) ∧
    lookupName st.env "%67"  = some (.ptr wFr.arena.scratch) ∧
    lookupName st.env "%47"  = some (.int 64 (BitVec.ofNat 64 (wBs.length + 64))) ∧
    lookupName st.env "%11"  = some (.ptr (wFr.alloc + 80)) ∧
    lookupName st.env "%17"  = some (.ptr (wFr.alloc + 216)) ∧
    lookupName st.env "%12"  = some (.ptr (wFr.alloc + 104)) :=
  staging_walk_supply Limits.default wBs (base := wFr.base) wFr wMem wPre w_hn w_hpos
    w_hmax w_hmaxlt w_hstage w_hbase0 w_halloc w_hbase

#print axioms staging_walk_supply  -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
