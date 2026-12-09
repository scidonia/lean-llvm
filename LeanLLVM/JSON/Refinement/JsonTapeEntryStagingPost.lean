/-
The staging row at the adapter's frame.

`entryStagingPost` states the accepting staging run at the argument vector the
adapter passes to the producer symbol.  The entry is the walk start state at
`fastStageFrame Limits.default bs …` (`JsonTapeEntryFrame`), and the conclusion
is the staging chain's at that frame: the path over `stageCallsUtf8`, its
budget, the `202` entry, block `202`'s run to `st'`, the `any_hi` value and its
store, the walk's `WalkEntrySupply`, the document read at the frame's `data`,
the sink, writer and limits reads at the endpoint, and the walk's
entry-position and escape-count argument cells `%170` and `%205`.

The row's inputs are the document, the frame's arena and memory, the staging
pre-state and stage result, the in-limit bounds, and the sink global's pinned
eighty bytes with their separation from the frame's regions.

What is not claimed: the `@leanllvm_json_walk` call and its result, the
post-walk status packing, `parseBytesNativeTape`, and any refinement of the
flat lane's inline staging.  The walk's contract is above this row.
-/
import LeanLLVM.JSON.Refinement.JsonTapeEntryFrame
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSuccess
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSupply
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Block168Mem
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Prefilter
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkEnv

namespace LeanLLVM.Refinement

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonTapeStaging

/-- **The staging row at the adapter's frame.**  From the fast lane's argument
vector, the staging pre-state, the in-limit bounds and the sink global's pinned
bytes, the staging chain reaches block `202` and its walk call: the `any_hi`
word is the model's `anyHi` and is stored at `fr.tw + 64`, and the document
read, the walk's twelve argument cells, the sink record, the writer words and
the limits are read back at the block's exit. -/
theorem entryStagingPost (bs : List UInt8) (s : Staged)
    (inPtr recv out base alloc : Nat) (arena : StageArena bs base) (mem : Mem)
    (hpre : StagePre (fastStageFrame Limits.default bs inPtr recv out base alloc arena)
      mem)
    (hstage : stage Limits.default bs = .ok s)
    (hpos : 0 < bs.length)
    (hmaxTokens : bs.length ≤ Limits.default.maxTokens)
    (hbound : bs.length ≤ 2 ^ 30 - 1)
    (hmax : bs.length ≤ Limits.default.maxInput)
    (hmaxlt : Limits.default.maxInput < 2 ^ 64)
    (hlen64 : bs.length < 2 ^ 64)
    (hbase0 : 0 < base)
    (halloc : alloc + 296 < 2 ^ 64)
    (hbase : base + arenaBytes bs < 2 ^ 64)
    {tail : List UInt8} (htail : tail.length = 72)
    {g : Nat}
    (hsink0 : readBytes mem g 80 = some (sinkSource tail))
    (hgout : RegionsApart g 80 out 48)
    (hgbase : RegionsApart g 80 base (arenaBytes bs))
    (hgalloc : RegionsApart g 80 alloc 296) :
    ∃ (st st' : State)
      (p : Path (stageCallsUtf8 base arena.win) tapeStagingFunction (fun _ => True)
        (walkStartState (fastStageFrame Limits.default bs inPtr recv out base alloc
          arena) mem g) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + utf8Budget bs.length
        + tailBudgetB bs.length + 21 + prefilterBudget bs.length + block202Budget ∧
      st.pc = "202" ∧
      denoteCode (stageCallsUtf8 base arena.win) stage202Instrs st = some st' ∧
      st'.pc = "202" ∧
      lookupName st'.env "%203" = some (.int 32 (if anyHi bs then 1 else 0)) ∧
      readBytes st'.mem ((fastStageFrame Limits.default bs inPtr recv out base alloc
        arena).tw + 64) 4 =
        some (natToBytes (if anyHi bs then 1 else 0) 4) ∧
      WalkEntrySupply Limits.default bs
        (fastStageFrame Limits.default bs inPtr recv out base alloc arena) st' ∧
      readBytes st'.mem ((fastStageFrame Limits.default bs inPtr recv out base alloc
        arena).data) bs.length = some bs ∧
      readBytes st'.mem ((fastStageFrame Limits.default bs inPtr recv out base alloc
        arena).alloc + 216) 80 =
        some (sinkBytes (fastStageFrame Limits.default bs inPtr recv out base alloc
          arena) tail) ∧
      readBytes st'.mem (fastStageFrame Limits.default bs inPtr recv out base alloc
        arena).tw 64 =
        some (writerBytes (fastStageFrame Limits.default bs inPtr recv out base alloc
          arena)) ∧
      readBytes st'.mem ((fastStageFrame Limits.default bs inPtr recv out base alloc
        arena).alloc + 80) 24 = some (limitBytes Limits.default) ∧
      lookupName st'.env "%170" =
        some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      lookupName st'.env "%205" =
        some (.int 64 (BitVec.ofNat 64 (kEscapePositions bs).length)) := by
  exact staging_walk_success (bs := bs) (s := s) (mem := mem)
    (fr := fastStageFrame Limits.default bs inPtr recv out base alloc arena)
    hpre hstage hpos hmaxTokens hbound hmax hmaxlt hlen64 hbase0 halloc hbase
    (tail := tail) htail (g := g) hsink0 hgout hgbase hgalloc

/-! ### The witness

The row is inhabited: the three-byte document `"A"` at the fast frame, with the
sink global's eighty bytes outside the frame's regions.  The arena's bytes are
the caller's; the window sits inside the arena, and the frame's data, output
header and allocator slots are the reads `StagePre` names. -/

private def wBs : List UInt8 := [0x22, 0x41, 0x22]

private def wTail : List UInt8 := List.replicate 72 0

private def wAr : StageArena wBs 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

private def bytesFrom (a : Nat) (vs : List UInt8) : Mem :=
  (List.range vs.length).map (fun j => (a + j, vs.getD j 0))

private def zerosFrom (a n : Nat) : Mem :=
  (List.range n).map (fun j => (a + j, (0 : UInt8)))

private def wMem : Mem :=
  bytesFrom 1926 (padded wBs) ++ zerosFrom 1024 1065 ++ bytesFrom 64 wBs ++
    zerosFrom 4096 48 ++ zerosFrom 8192 8 ++ zerosFrom 8312 24 ++
    zerosFrom 8384 16 ++ bytesFrom 20000 (sinkSource wTail)

private def wStaged : Staged :=
  { ep := entryPositions wBs, xp := stagedEscapes wBs, hi := anyHi wBs }

private theorem wStage : stage Limits.default wBs = .ok wStaged := by
  have hg : stageGate Limits.default wBs = .ok () := by decide
  unfold stage
  rw [hg]
  rfl

set_option maxHeartbeats 1000000 in
private theorem wPre :
    StagePre (fastStageFrame Limits.default wBs 40 512 4096 1024 8192 wAr) wMem := by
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

private theorem w_sink : readBytes wMem 20000 80 = some (sinkSource wTail) := by
  decide

private theorem w_rout : RegionsApart 20000 80 4096 48 := by
  simp only [RegionsApart]; decide

private theorem w_rbase : RegionsApart 20000 80 1024 (arenaBytes wBs) := by
  simp only [RegionsApart]; decide

private theorem w_ralloc : RegionsApart 20000 80 8192 296 := by
  simp only [RegionsApart]; decide

example :
    StagePre (fastStageFrame Limits.default wBs 40 512 4096 1024 8192 wAr) wMem ∧
    stage Limits.default wBs = .ok wStaged ∧
    0 < wBs.length ∧ wBs.length ≤ Limits.default.maxTokens ∧
    wBs.length ≤ 2 ^ 30 - 1 ∧ wBs.length ≤ Limits.default.maxInput ∧
    Limits.default.maxInput < 2 ^ 64 ∧ wBs.length < 2 ^ 64 ∧
    0 < 1024 ∧ 8192 + 296 < 2 ^ 64 ∧ 1024 + arenaBytes wBs < 2 ^ 64 ∧
    wTail.length = 72 ∧ readBytes wMem 20000 80 = some (sinkSource wTail) ∧
    RegionsApart 20000 80 4096 48 ∧
    RegionsApart 20000 80 1024 (arenaBytes wBs) ∧
    RegionsApart 20000 80 8192 296 :=
  ⟨wPre, wStage, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, w_sink, w_rout, w_rbase,
    w_ralloc⟩

#print axioms entryStagingPost -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement
