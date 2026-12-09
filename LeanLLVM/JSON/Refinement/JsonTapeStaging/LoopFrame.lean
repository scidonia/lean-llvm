/-
C3c: the accepted gate-and-loop run's frame.

`Utf8Refusal.lean` records the write set of the whole post-loop UTF-8 refusal
(`StageUtf8RefusalWrites`): the gate's arena and window, the block loop's
streams and slots, and the 48-byte outcome header.  The refusal writer's own
frame (the header entry) is proved there; this module proves the frame the
composition needs from the accepted gate-and-loop run: from the `StagePre`
memory, the run to the loop's exit at `pc = "120"` leaves every byte outside
that list as it was.

The gate and the loop each contribute their own frame — the arena and header
from the gate, the streams and slots from the loop —, and their union is the
recorded list: `win - 3` lies inside the arena, and the escape count slot is the
frame's `alloc` word.

**Axiom expectations.**  The row is pinned at the end of the module; the
observed set is reported there.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Refusal

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.BlockEval

/-- **The accepted run's refusal frame (C3c).**  The gate-and-loop run that
reaches the loop's exit at `pc = "120"` writes only the regions
`StageUtf8RefusalWrites` records. -/
theorem stageLoop_run_refusalFrame (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      UnchangedOutside mem st.mem (StageUtf8RefusalWrites bs fr) := by
  obtain ⟨st, p, hlen, hpc, hframe⟩ :=
    stageLoop_run_frame l bs ar fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0 halloc hbase
  refine ⟨st, p, hlen, hpc, ?_⟩
  refine UnchangedOutside.widen hframe ?_
  intro a ha r hr
  rcases List.mem_append.mp hr with hg | hl
  · simp only [stageGateMemWrites, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h
    · cases h
      intro hc
      exact ha (fr.base, arenaBytes bs) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.out, 48) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.xcount, 8) (by simp [StageUtf8RefusalWrites])
        (by simpa [StageFrame.xcount] using hc)
    · cases h
      intro hc
      exact ha (fr.xcarry, 16) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.carry, 24) (by simp [StageUtf8RefusalWrites]) hc
  · simp only [stageLoopWrites, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h | h | h | h | h
    · cases h
      intro hc
      exact ha (fr.arena.ep, 4 * fr.arena.epWords) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.arena.xp, 4 * fr.arena.xpWords) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.entw, 8) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.xcarry, 16) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.xcount, 8) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.carry, 24) (by simp [StageUtf8RefusalWrites]) hc
    · cases h
      intro hc
      exact ha (fr.masks, 48) (by simp [StageUtf8RefusalWrites]) hc

#print axioms stageLoop_run_refusalFrame -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
