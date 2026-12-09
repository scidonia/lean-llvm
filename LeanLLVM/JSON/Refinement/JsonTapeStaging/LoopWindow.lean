/-
The staging loop's window row.

`Utf8SuccessFinal.lean` states the loop lane's interface to the post-loop rows
as `StageLoopWindow`: at the loop's exit the window base `%69` is bound, the
gate's three prefix bytes and padded document read back from `win - 3`, and the
loop's write set is apart from that window.  This module inhabits the interface
from the accepted gate-and-loop run:

* the run itself (`stageLoop_run_window`) gives `%69` and the `win - 3` read;
* `StagePre` and the arena's own alignment equations give the window's
  separation from every region the loop writes.

**Axiom expectations.**  The row is pinned at the end of the module; the
observed set is reported there.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8SuccessFinal

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.BlockEval

/-- **The loop's window row.**  The accepted gate-and-loop run reaches the
loop's exit at `pc = "120"` with the staged UTF-8 window and its base `%69`
intact, and with the loop's writes apart from that window. -/
theorem stageLoop_run_windowRow (l : Limits) (bs : List UInt8) {base : Nat}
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
      StageLoopWindow l bs fr st := by
  obtain ⟨st, p, hlen, hpc, hwin3, h69⟩ :=
    stageLoop_run_window l bs ar fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0 halloc hbase
  refine ⟨st, p, hlen, hpc, h69, hwin3, ?_⟩
  exact stageLoopWrites_apart_window bs fr mem hpre

#print axioms stageLoop_run_windowRow -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
