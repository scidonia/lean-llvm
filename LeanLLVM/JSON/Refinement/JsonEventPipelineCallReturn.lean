/-
# The route's call and return: the stage-2 callee at the pipeline's exit

The pipeline's own result (`evb_pipeline_result`) takes five families of walk
hypotheses and the walk's outcome evidence universally.  The staged consumer
(`evb_caller_result_staged`) takes neither, but it takes the staged entry as an
input.  This module joins the two at one execution: the stage-1 lane's exit is the
staged entry, the pipeline's stage-2 call is the walk at the work space, and the
wrapper's exit lemma returns the callee's memory.

The stage-1 middle state is `EvbStage1ExitAt`: the reached exit state, the emitted
entry indices `[0, 1, 2]`, both stage-1 counts, the document's length, the two
count slots' identity with the caller's, the staging bytes preserved at the memory
the iteration produced, and the run prefix from the public entry.  `EvbStage2Staged`
is the exit as the stage-2 call sees it: the geometry and stage the adapter's
precondition determines, the walk's seed invariant at the call's memory (via the
seed's three-step prefix), and the eight rows the staged consumer reads.  It is
the one bridge this module does not derive from the exit — the projection is
`PipelineDischarge.stage2Pre_of_exit` (the fixed record's pre) followed by
`JsonStage2WalkAssembly.walkStage_at_pre_fields` and the staging rows
(`evb_stage_ndst`, `evb_stage_nev`, the loop's document and stream coordinates).
No row of it is an accepting run, a final read or a universal statement.

`EvbStage2CountFrame` is the run-level frame for the caller's two count slots:
they are not among the stage-2 ABI's thirteen arguments, so no post at those
arguments mentions them, and the model has no stack allocation to separate them.
The staged predicate separates them as a precondition; this names the same fact
at the run, which is what the wrapper's tail needs to report the counts.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.JsonEventPipelineStaged
import LeanLLVM.JSON.Refinement.JsonEventCallerResultEntry
import LeanLLVM.JSON.Refinement.JsonStage2WalkSeedAtEntry
import LeanLLVM.JSON.Refinement.PipelineDischarge
import LeanLLVM.JSON.Refinement.JsonStage2WalkAssembly

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 3200000

namespace LeanLLVM.Refinement
namespace WalkScope

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonStage2IR
open LeanLLVM.Refinement.JsonPipelineIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonPipelineBlockEval
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonS1MasksIR
open PipelineBodyFacts

/-- **The agreed stage-1 middle state, as hypotheses.**  The loop's exit at the
concrete staging: the entry stream the single iteration wrote, both counts, the
document's length, the two count slots as the caller names them, and the prefix
that reaches it from the public entry (at an arbitrary stage-2 selection, because
the loop calls none).

Its named counterpart is `JsonPipelineStage1Exit.EvbStage1Exit`, which carries the
same content as *data* - the state, the memory the iteration produced, the counts
and the staging frame.  The bridge from that structure to this Prop is not proved
here; the interface is the producer, and wiring it in is the next merge rather
than a rewrite. -/
structure EvbStage1ExitAt (j : Nat) (S : PipelineLoopCarried) (e : State) : Prop where
  j_le : j ≤ 4
  exitAt : pipelineLoopExitAt evbMem evbArgs evbLayout.tab S e
  k_eq : S.k = 3
  xn_eq : S.xn = 0
  n_eq : S.n = BitVec.ofNat 64 3
  ent_eq : S.ent = [0, 1, 2]
  nk_eq : S.nk = evbLayout.nk
  nxp_eq : S.nxp = evbLayout.nxp
  next_eq : e.next = routeNext evbLayout evbDoc
  reached : ∀ (s2 : Calls) (k : Nat),
      runFuel (pipelineCalls evbLayout.tab evbLayout.base s2) (j + k) pipelineBody
        (EntryState pipelineBody evbArgs evbMem (routeNext evbLayout evbDoc)) =
      runFuel (pipelineCalls evbLayout.tab evbLayout.base s2) k pipelineBody e

/-- **The exit as the stage-2 call sees it.**  At the count store's memory `m30`
and the UTF-8 stage's cursor `n30`, the adapter's precondition determines a
geometry and a stage; the walk's seed invariant holds at the staged entry, the
seed's three steps reach it from the call's own entry, and the staged consumer's
eight layout rows hold at that memory. -/
structure EvbStage2Staged (S : PipelineLoopCarried) (m30 : Mem) (n30 : Nat) where
  G : WalkGeom m30
  Sw : WalkStage G
  s0 : State
  hInv : WalkInv G (walkSeed G Sw) s0
  hmem : s0.mem = walkEntryMem G Sw
  hstageWord : readBytes m30 G.ndst 8 = readBytes evbMem evbLayout.ndst 8
  hndst : G.ndst = evbLayout.ndst
  hnev : G.nev = evbLayout.nev
  hdst : G.dst = evbLayout.dst
  hev : G.ev = evbLayout.ev
  hnev0 : G.nev0 = 0
  hbs : G.bs = evbDoc
  hent : G.ent = [0, 1, 2]
  hpre2 : Γ_stage2.pre
    (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
      (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30 n30
  hstagedPre : stage2StagedPre
    (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
      (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30 n30
    (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
    (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
    (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
    (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab) S.nk S.nxp
  hseed : ∀ k : Nat,
    runFuel (stage2Calls stage2SubCalls) (3 + k) stage2Body
      (EntryState stage2Body
        (JsonStage2IR.stage2Args
          (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
            (BitVec.ofNat 64 S.xn) S.dstcap S.evcap)
          (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
          (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
          (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
          (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab))
        m30 n30) =
      runFuel (stage2Calls stage2SubCalls) k stage2Body s0

/-- **The count words survive the stage-2 call.**  At the adapter's own record,
every outcome of the pinned body at the call's cursor leaves the caller's two
count slots' bytes as the caller staged them. -/
def EvbStage2CountFrame : Prop :=
  ∀ (args : List Value) (mem : Mem) (next : Nat) (nkSlot nxpSlot : Nat)
      (v : Value) (m : Mem),
    Γ_stage2.pre args mem next →
    stage2StagedPre args mem next (stage2WorkD evbLayout.tab)
      (stage2WorkC evbLayout.tab) (stage2WorkCtype evbLayout.tab)
      (stage2WorkCst evbLayout.tab) (stage2WorkTok evbLayout.tab)
      (stage2WorkS evbLayout.tab) (stage2WorkZ evbLayout.tab)
      (stage2WorkE evbLayout.tab) nkSlot nxpSlot →
    runFuel (stage2Calls stage2SubCalls) (stage2Budget args mem) stage2Body
        (EntryState stage2Body
          (JsonStage2IR.stage2Args args (stage2WorkD evbLayout.tab)
            (stage2WorkC evbLayout.tab) (stage2WorkCtype evbLayout.tab)
            (stage2WorkCst evbLayout.tab) (stage2WorkTok evbLayout.tab)
            (stage2WorkS evbLayout.tab) (stage2WorkZ evbLayout.tab)
            (stage2WorkE evbLayout.tab))
          mem next) =
      some (.ret (some v) m) →
    (∀ k, k < 8 → readByte m (nkSlot + k) = readByte mem (nkSlot + k)) ∧
    (∀ k, k < 8 → readByte m (nxpSlot + k) = readByte mem (nxpSlot + k))

/-- **The route's result from the stage-1 exit, the concrete stage-2 call, and the
wrapper's exit lemma.**  The exit state is the staged entry: the staged consumer
returns the accepting verdict at a memory, the wrapper's exit lemma returns that
memory as the pipeline's, and both count words cross the call.  The UTF-8 stage's
acceptance at the exit and the staged view of the call are the two layout facts
supplied; neither is the pipeline's accepting run, a final read at its memory, nor
a universal statement. -/
theorem evb_pipeline_call_return
    (hpre : routePre evbLayout evbDoc)
    (hcount : EvbStage2CountFrame)
    {j : Nat} {S : PipelineLoopCarried} {e : State}
    (hstage : EvbStage1ExitAt j S e)
    (m30 : Mem) (n30 : Nat)
    (hm30 : m30 = writeBytes e.mem S.nk (natToBytes S.kw.toNat 8))
    (hcall30' : pipelineCalls evbLayout.tab evbLayout.base evbStage2Selection
      "leanllvm_json_utf8"
      [.ptr S.b, .int 64 S.n, .int 32 (tailGate S.armSel)]
      (writeBytes e.mem S.nk (natToBytes S.kw.toNat 8)) e.next =
      some ⟨.int 64 0, m30, n30⟩)
    (hstaged : EvbStage2Staged S m30 n30)
    (hsepNkNxp : S.nk + 8 ≤ S.nxp ∨ S.nxp + 8 ≤ S.nk) :
    ∃ (m : Mem),
      runFuel evbPipelineCalls (pipelineBudget evbArgs evbMem)
          JsonPipelineIR.pipelineBody
          (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
            (routeNext evbLayout evbDoc)) =
        some (.ret (some (.int 64 1)) m) ∧
      readBytes m evbLayout.nk 8 = some (wordBytes 8 3) ∧
      readBytes m evbLayout.nxp 8 = some (wordBytes 8 0) ∧
      readBytes m evbLayout.ndst 8 = some (wordBytes 8 0) ∧
      readBytes m evbLayout.nev 8 = some (wordBytes 8 11) ∧
      readBytes m evbLayout.dst 0 = some ([] : List UInt8) ∧
      readBytes m evbLayout.ev 11 = some evbEvents ∧
      (eventsOfBytesIndexed (ByteString.literal evbDoc)
          (ByteString.literal evbEvents) (ByteString.literal ([] : List UInt8))).bind
        valueOfEvents = scalarCanonValueOfBytes evbDoc ∧
      Nonempty EvbCertificate := by
  obtain ⟨hpc, htie, hstream, hord, hbnd, hbnd64, hpreE, hcells, hcountS, hnxpslot,
    hxngr, hdocs, hsxp, hframe, hib, hnxp0slot, hxn0lt, hcaps, htabTab⟩ := hstage.exitAt
  obtain ⟨hk_eq, hxn_eq, hn_eq, hstageEnt, hnk_eq, hnxp_eq, hnextE, hreach⟩ :=
    hstage.k_eq, hstage.xn_eq, hstage.n_eq, hstage.ent_eq, hstage.nk_eq,
    hstage.nxp_eq, hstage.next_eq, hstage.reached
  obtain ⟨hkw, hcountReg⟩ := hcountS
  obtain ⟨G, Sw, s0, hInv, hmem, hstageWord, hndstG, hnevG, hdstG, hevG, hnev0G,
    hbs, hent, hpre2, hstagedPre, hseed⟩ := hstaged
  have hk64 : S.k < 2 ^ 64 := by
    have h1 : S.k ≤ 64 * S.i := exit_k_le hstream hord hbnd64
    have h2 : S.i ≤ pipelineBlocks S.n.toNat := hib
    rw [hn_eq] at h2
    have h3 : pipelineBlocks (BitVec.ofNat 64 3).toNat = 1 := by decide
    rw [h3] at h2
    omega
  have hword : natToBytes S.kw.toNat 8 = wordBytes 8 S.k := by
    rw [hkw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    rfl
  have hkwNat : S.kw.toNat = S.k := by
    have hres := wordBytes_residue (x := S.kw.toNat) (y := S.k) hword
    rwa [Nat.mod_eq_of_lt S.kw.isLt, Nat.mod_eq_of_lt hk64] at hres
  have hxn64 : S.xn < 2 ^ 64 := by
    have h1 : S.xn ≤ S.xn0 + 64 * S.i := hxngr
    have h2 := hib
    rw [hn_eq] at h2
    have h3 : pipelineBlocks (BitVec.ofNat 64 3).toNat = 1 := by decide
    rw [h3] at h2
    have h4 := hxn0lt
    omega
  -- the escape count at the count store
  have hld : readBytes m30 S.nxp 8 = some (natToBytes (BitVec.ofNat 64 S.xn).toNat 8) := by
    rw [hm30]
    have hsep : ∀ r ∈ [(S.nk, (natToBytes S.kw.toNat 8).length)],
        r.1 + r.2 ≤ S.nxp ∨ S.nxp + (wordBytes 8 S.xn).length ≤ r.1 := by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      rw [natToBytes_length, wordBytes, natToBytes_length]
      exact hsepNkNxp
    have hbase : readBytes e.mem S.nxp (wordBytes 8 S.xn).length =
        some (wordBytes 8 S.xn) := by
      simpa [wordBytes, natToBytes_length] using hnxpslot
    have hfr := readBytes_of_frame_atom
      (unchangedOutside_writeBytes_own e.mem S.nk (natToBytes S.kw.toNat 8)) hsep hbase
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxn64]
    simpa [wordBytes, natToBytes_length] using hfr
  -- the staged consumer
  obtain ⟨q, m, nev', hq, hrunStaged, hreads, hndstRead, hnevSlot, hnevLen,
    hdstRead, hevRead, hcanon, hcert⟩ :=
    evb_caller_result_staged hpre hstageWord hndstG hnevG hdstG hevG hnev0G
      hInv hmem hbs hent
  -- the full stage-2 run at the call's own budget
  have hrunFull : runFuel (stage2Calls stage2SubCalls)
      (3 + (9 + 2 + 16 + 2 + 11 + (q + 2))) stage2Body
      (EntryState stage2Body
        (JsonStage2IR.stage2Args
          (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
            (BitVec.ofNat 64 S.xn) S.dstcap S.evcap)
          (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
          (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
          (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
          (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab))
        m30 n30) = some (.ret (some (.int 64 1)) m) :=
    runFuel_prefix_some hseed hrunStaged
  have hbudgetVal : stage2Budget
      (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
        (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30 = 152 := by
    simp only [stage2Budget, stage2Args, stage2EntryAllowance, stage2ByteAllowance,
      stage2PositionAllowance, stage2FinalisationAllowance]
    rw [hn_eq, hkwNat, hk_eq, hxn_eq]
    simp [BitVec.toNat_ofNat]
  have hrunBudget : runFuel (stage2Calls stage2SubCalls)
      (stage2Budget
        (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
          (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30) stage2Body
      (EntryState stage2Body
        (JsonStage2IR.stage2Args
          (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
            (BitVec.ofNat 64 S.xn) S.dstcap S.evcap)
          (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
          (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
          (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
          (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab))
        m30 n30) = some (.ret (some (.int 64 1)) m) := by
    refine runFuel_mono_le ?_ hrunFull
    rw [hbudgetVal]
    omega
  have hlen13 : (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
      (BitVec.ofNat 64 S.xn) S.dstcap S.evcap).length = 13 := by
    simp [stage2Args]
  have henv : envForUnit "leanllvm_json_stage2"
      (Γ_stage2work (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
        (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
        (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
        (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab))
      (stage2Calls stage2SubCalls) stage2Body "leanllvm_json_stage2"
      (JsonStage2IR.stage2Args
        (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
          (BitVec.ofNat 64 S.xn) S.dstcap S.evcap)
        (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
        (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
        (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
        (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab))
      m30 n30 = some ⟨.int 64 1, m, n30 + 0⟩ := by
    have hbud : (Γ_stage2work (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
        (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
        (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
        (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab)).budget
        (JsonStage2IR.stage2Args
          (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
            (BitVec.ofNat 64 S.xn) S.dstcap S.evcap)
          (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
          (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
          (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
          (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab)) m30 =
        stage2Budget
          (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
            (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30 := by
      simp only [Γ_stage2work, Γ_stage2]
      rw [stage2Args_take13 _ hlen13]
    simp only [envForUnit, ite_true, hbud, hrunBudget]
  have hcall2 : pipelineCalls evbLayout.tab evbLayout.base evbStage2Selection
      "leanllvm_json_stage2"
      (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
        (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30 n30 =
      some ⟨.int 64 1, m, n30 + 0⟩ := by
    show pipelineCalls evbLayout.tab evbLayout.base evbStage2Selection stage2Sym
      (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
        (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30 n30 = _
    rw [pipelineCalls_stage2]
    show envForUnit "leanllvm_json_stage2"
      (Γ_stage2work (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
        (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
        (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
        (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab))
      (stage2Calls stage2SubCalls) stage2Body "leanllvm_json_stage2"
      (JsonStage2IR.stage2Args
        (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
          (BitVec.ofNat 64 S.xn) S.dstcap S.evcap)
        (stage2WorkD evbLayout.tab) (stage2WorkC evbLayout.tab)
        (stage2WorkCtype evbLayout.tab) (stage2WorkCst evbLayout.tab)
        (stage2WorkTok evbLayout.tab) (stage2WorkS evbLayout.tab)
        (stage2WorkZ evbLayout.tab) (stage2WorkE evbLayout.tab))
      m30 n30 = _
    exact henv
  -- the wrapper's exit lemma
  have hsel : evalOperand (BlockEval.stateAt e.env e) (.reg S.arm.countReg) =
      some (.int 64 S.kw) :=
    BlockEval.evalOperand_reg_of e.env e S.arm.countReg (.int 64 S.kw) hcountReg
  have hnkC : lookupName e.env "%nk" = some (.ptr S.nk) := hcells.1
  have hdstC : lookupName e.env "%dst" = some (.ptr S.dst) := hcells.2.1
  have hdcapC : lookupName e.env "%dstcap" = some (.int 64 S.dstcap) := hcells.2.2.1
  have hndstC : lookupName e.env "%ndst" = some (.ptr S.ndst) := hcells.2.2.2.1
  have hevC : lookupName e.env "%ev" = some (.ptr S.ev) := hcells.2.2.2.2.1
  have hecapC : lookupName e.env "%evcap" = some (.int 64 S.evcap) := hcells.2.2.2.2.2.1
  have hnevC : lookupName e.env "%nev" = some (.ptr S.nev) := hcells.2.2.2.2.2.2.1
  have herrC : lookupName e.env "%err" = some (.ptr S.err) := hcells.2.2.2.2.2.2.2.1
  have harmC : lookupName e.env "%arm" = some (.int 64 S.armSel) := hcells.2.2.2.2.2.2.2.2.1
  have hxpC : lookupName e.env "%xp" = some (.ptr S.xp) := hcells.2.2.2.2.2.2.2.2.2.1
  have hnxpC : lookupName e.env "%nxp" = some (.ptr S.nxp) := hcells.2.2.2.2.2.2.2.2.2.2.1
  have hbC : lookupName e.env "%b" = some (.ptr S.b) := hcells.2.2.2.2.2.2.2.2.2.2.2.1
  have hnC : lookupName e.env "%n" = some (.int 64 S.n) := hcells.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hepC : lookupName e.env "%ep" = some (.ptr S.ep) := hcells.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htail := pipelineExit_accept_at evbLayout.tab evbLayout.base evbStage2Selection e
    S.arm.head S.arm.countReg S.kw S.b S.nk S.xp S.nxp S.ep S.dst S.ndst S.ev S.nev
    S.err S.n S.armSel S.dstcap S.evcap (BitVec.ofNat 64 S.xn) m30 n30
    ⟨.int 64 1, m, n30 + 0⟩ (by simp)
    hpc hpreE (phiIncoming_cleanupPhi S.arm) hsel hnkC hbC hnC harmC hxpC hnxpC hepC
    hdstC hdcapC hndstC hevC hecapC hnevC herrC hcall30' hld hcall2
  have hrun3 : runFuel (pipelineCalls evbLayout.tab evbLayout.base evbStage2Selection)
      3 pipelineBody e = some (.ret (some (.int 64 1)) m) := by
    simpa using htail
  have hprefix : ∀ k, runFuel evbPipelineCalls (j + k) pipelineBody
      (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
        (routeNext evbLayout evbDoc)) =
      runFuel evbPipelineCalls k pipelineBody e := by
    intro k
    simpa [evbPipelineCalls] using hreach evbStage2Selection k
  have hrunJ := runFuel_prefix_some hprefix hrun3
  have hbud20 : pipelineBudget evbArgs evbMem = 20 := by decide
  have hrunPub : runFuel evbPipelineCalls (pipelineBudget evbArgs evbMem)
      JsonPipelineIR.pipelineBody
      (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
        (routeNext evbLayout evbDoc)) = some (.ret (some (.int 64 1)) m) := by
    refine runFuel_mono_le ?_ hrunJ
    rw [hbud20]
    have := hstage.j_le
    omega
  -- both count words cross the call
  obtain ⟨hkeepNk, hkeepNxp⟩ :=
    hcount (stage2Args S.b S.ep S.xp S.dst S.ndst S.ev S.nev S.err S.n S.kw
        (BitVec.ofNat 64 S.xn) S.dstcap S.evcap) m30 n30 S.nk S.nxp
      (.int 64 1) m hpre2 hstagedPre hrunBudget
  have hcountStore : readBytes m30 S.nk 8 = some (wordBytes 8 S.k) := by
    rw [hm30, hword]
    exact readBytes_writeBytes_same e.mem (wordBytes 8 S.k)
  have hnxpCall : readBytes m30 S.nxp 8 = some (wordBytes 8 S.xn) := by
    rw [hm30]
    refine (readBytes_writeBytes_of_disjoint (m := e.mem) (start := S.nk)
      (bs := natToBytes S.kw.toNat 8) (a := S.nxp) (N := 8) ?_).trans hnxpslot
    rw [natToBytes_length]
    exact Or.comm.mp hsepNkNxp
  have hnkM : readBytes m S.nk 8 = some (wordBytes 8 S.k) :=
    (readBytes_of_readByte_eq hkeepNk).trans hcountStore
  have hnxpM : readBytes m S.nxp 8 = some (wordBytes 8 S.xn) :=
    (readBytes_of_readByte_eq hkeepNxp).trans hnxpCall
  have hnkFinal : readBytes m evbLayout.nk 8 = some (wordBytes 8 3) := by
    rw [← hnk_eq]
    simpa [hk_eq] using hnkM
  have hnxpFinal : readBytes m evbLayout.nxp 8 = some (wordBytes 8 0) := by
    rw [← hnxp_eq]
    simpa [hxn_eq] using hnxpM
  have hnev11 : nev' = 11 := by rw [hnevLen, evbEvents_length]
  have hnevSlot11 : readBytes m evbLayout.nev 8 = some (wordBytes 8 11) := by
    rw [← hnev11]; exact hnevSlot
  exact ⟨m, hrunPub, hnkFinal, hnxpFinal, hndstRead, hnevSlot11, hdstRead,
    by simpa [hnev11] using hevRead, hcanon, hcert⟩

end WalkScope
end LeanLLVM.Refinement

/-! ### Axiom footprint -/

/-- info: 'LeanLLVM.Refinement.WalkScope.evb_pipeline_call_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.evb_pipeline_call_return
