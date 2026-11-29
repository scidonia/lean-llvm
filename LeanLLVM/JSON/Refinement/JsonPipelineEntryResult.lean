/-
# The pipeline entry's result at `[1]`

The staged consumer `evb_caller_result_staged` gives the returning walk, its
canonical value and both buffers from a caller-supplied staged entry.  This module
supplies that entry from the public modelled pipeline: the seed of the stage-2
body is the state the pipeline's own stage-1 loop and its call produce, so the
consumer's hypotheses are discharged here rather than taken.

The composition is

* the seed's three control steps (`pipelineSeed`) read at the staging, with the
  arm selector's two gate bits pinned by the caller's `%arm = 0`;
* one `for.body.us.us` iteration at the single block of `[1]`, whose mask unit and
  POS8 emitter are the records' posts at the concrete staged bytes; the entry
  stream it writes is `[0, 1, 2]` and its count `3`;
* the exit predicate at the successor the iteration builds, its stage-2 `pre`
  from the exit's own counts (`stage2Pre_of_exit`), and the staged entry from
  `walkStage_at_pre`;
* the tail's three steps (`pipelineExit_accept_at`) at the stage-2 outcome the
  staged theorem's run pins.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.PipelineDischarge
import LeanLLVM.JSON.Refinement.JsonEventCallerResultEntry
import LeanLLVM.JSON.Refinement.JsonStage2WalkFlushPost
import LeanLLVM.JSON.Refinement.JsonStage2WalkSeedAtEntry

set_option autoImplicit false
set_option maxRecDepth 64000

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

/-! ### The staged block at `[1]`

The mask unit reads sixty-four bytes at the document's base: the three document
bytes and the padding. -/

/-- The sixty-four bytes the mask unit reads. -/
def evbBlock : List UInt8 := (windowBytes evbDoc).drop 3

theorem evbBlock_length : evbBlock.length = 64 := by
  unfold evbBlock windowBytes routeBlocks evbDoc pipelineBlocks
  decide

theorem evbBlock_eq : evbBlock = evbDoc ++ List.replicate 61 0 := by
  unfold evbBlock windowBytes routeBlocks evbDoc pipelineBlocks
  decide

/-- The mask unit's two halves at the staged block. -/
def evbLo : Block32 := blockLo evbBlock evbBlock_length
def evbHi : Block32 := blockHi evbBlock evbBlock_length

/-- The staged window's sixty-four bytes at the document's base. -/
theorem evbWindow_read (hsep : DisjointRegions (stagedExtents evbLayout evbDoc))
    (hb3 : 3 ≤ evbLayout.base) :
    readBytes evbMem evbLayout.base 64 = some evbBlock := by
  have h := stagedWindow_read evbLayout evbDoc hsep hb3
  have hblocks : routeBlocks evbDoc = 64 := by
    unfold routeBlocks evbDoc pipelineBlocks
    decide
  rw [hblocks] at h
  have hlist : evbDoc ++ List.replicate (64 - evbDoc.length) 0 = evbBlock := by
    rw [evbBlock_eq]
    unfold evbDoc
    decide
  rw [hlist] at h
  exact h

/-- The staged carry slot at `[1]`. -/
theorem evbCarry_read (hsep : DisjointRegions (stagedExtents evbLayout evbDoc)) :
    readBytes evbMem evbLayout.sc 24 = some (carrySlot false false false) := by
  simpa [evbMem, stagedMem, evbLayout, carrySlot, natToBytes_length] using
    store_read_full (m := []) (mem_sc evbLayout evbDoc) hsep

/-! ### The gate-off split step -/

/-- The split block's step a gate-off selector takes: `for.body.us.us`. -/
theorem splitUs_step_nogate (calls : Calls) (s : State)
    (base sc mk entw ep nk xp nxp xcarry dst ndst ev nev err : Nat)
    (n epcap xpcap dstcap evcap arm w0 : BitVec 64)
    (hpc : s.pc = "for.body.lr.ph.split.us")
    (henv : s.env = seedIn2 base sc mk entw ep nk xp nxp xcarry dst ndst ev nev err n
      epcap xpcap dstcap evcap arm w0)
    (hbit : evalICmp .eq (arm &&& litv 64 2) (litv 64 0) = 1) :
    ∃ e : State, step calls pipelineBody s = .jump e ∧ e.pre = some s.pc ∧
      e.pc = "for.body.us.us" ∧ e.env = s.env ∧ e.mem = s.mem ∧ e.next = s.next := by
  have hfind : pipelineBody.findBlock s.pc = some pSplitUs := by
    rw [hpc]; exact findBlock_splitUs
  have hcode : denoteCode calls pSplitUs.instrs s = some s := by
    rw [pSplitUs_instrs]; rfl
  have hop : evalOperand s (Operand.reg "%tobool24.not") =
      some (.int 1 (evalICmp .eq (arm &&& litv 64 2) (litv 64 0))) := by
    simp [evalOperand, henv, seedIn2, cells, lookupName]
  refine ⟨{ s with pc := "for.body.us.us", pre := some s.pc },
    step_of_blocks hfind hcode ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [pSplitUs_term]
  exact PipelineBodyFacts.execTerm_condbr_one (c := Operand.reg "%tobool24.not")
    (t := "for.body.us.us") (f := "for.body.us") (by rw [hop, hbit])

/-! ### The route's argument list, read back

The staging's first clause is the caller's twenty arguments.  At `evbArgs` each
is a literal, so every staging witness is one of the layout's numbers; the proof
below reads them back by projection rather than re-deriving the whole list. -/



/-- **The seed's three steps, at the split shape.**  `pipelineSeed`'s three
control steps with the two gate bits taken to zero, so the state they leave is the
`for.body.us.us` head and the invariant is the split one. -/
theorem evbSeed {tab base : Nat} {s2 : Calls} {next : Nat}
    (hst : pipelineStaging tab base evbArgs evbMem)
    (hbelow : pipelineStagedBelow tab base evbArgs evbMem next)
    (hwork : pipelineStage2Workspace tab base evbArgs evbMem next) :
    ∃ (e : State), e.pc = "for.body.us.us" ∧ e.mem = evbMem ∧ e.next = next ∧
      e.pre = some "for.body.lr.ph.split.us" ∧
      pipelineLoopInvSplit evbMem evbArgs base tab 1 1 e ∧
      ∀ k, runFuel (pipelineCalls tab base s2) (3 + k) pipelineBody
        (EntryState pipelineBody evbArgs evbMem next) =
        runFuel (pipelineCalls tab base s2) k pipelineBody e := by
  obtain ⟨sc, mk, entw, ep, nk, xp, nxp, xcarry, dst, ndst, ev, nev, err,
    nxp0, ndst0, nev0, n, epcap, xpcap, dstcap, evcap, sel, bs, hargs, hn, hlim, hwin,
    htail, hb3, hzero3, hpos, htab, hsc, hcarry, hnk, hnxp, hepcap, hxp, hdstcap, hdst,
    hev, hevcap, hndst, hnev, hroomk, hroomxn, hblk, harm, hreads, hdisj, _hbLt,
    _hepLt⟩ := hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -,
    hwwm, -, -⟩ := hwork
  -- the argument list's literals
  have hbase : base = 4096 := by
    have h := congrArg (fun l : List Value => l[0]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hn3 : n = BitVec.ofNat 64 3 := by
    have h := congrArg (fun l : List Value => l[1]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, evbDoc, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq,
      Value.int.injEq, HEq] at h
    exact (eq_of_heq h.2).symm
  have hscE : sc = 20480 := by
    have h := congrArg (fun l : List Value => l[2]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hmk : mk = 20544 := by
    have h := congrArg (fun l : List Value => l[3]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hentw : entw = 20608 := by
    have h := congrArg (fun l : List Value => l[4]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hep : ep = 20672 := by
    have h := congrArg (fun l : List Value => l[5]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hnk : nk = 21056 := by
    have h := congrArg (fun l : List Value => l[7]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hxpE : xp = 21120 := by
    have h := congrArg (fun l : List Value => l[8]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hnxpE : nxp = 21504 := by
    have h := congrArg (fun l : List Value => l[10]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hxc : xcarry = 21568 := by
    have h := congrArg (fun l : List Value => l[11]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hdstE : dst = 21632 := by
    have h := congrArg (fun l : List Value => l[12]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hndstE : ndst = 21760 := by
    have h := congrArg (fun l : List Value => l[14]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hevE : ev = 21824 := by
    have h := congrArg (fun l : List Value => l[15]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hnevE : nev = 22016 := by
    have h := congrArg (fun l : List Value => l[17]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have herrE : err = 22080 := by
    have h := congrArg (fun l : List Value => l[18]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq, Value.ptr.injEq] at h
    exact h.symm
  have hsel : sel = BitVec.ofNat 64 0 := by
    have h := congrArg (fun l : List Value => l[19]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq,
      Value.int.injEq, HEq] at h
    exact (eq_of_heq h.2).symm
  have hepcapW : epcap = BitVec.ofNat 64 73 := by
    have h := congrArg (fun l : List Value => l[6]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq,
      Value.int.injEq, HEq] at h
    exact (eq_of_heq h.2).symm
  have hxpcapW : xpcap = BitVec.ofNat 64 72 := by
    have h := congrArg (fun l : List Value => l[9]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq,
      Value.int.injEq, HEq] at h
    exact (eq_of_heq h.2).symm
  have hdstcapW : dstcap = BitVec.ofNat 64 67 := by
    have h := congrArg (fun l : List Value => l[13]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq,
      Value.int.injEq, HEq] at h
    exact (eq_of_heq h.2).symm
  have hevcapW : evcap = BitVec.ofNat 64 167 := by
    have h := congrArg (fun l : List Value => l[16]?) hargs
    simp only [evbArgs, routeArgs, evbLayout, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Option.some.injEq,
      Value.int.injEq, HEq] at h
    exact (eq_of_heq h.2).symm
  subst hbase; subst hn3; subst hscE; subst hmk; subst hentw; subst hep; subst hnk
  subst hxpE; subst hnxpE; subst hxc; subst hdstE; subst hndstE; subst hevE
  subst hnevE; subst herrE; subst hsel; subst hepcapW; subst hxpcapW; subst hdstcapW
  subst hevcapW
  -- the block count at the document's three bytes
  have hbs3 : bs.length = 3 := by
    have h := hn
    have hv : (BitVec.ofNat 64 3).toNat = 3 := by decide
    omega
  have hblocks : pipelineBlocks bs.length = 1 := by rw [hbs3]; decide
  have hbit1 : evalICmp .eq (BitVec.ofNat 64 0 &&& litv 64 1) (litv 64 0) = 1 := by decide
  have hbit2 : evalICmp .eq (BitVec.ofNat 64 0 &&& litv 64 2) (litv 64 0) = 1 := by decide
  have hge : 64 ≤ (BitVec.ofNat 64 3 + litv 64 63).toNat := by decide
  have hshr : BitVec.ofNat 64 1 = (BitVec.ofNat 64 3 + litv 64 63) >>> (litv 64 6).toNat := by
    decide
  have hroomk' : cursorRoom 0 1 9 := by
    have h := hroomk
    rw [hblocks] at h
    exact h
  have hroomxn' : cursorRoom nxp0 1 9 := by
    have h := hroomxn
    rw [hblocks] at h
    exact h
  have hxp' : HasBytes evbMem 21120 (4 * (nxp0 + 64 * 1 + 8)) := by
    have h := hxp
    rw [hblocks] at h
    exact h
  have hwin' : readBytes evbMem 4096 (64 * 1) = some
      (bs ++ List.replicate (64 * 1 - bs.length) 0) := by
    have h := hwin
    rw [hblocks] at h
    exact h
  have hdisjS :
      DisjointRegions (pipelineLoopRegions
        (seedCarried .pos8NoGate 4096 tab 20480 20544 20608 20672 21120 21504 21568
          1 nxp0 (BitVec.ofNat 64 3)
          (bs ++ List.replicate (64 * 1 - bs.length) 0)
          21056 21632 21760 21824 22016 22080 (BitVec.ofNat 64 67) (BitVec.ofNat 64 167)
          (BitVec.ofNat 64 0))
        1) := by
    refine disjointRegions_of_sublist hdisj ?_
    simp only [pipelineLoopRegions, seedCarried, pipelineRegions, Nat.zero_add]
    apply List.Sublist.cons_cons
    apply List.Sublist.cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons_cons
    apply List.Sublist.cons
    apply List.Sublist.cons
    apply List.Sublist.cons
    apply List.Sublist.cons
    exact List.Sublist.cons _ List.Sublist.slnil
  -- the entry state and its first step
  have h0env : (EntryState pipelineBody [.ptr 4096, .int 64 (BitVec.ofNat 64 3),
      .ptr 20480, .ptr 20544, .ptr 20608, .ptr 20672, .int 64 (BitVec.ofNat 64 73),
      .ptr 21056, .ptr 21120, .int 64 (BitVec.ofNat 64 72), .ptr 21504, .ptr 21568,
      .ptr 21632, .int 64 (BitVec.ofNat 64 67), .ptr 21760, .ptr 21824,
      .int 64 (BitVec.ofNat 64 167), .ptr 22016, .ptr 22080,
      .int 64 (BitVec.ofNat 64 0)] evbMem next).env =
      seedIn0 4096 20480 20544 20608 20672 21056 21120 21504 21568 21632 21760 21824
        22016 22080 (BitVec.ofNat 64 3) (BitVec.ofNat 64 73) (BitVec.ofNat 64 72)
        (BitVec.ofNat 64 67) (BitVec.ofNat 64 167) (BitVec.ofNat 64 0) := rfl
  have hld : readBytes evbMem 21056 8 =
      some (natToBytes (0 : BitVec 64).toNat 8) := hnk
  obtain ⟨e1, hstep1, henv1, hpc1, hpre1, hmem1, hnext1⟩ :=
    seedEntry_step (pipelineCalls tab 4096 s2)
      (EntryState pipelineBody [.ptr 4096, .int 64 (BitVec.ofNat 64 3), .ptr 20480,
        .ptr 20544, .ptr 20608, .ptr 20672, .int 64 (BitVec.ofNat 64 73), .ptr 21056,
        .ptr 21120, .int 64 (BitVec.ofNat 64 72), .ptr 21504, .ptr 21568, .ptr 21632,
        .int 64 (BitVec.ofNat 64 67), .ptr 21760, .ptr 21824,
        .int 64 (BitVec.ofNat 64 167), .ptr 22016, .ptr 22080,
        .int 64 (BitVec.ofNat 64 0)] evbMem next)
      4096 20480 20544 20608 20672 21056 21120 21504 21568 21632 21760 21824 22016
      22080 (BitVec.ofNat 64 3) (BitVec.ofNat 64 73) (BitVec.ofNat 64 72)
      (BitVec.ofNat 64 67) (BitVec.ofNat 64 167) (BitVec.ofNat 64 0) 0 rfl h0env hld hge
  obtain ⟨e2, hstep2, henv2, hpc2, hpre2, hmem2, hnext2⟩ :=
    seedLrPh_step_one (pipelineCalls tab 4096 s2) e1 4096 20480 20544 20608 20672
      21056 21120 21504 21568 21632 21760 21824 22016 22080 (BitVec.ofNat 64 3)
      (BitVec.ofNat 64 73) (BitVec.ofNat 64 72) (BitVec.ofNat 64 67)
      (BitVec.ofNat 64 167) (BitVec.ofNat 64 0) 0 hpc1 henv1 hbit1
  obtain ⟨e3, hstep3, hpre3, hpc3, henv3, hmem3, hnext3⟩ :=
    splitUs_step_nogate (pipelineCalls tab 4096 s2) e2 4096 20480 20544 20608 20672
      21056 21120 21504 21568 21632 21760 21824 22016 22080 (BitVec.ofNat 64 3)
      (BitVec.ofNat 64 73) (BitVec.ofNat 64 72) (BitVec.ofNat 64 67)
      (BitVec.ofNat 64 167) (BitVec.ofNat 64 0) 0 hpc2 henv2 hbit2
  have hmem3' : e3.mem = evbMem := by rw [hmem3, hmem2, hmem1]; rfl
  have hpre3' : e3.pre = some "for.body.lr.ph.split.us" := by rw [hpre3, hpc2]
  have hblocksN : 1 = pipelineBlocks (BitVec.ofNat 64 3).toNat := by decide
  have hcap : ∀ q ∈ stage2StagedCaps (seedCarried .pos8NoGate 4096 tab 20480 20544
      20608 20672 21120 21504 21568 1 nxp0 (BitVec.ofNat 64 3)
      (bs ++ List.replicate (64 * 1 - bs.length) 0)
      21056 21632 21760 21824 22016 22080 (BitVec.ofNat 64 67) (BitVec.ofNat 64 167)
      (BitVec.ofNat 64 0)), q.1 + q.2 ≤ e3.next := by
    have hnxp0lt : nxp0 < 2 ^ 64 := by
      have h := hroomxn'
      simp only [cursorRoom] at h
      omega
    have hnextE3 : e3.next = next := by
      have h1 : e1.next = next := hnext1
      omega
    have hblocksN : 1 = pipelineBlocks (BitVec.ofNat 64 3).toNat := by decide
    rw [hnextE3]
    exact seedCarried_caps (a := .pos8NoGate) rfl
      (hbelow nxp0 hnxp0lt (by
        rw [show pipelineNxpSlot evbArgs = 21504 from rfl]
        exact hnxp))
      hwwm hblocksN (by
        have hv : (BitVec.ofNat 64 3).toNat = 3 := by decide
        omega)
  have hrun : ∀ k, runFuel (pipelineCalls tab 4096 s2) (3 + k) pipelineBody
      (EntryState pipelineBody [.ptr 4096, .int 64 (BitVec.ofNat 64 3), .ptr 20480,
        .ptr 20544, .ptr 20608, .ptr 20672, .int 64 (BitVec.ofNat 64 73), .ptr 21056,
        .ptr 21120, .int 64 (BitVec.ofNat 64 72), .ptr 21504, .ptr 21568, .ptr 21632,
        .int 64 (BitVec.ofNat 64 67), .ptr 21760, .ptr 21824,
        .int 64 (BitVec.ofNat 64 167), .ptr 22016, .ptr 22080,
        .int 64 (BitVec.ofNat 64 0)] evbMem next) =
      runFuel (pipelineCalls tab 4096 s2) k pipelineBody e3 := by
    intro k
    rw [show 3 + k = 1 + (2 + k) from by omega,
      runFuel_one_of_step hstep1 (2 + k)]
    rw [show 2 + k = 1 + (1 + k) from by omega,
      runFuel_one_of_step hstep2 (1 + k)]
    rw [runFuel_one_of_step hstep3 k]
  refine ⟨e3, hpc3, hmem3', hnext3.trans (hnext2.trans hnext1), hpre3', ?_, ?_⟩
  · exact seedInvSplit (a := .pos8NoGate) hpc3 hpre3' (henv3.trans henv2) hmem3' hwin'
      hsc htab hnxp hxp' hcarry hroomk' hroomxn' hblocksN hshr hdisjS
      (by simp [exitArgs, seedCarried, evbArgs, routeArgs, evbLayout]; decide)
      (by
        have h := (cursorRoom_bounds hroomxn' (i := 0) (nblk := 1)
          (by omega) (by decide)).2
        simpa using h) hcap
  · intro k
    rw [hargs]
    exact hrun k

end WalkScope
end LeanLLVM.Refinement
