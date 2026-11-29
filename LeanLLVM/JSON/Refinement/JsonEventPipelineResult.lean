/-
# The event route's result at the public modelled pipeline entry

`evb_run_to_emission` (`JsonEventEmission`) states the emission from an
**accepting** run of `pipelineBody` at the caller's staged entry, together with
the run's units post, its extent pair and the arena word.  Its hypotheses leave
three things open for a caller starting at the entry: the accepting verdict, the
specification post at that verdict, and the arena cursor's word.  This module
closes them from the pipeline's own records.

# What is assumed

Two groups, both about the stage-2 walk and neither about this result:

1. **The walk's payload groups.**  `pipeline_satisfies_at_stage2_of_exitStage2`
   proves the pinned pipeline body satisfies `Γ_pipeline_units` at the concrete
   stage-2 selection `envForStage2Work evbLayout.tab stage2SubCalls`, given the
   five payload groups the walk's dispatch consumes.  Those groups are the walk's
   open premises — the continuing entry's and the last entry's rows — not a
   statement about `[1]`'s output.
2. **The walk's outcome evidence.**  `hev` is the producer `Γ_stage2work`'s
   consumer asks for (`pipeline_satisfies_stage2_of_evidence`): at every
   behaviour of the pipeline it supplies the walk's evidence — the parsed tape,
   the record trace and the arena accounting.  It is the one call-side record the
   pipeline's own refinement does not state, and it is listed as an external
   assumption rather than assumed twice.

Nothing else is supplied: the verdict, both counts, both payloads, the canonical
value and the certificate are conclusions.

# What is derived

* the run at `EntryState pipelineBody evbArgs evbMem (routeNext evbLayout evbDoc)`
  returns `some (.ret (some (.int 64 1)) m)` — the accepting verdict, from the
  specification post at the same run and `[1]`'s parser acceptance;
* the units post at that run, from the pipeline's `Satisfies` at
  `Γ_pipeline_units`;
* the two extents: the arena cursor is the staged zero and the event cursor is
  the trace's width, the first from the evidence's accounting and the second from
  its record trace;
* the two payloads: the arena is empty and the event stream is `evbEvents`;
* the indexed decoder at exactly those buffers returns
  `scalarCanonValueOfBytes evbDoc`, and the certificate names the linked unit.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.JsonEventEmission
import LeanLLVM.JSON.Refinement.JsonStage2Hsem
import LeanLLVM.JSON.Refinement.PipelineDischarge
import LeanLLVM.JSON.Refinement.JsonStage2WalkFlushPost

set_option autoImplicit false

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The pipeline's call environment at the route's staging

The pipeline calls its stage-2 callee through `envForStage2Work`, the selection
that runs the walk at the fixed adapter record.  The route's table and base are
`evbLayout`'s, so the pipeline's own argument list is `evbArgs` and the memory it
starts in is `evbMem`. -/

/-- The stage-2 selection the pipeline's own refinement uses: the walk at the
work space the route stages. -/
def evbStage2Selection : Calls :=
  WalkScope.envForStage2Work evbLayout.tab stage2SubCalls

/-- The pipeline's call environment at the route's staging. -/
def evbPipelineCalls : Calls :=
  JsonPipelineIR.pipelineCalls evbLayout.tab evbLayout.base evbStage2Selection

/-! ### The run, from the walk's groups

`evb_run_terminates` takes the pipeline's units record as a hypothesis.  At the
route's staging that record is the pipeline body's own theorem, so the
terminating run is a conclusion rather than an assumption. -/

/-- **The pipeline run at the public entry terminates at the walk's own groups.**
The run returns a value and the units post at the route's arguments, with the
verdict left where the post leaves it. -/
theorem evb_pipeline_terminates
    (hcont : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HcontPayload G)
    (hrows : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HcontClassRows G)
    (hlast : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HlastPayload G)
    (hlastRows : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HlastClassRows G)
    (hlastArms : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HlastArmRows G)
    (hpre : routePre evbLayout evbDoc) :
    ∃ (v : Value) (m : Mem),
      runFuel evbPipelineCalls (pipelineBudget evbArgs evbMem)
          JsonPipelineIR.pipelineBody
          (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
            (routeNext evbLayout evbDoc)) =
        some (.ret (some v) m) ∧
      pipelineUnitsPost evbArgs evbMem (routeNext evbLayout evbDoc)
        (.ret (some v) m) :=
  evb_run_terminates
    (pipeline_satisfies_at_stage2_of_exitStage2 evbLayout.tab
      hcont hrows hlast hlastRows hlastArms evbLayout.base)
    hpre

/-! ### The specification at the run's own behaviour

`pipeline_satisfies_stage2_of_evidence` turns the units record and the walk's
evidence into the specification record at the same call environment.  Its post is
`Sigma_pipeline stage2EventRel`, which names the parser's answer at the run's own
outcome. -/

/-- The specification record's post at the route's arguments, at an outcome. -/
abbrev evbSigma (o : Outcome) : Prop :=
  Sigma_pipeline stage2EventRel evbLayout.base evbArgs evbMem
    (routeNext evbLayout evbDoc) o

/-- **The accepting verdict, from the specification post and `[1]`'s parse.**
At a returning outcome the specification's verdict is one of the ABI's two
words, and acceptance is the reference parser's: the document `[1]` parses, so
the refuse word is excluded.  The derivation is stated at the outcome's own
`verdict` and memory, so no caller chooses either. -/
theorem evb_sigma_verdict {verdict : BitVec 64} {m : Mem}
    (hpre : routePre evbLayout evbDoc)
    (h : evbSigma (.ret (some (.int 64 verdict)) m)) :
    verdict = 1 := by
  obtain ⟨-, hb3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := hpre
  simp only [evbSigma, Sigma_pipeline, evbArgs, routeArgs] at h
  obtain ⟨bs, -, -, -, -, -, hlen, hread, -, -, -, -, -, hverdict, hacc, -, -, -⟩ := h
  have hn : (BitVec.ofNat 64 evbDoc.length).toNat = evbDoc.length :=
    bitVecOfNat_toNat (by decide)
  rw [hn] at hread
  have hbs : bs = evbDoc :=
    Option.some.inj (hread.symm.trans (stagedDoc_read evbLayout evbDoc hsep hb3))
  subst hbs
  rcases hverdict with h0 | h1
  · subst h0
    have hnone : ¬ (∃ t : Tape,
        parseBytes Limits.default (ByteString.literal evbDoc) = .ok t) :=
      fun ht => absurd (hacc.mpr ht) (by decide)
    exact absurd ⟨evbTape, evb_parse⟩ hnone
  · exact h1

/-! ### The result at the entry

The run's verdict, both counts, both payloads and the canonical value, at the
memory the run returns.  The evidence supplies the arena's accounting and the
trace; the units post supplies the counts and the extent pair; the emission
theorem reads the indexed decoder at those buffers. -/

set_option maxHeartbeats 1600000 in
/-- **`[1]`'s result at the public pipeline entry.**  The run starts at
`EntryState pipelineBody evbArgs evbMem (routeNext evbLayout evbDoc)`, returns the
accepting verdict `1` at a memory `m`, and at that memory:

* the entry count slot holds the loop's count `nk'` and the escape count slot
  holds `nxp'`;
* the arena cursor is `0` and the event cursor is the trace's width;
* the arena's payload is empty and the event payload is `evbEvents`;
* the indexed decoder at exactly those buffers returns the reference's canonical
  value for `evbDoc`, and the certificate names the linked unit. -/
theorem evb_pipeline_result
    (hcont : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HcontPayload G)
    (hrows : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HcontClassRows G)
    (hlast : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HlastPayload G)
    (hlastRows : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HlastClassRows G)
    (hlastArms : ∀ {m0 : Mem} (G : WalkGeom m0), WalkScope.HlastArmRows G)
    (hpre : routePre evbLayout evbDoc)
    (hev : ∀ (args : List Value) (mem : Mem) (next : Nat) (o : Outcome)
        (ndst' nev' : Nat),
      pipelineStaging evbLayout.tab evbLayout.base args mem →
      BehFromState evbPipelineCalls JsonPipelineIR.pipelineBody
        (EntryState JsonPipelineIR.pipelineBody args mem next) o →
      pipelineOutputExtents args o ndst' nev' →
      Stage2OutcomeEvidence evbLayout.base args mem ndst' nev' o) :
    ∃ (m : Mem) (nk' nxp' ndstU nev' : Nat) (arena evs : List UInt8),
      runFuel evbPipelineCalls (pipelineBudget evbArgs evbMem)
          JsonPipelineIR.pipelineBody
          (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
            (routeNext evbLayout evbDoc)) =
        some (.ret (some (.int 64 1)) m) ∧
      readBytes m evbLayout.nk 8 = some (wordBytes 8 nk') ∧
      readBytes m evbLayout.nxp 8 = some (wordBytes 8 nxp') ∧
      ndstU = 0 ∧
      readBytes m evbLayout.ndst 8 = some (wordBytes 8 ndstU) ∧
      readBytes m evbLayout.nev 8 = some (wordBytes 8 nev') ∧
      readBytes m evbLayout.dst ndstU = some arena ∧
      readBytes m evbLayout.ev nev' = some evs ∧
      arena = [] ∧
      evs = evbEvents ∧
      nev' = evbEvents.length ∧
      (eventsOfBytesIndexed (ByteString.literal evbDoc)
          (ByteString.literal evs) (ByteString.literal arena)).bind valueOfEvents =
        scalarCanonValueOfBytes evbDoc ∧
      Nonempty EvbCertificate := by
  have hunits : Satisfies evbPipelineCalls JsonPipelineIR.pipelineBody
      (Γ_pipeline_units evbLayout.tab evbLayout.base) :=
    pipeline_satisfies_at_stage2_of_exitStage2 evbLayout.tab
      hcont hrows hlast hlastRows hlastArms evbLayout.base
  have hspecS : Satisfies evbPipelineCalls JsonPipelineIR.pipelineBody
      (Γ_pipeline_stage2 evbLayout.tab evbLayout.base) :=
    pipeline_satisfies_stage2_of_evidence hunits hev
  obtain ⟨v, m, hrun, hpost⟩ := evb_run_terminates hunits hpre
  have hspecPre : pipelineSpecPre evbLayout.tab evbLayout.base evbArgs evbMem
      (routeNext evbLayout evbDoc) :=
    routeSpecPre evbLayout evbDoc hpre
  have hbeh : BehFromState evbPipelineCalls JsonPipelineIR.pipelineBody
      (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
        (routeNext evbLayout evbDoc)) (.ret (some v) m) :=
    Or.inr ⟨pipelineBudget evbArgs evbMem, hrun⟩
  have hspec : evbSigma (.ret (some v) m) :=
    ((hspecS evbArgs evbMem (routeNext evbLayout evbDoc) hspecPre).2
      (.ret (some v) m)) hbeh
  -- the units post's own verdict word, and the value's shape from its match
  simp only [pipelineUnitsPost, evbArgs, routeArgs] at hpost
  split at hpost
  · exact hpost.elim
  · rename_i _o0 verdict m' heq
    injection heq with hsome hm
    injection hsome with hval
    -- `hval : v = .int 64 verdict` and `hm` relates the two memories
    obtain ⟨hverdict, nk', nxp', ndstU, ndst', nev', ent, ps, out, evs,
      c₂, ctype₂, cst₂, tok₂, s₂, z₂, e₂, d₂, alloc₂, allocEnd₂,
      hUle, hext, hnk, hnxp, hent, hxp, hdst, hevRead, herr, hunch⟩ := hpost
    -- the specification at the same verdict
    have hspec' : evbSigma (.ret (some (.int 64 verdict)) m') := by
      rw [← hval, ← hm]
      exact hspec
    have hverdict1 : verdict = 1 := evb_sigma_verdict hpre hspec'
    subst hverdict1
    -- the accepting run, at the value's own shape
    have hrun' : runFuel evbPipelineCalls (pipelineBudget evbArgs evbMem)
        JsonPipelineIR.pipelineBody
        (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
          (routeNext evbLayout evbDoc)) =
        some (.ret (some (.int 64 1)) m') := by
      rw [← hm, ← hval]
      exact hrun
    have hspec'' : evbSigma (.ret (some (.int 64 1)) m') := by
      rw [← hm, ← hval]
      exact hspec
    -- the units post's extent pair, at the outcome's own shape
    have hext' : pipelineOutputExtents evbArgs
        (.ret (some (.int 64 1)) m') ndstU nev' := by
      rw [← hm, ← hval]
      simpa only [evbArgs, routeArgs] using hext
    -- the walk's evidence at the accepting outcome, and the arena's word
    have hbeh' : BehFromState evbPipelineCalls JsonPipelineIR.pipelineBody
        (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
          (routeNext evbLayout evbDoc)) (.ret (some (.int 64 1)) m') :=
      Or.inr ⟨pipelineBudget evbArgs evbMem, hrun'⟩
    have hEv : Stage2OutcomeEvidence evbLayout.base evbArgs evbMem ndstU nev'
        (.ret (some (.int 64 1)) m') :=
      hev evbArgs evbMem (routeNext evbLayout evbDoc) (.ret (some (.int 64 1)) m')
        ndstU nev' (evb_staging hpre) hbeh' hext'
    obtain ⟨arena₀, hndstU, hreadA₀, har₀, hall₀⟩ :=
      evb_arena_extent_zero_of_evidence hpre hext' hEv
    have hndst : readBytes m' evbLayout.ndst 8 = some (wordBytes 8 0) := by
      rw [← hndstU]
      have hslot : readBytes m' evbLayout.ndst 8 = some (wordBytes 8 ndstU) := by
        have h := hext'
        simp only [pipelineOutputExtents, evbArgs, routeArgs] at h
        exact h.2.2.1
      exact hslot
    obtain ⟨hrunE, arena, evsOut, hndstR, hnevR, hdstR, hevR, hcanon, hcert⟩ :=
      evb_run_to_emission hpre hrun' hext' hspec'' hndst
    obtain ⟨evsE, hevReadE, hevsEq⟩ := evb_events_of_evidence hpre hEv
    have har : arena = ([] : List UInt8) :=
      (Option.some.inj (hreadA₀.symm.trans hdstR)).symm.trans har₀
    have hevs : evsOut = evbEvents :=
      (Option.some.inj (hevReadE.symm.trans hevR)).symm.trans hevsEq
    have hnevLen : nev' = evbEvents.length := by
      have hlen := JsonEntrySteps.readBytes_length m' evbLayout.ev nev' hevR
      rw [hevs, evbEvents_length] at hlen
      rw [evbEvents_length]
      exact hlen.symm
    refine ⟨m', nk', nxp', ndstU, nev', arena, evsOut, hrunE, hnk, hnxp,
      hndstU, hndstR, hnevR, hdstR, hevR, har, hevs, hnevLen, hcanon, hcert⟩
  · exact hpost.elim

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.evb_pipeline_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evb_pipeline_terminates

/-- info: 'LeanLLVM.Refinement.evb_sigma_verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evb_sigma_verdict

/-- info: 'LeanLLVM.Refinement.evb_pipeline_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evb_pipeline_result

end LeanLLVM.Refinement
