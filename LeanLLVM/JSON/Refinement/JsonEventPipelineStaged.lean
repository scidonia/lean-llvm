/-
# Route B's evidence premise, at `[1]`'s one staged point

`evb_pipeline_result` (`JsonEventPipelineResult`) takes the stage-2 outcome
evidence universally over every behaviour of the pinned body:

```
∀ args mem next o ndst' nev', pipelineStaging evbLayout.tab evbLayout.base args mem →
  BehFromState evbPipelineCalls pipelineBody (EntryState pipelineBody args mem next) o →
  pipelineOutputExtents args o ndst' nev' → Stage2OutcomeEvidence evbLayout.base args mem ndst' nev' o
```

Its proof applies that premise exactly once — at `evbArgs`, `evbMem`,
`routeNext evbLayout evbDoc`, the accepting outcome, and the pair the units post
reports.  This module supplies that one instance and a version of the result that
takes it instead of the universal.

## What the instance is

`evb_evidence_at_staged` builds `Stage2OutcomeEvidence` at the literal from the
route's precondition and the staged consumer's four caller-visible rows: the
`ndst` slot's zero, the empty destination read at zero, the event read at
`nev'`, and `nev' = evbEvents.length`.  Everything else the evidence asks for is
`[1]`'s own: the document read (`stagedDoc_read`), its acceptance
(`evb_parse`), its ASCII window (`skip_sound`), its record trace (`evb_records`,
the arena accounting therefore zero), and the staged cursor (`evb_stage_ndst`).

`evb_evidence_of_staged` is the same instance at the run `evb_caller_result_staged`
produces: its hypotheses are the staged consumer's (the layout rows, the staged
entry, `[1]`'s document and entry stream), and its conclusion names the evidence
at the memory that run returns.  The five payload groups do not occur: the
staged consumer does not take them, and the evidence's accepted branch at `[1]`
is its own trace, not the walk's dispatch.

## What the instance replaces

`evb_pipeline_result_at_staged` is route B's conclusion with the universal
premise replaced by the instance.  The pipeline's own run and its two count rows
(`nk`, `nxp`) stay hypotheses: they are the stage-1 loop's and the tail's record,
not the stage-2 call's, and the staged consumer's conclusion does not read them.
What the instance supplies is exactly the evidence's share — the arena's extent
and accounting, the event stream, and through them the canonical value and the
certificate.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.JsonEventPipelineResult
import LeanLLVM.JSON.Refinement.JsonEventCallerResultEntry

set_option autoImplicit false

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The evidence at the literal point -/

/-- **The evidence instance at the route's one staged point.**  At `evbArgs` and
`evbMem` the evidence's accepted branch is `[1]`'s: the document it reads is the
staged one (`stagedDoc_read`), the tape is `evbTape` (`evb_parse`), the window is
ASCII (`skip_sound`), and the trace is `evbRecords` (`evb_records`), whose arena
accounting is zero.  The caller supplies the two rows the staged consumer's
return carries that the evidence reads: the empty destination read at zero and
the event read at `nev'`.  Neither the `ndst` slot's zero nor `nev'`'s value is
among them: the evidence's cursor is the one `evbMem` stages (`evb_stage_ndst`)
plus `evbRecords`' zero accounting, and its event extent is whatever the read
uses — so the returned slot words and the stream's width are conclusions of the
result rather than data of the evidence. -/
theorem evb_evidence_at_staged {m : Mem} {nev' : Nat}
    (hpre : routePre evbLayout evbDoc)
    (hdst : readBytes m evbLayout.dst 0 = some ([] : List UInt8))
    (hev : readBytes m evbLayout.ev nev' = some evbEvents) :
    Stage2OutcomeEvidence evbLayout.base evbArgs evbMem 0 nev'
      (.ret (some (.int 64 1)) m) := by
  obtain ⟨-, hb3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := hpre
  have hn : (BitVec.ofNat 64 evbDoc.length).toNat = evbDoc.length :=
    bitVecOfNat_toNat (by decide)
  simp only [Stage2OutcomeEvidence, evbArgs, routeArgs]
  refine ⟨evbDoc, hn, ?_, Or.inl ⟨trivial, ?_, evbTape, evbRecords, [], evbEvents,
    evb_parse, hdst, hev, evb_events, evb_records, 0, evb_stage_ndst hsep, ?_⟩⟩
  · rw [hn]
    exact stagedDoc_read evbLayout evbDoc hsep hb3
  · rw [show pipelineBlocks evbDoc.length = JsonScanSpec.blocksOf evbDoc.length
        from rfl]
    exact skip_sound evbDoc (by decide : ∀ x ∈ evbDoc, x.toNat < 0x80)
  · rw [evb_arenaExtent_nil]

/-! ### The evidence at the staged consumer's run -/

namespace WalkScope

open LeanLLVM.Refinement.JsonStage2IR

/-- **The instance, from the staged consumer's own hypotheses.**  `[1]`'s
caller result returns the accepting verdict at a memory whose four caller-visible
rows are the evidence's; at that memory the evidence holds at the reported event
extent with the arena at zero.  The hypotheses are the staged consumer's — the
layout rows, the staged entry given by `WalkInv` and the entry memory, and the
document with its entry stream — and no payload group occurs among them. -/
theorem evb_evidence_of_staged {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G}
    {s₀ : State}
    (hpre : routePre evbLayout evbDoc)
    (hstageWord : readBytes m0 G.ndst 8 = readBytes evbMem evbLayout.ndst 8)
    (hndstG : G.ndst = evbLayout.ndst)
    (hnevG : G.nev = evbLayout.nev)
    (hdstG : G.dst = evbLayout.dst)
    (hevG : G.ev = evbLayout.ev)
    (hnev0 : G.nev0 = 0)
    (hInv₀ : WalkInv G (walkSeed G S) s₀) (hmem : s₀.mem = walkEntryMem G S)
    (hbs : G.bs = evbDoc) (hent : G.ent = [0, 1, 2]) :
    ∃ (q nev' : Nat) (m : Mem),
      runFuel (stage2Calls stage2SubCalls) (9 + 2 + 16 + 2 + 11 + (q + 2))
          stage2Body s₀ = some (.ret (some (.int 64 1)) m) ∧
      nev' = evbEvents.length ∧
      readBytes m evbLayout.ndst 8 = some (wordBytes 8 0) ∧
      readBytes m evbLayout.dst 0 = some ([] : List UInt8) ∧
      readBytes m evbLayout.ev nev' = some evbEvents ∧
      Stage2OutcomeEvidence evbLayout.base evbArgs evbMem 0 nev'
        (.ret (some (.int 64 1)) m) := by
  obtain ⟨q, m, nev', -, hrun, -, hndst, -, hnev, hdst, hev, -, -⟩ :=
    evb_caller_result_staged hpre hstageWord hndstG hnevG hdstG hevG hnev0
      hInv₀ hmem hbs hent
  exact ⟨q, nev', m, hrun, hnev, hndst, hdst, hev,
    evb_evidence_at_staged hpre hdst hev⟩

end WalkScope

/-! ### The result at the instance

Route B's conclusion, with the universal evidence premise replaced by the
instance and nothing else changed.  The evidence's two jobs — the arena's extent
(`ndstU = 0`, the destination empty at it) and the event stream at the reported
extent — are its own accepted branch's; the emission at those buffers is
`evb_emission_of_evidence`, and the caller's rows fix its arena to `[]` and its
stream to `evbEvents` by the uniqueness of a read at one address. -/

/-- **`[1]`'s result at the evidence instance.**  At the returned memory of the
pipeline's own accepting run, the counts are the memory's words, the reported
extents are `0` and `nev'`, the arena is empty, the event stream is `evbEvents`,
and the indexed decoder at those buffers returns the reference's canonical value
with a certificate — from the one instance of the evidence premise, not from a
universal one and not from the five payload groups. -/
theorem evb_pipeline_result_at_staged
    (hpre : routePre evbLayout evbDoc)
    {m : Mem} {nk' nxp' nev' : Nat}
    (hrun : runFuel evbPipelineCalls (pipelineBudget evbArgs evbMem)
        JsonPipelineIR.pipelineBody
        (EntryState JsonPipelineIR.pipelineBody evbArgs evbMem
          (routeNext evbLayout evbDoc)) =
      some (.ret (some (.int 64 1)) m))
    (hnk : readBytes m evbLayout.nk 8 = some (wordBytes 8 nk'))
    (hnxp : readBytes m evbLayout.nxp 8 = some (wordBytes 8 nxp'))
    (hnev : nev' = evbEvents.length)
    (hndst : readBytes m evbLayout.ndst 8 = some (wordBytes 8 0))
    (hnevSlot : readBytes m evbLayout.nev 8 = some (wordBytes 8 nev'))
    (hdst : readBytes m evbLayout.dst 0 = some ([] : List UInt8))
    (hev : readBytes m evbLayout.ev nev' = some evbEvents) :
    ∃ (nk' nxp' ndstU nev' : Nat) (arena evs : List UInt8),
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
  have hndstLt : 0 < 2 ^ 64 := by decide
  have hnevLt : nev' < 2 ^ 64 := by
    rw [hnev]
    exact evbEvents_length_lt
  have hext : pipelineOutputExtents evbArgs (.ret (some (.int 64 1)) m) 0 nev' := by
    simp only [pipelineOutputExtents, evbArgs, routeArgs]
    exact ⟨hndstLt, hnevLt, hndst, hnevSlot⟩
  have hEv : Stage2OutcomeEvidence evbLayout.base evbArgs evbMem 0 nev'
      (.ret (some (.int 64 1)) m) :=
    evb_evidence_at_staged hpre hdst hev
  obtain ⟨arena', evs', -, -, hdstR, hevR, hcanon, hcert⟩ :=
    evb_emission_of_evidence hpre hext hEv
  have harena : arena' = [] := Option.some.inj (hdstR.symm.trans hdst)
  have hevs' : evs' = evbEvents := Option.some.inj (hevR.symm.trans hev)
  rw [harena, hevs'] at hcanon
  refine ⟨nk', nxp', 0, nev', [], evbEvents, hrun, hnk, hnxp, rfl, hndst, hnevSlot,
    hdst, hev, rfl, rfl, hnev, hcanon, hcert⟩

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.evb_evidence_at_staged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evb_evidence_at_staged

/-- info: 'LeanLLVM.Refinement.WalkScope.evb_evidence_of_staged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WalkScope.evb_evidence_of_staged

/-- info: 'LeanLLVM.Refinement.evb_pipeline_result_at_staged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evb_pipeline_result_at_staged

end LeanLLVM.Refinement
