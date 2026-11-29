/-
# The stage-1 exit, read off the loop's own step lemma

`evbSeed` (`JsonPipelineEntryResult`) reaches the first `for.body.us.us` head
with the split invariant, the original memory `evbMem` and the split block as
its predecessor.  The single iteration that writes the entry indices is the
split shape's one step, which `PipelineBodyStep.usUs_split_step` already takes
at the first arm (`pos8NoGate` at `[1]`'s arguments).  This module reads the
exit interface off that step rather than off the block's denotation.

## What the step lemma names

At the exit test's firing branch (`r = 0`, one block) the step's conclusion is

```
∃ e j, j ≤ 1 ∧ pipelineLoopInv evbMem evbArgs base tab 1 0 e ∧
  ∀ k, runFuel … (j + k) e₃ = runFuel … k e
```

and `pipelineLoopInv … 0 e` is `pipelineLoopExit evbMem evbArgs tab e` by its
own definition, i.e. `∃ S, pipelineLoopExitAt evbMem evbArgs tab S e`.  So the
lemma names

* the exit state `e`, its program counter `for.cond.cleanup` and its predecessor;
* the memory `e.mem`, through the exit predicate's reads (`readLanes32 e.mem …`,
  `readBytes e.mem …`) and its frame `UnchangedOutside evbMem e.mem …`;
* the carried record `S` only as an existential;
* the run prefix from the public entry, with `evbSeed`'s three steps.

As stated at `66eb71b`, it does **not** name the carried record's values: the
hypothesis is `∃ S, …`, so the conclusion cannot mention `usUsSucc S …`, and
the agreed middle state's four concrete fields are not conclusions:

* `S.k = 3` — the entry count after the iteration,
* `S.xn = 0` — the escape count after the iteration,
* `S.ent = [0, 1, 2]` — the emitted entry indices,
* `e.next = routeNext evbLayout evbDoc` — the allocator cursor.

`pipelineLoopExitAt` then bounds `S.i ≤ pipelineBlocks S.n.toNat` and
`S.xn ≤ S.xn0 + 64 * S.i`; at `[1]`'s arguments (`S.n = 3`, `S.xn0 = 0`) those
give only `S.i ≤ 1` and `S.xn ≤ 64`, and nothing at all about `S.k` or `S.ent`.

**Since this module was written the step has been strengthened**:
`PipelineBodyFacts.pipelineLoopInvSplitAt` names the input record, and
`usUs_split_step`'s added conjunct gives `S' = usUsSucc S ins o p k' sw w`, the
appended stream, the count-slot read, `e.next = s.next`, `e.mem = r2.mem` and,
at the exiting budget, `pipelineLoopExitAt … S' e`.  The theorems below still
rest on the old projection only; what now remains for the literal
`[0,1,2]`/`3`/`0` is the mask unit's word identities (`w1 … w4` and
`w = vent …`), which `usUs_calls` returns as readbacks rather than as equalities
— the construction lane's `evbMaskWords` work.

## What is delivered

`EvbStage1ExitShape` is the part the old statement determines, field for field
except the four above; `EvbStage1ExitGap` names exactly those four; and
`EvbStage1ExitEvidence` is the agreed middle state, assembled only when the gap
is supplied.  The staging the loop carried is read back at the exit's own
memory for the two objects the tail needs — the document window and the POS8
table — because every region of `pipelineLoopWrites S` starts at or above
`20480` and those two end below it.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.JsonPipelineEntryResult
import LeanLLVM.JSON.Refinement.JsonEscapeFinalCopy

set_option autoImplicit false
set_option maxRecDepth 64000

namespace LeanLLVM.Refinement
namespace WalkScope

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonStage2IR
open LeanLLVM.Refinement.JsonPipelineIR
open LeanLLVM.Refinement.JsonPipelineBlockEval
open LeanLLVM.Refinement.JsonEntryIR

/-! ### The agreed middle state, split at the gap -/

/-- **The exit interface's fields the loop step determines.**  The exit state at
`for.cond.cleanup`, the loop's exit predicate at the iteration's own memory
`e.mem`, and the run prefix from the public entry.  `j` counts the control steps
from `EntryState pipelineBody evbArgs evbMem (routeNext evbLayout evbDoc)`: the
seed's three plus the one iteration's at most one. -/
structure EvbStage1ExitShape (s2 : Calls) (j : Nat) (S : PipelineLoopCarried)
    (e : State) : Prop where
  /-- The prefix is inside the seed's three steps plus the iteration's one. -/
  j_le : j ≤ 4
  /-- The loop's exit predicate, at the iteration's own memory. -/
  exitAt : pipelineLoopExitAt evbMem evbArgs evbLayout.tab S e
  /-- The public entry reaches the exit in `j` control steps, at the loop's own
  call environment. -/
  reached : ∀ k,
    runFuel (pipelineCalls evbLayout.tab evbLayout.base s2) (j + k) pipelineBody
      (EntryState pipelineBody evbArgs evbMem (routeNext evbLayout evbDoc)) =
    runFuel (pipelineCalls evbLayout.tab evbLayout.base s2) k pipelineBody e

/-- **The four fields the loop step's conclusion does not name.**  They are the
carried record's identity at the successor the iteration builds: the entry count,
the escape count, the emitted indices and the caller's cursor.  The step lemma
quantifies the record, so these are hypotheses of the assembled interface rather
than conclusions of the derivation through it. -/
structure EvbStage1ExitGap (S : PipelineLoopCarried) (e : State) : Prop where
  /-- The entry count after the one iteration. -/
  k_eq : S.k = 3
  /-- The escape count after the one iteration: `[1]` has no escapes. -/
  xn_eq : S.xn = 0
  /-- The emitted entry indices. -/
  ent_eq : S.ent = [0, 1, 2]
  /-- The exit state's allocator cursor is the entry's. -/
  next_eq : e.next = routeNext evbLayout evbDoc

/-- **The agreed middle state**: the exit predicate at the iteration's memory,
the emitted indices, both counts, the cursor, and the run prefix from the public
entry.  This is the structure the call-and-return lane consumes. -/
structure EvbStage1ExitEvidence (s2 : Calls) (j : Nat) (S : PipelineLoopCarried)
    (e : State) : Prop where
  j_le : j ≤ 4
  exitAt : pipelineLoopExitAt evbMem evbArgs evbLayout.tab S e
  k_eq : S.k = 3
  xn_eq : S.xn = 0
  ent_eq : S.ent = [0, 1, 2]
  next_eq : e.next = routeNext evbLayout evbDoc
  reached : ∀ k,
    runFuel (pipelineCalls evbLayout.tab evbLayout.base s2) (j + k) pipelineBody
      (EntryState pipelineBody evbArgs evbMem (routeNext evbLayout evbDoc)) =
    runFuel (pipelineCalls evbLayout.tab evbLayout.base s2) k pipelineBody e

/-- **The shape and the gap are the agreed middle state.**  The four fields are
the only difference; nothing else is re-derived. -/
theorem EvbStage1ExitEvidence.of_parts {s2 : Calls} {j : Nat}
    {S : PipelineLoopCarried} {e : State}
    (h : EvbStage1ExitShape s2 j S e) (hg : EvbStage1ExitGap S e) :
    EvbStage1ExitEvidence s2 j S e where
  j_le := h.j_le
  exitAt := h.exitAt
  k_eq := hg.k_eq
  xn_eq := hg.xn_eq
  ent_eq := hg.ent_eq
  next_eq := hg.next_eq
  reached := h.reached

/-! ### The step's own content, from `evbSeed` -/

/-- **The exit shape, from `evbSeed` and one `for.body.us.us` step.**  The seed's
three control steps reach the split head; `usUs_split_step` takes the one
iteration at the `pos8NoGate` arm, whose exit test fires on `[1]`'s single block
and whose successor is `for.cond.cleanup`.  The step's conclusion is the loop's
exit predicate at the successor, and its run equation composes with the seed's
into the public-entry prefix.

This is the whole of what the step lemma exposes: the four gap fields are not
among the conclusions (see the module note). -/
theorem evbStage1ExitShape {s2 : Calls} {Γ2 : MemContract}
    (hunits : PipelineUnits evbLayout.tab evbLayout.base s2 Γ2)
    (hst : pipelineStaging evbLayout.tab evbLayout.base evbArgs evbMem)
    (hbelow : pipelineStagedBelow evbLayout.tab evbLayout.base evbArgs evbMem
      (routeNext evbLayout evbDoc))
    (hwork : pipelineStage2Workspace evbLayout.tab evbLayout.base evbArgs evbMem
      (routeNext evbLayout evbDoc)) :
    ∃ (j : Nat) (S : PipelineLoopCarried) (e : State),
      EvbStage1ExitShape s2 j S e := by
  -- the seed's three steps: the split head, its invariant and the prefix
  obtain ⟨e₃, hpc₃, -, -, -, hinv, hrun₃⟩ :=
    evbSeed (tab := evbLayout.tab) (base := evbLayout.base) (s2 := s2)
      (next := routeNext evbLayout evbDoc) hst hbelow hwork
  -- the single iteration, at the exit test's firing branch
  have hcap : 64 * 1 + 63 < 2 ^ 32 := by decide
  obtain ⟨e, j, hj, hinv₀, hstep, -⟩ :=
    usUs_split_step evbLayout.tab evbLayout.base s2 Γ2 hunits 1 hcap 0 e₃ evbMem
      hinv hpc₃
  -- `pipelineLoopInv … 0` is the loop's exit predicate by definition
  have hexit : pipelineLoopExit evbMem evbArgs evbLayout.tab e := hinv₀
  obtain ⟨S, hS⟩ := hexit
  refine ⟨3 + j, S, e, ?_⟩
  refine ⟨by omega, hS, ?_⟩
  intro k
  rw [show 3 + j + k = 3 + (j + k) from by omega, hrun₃ (j + k), hstep k]

/-! ### The staging the loop carried, read back at the exit -/

/-- **The POS8 table's staging clause, as a projection.**  The table is one
conjunct of `pipelineStaging`; this names it so the exit's preserved reads do
not carry the whole 52-tuple. -/
theorem pipelineStaging_table {tab base : Nat} {args : List Value} {mem : Mem}
    (hst : pipelineStaging tab base args mem) :
    readBytes mem tab 8192 = some pos8Table := by
  obtain ⟨sc, mk, entw, ep, nk, xp, nxp, xcarry, dst, ndst, ev, nev, err,
    nxp0, ndst0, nev0, n, epcap, xpcap, dstcap, evcap, arm, bs, hargs, hn, hlim,
    hwin, htail, hb3, hzero3, hpos, htab, hsc, hcarry, hnk, hnxp, hepcap, hxp,
    hdstcap, hdst, hev, hevcap, hndst, hnev, hroomk, hroomxn, hblk, harm, hreads,
    hdisj, hbLt, hepLt⟩ := hst
  exact htab

/-- **The staging the loop carried survives the iteration.**  Every region of
`pipelineLoopWrites S` starts at or above `20480` (the carried record's fields
are the caller's own, by the exit predicate's `exitArgs`), while the document
window ends at `4160` and the POS8 table at `16384`; so the exit's frame gives
both reads at `e.mem` unchanged from `evbMem`.  The document is the staged
window, so the carried record's `doc` is `evbBlock`.

The bytes above `20480` are the iteration's own; the exit predicate's write list
is a may-have-written list, so its frame says nothing about them. -/
theorem evbStage1Exit_preserved {S : PipelineLoopCarried} {e : State}
    (hS : pipelineLoopExitAt evbMem evbArgs evbLayout.tab S e)
    (hpre : routePre evbLayout evbDoc)
    (htabEv : readBytes evbMem evbLayout.tab 8192 = some pos8Table) :
    readBytes e.mem evbLayout.base 64 = some evbBlock ∧
      S.doc = evbBlock ∧
      readBytes e.mem evbLayout.tab 8192 = some pos8Table := by
  obtain ⟨-, hexitArgs, -, -, -, -, -, -, -, -, -, hwin, -, hframe, -, -, -, -, -⟩ := hS
  obtain ⟨-, hb3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := hpre
  -- the carried record's addresses are the caller's
  simp only [exitArgs, evbArgs, routeArgs, evbLayout, evbDoc] at hexitArgs
  obtain ⟨hb, hn, hsc, hmk, hew, hep, hnk, hxp, hnxp, hxc, -, -, -, -, -, -, -⟩ :=
    hexitArgs
  -- every write region starts above the two preserved objects
  have hregs : ∀ r ∈ pipelineLoopWrites S, 20480 ≤ r.1 := by
    intro r hr
    simp only [pipelineLoopWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
  have hframeAt : ∀ {a k : Nat}, a + k ≤ 20480 →
      readBytes e.mem a k = readBytes evbMem a k := by
    intro a k h
    refine readBytes_of_UnchangedOutside hframe (fun x hx1 hx2 r hr hcon => ?_)
    have := hregs r hr
    omega
  -- the document window and the table, at the exit's own memory
  have hdocE : readBytes e.mem evbLayout.base 64 = some evbBlock := by
    rw [hframeAt (a := evbLayout.base) (k := 64) (by unfold evbLayout; decide)]
    exact evbWindow_read hsep hb3
  have htabE : readBytes e.mem evbLayout.tab 8192 = some pos8Table := by
    rw [hframeAt (a := evbLayout.tab) (k := 8192) (by unfold evbLayout; decide)]
    exact htabEv
  -- the carried record's document is the staged window
  have hblocks : pipelineBlocks S.n.toNat = 1 := by
    rw [hn.symm]
    decide
  have hdocS : readBytes e.mem evbLayout.base 64 = some S.doc := by
    have h := hwin
    rw [hb.symm, hblocks, Nat.mul_one] at h
    simpa only [evbLayout] using h
  have hdocEq : S.doc = evbBlock :=
    Option.some.inj (hdocS.symm.trans hdocE)
  exact ⟨hdocE, hdocEq, htabE⟩

/-- **What the exit predicate fixes at `[1]`'s arguments.**  The carried
record's length argument is the staged three bytes, so its block count is one;
the escape count's *initial* value is zero.  The post-iteration counts are only
bounded: `S.i ≤ 1` and `S.xn ≤ 64`.  This is exactly the reach of the step
lemma's conclusion — the successor's `k` and `ent` have no conjunct at all. -/
theorem evbStage1Exit_bounds {S : PipelineLoopCarried} {e : State}
    (hS : pipelineLoopExitAt evbMem evbArgs evbLayout.tab S e)
    (hpre : routePre evbLayout evbDoc) :
    S.n = BitVec.ofNat 64 3 ∧ pipelineBlocks S.n.toNat = 1 ∧ S.i ≤ 1 ∧
      S.xn0 = 0 ∧ S.xn ≤ 64 := by
  obtain ⟨-, hexitArgs, -, -, -, -, -, -, -, -, hxngrow, -, -, -, hi, hnxp0, hxn0lt,
    -, -⟩ := hS
  obtain ⟨-, hb3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := hpre
  simp only [exitArgs, evbArgs, routeArgs, evbLayout, evbDoc] at hexitArgs
  obtain ⟨-, hn, -, -, -, -, -, -, hnxp, -, -, -, -, -, -, -, -⟩ := hexitArgs
  have hSn : S.n = BitVec.ofNat 64 3 := hn.symm
  have hSnxp : S.nxp = evbLayout.nxp := hnxp.symm
  have hblocks : pipelineBlocks S.n.toNat = 1 := by
    rw [hSn]
    decide
  have hi1 : S.i ≤ 1 := by
    rw [hblocks] at hi
    exact hi
  have hnxpEq : S.xn0 = 0 := by
    have h1 : readBytes evbMem S.nxp 8 = some (wordBytes 8 S.xn0) := hnxp0
    rw [hSnxp] at h1
    have h2 : wordBytes 8 S.xn0 = wordBytes 8 0 :=
      Option.some.inj (h1.symm.trans (evb_stage_nxp hsep))
    exact natToBytes8_inj (by omega : S.xn0 < 2 ^ 64) (by decide) h2
  refine ⟨hSn, hblocks, hi1, hnxpEq, ?_⟩
  rw [hnxpEq] at hxngrow
  omega

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.WalkScope.EvbStage1ExitEvidence.of_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvbStage1ExitEvidence.of_parts

/-- info: 'LeanLLVM.Refinement.WalkScope.pipelineStaging_table' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pipelineStaging_table

/-- info: 'LeanLLVM.Refinement.WalkScope.evbStage1ExitShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evbStage1ExitShape

/-- info: 'LeanLLVM.Refinement.WalkScope.evbStage1Exit_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evbStage1Exit_preserved

/-- info: 'LeanLLVM.Refinement.WalkScope.evbStage1Exit_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evbStage1Exit_bounds

end WalkScope
end LeanLLVM.Refinement
