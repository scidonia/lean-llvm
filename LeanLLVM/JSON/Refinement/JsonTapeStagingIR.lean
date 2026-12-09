/-
The staging IR's refinement rows, at the model's own outcome.

The five theorems restate the landed staging rows at the model's `stage`: the
document gate's length and byte-order-mark refusals with the model's own status,
header and frame; the accepted document's walk pre-state with the entry and
escape arrays read as `s.ep` and `s.xp`; the empty document's tail with the
model's empty arrays; the 64-byte block loop's invariant, establishment,
preservation and exit at `pc = "120"` with exact path counts; and the whole
gate-and-loop run from the model's accepted outcome to the walk call at
`pc = "120"` with the model's arrays, escape count and quote accumulator.

The module does not certify the body's UTF-8 verdict or the UTF-8 refusal: the
UTF-8 call is outside the pinned fixture, so the model's UTF-8 arm is excluded
by `r.reason ≠ rBadUtf8`.  It also does not certify the `any_hi` dispatch, which
is written by a store the fixture does not contain, nor the walk itself or the
post-walk status packing: `WalkStaged` is the walk's pre-state and these rows
stop there.  The `malloc`-failure arm (`stageCallsNull`, status 5) has no model
counterpart and is not restated, the inline fast lane `@leanllvm_json_tape_flat`
is outside the fixture, and the single-block nonempty document is carried by the
walk pre-state row rather than by the loop chain, which needs a gate head of at
least two blocks.  No `StageExit` value or `tapeStaging_refines` instance is
claimed: the staged arm's frame is not available from the rows.
-/

import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Refusals
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm1
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm2
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm3
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopEntry
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopExit
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopStep
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopEmpty
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopWalk
import LeanLLVM.JSON.Refinement.JsonTapeStaging.GateRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSupply

namespace LeanLLVM.Refinement

set_option autoImplicit false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonTapeStaging

/-- The model's document refusals are the gate's, at the IR's own result.  For
every frame satisfying `StagePre`, every refusal `r` of `stage` whose reason is
not the UTF-8 reason is the gate's: the run returns `r`'s status word, writes
`r`'s own forty-eight-byte header, changes nothing outside it, and `r`'s status
is `1` or `2`. -/
theorem staging_refusal_dispatch (l : Limits) (bs : List UInt8) (r : PRefusal)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbslt : bs.length < 2 ^ 64)
    (hstage : stage l bs = .error r) (hreason : r.reason ≠ rBadUtf8) :
    ∃ M' : Mem,
      (r.status = 1 ∨ r.status = 2) ∧
      runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some (.int 64 (BitVec.ofNat 64 r.status))) M') ∧
      readBytes M' fr.out 48 = some
        (headerBytes r.status r.reason r.found r.lit r.offset r.count) ∧
      UnchangedOutside mem M' [(fr.out, 48)] := by
  -- The staging refusal is the gate's refusal.
  have hgate : stageGate l bs = .error r := by
    have h' := hstage
    unfold stage at h'
    split at h'
    · rename_i r0 hr0
      cases h'
      exact hr0
    · cases h'
  by_cases hlong : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1
  · -- the input bound is exceeded: status 2, offset `bs.length`
    rw [stageGate_inputTooLong l bs hlong] at hgate
    cases hgate
    obtain ⟨M', hrun, hhdr, hframe⟩ :=
      (staging_gate_refusals l bs hpre hmaxlt hbslt).1 hlong
    exact ⟨M', Or.inr rfl, hrun, hhdr, hframe⟩
  · by_cases hbom : (bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
        bs[2]? = some 0xBF) = true
    · -- the byte-order mark: status 1, reason 16, offset 0
      rw [stageGate_bom l bs hlong hbom] at hgate
      cases hgate
      have hb := hbom
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨h3, h0⟩, h1⟩, h2⟩ := hb
      obtain ⟨M', hrun, hhdr, hframe⟩ :=
        (staging_gate_refusals l bs hpre hmaxlt hbslt).2.1 hlong h3 h0 h1 h2
      exact ⟨M', Or.inl rfl, hrun, hhdr, hframe⟩
    · have hbomF : (bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
          bs[2]? = some 0xBF) = false := by
        cases hb' : (bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
            bs[2]? = some 0xBF)
        · rfl
        · exact absurd hb' hbom
      by_cases hutf : kUtf8Verdict bs = false
      · -- the UTF-8 verdict, excluded by `hreason`
        rw [stageGate_badUtf8 l bs hlong hbomF hutf] at hgate
        cases hgate
        exact (hreason rfl).elim
      · -- the gate passes, contradicting the refusal
        have hutf' : kUtf8Verdict bs = true := by
          cases bk : kUtf8Verdict bs
          · exact absurd bk hutf
          · rfl
        have hgok : stageGate l bs = .ok () := by
          unfold stageGate
          rw [ite_eq_right hlong, ite_eq_right hbom]
          by_cases hb : Bool.not (kUtf8Verdict bs) = true
          · rw [hutf'] at hb
            exact absurd hb (by decide)
          · rw [ite_eq_right hb]
        rw [hgok] at hgate
        cases hgate

/-- The model's accepted document is the walk's pre-state.  For a non-empty
document the model stages and the length and policy bounds hold, the emitted
gate-and-loop path reaches `pc = "120"` within `stageGateBudget + blocksOf
bs.length + 2` steps with `WalkStaged` read at the model's `s.ep` and `s.xp`
and the twelve walk argument cells present at the walk's call. -/
theorem staging_staged_supply (l : Limits) (bs : List UInt8) (s : Staged)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hstage : stage l bs = .ok s)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      readLanes32 st.mem fr.arena.ep s.ep.length = some s.ep ∧
      readLanes32 st.mem fr.arena.xp s.xp.length = some s.xp ∧
      readBytes st.mem fr.xcount 8 = some (wordBytes 8 s.xp.length) ∧
      lookupName st.env "%0"   = some (.ptr fr.data) ∧
      lookupName st.env "%70"  = some (.ptr fr.arena.win) ∧
      lookupName st.env "%1"   = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName st.env "%60"  = some (.ptr fr.arena.ep) ∧
      lookupName st.env "%111" = some (.int 64 (BitVec.ofNat 64 s.ep.length)) ∧
      lookupName st.env "%64"  = some (.ptr fr.arena.xp) ∧
      lookupName st.env "%67"  = some (.ptr fr.arena.scratch) ∧
      lookupName st.env "%47"  = some (.int 64 (BitVec.ofNat 64 (bs.length + 64))) ∧
      lookupName st.env "%11"  = some (.ptr (fr.alloc + 80)) ∧
      lookupName st.env "%17"  = some (.ptr (fr.alloc + 216)) ∧
      lookupName st.env "%12"  = some (.ptr (fr.alloc + 104)) := by
  -- The staged record is the model's accepted outcome.
  have hs : s = { ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } := by
    have h' := hstage
    unfold stage at h'
    split at h'
    · cases h'
    · have hEq : ({ ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } :
          Staged) = s := by
        simpa only [Except.ok.injEq] using h'
      exact hEq.symm
  have hep : s.ep = kEntryPositions bs := by
    rw [hs]
    exact (kEntryPositions_eq bs).symm
  have hxp : s.xp = kEscapePositions bs := by
    rw [hs]
    exact (kEscapePositions_eq bs).symm
  obtain ⟨st, p, hlen, hpc, hwalk, h0, h70, h1, h60, h111, h64, hxc, h67, h47, h11, h17,
    h12⟩ :=
    staging_walk_supply l bs (base := fr.base) fr mem hpre hn hpos hmax hmaxlt ⟨s, hstage⟩
      hbase0 halloc hbase
  obtain ⟨hwep, hwxp⟩ := hwalk
  refine ⟨st, p, hlen, hpc, ?_, ?_, ?_, h0, h70, h1, h60, ?_, h64, h67, h47, h11, h17,
    h12⟩
  · rw [hep]
    exact hwep
  · rw [hxp]
    exact hwxp
  · rw [hxp]
    exact hxc
  · rw [hep]
    exact h111

/-- The empty document reaches the empty tail with the model's empty arrays.
For `bs.length = 0`, a document the model stages leaves the gate at `pc = "117"`
within `stageGateBudget + 2` steps, with `s.ep` and `s.xp` read at the arena and
the escape count zero. -/
theorem staging_staged_empty (l : Limits) (bs : List UInt8) (s : Staged)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hstage : stage l bs = .ok s)
    (hzero : bs.length = 0)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + 2 ∧
      st.pc = "117" ∧
      readLanes32 st.mem fr.arena.ep s.ep.length = some s.ep ∧
      readLanes32 st.mem fr.arena.xp s.xp.length = some s.xp ∧
      readBytes st.mem fr.xcount 8 = some (wordBytes 8 0) := by
  have hs : s = { ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } := by
    have h' := hstage
    unfold stage at h'
    split at h'
    · cases h'
    · have hEq : ({ ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } :
          Staged) = s := by
        simpa only [Except.ok.injEq] using h'
      exact hEq.symm
  have hep : s.ep = kEntryPositions bs := by
    rw [hs]
    exact (kEntryPositions_eq bs).symm
  have hxp : s.xp = kEscapePositions bs := by
    rw [hs]
    exact (kEscapePositions_eq bs).symm
  obtain ⟨st, p, hlen, hpc, hstaged, hcount⟩ :=
    stageLoop_empty l bs fr.arena fr mem hpre hzero hbase0 halloc hbase
  refine ⟨st, p, hlen, hpc, ?_, ?_, hcount⟩
  · rw [hep]
    exact hstaged.1
  · rw [hxp]
    exact hstaged.2.1

/-- The loop invariant is established, preserved, and yields the arrays at
exit.  From a gate head of at least two blocks, every block index `i` with
`1 ≤ i ≤ blocksOf bs.length - 1` carries `StageLoopInv` at `i` on a path of
exactly `i` steps from the gate head, and the whole run reaches `pc = "120"` in
exactly `blocksOf bs.length` steps with the entry stream, escape stream and
escape count at the model's positions. -/
theorem staging_loop_invariant (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (mem : Mem) (env : Env) (next : Nat)
    (hpos : 1 < blocksOf bs.length)
    (hhead : StageLoopHead bs ar carry xcarry entw xcount masks 0 0 0 0 false mem env)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks) :
    (∀ i, 1 ≤ i → i ≤ blocksOf bs.length - 1 →
      ∃ (mem' : Mem) (env' : Env) (k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
        (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
          { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
          { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
        StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem' env' ∧
        p.length = i) ∧
    (∃ (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
        { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
        { env := env', mem := mem', next := next, pc := "120", pre := some "80" }),
      p.length = blocksOf bs.length ∧
      readLanes32 mem' ar.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
      readLanes32 mem' ar.xp (kEscapePositions bs).length = some (kEscapePositions bs) ∧
      readBytes mem' xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
      lookupName env' "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
      lookupName env' "%111" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))) := by
  have hfirst : ∀ i, 1 ≤ i → i ≤ blocksOf bs.length - 1 →
      ∃ (mem' : Mem) (env' : Env) (k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
        (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
          { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
          { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
        StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem' env' ∧
        p.length = i := by
    intro i
    induction i with
    | zero =>
      intro h1 _
      omega
    | succ i ih =>
      intro h1 hi
      by_cases hi0 : i = 0
      · subst i
        obtain ⟨k', nxp', quote', prevS', mem', env', p, hinv, hlen, -, -, -, -⟩ :=
          stageLoop_entry bs ar carry xcarry entw xcount masks mem env next hpos hhead hn hsep
        exact ⟨mem', env', k', nxp', quote', prevS', p, hinv, hlen⟩
      · have h1i : 1 ≤ i := by omega
        have hile : i ≤ blocksOf bs.length - 1 := by omega
        obtain ⟨mem', env', k, nxp, quote, prevS, p, hinv, hlen⟩ := ih h1i hile
        obtain ⟨k'', nxp'', quote'', prevS'', mem'', env'', p2, hinv2, hlen2, -, -, -, -⟩ :=
          stageLoop_step bs ar carry xcarry entw xcount masks i k nxp quote prevS mem' env' next
            hinv (by omega) hn hsep
        refine ⟨mem'', env'', k'', nxp'', quote'', prevS'', Path.append p p2, hinv2, ?_⟩
        show (Path.append p p2).length = i + 1
        rw [Path.length_append, hlen, hlen2]
  refine ⟨hfirst, ?_⟩
  have hblocks_pos : 0 < blocksOf bs.length := by omega
  have hlast_ge : 1 ≤ blocksOf bs.length - 1 := by omega
  obtain ⟨mem', env', k, nxp, quote, prevS, p, hinv, hlen⟩ :=
    hfirst (blocksOf bs.length - 1) hlast_ge (le_refl _)
  obtain ⟨mem'', env'', p2, hlen2, hr1, hr2, hc, hq, h111⟩ :=
    stageLoop_exit bs ar carry xcarry entw xcount masks (blocksOf bs.length - 1) k nxp quote
      prevS mem' env' next hinv rfl hblocks_pos hn hsep
  have hlenApp : (Path.append p p2).length = blocksOf bs.length := by
    rw [Path.length_append, hlen, hlen2]
    omega
  exact ⟨mem'', env'', Path.append p p2, hlenApp, hr1, hr2, hc, hq, h111⟩

/-- The model's accepted document runs the whole block loop to the walk call.
For a non-empty document the model stages and the frame pre holds, the emitted
gate-and-loop path reaches `pc = "120"` within `stageGateBudget + blocksOf
bs.length + 2` steps with the model's entry and escape arrays, the model's
escape count and the model's quote accumulator. -/
theorem staging_loop_run (l : Limits) (bs : List UInt8) (s : Staged)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hstage : stage l bs = .ok s)
    (hpos : 0 < bs.length) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      readLanes32 st.mem fr.arena.ep s.ep.length = some s.ep ∧
      readLanes32 st.mem fr.arena.xp s.xp.length = some s.xp ∧
      readBytes st.mem fr.xcount 8 = some (wordBytes 8 s.xp.length) ∧
      lookupName st.env "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) := by
  -- The gate passes, at the accepted outcome's own entry.
  have hg : stageGate l bs = .ok () := by
    cases hu : stageGate l bs with
    | error e =>
      exfalso
      have h' : (Except.error e : Except PRefusal Staged) = Except.ok s := by
        simpa only [stage, hu] using hstage
      cases h'
    | ok u =>
      exact congrArg Except.ok (Subsingleton.elim u ())
  -- The length bounds are the gate's absent length arm.
  have hlen : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) := by
    intro hc
    have h' : stageGate l bs =
        .error { status := statusInputTooLong, reason := 0, offset := bs.length } :=
      stageGate_inputTooLong l bs hc
    rw [hg] at h'
    cases h'
  have hn : bs.length ≤ 2 ^ 30 - 1 := by omega
  have hmax : bs.length ≤ l.maxInput := by omega
  -- The byte-order mark is absent.
  have hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF) := by
    intro hb
    obtain ⟨h3, h0, h1, h2⟩ := hb
    have hbomTrue : (bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
        bs[2]? = some 0xBF) = true := by
      rw [decide_eq_true h3, decide_eq_true h0, decide_eq_true h1, decide_eq_true h2]
      rfl
    have h' : stageGate l bs =
        .error { status := statusInvalid, reason := rByteOrderMark, offset := 0 } :=
      stageGate_bom l bs hlen hbomTrue
    rw [hg] at h'
    cases h'
  -- The staged record is the model's accepted outcome.
  have hs : s = { ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } := by
    have h' := hstage
    unfold stage at h'
    split at h'
    · cases h'
    · have hEq : ({ ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } :
          Staged) = s := by
        simpa only [Except.ok.injEq] using h'
      exact hEq.symm
  have hep : s.ep = kEntryPositions bs := by
    rw [hs]
    exact (kEntryPositions_eq bs).symm
  have hxp : s.xp = kEscapePositions bs := by
    rw [hs]
    exact (kEscapePositions_eq bs).symm
  obtain ⟨st, p, hlenb, hpc, hstaged, h88⟩ :=
    stageLoop_run l bs fr.arena fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0 halloc hbase
  refine ⟨st, p, hlenb, hpc, ?_, ?_, ?_, h88⟩
  · rw [hep]
    exact hstaged.1
  · rw [hxp]
    exact hstaged.2.1
  · rw [hxp]
    exact hstaged.2.2

#print axioms staging_refusal_dispatch
#print axioms staging_staged_supply
#print axioms staging_staged_empty
#print axioms staging_loop_invariant
#print axioms staging_loop_run

end LeanLLVM.Refinement
