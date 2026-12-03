/-
The whole-run forms reduced to the value phase.

`NativeEntry` states the producer model's two whole-run links as premises:
`WalkDecidesLikeReference` (the acceptance equivalence) and `StagedTokensAgree`
(the produced words' token agreement).  This module reduces both to a single
phase-determined premise, `ValueResume`: the walk's run reaches the top-level
after-value state carrying the reference's top-level value tokens and standing
on the reference's next byte.

What is proved here, for every document and every staged stream:

* the walk's trace splits the run (`walkGo_eq_walkGo_of_trace`): a trace entry
  at index `j` is the state the run is in, and the remaining fuel continues
  from it;
* a trace entry is bounded by the rank (`walkTrace_bound`), so a trace entry
  carries index at most `2 * |ep|`, which leaves the `2 * |ep| + 1` fuel one
  step at the after-value state the premise names; this is where `step_rank`
  and `step_k_le` are consumed;
* at the top level the after-value step is the document's boundary test
  (`step_afterValue_zero`), and `parseBytes` — through `parseBytesRev_eq` — is
  the trailing-data test followed by the capacity test
  (`parseBytes_eq_boundary`);
* the two whole-run forms follow from `ValueResume`
  (`walkRun_ok_iff_of_valueResume`), and so do the two premises `NativeEntry`
  names (`walkDecidesLikeReference_of_valueResume`,
  `stagedTokensAgree_of_valueResume`).

What stays open, exactly, is the value phase's own remainder: P13's R2 (the
`{`, `[` and `"` value phases), R3 (the scalar and string/key bodies), R4 (the
object phases) and R1 (the staging alignment, `entryPositions` against
`skipFrom`).  No lemma here relates `entryPositions` to `skipFrom`; that is
P13's stated R1 and it is not supplied.  The premise names the document's own
top-level value call at `skipFrom 0`: no field quantifies over a reference
continuation, and no fixture refutes it.

The two exports are conditional on the universal hypothesis: they take
`ValueResume` at every staged document, and nothing here supplies that
hypothesis for an arbitrary document.

Two limit findings are recorded by the reduction.  `WalkDecidesLikeReference l`
as stated in `JsonTapeProducer` is false for a limit whose token capacity is below
some staged document's token count (witnessed by `[1]` at `maxTokens = 0`),
and for a limit above the walk's 520 clamp on a document deep enough to reach
it (witnessed by 521 nested arrays at `maxDepth = 521`).  `ValueResume.capacity`
excludes the capacity case; the trace excludes the depth case.  The premise
excludes the two limit witnesses, so the reduction needs no limit hypothesis.
-/
import LeanLLVM.JSON.Refinement.JsonTapeArrayResume
import LeanLLVM.JSON.Refinement.JsonTapeOutcome
import LeanLLVM.JSON.ParseRevCorrect

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The walk's trace

`walkGo` returns only the halt, so a run's intermediate states are not
observable.  `walkTrace` is the same recursion returning the visited phases and
states: its entry `j` is the state before step `j`, and it ends at a halt or at
the fuel's end. -/

/-- The walk's visited phases and states, bounded by the fuel. -/
def walkTrace (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) : Nat → Phase → WSt → List (Phase × WSt)
  | 0, _, _ => []
  | f + 1, ph, s =>
      match step l bs ep xp hi n ph s with
      | .cont ph' s' => (ph, s) :: walkTrace l bs ep xp hi n f ph' s'
      | .halt _ => [(ph, s)]

/-- The trace's zero-fuel equation. -/
theorem walkTrace_zero (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (ph : Phase) (s : WSt) :
    walkTrace l bs ep xp hi n 0 ph s = [] := rfl

/-- The trace's successor equation. -/
theorem walkTrace_succ_def (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f : Nat) (ph : Phase) (s : WSt) :
    walkTrace l bs ep xp hi n (f + 1) ph s =
      (match step l bs ep xp hi n ph s with
       | .cont ph' s' => (ph, s) :: walkTrace l bs ep xp hi n f ph' s'
       | .halt _ => [(ph, s)]) := rfl

/-- The trace is no longer than the fuel. -/
theorem walkTrace_length_le (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (f : Nat) (ph : Phase) (s : WSt),
      (walkTrace l bs ep xp hi n f ph s).length ≤ f := by
  intro f
  induction f with
  | zero =>
      intro ph s
      rw [walkTrace_zero]
      simp
  | succ f ih =>
      intro ph s
      rw [walkTrace_succ_def]
      split
      · rename_i ph' s' _
        simp only [List.length_cons]
        have := ih ph' s'
        omega
      · simp only [List.length_singleton]
        omega

/-- A non-empty trace starts at the state it was called with. -/
theorem walkTrace_head_succ (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f : Nat) (ph : Phase) (s : WSt) :
    (walkTrace l bs ep xp hi n (f + 1) ph s).head? = some (ph, s) := by
  rw [walkTrace_succ_def]
  split <;> rfl

/-- The first trace entry is the starting state. -/
theorem walkTrace_get_zero (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f : Nat) (ph : Phase) (s : WSt) (phj : Phase) (sj : WSt)
    (h : (walkTrace l bs ep xp hi n f ph s)[0]? = some (phj, sj)) :
    phj = ph ∧ sj = s := by
  cases f with
  | zero =>
      rw [walkTrace_zero] at h
      simp at h
  | succ f =>
      have hhead := walkTrace_head_succ l bs ep xp hi n f ph s
      have h0 : (walkTrace l bs ep xp hi n (f + 1) ph s)[0]? =
          (walkTrace l bs ep xp hi n (f + 1) ph s).head? := by
        cases walkTrace l bs ep xp hi n (f + 1) ph s <;> rfl
      rw [h0, hhead] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩

/-- A later trace entry is reached by a step from the previous one. -/
theorem walkTrace_succ (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (f j : Nat) (ph : Phase) (s : WSt) (phj : Phase) (sj : WSt),
      (walkTrace l bs ep xp hi n f ph s)[j + 1]? = some (phj, sj) →
      ∃ (ph' : Phase) (s' : WSt),
        (walkTrace l bs ep xp hi n f ph s)[j]? = some (ph', s') ∧
        step l bs ep xp hi n ph' s' = .cont phj sj := by
  intro f
  induction f with
  | zero =>
      intro j ph s phj sj h
      rw [walkTrace_zero] at h
      simp at h
  | succ f ih =>
      intro j ph s phj sj h
      rw [walkTrace_succ_def] at h
      split at h
      · rename_i ph' s' hstep
        cases j with
        | zero =>
            simp only [List.getElem?_cons_succ] at h
            obtain ⟨h1, h2⟩ := walkTrace_get_zero l bs ep xp hi n f ph' s' phj sj h
            subst h1
            subst h2
            refine ⟨ph, s, ?_, hstep⟩
            rw [walkTrace_succ_def, hstep]
            rfl
        | succ j =>
            simp only [List.getElem?_cons_succ] at h
            obtain ⟨ph'', s'', hget, hst⟩ := ih j ph' s' phj sj h
            refine ⟨ph'', s'', ?_, hst⟩
            rw [walkTrace_succ_def, hstep]
            simp only [List.getElem?_cons_succ]
            exact hget
      · rename_i o hhalt
        simp at h

/-- A non-halting step continues the run at the successor state. -/
theorem walkGo_succ_cont (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (f : Nat) (ph : Phase) (s : WSt)
    (ph' : Phase) (s' : WSt)
    (h : step l bs ep xp hi n ph s = .cont ph' s') :
    walkGo l bs ep xp hi n (f + 1) ph s = walkGo l bs ep xp hi n f ph' s' := by
  cases ph
  case accept =>
    simp only [step] at h
    cases h
  all_goals
    simp only [walkGo] at h ⊢
    split
    · rename_i q q' hq
      rw [h] at hq
      cases hq
      rfl
    · rename_i o ho
      rw [h] at ho
      cases ho

/-- A halting step ends the run: the successor fuel returns the halt. -/
theorem walkGo_succ_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (f : Nat) (ph : Phase) (s : WSt) (o : POut)
    (h : step l bs ep xp hi n ph s = .halt o) :
    walkGo l bs ep xp hi n (f + 1) ph s = o := by
  cases ph
  case accept =>
    simp only [step] at h
    cases h
    simp only [walkGo]
  all_goals
    simp only [walkGo] at h ⊢
    split
    · rename_i q q' hq
      rw [h] at hq
      cases hq
    · rename_i p hp
      rw [h] at hp
      cases hp
      rfl

/-- A trace entry splits the run: the fuel remaining at entry `j` continues
from that entry's state. -/
theorem walkGo_eq_walkGo_of_trace (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (f j : Nat) (ph : Phase) (s : WSt) (phj : Phase) (sj : WSt),
      (walkTrace l bs ep xp hi n f ph s)[j]? = some (phj, sj) →
      walkGo l bs ep xp hi n (f - j) phj sj = walkGo l bs ep xp hi n f ph s := by
  intro f
  induction f with
  | zero =>
      intro j ph s phj sj h
      rw [walkTrace_zero] at h
      simp at h
  | succ f ih =>
      intro j ph s phj sj h
      rw [walkTrace_succ_def] at h
      split at h
      · rename_i ph' s' hstep
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [walkGo]
        | succ j =>
            simp only [List.getElem?_cons_succ] at h
            have ih' := ih j ph' s' phj sj h
            have hgo := walkGo_succ_cont l bs ep xp hi n f ph s ph' s' hstep
            rw [hgo, Nat.succ_sub_succ]
            exact ih'
      · rename_i o hhalt
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
        | succ j =>
            simp only [List.getElem?_cons_succ] at h
            simp at h

/-- Every trace entry is not past the stream's end, and its rank accounting is
within the start's: `j` steps have each dropped the rank by at least one. -/
theorem walkTrace_bound (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f : Nat) :
    ∀ (j : Nat) (ph : Phase) (s : WSt) (phj : Phase) (sj : WSt),
      s.k ≤ ep.length → bs.length ≤ n →
      2 * (ep.length - s.k) + fuelRank ph ≤ 2 * ep.length →
      (walkTrace l bs ep xp hi n f ph s)[j]? = some (phj, sj) →
      sj.k ≤ ep.length ∧
        j + (2 * (ep.length - sj.k) + fuelRank phj) ≤ 2 * ep.length := by
  intro j
  induction j with
  | zero =>
      intro ph s phj sj hk hn hr h
      obtain ⟨rfl, rfl⟩ := walkTrace_get_zero l bs ep xp hi n f ph s phj sj h
      exact ⟨hk, by simpa using hr⟩
  | succ j ih =>
      intro ph s phj sj hk hn hr h
      obtain ⟨ph', s', hget, hstep⟩ := walkTrace_succ l bs ep xp hi n f j ph s phj sj h
      obtain ⟨hk', hb'⟩ := ih ph s ph' s' hk hn hr hget
      refine ⟨step_k_le l bs ep xp hi n ph' s' phj sj hk' hn hstep, ?_⟩
      have hrank := step_rank l bs ep xp hi n ph' s' phj sj hk' hn hstep
      omega

/-- The run's fuel reaches the trace entry: the entry's index is at most the
start's rank, `2 * |ep|`. -/
theorem walkTrace_index_le (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f : Nat) (j : Nat) (ph : Phase) (s : WSt)
    (phj : Phase) (sj : WSt)
    (hk : s.k ≤ ep.length) (hn : bs.length ≤ n)
    (hr : 2 * (ep.length - s.k) + fuelRank ph ≤ 2 * ep.length)
    (h : (walkTrace l bs ep xp hi n f ph s)[j]? = some (phj, sj)) :
    j ≤ 2 * ep.length := by
  have := (walkTrace_bound l bs ep xp hi n f j ph s phj sj hk hn hr h).2
  omega

/-! ### The top-level boundary

The `.afterValue` step at `sp = 0` is the document's boundary test: past the
last entry it accepts, before it refuses with the trailing-data word.  With the
state's fields named, the step is an `if` and the run's fuel is irrelevant to
the step's shape. -/

/-- The top-level after-value step: accept at the document's end, refuse with
the trailing-data word before it. -/
theorem step_afterValue_zero (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64) :
    step l bs ep xp hi n .afterValue ⟨k, 0, frame, stk, p, out⟩ =
      (if epAt ep n k < n then .halt (refAt bs rTrailingData (epAt ep n k))
       else .halt (.ok out.reverse)) := by
  rw [step.eq_def]
  rfl

/-- The split of a run at a top-level after-value state. -/
theorem walkGo_afterValue_succ_eq (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f k sp frame : Nat) (stk : List Nat) (p : Nat)
    (out : List UInt64) :
    walkGo l bs ep xp hi n (f + 1) .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      (match step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ with
       | .cont ph' s' => walkGo l bs ep xp hi n f ph' s'
       | .halt o => o) := rfl

/-- The walk with fuel at a halting after-value step: the successor fuel
returns the halt. -/
theorem walkGo_afterValue_succ_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n f k sp frame : Nat) (stk : List Nat) (p : Nat)
    (out : List UInt64) (o : POut)
    (h : step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ = .halt o) :
    walkGo l bs ep xp hi n (f + 1) .afterValue ⟨k, sp, frame, stk, p, out⟩ = o := by
  rw [walkGo_afterValue_succ_eq, h]

/-- The run's equation at its own start. -/
theorem walkRun_eq_walkGo (l : Limits) (bs : List UInt8) (st : Staged) :
    walkRun l bs st =
      walkGo l bs st.ep st.xp st.hi bs.length (2 * st.ep.length + 1) .value {} := rfl

/-! ### The reference's boundary

`parseBytes` is the reverse descent (`parseBytesRev_eq`), whose body with the
top-level value parse known is the trailing-data test and then the capacity
test. -/

/-- **The reference boundary.**  With the top-level value parse known and the
document gate's first two checks passed, `parseBytes` is the trailing-data test
and the capacity test, returning the document's value tokens. -/
theorem parseBytes_eq_boundary (l : Limits) (bs : List UInt8)
    (pv : ParsedRev (skipFrom (ByteString.literal bs) 0))
    (hlen : ¬ (ByteString.literal bs).length > l.maxInput)
    (hbom : HasBOMB (ByteString.literal bs) = false)
    (hparse : parseValueRev (ByteString.literal bs) (skipFrom (ByteString.literal bs) 0)
        l.maxDepth [] 0 = .done pv) :
    parseBytes l (ByteString.literal bs) =
      (if skipFrom (ByteString.literal bs) pv.next < (ByteString.literal bs).length then
         .error (.invalid (.trailingData (skipFrom (ByteString.literal bs) pv.next)))
       else if pv.count ≤ l.maxTokens then
         .ok ⟨ByteString.literal bs, pv.tokens.reverse⟩
       else .error .outOfCapacity) := by
  rw [← parseBytesRev_eq]
  unfold parseBytesRev
  rw [if_neg hlen, if_neg (by simp [hbom]), hparse]

/-- **The reference never accepts a trailing-data document.** -/
theorem parseBytes_ne_ok_of_trailing (l : Limits) (bs : List UInt8)
    (pv : ParsedRev (skipFrom (ByteString.literal bs) 0))
    (hlen : ¬ (ByteString.literal bs).length > l.maxInput)
    (hbom : HasBOMB (ByteString.literal bs) = false)
    (hparse : parseValueRev (ByteString.literal bs) (skipFrom (ByteString.literal bs) 0)
        l.maxDepth [] 0 = .done pv)
    (hlt : skipFrom (ByteString.literal bs) pv.next < (ByteString.literal bs).length) :
    ∀ t : Tape, parseBytes l (ByteString.literal bs) ≠ .ok t := by
  intro t hok
  rw [parseBytes_eq_boundary l bs pv hlen hbom hparse, if_pos hlt] at hok
  cases hok

/-! ### The document gate's first two checks -/

/-- `ByteString.literal` preserves the list's length. -/
theorem literal_length (bs : List UInt8) :
    (ByteString.literal bs).length = bs.length := by simp

/-- Staging succeeds only after the gate's first check. -/
theorem stage_gate_ok (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : stageGate l bs = .ok () := by
  unfold stage at h
  split at h
  · cases h
  · rename_i u hu
    rw [hu]

/-- The gate's first check, inverted. -/
theorem stageGate_ok_first (l : Limits) (bs : List UInt8)
    (h : stageGate l bs = .ok ()) :
    ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) := by
  unfold stageGate at h
  split at h
  · cases h
  · rename_i hc
    exact hc

/-- The gate's byte-order-mark check, inverted. -/
theorem stageGate_ok_bom (l : Limits) (bs : List UInt8)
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

/-- The three reads of the literal are the list's lookups. -/
theorem hasBOMB_literal_false {bs : List UInt8}
    (hbom : ¬ ((decide (bs.length ≥ 3) && decide (bs[0]? = some 0xEF) &&
        decide (bs[1]? = some 0xBB) && decide (bs[2]? = some 0xBF)) = true)) :
    HasBOMB (ByteString.literal bs) = false := by
  by_cases hb : HasBOMB (ByteString.literal bs) = true
  · exfalso
    obtain ⟨h0, h1, h2⟩ := hasBOMB_reads.mp hb
    rw [ByteString.getElem?_literal] at h0 h1 h2
    have hlen : 3 ≤ bs.length := by
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h2
      omega
    apply hbom
    rw [decide_eq_true hlen, decide_eq_true h0, decide_eq_true h1,
      decide_eq_true h2]
    rfl
  · cases hb' : HasBOMB (ByteString.literal bs) with
    | false => rfl
    | true => exact absurd hb' hb

/-- Staging's first document check: not over the caller's bound. -/
theorem stage_ok_not_tooLong (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : ¬ (ByteString.literal bs).length > l.maxInput := by
  have hfirst := stageGate_ok_first l bs (stage_gate_ok l bs st h)
  have hlen := literal_length bs
  rw [hlen]
  exact fun hlt => hfirst (Or.inl hlt)

/-- Staging's second document check: no byte-order mark. -/
theorem stage_ok_hasBOMB_false (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : HasBOMB (ByteString.literal bs) = false :=
  hasBOMB_literal_false (stageGate_ok_bom l bs (stage_gate_ok l bs st h))

/-! ### The value-phase premise -/

/-- **The value phase, exactly.**  The walk's run reaches the top-level
after-value state after `j` steps; there its records are the reference's
top-level value tokens (both in reverse order), its cursor is the reference's
next byte, and the reference's capacity test cannot refuse the document.  The
reference call is the document's own `parseValueRev` at `skipFrom 0`, and the
walk state is the trace's own entry: no continuation is quantified. -/
structure ValueResume (l : Limits) (bs : List UInt8) (st : Staged)
    (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0)) : Prop where
  /-- The staged stream's first entry is the reference's first byte. -/
  first : epAt st.ep bs.length 0 = skipFrom (ByteString.literal bs) 0
  /-- The walk reaches the top-level after-value state after `j` steps. -/
  atAfterValue : (walkTrace l bs st.ep st.xp st.hi bs.length (2 * st.ep.length + 1)
            .value {})[j]? = some (.afterValue, s)
  /-- Nothing is open at the top level. -/
  sp : s.sp = 0
  /-- The reference's top-level value parse. -/
  value : parseValueRev (ByteString.literal bs) (skipFrom (ByteString.literal bs) 0)
            l.maxDepth [] 0 = .done pv
  /-- The walk's records are the reference's value tokens, in the walk's order. -/
  output : s.out.map recordToken = pv.tokens
  /-- The walk's cursor is the reference's next byte. -/
  cursor : epAt st.ep bs.length s.k = skipFrom (ByteString.literal bs) pv.next
  /-- The reference's capacity test cannot refuse the document. -/
  capacity : pv.tokens.length ≤ l.maxTokens

/-- **A successful run's records, from the premise.**  With the cursor at or
past the document's end, the whole run accepts with the output reversed. -/
theorem walkRun_eq_accept_of_ge (l : Limits) (bs : List UInt8) (st : Staged)
    (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0))
    (hres : ValueResume l bs st j s pv)
    (hge : ¬ epAt st.ep bs.length s.k < bs.length) :
    walkRun l bs st = .ok s.out.reverse := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  have hsp : sp = 0 := hres.sp
  subst hsp
  have hfuel : 1 ≤ 2 * st.ep.length + 1 - j := by
    have hle := walkTrace_index_le l bs st.ep st.xp st.hi bs.length
      (2 * st.ep.length + 1) j .value {} .afterValue ⟨k, 0, frame, stk, p, out⟩
      (by simp) (Nat.le_refl _) (by simp [fuelRank]) hres.atAfterValue
    omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
    2 * st.ep.length + 1 - j ≠ 0)
  have hstep : step l bs st.ep st.xp st.hi bs.length .afterValue
      ⟨k, 0, frame, stk, p, out⟩ = .halt (.ok out.reverse) := by
    rw [step_afterValue_zero, if_neg hge]
  have hgo := walkGo_afterValue_succ_halt l bs st.ep st.xp st.hi bs.length f
    k 0 frame stk p out (.ok out.reverse) hstep
  rw [walkRun_eq_walkGo]
  rw [← walkGo_eq_walkGo_of_trace l bs st.ep st.xp st.hi bs.length
    (2 * st.ep.length + 1) j .value {} .afterValue ⟨k, 0, frame, stk, p, out⟩
    hres.atAfterValue]
  rw [hf]
  exact hgo

/-- **A successful run's cursor is at the boundary.**  The premise's
`atAfterValue` and the run's outcome force the walk's cursor at or past the
document's end. -/
theorem walkRun_ok_cursor_ge (l : Limits) (bs : List UInt8) (st : Staged)
    (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0))
    (hres : ValueResume l bs st j s pv) {ws : List UInt64}
    (hok : walkRun l bs st = .ok ws) :
    ¬ epAt st.ep bs.length s.k < bs.length := by
  rintro hlt
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  have hsp : sp = 0 := hres.sp
  subst hsp
  have hfuel : 1 ≤ 2 * st.ep.length + 1 - j := by
    have hle := walkTrace_index_le l bs st.ep st.xp st.hi bs.length
      (2 * st.ep.length + 1) j .value {} .afterValue ⟨k, 0, frame, stk, p, out⟩
      (by simp) (Nat.le_refl _) (by simp [fuelRank]) hres.atAfterValue
    omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
    2 * st.ep.length + 1 - j ≠ 0)
  have hstep : step l bs st.ep st.xp st.hi bs.length .afterValue
      ⟨k, 0, frame, stk, p, out⟩ =
        .halt (refAt bs rTrailingData (epAt st.ep bs.length k)) := by
    rw [step_afterValue_zero, if_pos hlt]
  have hgo := walkGo_afterValue_succ_halt l bs st.ep st.xp st.hi bs.length f
    k 0 frame stk p out (refAt bs rTrailingData (epAt st.ep bs.length k)) hstep
  rw [walkRun_eq_walkGo] at hok
  rw [← walkGo_eq_walkGo_of_trace l bs st.ep st.xp st.hi bs.length
    (2 * st.ep.length + 1) j .value {} .afterValue ⟨k, 0, frame, stk, p, out⟩
    hres.atAfterValue] at hok
  rw [hf, hgo] at hok
  cases hok

/-- **Both whole-run forms from the value phase.**  For a staged document, the
walk accepts exactly when the reference does, and every acceptance's records
decode to the reference's tokens. -/
theorem walkRun_ok_iff_of_valueResume (l : Limits) (bs : List UInt8) (st : Staged)
    (hstage : stage l bs = .ok st)
    (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0))
    (hres : ValueResume l bs st j s pv) :
    ((∃ ws, walkRun l bs st = .ok ws) ↔
        (∃ t, parseBytes l (ByteString.literal bs) = .ok t)) ∧
      (∀ ws, walkRun l bs st = .ok ws → StagedTokensRefine l bs ws) := by
  have htooLong := stage_ok_not_tooLong l bs st hstage
  have hbom := stage_ok_hasBOMB_false l bs st hstage
  have hbnd := parseBytes_eq_boundary l bs pv htooLong hbom hres.value
  have hcount : pv.count = pv.tokens.length :=
    parseValueRev_count (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) 0) l.maxDepth [] pv hres.value
  have hcap : pv.count ≤ l.maxTokens := by rw [hcount]; exact hres.capacity
  have hlen := literal_length bs
  constructor
  · constructor
    · rintro ⟨ws, hok⟩
      have hge := walkRun_ok_cursor_ge l bs st j s pv hres hok
      have hnt : ¬ skipFrom (ByteString.literal bs) pv.next <
          (ByteString.literal bs).length := by
        simpa [hres.cursor, hlen] using hge
      rw [hbnd, if_neg hnt, if_pos hcap]
      exact ⟨_, rfl⟩
    · rintro ⟨t, hok⟩
      have hnt : ¬ skipFrom (ByteString.literal bs) pv.next <
          (ByteString.literal bs).length :=
        fun hlt =>
          parseBytes_ne_ok_of_trailing l bs pv htooLong hbom hres.value hlt t hok
      have hge : ¬ epAt st.ep bs.length s.k < bs.length := by
        simpa [hres.cursor, hlen] using hnt
      exact ⟨_, walkRun_eq_accept_of_ge l bs st j s pv hres hge⟩
  · intro ws hok
    intro t hokt
    have hge := walkRun_ok_cursor_ge l bs st j s pv hres hok
    have hnt : ¬ skipFrom (ByteString.literal bs) pv.next <
        (ByteString.literal bs).length := by
      simpa [hres.cursor, hlen] using hge
    have hacc := walkRun_eq_accept_of_ge l bs st j s pv hres hge
    rw [hacc] at hok
    injection hok with hws
    rw [hbnd, if_neg hnt, if_pos hcap] at hokt
    injection hokt with ht
    subst ht
    rw [← hws, List.map_reverse, hres.output]

/-- **The token agreement, from the value phase.**  The second whole-run form,
named for the run rather than for the producer. -/
theorem stagedTokensRefine_of_valueResume (l : Limits) (bs : List UInt8) (st : Staged)
    (hstage : stage l bs = .ok st)
    (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0))
    (hres : ValueResume l bs st j s pv) :
    ∀ ws, walkRun l bs st = .ok ws → StagedTokensRefine l bs ws :=
  (walkRun_ok_iff_of_valueResume l bs st hstage j s pv hres).2

/-- **The acceptance equivalence, from the value phase.**  The first whole-run
form, named for the run rather than for the producer. -/
theorem walkAcceptsIffReference_of_valueResume (l : Limits) (bs : List UInt8) (st : Staged)
    (hstage : stage l bs = .ok st)
    (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0))
    (hres : ValueResume l bs st j s pv) :
    (∃ ws, walkRun l bs st = .ok ws) ↔
      (∃ t, parseBytes l (ByteString.literal bs) = .ok t) :=
  (walkRun_ok_iff_of_valueResume l bs st hstage j s pv hres).1


end LeanLLVM.Refinement

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement

/-- The producer's unfolding: the gate, then the run. -/
theorem producer_eq (l : Limits) (bs : List UInt8) :
    producer l bs =
      (match stage l bs with
       | .error r => .refused r
       | .ok st => walkRun l bs st) := rfl

/-! ### The two premises `JsonTapeProducer` declares -/

/-- **The acceptance equivalence**, from the value phase at every staged
document. -/
theorem walkDecidesLikeReference_of_valueResume (l : Limits)
    (h : ∀ (bs : List UInt8) (st : Staged), stage l bs = .ok st →
      ∃ (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0)),
        ValueResume l bs st j s pv) :
    WalkDecidesLikeReference l := by
  intro bs st hstage
  obtain ⟨j, s, pv, hres⟩ := h bs st hstage
  exact (walkRun_ok_iff_of_valueResume l bs st hstage j s pv hres).1

/-- **The producer-quantified token agreement**, from the value phase at every
staged document. -/
theorem stagedTokensAgree_of_valueResume (l : Limits)
    (h : ∀ (bs : List UInt8) (st : Staged), stage l bs = .ok st →
      ∃ (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0)),
        ValueResume l bs st j s pv) :
    StagedTokensAgree l := by
  intro bs ws hprod
  rw [producer_eq] at hprod
  cases hst : stage l bs with
  | error r =>
      rw [hst] at hprod
      cases hprod
  | ok st =>
      rw [hst] at hprod
      obtain ⟨j, s, pv, hres⟩ := h bs st hst
      exact (walkRun_ok_iff_of_valueResume l bs st hst j s pv hres).2 ws hprod

end LeanLLVM.JSON.Refinement
