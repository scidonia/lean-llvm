/-
The producer model's two outcomes that were premises: the walk's fuel reaches a
halt of the walk's own, and every refusal the producer constructs carries a
non-zero status.

`JsonTapeProducer` leaves the first open as `FuelSufficient`, the run's
separation from `fuelFallback`, the word `walkGo` returns at fuel zero;
`NativeEntry` leaves the second open as `ModelRefusalStatus` for `producer` and
consumes it as a premise.  This module closes both from the walk's rank
decrease (`step_rank`), its cursor bound (`step_k_le`) and the refusal
constructors of the staging gate, `refAt`, the depth guard and `walkBody`.

The two are kept apart.  A refusal's non-zero status is a property of the word
the producer built, and it holds of the fuel fallback too; the fuel separation
is that the run's word is not the fallback at all.  Neither is used to prove
the other, and the fallback's status is not read as evidence that a genuine
refusal has one.

The body branch is the part the producer module left unsplit: `step` propagates
a `walkBody` refusal word, and its reason field — `rUnpairedSurrogate`,
`rNoncharacter`, `rControlCharacter` or `rBadEscape` — is what separates it from
the fallback, whose reason is zero.  `walkBody_error_status` and
`walkBody_error_reason_ne_zero` split that transcription once for each theorem:
the status theorem reads the former, the fuel separation the latter.
-/
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.NativeEntry

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The fallback word

A refusal whose reason is non-zero, or whose status is not the invalid one,
is not `fuelFallback`: that word is status `statusInvalid`, reason `0`, and
every other field zero. -/

/-- A refusal with a non-zero reason is not the out-of-fuel word. -/
theorem refused_ne_fuelFallback_of_reason {r : PRefusal} (h : r.reason ≠ 0) :
    POut.refused r ≠ fuelFallback := by
  intro hh
  have hz := congrArg
    (fun o : POut => match o with | .refused q => q.reason | .ok _ => 0) hh
  simp only [fuelFallback] at hz
  exact h hz

/-- A refusal whose status is not `statusInvalid` is not the out-of-fuel word:
the fallback carries that status, and the depth guard's refusals do not. -/
theorem refused_ne_fuelFallback_of_status {r : PRefusal}
    (h : r.status ≠ statusInvalid) : POut.refused r ≠ fuelFallback := by
  intro hh
  have hz := congrArg
    (fun o : POut => match o with | .refused q => q.status | .ok _ => 0) hh
  simp only [fuelFallback] at hz
  exact h hz

/-! ### The body branch's refusals

`walkBody`'s four `.error` sites all carry `statusInvalid`, and their
reasons are the surrogate, noncharacter and control/escape words — never zero. -/

/-- A body refusal carries the invalid status. -/
theorem walkBody_error_status {bs : List UInt8} {xp : List Nat} {hi : Bool}
    {quote close : Nat} {r : PRefusal}
    (h : walkBody bs xp hi quote close = .error r) : r.status = statusInvalid := by
  simp only [walkBody] at h
  split at h
  · split at h
    · split at h <;> (cases h <;> rfl)
    · cases h
  · repeat (first | split at h | (cases h <;> rfl))

/-- A body refusal's status is non-zero. -/
theorem walkBody_error_status_ne_zero {bs : List UInt8} {xp : List Nat} {hi : Bool}
    {quote close : Nat} {r : PRefusal}
    (h : walkBody bs xp hi quote close = .error r) : r.status ≠ 0 := by
  rw [walkBody_error_status h]
  simp only [statusInvalid]
  omega

/-- A body refusal's reason is non-zero, so the word is not the fuel's. -/
theorem walkBody_error_reason_ne_zero {bs : List UInt8} {xp : List Nat} {hi : Bool}
    {quote close : Nat} {r : PRefusal}
    (h : walkBody bs xp hi quote close = .error r) : r.reason ≠ 0 := by
  simp only [walkBody] at h
  split at h
  · split at h
    · split at h <;>
        (cases h <;> (intro hz; simp only [rNoncharacter] at hz; omega))
    · cases h
  · repeat
      (first
       | split at h
       | (cases h <;>
          (intro hz; try split at hz;
           simp only [rNoncharacter, rUnpairedSurrogate, rControlCharacter,
             rBadEscape] at hz;
           omega)))

/-! ### The step's halts

The grammar's halting branches construct either a success or one of four
refusals: the depth guard (`statusDepthExceeded`), `refAt` (a non-zero reason),
the unexpected-end word (reason `rUnexpectedEnd`), and the propagated body word
(reason non-zero by the lemmas above).  None is `fuelFallback`. -/

/-- Every non-success halt of `step` is a word other than the fuel's. -/
theorem step_halt_ne_fuelFallback (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (ph : Phase) (s : WSt) (o : POut)
    (h : step l bs ep xp hi n ph s = .halt o) : o ≠ fuelFallback := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  cases ph <;>
    simp only [step, scalarStep] at h <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;>
    (try (cases h)) <;>
    first
    | exact refused_ne_fuelFallback_of_reason (by decide)
    | exact refused_ne_fuelFallback_of_status (by decide)
    | exact refused_ne_fuelFallback_of_reason
        (walkBody_error_reason_ne_zero (by assumption))
    | (intro hh; unfold fuelFallback at hh; cases hh)

/-- The walk with fuel: a bound on its rank reaches a halt of the walk's own.
`step_rank` drops the rank by one on the transition, `step_k_le` keeps the
cursor inside the stream for the induction, and the halt word is never the
fuel's. -/
theorem walkGo_ne_fuelFallback (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (hn : bs.length ≤ n) :
    ∀ (f : Nat) (ph : Phase) (s : WSt), s.k ≤ ep.length →
      2 * (ep.length - s.k) + fuelRank ph < f →
      walkGo l bs ep xp hi n f ph s ≠ fuelFallback := by
  intro f
  induction f with
  | zero =>
      intro ph s hk hrank
      omega
  | succ f ih =>
      intro ph s hk hrank
      cases ph
      case accept =>
        intro hh
        simp only [walkGo, fuelFallback] at hh
        cases hh
      all_goals
        simp only [walkGo, fuelRank] at hrank ⊢
        split
        · rename_i ph' s' hstep
          refine ih ph' s'
            (step_k_le l bs ep xp hi n _ s ph' s' hk hn hstep) ?_
          have hr := step_rank l bs ep xp hi n _ s ph' s' hk hn hstep
          cases ph' <;> simp only [fuelRank] at hr hrank ⊢ <;> omega
        · rename_i o hstep
          exact step_halt_ne_fuelFallback l bs ep xp hi n _ s o hstep

/-- **Fuel adequacy.**  The bounded run is not the out-of-fuel word: its halt is
a `step` result, body-propagated refusals included.  This inhabits
`JsonTapeProducer`'s open `FuelSufficient` predicate. -/
theorem walkRun_ne_fuelFallback (l : Limits) (bs : List UInt8) (st : Staged) :
    walkRun l bs st ≠ fuelFallback := by
  unfold walkRun
  exact walkGo_ne_fuelFallback l bs st.ep st.xp st.hi bs.length (Nat.le_refl _)
    (2 * st.ep.length + 1) .value {} (by simp)
    (by simp only [fuelRank]; omega)

/-- `FuelSufficient` holds for every document and limit. -/
theorem fuelSufficient (l : Limits) (bs : List UInt8) (st : Staged) :
    FuelSufficient l bs st :=
  walkRun_ne_fuelFallback l bs st

end LeanLLVM.Refinement

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement

/-! ### The refusals' status

The gate's refusals are `statusInputTooLong` or `statusInvalid`; the walk's are
`statusInvalid` from `refAt`, the unexpected-end word and the body branch, or
`statusDepthExceeded` from the depth guard.  None is zero, and the fuel
fallback — reached only at fuel zero — is itself `statusInvalid`. -/

/-- The staging gate's refusals carry a non-zero status. -/
theorem stageGate_refused_status (l : Limits) (bs : List UInt8) (r : PRefusal)
    (h : stageGate l bs = .error r) : r.status ≠ 0 := by
  unfold stageGate at h
  split at h
  · cases h; simp only [statusInputTooLong]; omega
  · split at h
    · cases h; simp only [statusInvalid]; omega
    · split at h
      · cases h; simp only [statusInvalid]; omega
      · cases h

/-- The staged outcome's refusals carry a non-zero status. -/
theorem stage_refused_status (l : Limits) (bs : List UInt8) (r : PRefusal)
    (h : stage l bs = .error r) : r.status ≠ 0 := by
  unfold stage at h
  split at h
  · cases h
    exact stageGate_refused_status l bs _ (by assumption)
  · cases h

/-- Every refusal a halting `step` constructs carries a non-zero status:
`refAt`'s, the depth guard's, the unexpected-end word and the body's, the last
through `walkBody_error_status`. -/
theorem step_halt_refused_status (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (ph : Phase) (s : WSt) (r : PRefusal)
    (h : LeanLLVM.Refinement.step l bs ep xp hi n ph s = .halt (.refused r)) : r.status ≠ 0 := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  cases ph <;>
    simp only [LeanLLVM.Refinement.step, scalarStep] at h <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
    (try (split at h)) <;>
    (try (cases h)) <;>
    first
    | exact walkBody_error_status_ne_zero (by assumption)
    | (intro hz
       simp only [statusInvalid, statusDepthExceeded] at hz
       omega)

/-- Every refusal `walkGo` returns carries a non-zero status, at every fuel:
the zero-fuel word is the fallback's `statusInvalid`, and a positive-fuel call
either descends or halts at a `step` refusal. -/
theorem walkGo_refused_status (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (f : Nat) (ph : Phase) (s : WSt) (r : PRefusal),
      walkGo l bs ep xp hi n f ph s = .refused r → r.status ≠ 0 := by
  intro f
  induction f with
  | zero =>
      intro ph s r h
      simp only [walkGo] at h
      cases h
      simp only [statusInvalid]
      omega
  | succ f ih =>
      intro ph s r h
      cases ph
      case accept =>
        simp only [walkGo] at h
        cases h
      all_goals
        simp only [walkGo] at h
        split at h
        · rename_i ph' s' hstep
          exact ih ph' s' r h
        · rename_i o hstep
          cases h
          exact step_halt_refused_status l bs ep xp hi n _ s r hstep

/-- **The premise as a theorem.**  Every refusal the producer model constructs
has a non-zero status: the gate's before staging, the walk's after it.  This
inhabits `NativeEntry`'s open `ModelRefusalStatus` predicate. -/
theorem modelRefusalStatus (l : Limits) : ModelRefusalStatus l := by
  intro bs r h
  unfold producer at h
  split at h
  · cases h
    exact stage_refused_status l bs _ (by assumption)
  · exact walkGo_refused_status l bs _ _ _ _ _ _ _ r
      (by simpa [walkRun] using h)

end LeanLLVM.JSON.Refinement
