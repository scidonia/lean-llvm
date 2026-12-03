/-
The walk as a fuel-free transition system, and the default stage gate's UTF-8
verdict.

`walkRun` is `walkGo` at the fuel `2 * |ep| + 1`: it returns only the halt, and a
proof that reasons about the run's intermediate states has to count fuel.  The
evaluator below removes the count: `runPhase` is one transition (with the
`accept` label's halt written as a transition so the two agree everywhere), and
`runTo` is its `j`-fold iterate.  Each lemma relates that iterate to `walkGo`,
to the visited-state trace, and to the walk's rank bound, so a later argument can
pick a step count from the structure of the document rather than from the fuel.

The second part reads the gate: a staged document's `kUtf8Verdict` — the DFA's
accumulator verdict conjoined with the final-character tail test — implies that
the document's bytes are a sequence of complete UTF-8 characters.  The whole-block
case is where the two calls are both needed: the DFA admits a document ending in
an unfinished character, and `kTailComplete` is what excludes it.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValuePhase
import LeanLLVM.JSON.Refinement.JsonTapeNumLeaf
import LeanLLVM.JSON.Refinement.JsonTapeContainerPhase
import LeanLLVM.JSON.Refinement.JsonTapeStringPhase
import LeanLLVM.JSON.Refinement.JsonTapeArrayResume
import LeanLLVM.JSON.Refinement.JsonTapeResumeWhole
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonUtf8Fused

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonUtf8Spec
open LeanLLVM.Refinement.JsonUtf8Fused
open LeanLLVM.Refinement.JsonUtf8Steps
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The walk as a transition system

`runPhase` is `step`, except that `step` is not defined at `accept` (the walk's
recursion handles that label before calling it).  Writing the `accept` halt as a
`runPhase` transition makes `runPhase` total on phases, so `runTo` is one uniform
iteration and `runPhase_cont`/`runPhase_halt` invert it without a label case at
each use site. -/

/-- One transition of the walk.  The `accept` label halts with the reversed
record stream, exactly as `walkGo` does; every other label is `step`. -/
def runPhase (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    Phase → WSt → WRes
  | .accept, s => .halt (.ok s.out.reverse)
  | ph, s => step l bs ep xp hi n ph s

/-- The `j`-fold iterate of `runPhase`: `.inl (ph, s)` is the state reached after
`j` transitions without a halt, `.inr o` is the halt the run met. -/
def runTo (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    Nat → Phase → WSt → Sum (Phase × WSt) POut
  | 0, ph, s => .inl (ph, s)
  | j + 1, ph, s =>
      match runPhase l bs ep xp hi n ph s with
      | .cont q t => runTo l bs ep xp hi n j q t
      | .halt o => .inr o

/-- A continuing `runPhase` transition is `step`'s transition: at a non-`accept`
label `runPhase` *is* `step`, and `step` never returns `.cont` at `accept`. -/
theorem runPhase_cont (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) (ph : Phase) (s : WSt) (q : Phase) (t : WSt)
    (h : runPhase l bs ep xp hi n ph s = .cont q t) :
    step l bs ep xp hi n ph s = .cont q t := by
  cases ph <;> simpa [runPhase] using h

/-- A halting `runPhase` transition is `step`'s halt, the `accept` label included
(where `step` halts with the same reversed stream). -/
theorem runPhase_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) (ph : Phase) (s : WSt) (o : POut)
    (h : runPhase l bs ep xp hi n ph s = .halt o) :
    step l bs ep xp hi n ph s = .halt o := by
  cases ph with
  | accept => simpa [runPhase, step] using h
  | _ => simpa [runPhase] using h

/-- `walkGo` at `f + 1` fuel is one `runPhase` transition and a recursive call,
so the iterate and the walk advance together. -/
theorem walkGo_succ_eq (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n f : Nat) (ph : Phase) (s : WSt) :
    walkGo l bs ep xp hi n (f + 1) ph s =
      (match runPhase l bs ep xp hi n ph s with
       | .cont q t => walkGo l bs ep xp hi n f q t
       | .halt o => o) := by
  cases ph with
  | accept => simp [walkGo, runPhase, step]
  | _ => simp only [walkGo, runPhase] <;> split <;> simp_all

/-! ### The iterate against the walk's trace

`walkTrace` records the state before each step.  `runTo_trace` says the iterate's
`j`-th state is the trace's `j`-th entry, and `walkGo_of_runTo_halt` says a halt
within `k` steps is the walk's halt at any fuel at least `k`. -/

/-- The state after `j` transitions is the `j`-th visited state, for any fuel
strictly larger than `j`. -/
theorem runTo_trace (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) : ∀ (F j : Nat) (ph : Phase) (s : WSt) (q : Phase) (t : WSt),
      j < F → runTo l bs ep xp hi n j ph s = .inl (q, t) →
      (walkTrace l bs ep xp hi n F ph s)[j]? = some (q, t) := by
  intro F
  induction F with
  | zero => intro j ph s q t hj _; omega
  | succ F ih =>
      intro j ph s q t hj hrun
      cases j with
      | zero =>
          simp only [runTo] at hrun
          injection hrun with h
          injection h with h1 h2
          subst h1; subst h2
          rw [walkTrace_succ_def]
          split <;> rfl
      | succ j =>
          rw [walkTrace_succ_def]
          simp only [runTo] at hrun
          split at hrun
          · rename_i ph' s' hstep
            rw [runPhase_cont l bs ep xp hi n ph s ph' s' hstep]
            simp only [List.getElem?_cons_succ]
            exact ih j ph' s' q t (by omega) hrun
          · rename_i o hstep
            rw [runPhase_halt l bs ep xp hi n ph s o hstep]
            cases hrun

/-- A halt reached after `k` transitions is the walk's halt at any fuel at least
`k`: the walk's recursion agrees with the iterate step for step. -/
theorem walkGo_of_runTo_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) : ∀ (k F : Nat) (ph : Phase) (s : WSt) (o : POut),
      runTo l bs ep xp hi n k ph s = .inr o → k ≤ F → walkGo l bs ep xp hi n F ph s = o := by
  intro k
  induction k with
  | zero => intro F ph s o h _; cases h
  | succ k ih =>
      intro F ph s o h hk
      cases F with
      | zero => omega
      | succ F =>
          rw [walkGo_succ_eq]
          simp only [runTo] at h
          split at h
          · rename_i q t hstep
            exact ih F q t o h (by omega)
          · rename_i o' hstep
            exact Sum.inr.inj h

/-! ### The iterate's algebra -/

/-- Splitting a run at `j`: the iterate's remaining `i` steps from whatever `j`
steps reached. -/
theorem runTo_add (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    ∀ (j i : Nat) (ph : Phase) (s : WSt),
      runTo l bs ep xp hi n (j + i) ph s =
        (match runTo l bs ep xp hi n j ph s with
         | .inl (q, t) => runTo l bs ep xp hi n i q t
         | .inr o => .inr o) := by
  intro j
  induction j with
  | zero => intro i ph s; simp [runTo]
  | succ j ih =>
      intro i ph s
      simp only [runTo, Nat.succ_add]
      split
      · rename_i q t hstep
        exact ih i q t
      · rfl

/-- The entry cursor never passes the staged stream: every `step` keeps
`s.k ≤ |ep|`, and a non-halting iterate of `j` steps preserves it. -/
theorem runTo_k_le (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    ∀ (j : Nat) (ph : Phase) (s : WSt) (q : Phase) (t : WSt),
      s.k ≤ ep.length → bs.length ≤ n → runTo l bs ep xp hi n j ph s = .inl (q, t) →
      t.k ≤ ep.length := by
  intro j
  induction j with
  | zero =>
      intro ph s q t hk hn h
      simp only [runTo] at h
      injection h with h
      injection h with h1 h2
      subst h1; subst h2
      exact hk
  | succ j ih =>
      intro ph s q t hk hn h
      simp only [runTo] at h
      split at h
      · rename_i ph' s' hstep
        have hs := runPhase_cont l bs ep xp hi n ph s ph' s' hstep
        exact ih ph' s' q t (step_k_le l bs ep xp hi n ph s ph' s' hk hn hs) hn h
      · cases h

/-- `j` steps consume at most their own rank: from a state whose remaining rank
fits in `2 * |ep|`, the iterate's `j` plus the reached state's rank is at most
the start's rank.  This is the accounting that lets the final walk's fuel be
chosen as `2 * |ep| + 1`. -/
theorem runTo_rank (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    ∀ (j : Nat) (ph : Phase) (s : WSt) (q : Phase) (t : WSt),
      s.k ≤ ep.length → bs.length ≤ n →
      2 * (ep.length - s.k) + fuelRank ph ≤ 2 * ep.length →
      runTo l bs ep xp hi n j ph s = .inl (q, t) →
      j + (2 * (ep.length - t.k) + fuelRank q) ≤ 2 * (ep.length - s.k) + fuelRank ph := by
  intro j
  induction j with
  | zero =>
      intro ph s q t hk hn hr h
      simp only [runTo] at h
      injection h with h
      injection h with h1 h2
      subst h1; subst h2
      omega
  | succ j ih =>
      intro ph s q t hk hn hr h
      simp only [runTo] at h
      split at h
      · rename_i ph' s' hstep
        have hs := runPhase_cont l bs ep xp hi n ph s ph' s' hstep
        have hk' := step_k_le l bs ep xp hi n ph s ph' s' hk hn hs
        have hr' := step_rank l bs ep xp hi n ph s ph' s' hk hn hs
        have := ih ph' s' q t hk' hn (by omega) h
        omega
      · cases h


/-- The byte at `k + j` of the document is the `j`-th byte past `k`. -/
theorem getD_drop (bs : List UInt8) (k j : Nat) :
    bs.getD (k + j) 0 = (bs.drop k).getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A byte in `[0xC0, 0xFF]` has its top two bits set: masking with `0xC0` is
`0xC0`. -/
theorem and_C0_eq_C0 {c : UInt8} (h : 0xC0 ≤ c) : c &&& 0xC0 = 0xC0 := by
  have h' : 192 ≤ c.toNat := (UInt8.le_iff_toNat_le).mp h
  have hmax : c.toNat < 2 ^ 8 := UInt8.toNat_lt c
  have hc : c = UInt8.ofNat (192 + (c.toNat - 192)) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hc]
  exact (by decide : ∀ i : Fin 64, (UInt8.ofNat (192 + i.val) &&& 0xC0) = 0xC0)
    ⟨c.toNat - 192, by omega⟩

/-- A continuation byte (`0x80`..`0xBF`) masks with `0xC0` to `0x80`. -/
theorem and_C0_eq_80 {c : UInt8} (h1 : 0x80 ≤ c) (h2 : c ≤ 0xBF) :
    c &&& 0xC0 = 0x80 := by
  have h1' : 128 ≤ c.toNat := (UInt8.le_iff_toNat_le).mp h1
  have h2' : c.toNat ≤ 191 := (UInt8.le_iff_toNat_le).mp h2
  have hc : c = UInt8.ofNat (128 + (c.toNat - 128)) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hc]
  exact (by decide : ∀ i : Fin 64, (UInt8.ofNat (128 + i.val) &&& 0xC0) = 0x80)
    ⟨c.toNat - 128, by omega⟩

/-- The tail need of a two-byte lead. -/
theorem kUtf8TailNeed_eq_two {c : UInt8} (h1 : 0xC2 ≤ c) (h2 : c ≤ 0xDF) :
    kUtf8TailNeed c = 2 := by
  have h1' : 194 ≤ c.toNat := (UInt8.le_iff_toNat_le).mp h1
  have h2' : c.toNat ≤ 223 := (UInt8.le_iff_toNat_le).mp h2
  have hc : c = UInt8.ofNat (194 + (c.toNat - 194)) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hc]
  exact (by decide : ∀ i : Fin 30, kUtf8TailNeed (UInt8.ofNat (194 + i.val)) = 2)
    ⟨c.toNat - 194, by omega⟩

/-- The tail need of a three-byte lead. -/
theorem kUtf8TailNeed_eq_three {c : UInt8} (h1 : 0xE0 ≤ c) (h2 : c ≤ 0xEF) :
    kUtf8TailNeed c = 3 := by
  have h1' : 224 ≤ c.toNat := (UInt8.le_iff_toNat_le).mp h1
  have h2' : c.toNat ≤ 239 := (UInt8.le_iff_toNat_le).mp h2
  have hc : c = UInt8.ofNat (224 + (c.toNat - 224)) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hc]
  exact (by decide : ∀ i : Fin 16, kUtf8TailNeed (UInt8.ofNat (224 + i.val)) = 3)
    ⟨c.toNat - 224, by omega⟩

/-- The tail need of a four-byte lead. -/
theorem kUtf8TailNeed_eq_four {c : UInt8} (h1 : 0xF0 ≤ c) (h2 : c ≤ 0xF4) :
    kUtf8TailNeed c = 4 := by
  have h1' : 240 ≤ c.toNat := (UInt8.le_iff_toNat_le).mp h1
  have h2' : c.toNat ≤ 244 := (UInt8.le_iff_toNat_le).mp h2
  have hc : c = UInt8.ofNat (240 + (c.toNat - 240)) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hc]
  exact (by decide : ∀ i : Fin 5, kUtf8TailNeed (UInt8.ofNat (240 + i.val)) = 4)
    ⟨c.toNat - 240, by omega⟩

/-- One backward step over a continuation byte. -/
theorem kTailBack_succ_cont (bs : List UInt8) (f cont i : Nat)
    (h : 0 < i ∧ (bs.getD i 0 &&& 0xC0) = 0x80 ∧ cont < 3) :
    kTailBack bs (f + 1) cont i = kTailBack bs f (cont + 1) (i - 1) := by
  rw [kTailBack, if_pos h]

/-- The backward walk stops at a byte that cannot continue a character. -/
theorem kTailBack_succ_stop (bs : List UInt8) (f cont i : Nat)
    (h : ¬ (0 < i ∧ (bs.getD i 0 &&& 0xC0) = 0x80 ∧ cont < 3)) :
    kTailBack bs (f + 1) cont i = i := by
  rw [kTailBack, if_neg h]

/-- **The backward walk from the document's last byte.**  If the document's
suffix from `k` is a lead byte followed by at most two continuation bytes, the
walk lands on the lead. This is `kTailBack`'s computation read off the byte
class of the suffix. -/
theorem kTailBack_eq_of_drop {bs : List UInt8} {k : Nat} {lead : UInt8}
    {conts : List UInt8}
    (hu : bs.drop k = lead :: conts) (hlen : conts.length ≤ 2)
    (hlead : (lead &&& 0xC0) = 0xC0)
    (hcont : ∀ c, c ∈ conts → (c &&& 0xC0) = 0x80) :
    kTailBack bs bs.length 0 (bs.length - 1) = k := by
  have hk : k ≤ bs.length := by
    have h := List.length_drop (l := bs) (i := k)
    rw [hu] at h
    simp only [List.length_cons] at h
    by_cases hle : k ≤ bs.length
    · exact hle
    · exfalso
      have h0 : bs.length - k = 0 := Nat.sub_eq_zero_of_le (by omega)
      omega
  have hlenbs : bs.length = k + (lead :: conts).length := by
    have h := List.length_drop (l := bs) (i := k)
    rw [hu] at h
    simp only [List.length_cons] at h
    have h' : bs.length = (conts.length + 1) + k :=
      (Nat.sub_eq_iff_eq_add hk).mp h.symm
    simp only [List.length_cons]
    omega
  have hget : ∀ j, bs.getD (k + j) 0 = (lead :: conts).getD j 0 := by
    intro j
    rw [getD_drop, hu]
  have hget0 : bs.getD k 0 = lead := by simpa using hget 0
  have hstop : ¬ (0 < k ∧ (bs.getD k 0 &&& 0xC0) = 0x80 ∧ 0 < 3) := by
    rintro ⟨hk, hc, -⟩
    rw [hget0, hlead] at hc
    exact absurd hc (by decide)
  cases conts with
  | nil =>
      simp only [List.length_cons, List.length_nil] at hlenbs
      rw [hlenbs, show k + 1 - 1 = k from by omega,
        kTailBack_succ_stop bs k 0 k hstop]
  | cons c1 conts =>
      cases conts with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hlenbs
          have hc1 : (c1 &&& 0xC0) = 0x80 := hcont c1 (by simp)
          have hc1d : bs.getD (k + 1) 0 = c1 := by simpa using hget 1
          have hstep : 0 < k + 1 ∧ (bs.getD (k + 1) 0 &&& 0xC0) = 0x80 ∧ 0 < 3 := by
            refine ⟨by omega, ?_, by omega⟩
            rw [hc1d, hc1]
          rw [hlenbs, show k + 2 - 1 = k + 1 from by omega,
            kTailBack_succ_cont bs (k + 1) 0 (k + 1) hstep,
            show k + 1 - 1 = k from by omega,
            kTailBack_succ_stop bs k 1 k (by
              rintro ⟨hk, hc, -⟩
              rw [hget0, hlead] at hc
              exact absurd hc (by decide))]
      | cons c2 conts =>
          cases conts with
          | nil =>
              simp only [List.length_cons, List.length_nil] at hlenbs
              have hc1 : (c1 &&& 0xC0) = 0x80 := hcont c1 (by simp)
              have hc2 : (c2 &&& 0xC0) = 0x80 := hcont c2 (by simp)
              have hc2d : bs.getD (k + 2) 0 = c2 := by simpa using hget 2
              have hc1d : bs.getD (k + 1) 0 = c1 := by simpa using hget 1
              have hstep2 : 0 < k + 2 ∧ (bs.getD (k + 2) 0 &&& 0xC0) = 0x80 ∧ 0 < 3 := by
                refine ⟨by omega, ?_, by omega⟩
                rw [hc2d, hc2]
              have hstep1 : 0 < k + 1 ∧ (bs.getD (k + 1) 0 &&& 0xC0) = 0x80 ∧ 1 < 3 := by
                refine ⟨by omega, ?_, by omega⟩
                rw [hc1d, hc1]
              rw [hlenbs, show k + 3 - 1 = k + 2 from by omega,
                kTailBack_succ_cont bs (k + 2) 0 (k + 2) hstep2,
                show k + 2 - 1 = k + 1 from by omega,
                kTailBack_succ_cont bs (k + 1) 1 (k + 1) hstep1,
                show k + 1 - 1 = k from by omega,
                kTailBack_succ_stop bs k 2 k (by
                  rintro ⟨hk, hc, -⟩
                  rw [hget0, hlead] at hc
                  exact absurd hc (by decide))]
          | cons c3 conts =>
              exfalso
              simp only [List.length_cons] at hlen
              omega


/-- `kTailComplete` fails whenever a suffix of the document is a proper,
nonempty prefix of a character: the backward walk lands on the character's lead
byte, whose need the suffix is too short for. -/
theorem kTailComplete_false_of_utf8PrefixOf {bs : List UInt8} {k : Nat}
    (hpref : Utf8PrefixOf (ByteString.literal (bs.drop k))) :
    kTailComplete bs = false := by
  obtain ⟨hne, b, c, r, hc, hlt, hprefix⟩ := hpref
  have hune : bs.drop k ≠ [] := by
    intro h
    apply hne
    rw [h]
    rfl
  have hupos : 0 < (bs.drop k).length := List.length_pos_iff.mpr hune
  have hlitlen : ∀ l : List UInt8, (ByteString.literal l).length = l.length := by
    intro l
    rw [ByteString.length_eq_size, ByteString.size_literal]
  have hprefix' : b.take (bs.drop k).length = ByteString.literal (bs.drop k) := by
    unfold HasPrefix at hprefix
    rw [ByteString.drop_zero] at hprefix
    rw [show (ByteString.literal (bs.drop k)).length = (bs.drop k).length from
      hlitlen (bs.drop k)] at hprefix
    exact hprefix
  have finish : ∀ (lead : UInt8) (conts : List UInt8) (charLen : Nat),
      bs.drop k = lead :: conts → conts.length ≤ 2 →
      (lead &&& 0xC0) = 0xC0 → (∀ x, x ∈ conts → (x &&& 0xC0) = 0x80) →
      kUtf8TailNeed lead = charLen → (bs.drop k).length < charLen →
      kTailComplete bs = false := by
    intro lead conts charLen hud hlen' hlead hcont hneed hltc
    have hbk := kTailBack_eq_of_drop hud hlen' hlead hcont
    have hklen : k ≤ bs.length := by
      have h := List.length_drop (l := bs) (i := k)
      rw [hud] at h
      simp only [List.length_cons] at h
      by_cases hle : k ≤ bs.length
      · exact hle
      · exfalso
        have h0 : bs.length - k = 0 := Nat.sub_eq_zero_of_le (by omega)
        omega
    have hlenbs : bs.length = k + (lead :: conts).length := by
      have h := List.length_drop (l := bs) (i := k)
      rw [hud] at h
      simp only [List.length_cons] at h
      have h' : bs.length = (conts.length + 1) + k :=
        (Nat.sub_eq_iff_eq_add hklen).mp h.symm
      simp only [List.length_cons]
      omega
    have hn0 : ¬ bs.length = 0 := by
      simp only [List.length_cons] at hlenbs
      omega
    have hget0 : bs.getD k 0 = lead := by
      have h := getD_drop bs k 0
      rw [hud] at h
      simpa using h
    have huk : bs.length - k = (bs.drop k).length :=
      (List.length_drop (l := bs) (i := k)).symm
    have hchpos : charLen ≠ 0 := by omega
    unfold kTailComplete
    rw [if_neg hn0]
    dsimp only
    rw [hbk, hget0, hneed]
    rw [decide_eq_true_eq.mpr hchpos, decide_eq_false_iff_not.mpr (by rw [huk]; omega)]
    rfl
  cases hc with
  | one hx =>
      rename_i x
      have h1 : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
        hlitlen (bs.drop k)
      have h2 : (x +: r).length - r.length = 1 := by
        simp only [ByteString.length_cons]
        omega
      omega
  | two h0 h0' h1 h1' =>
      rename_i b0 b1
      have hlen' : (bs.drop k).length < 2 := by
        have h1 : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2 : (b0 +: b1 +: r).length - r.length = 2 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hℓ : (bs.drop k).length = 1 := by omega
      have hu : bs.drop k = [b0] := by
        have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
        simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
          ByteString.data_toList_cons] at h
        rw [hℓ] at h
        simpa using h.symm
      exact finish b0 [] 2 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
        (by intro x hx; simp at hx) (kUtf8TailNeed_eq_two h0 h0') hlen'
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hlen' : (bs.drop k).length < 3 := by
        have hl : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2' : (0xE0 +: b1 +: b2 +: r).length - r.length = 3 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hu1 : (b1 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide))
      have hneed : kUtf8TailNeed 0xE0 = 3 :=
        kUtf8TailNeed_eq_three (by decide) (by decide)
      by_cases hℓ : (bs.drop k).length = 1
      · have hu : bs.drop k = [0xE0] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ] at h
          simpa using h.symm
        exact finish 0xE0 [] 3 hu (by simp) (and_C0_eq_C0 (by decide))
          (by intro x hx; simp at hx) hneed hlen'
      · have hℓ2 : (bs.drop k).length = 2 := by omega
        have hu : bs.drop k = [0xE0, b1] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ2] at h
          simpa using h.symm
        exact finish 0xE0 [b1] 3 hu (by simp) (and_C0_eq_C0 (by decide))
          (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu1) hneed hlen'
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      have hlen' : (bs.drop k).length < 3 := by
        have hl : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2' : (b0 +: b1 +: b2 +: r).length - r.length = 3 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hu1 : (b1 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide))
      have hneed : kUtf8TailNeed b0 = 3 := kUtf8TailNeed_eq_three (UInt8.le_trans (by decide) h0) (UInt8.le_trans h0' (by decide))
      by_cases hℓ : (bs.drop k).length = 1
      · have hu : bs.drop k = [b0] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ] at h
          simpa using h.symm
        exact finish b0 [] 3 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
          (by intro x hx; simp at hx) hneed hlen'
      · have hℓ2 : (bs.drop k).length = 2 := by omega
        have hu : bs.drop k = [b0, b1] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ2] at h
          simpa using h.symm
        exact finish b0 [b1] 3 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
          (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu1) hneed hlen'
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hlen' : (bs.drop k).length < 3 := by
        have hl : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2' : (0xED +: b1 +: b2 +: r).length - r.length = 3 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hu1 : (b1 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide))
      have hneed : kUtf8TailNeed 0xED = 3 :=
        kUtf8TailNeed_eq_three (by decide) (by decide)
      by_cases hℓ : (bs.drop k).length = 1
      · have hu : bs.drop k = [0xED] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ] at h
          simpa using h.symm
        exact finish 0xED [] 3 hu (by simp) (and_C0_eq_C0 (by decide))
          (by intro x hx; simp at hx) hneed hlen'
      · have hℓ2 : (bs.drop k).length = 2 := by omega
        have hu : bs.drop k = [0xED, b1] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ2] at h
          simpa using h.symm
        exact finish 0xED [b1] 3 hu (by simp) (and_C0_eq_C0 (by decide))
          (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu1) hneed hlen'
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      have hlen' : (bs.drop k).length < 3 := by
        have hl : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2' : (b0 +: b1 +: b2 +: r).length - r.length = 3 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hu1 : (b1 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide))
      have hneed : kUtf8TailNeed b0 = 3 := kUtf8TailNeed_eq_three (UInt8.le_trans (by decide) h0) (UInt8.le_trans h0' (by decide))
      by_cases hℓ : (bs.drop k).length = 1
      · have hu : bs.drop k = [b0] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ] at h
          simpa using h.symm
        exact finish b0 [] 3 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
          (by intro x hx; simp at hx) hneed hlen'
      · have hℓ2 : (bs.drop k).length = 2 := by omega
        have hu : bs.drop k = [b0, b1] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ2] at h
          simpa using h.symm
        exact finish b0 [b1] 3 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
          (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu1) hneed hlen'
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hlen' : (bs.drop k).length < 4 := by
        have hl : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2' : (0xF0 +: b1 +: b2 +: b3 +: r).length - r.length = 4 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hu1 : (b1 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide))
      have hu2 : (b2 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h2) (UInt8.le_trans h2' (by decide))
      have hu3 : (b3 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h3) (UInt8.le_trans h3' (by decide))
      have hneed : kUtf8TailNeed 0xF0 = 4 :=
        kUtf8TailNeed_eq_four (by decide) (by decide)
      by_cases hℓ : (bs.drop k).length = 1
      · have hu : bs.drop k = [0xF0] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ] at h
          simpa using h.symm
        exact finish 0xF0 [] 4 hu (by simp) (and_C0_eq_C0 (by decide))
          (by intro x hx; simp at hx) hneed hlen'
      · by_cases hℓ2 : (bs.drop k).length = 2
        · have hu : bs.drop k = [0xF0, b1] := by
            have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
            simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
              ByteString.data_toList_cons] at h
            rw [hℓ2] at h
            simpa using h.symm
          exact finish 0xF0 [b1] 4 hu (by simp) (and_C0_eq_C0 (by decide))
            (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu1) hneed hlen'
        · have hℓ3 : (bs.drop k).length = 3 := by omega
          have hu : bs.drop k = [0xF0, b1, b2] := by
            have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
            simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
              ByteString.data_toList_cons] at h
            rw [hℓ3] at h
            simpa using h.symm
          exact finish 0xF0 [b1, b2] 4 hu (by simp) (and_C0_eq_C0 (by decide))
            (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption) hneed hlen'
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i b0 b1 b2 b3
      have hlen' : (bs.drop k).length < 4 := by
        have hl : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2' : (b0 +: b1 +: b2 +: b3 +: r).length - r.length = 4 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hu1 : (b1 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide))
      have hu2 : (b2 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h2) (UInt8.le_trans h2' (by decide))
      have hu3 : (b3 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h3) (UInt8.le_trans h3' (by decide))
      have hneed : kUtf8TailNeed b0 = 4 := kUtf8TailNeed_eq_four (UInt8.le_trans (by decide) h0) (UInt8.le_trans h0' (by decide))
      by_cases hℓ : (bs.drop k).length = 1
      · have hu : bs.drop k = [b0] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ] at h
          simpa using h.symm
        exact finish b0 [] 4 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
          (by intro x hx; simp at hx) hneed hlen'
      · by_cases hℓ2 : (bs.drop k).length = 2
        · have hu : bs.drop k = [b0, b1] := by
            have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
            simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
              ByteString.data_toList_cons] at h
            rw [hℓ2] at h
            simpa using h.symm
          exact finish b0 [b1] 4 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
            (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu1) hneed hlen'
        · have hℓ3 : (bs.drop k).length = 3 := by omega
          have hu : bs.drop k = [b0, b1, b2] := by
            have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
            simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
              ByteString.data_toList_cons] at h
            rw [hℓ3] at h
            simpa using h.symm
          exact finish b0 [b1, b2] 4 hu (by simp) (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
            (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption) hneed hlen'
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hlen' : (bs.drop k).length < 4 := by
        have hl : (ByteString.literal (bs.drop k)).length = (bs.drop k).length :=
          hlitlen (bs.drop k)
        have h2' : (0xF4 +: b1 +: b2 +: b3 +: r).length - r.length = 4 := by
          simp only [ByteString.length_cons]
          omega
        omega
      have hu1 : (b1 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide))
      have hu2 : (b2 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h2) (UInt8.le_trans h2' (by decide))
      have hu3 : (b3 &&& 0xC0) = 0x80 :=
        and_C0_eq_80 (UInt8.le_trans (by decide) h3) (UInt8.le_trans h3' (by decide))
      have hneed : kUtf8TailNeed 0xF4 = 4 :=
        kUtf8TailNeed_eq_four (by decide) (by decide)
      by_cases hℓ : (bs.drop k).length = 1
      · have hu : bs.drop k = [0xF4] := by
          have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
          simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
            ByteString.data_toList_cons] at h
          rw [hℓ] at h
          simpa using h.symm
        exact finish 0xF4 [] 4 hu (by simp) (and_C0_eq_C0 (by decide))
          (by intro x hx; simp at hx) hneed hlen'
      · by_cases hℓ2 : (bs.drop k).length = 2
        · have hu : bs.drop k = [0xF4, b1] := by
            have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
            simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
              ByteString.data_toList_cons] at h
            rw [hℓ2] at h
            simpa using h.symm
          exact finish 0xF4 [b1] 4 hu (by simp) (and_C0_eq_C0 (by decide))
            (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu1) hneed hlen'
        · have hℓ3 : (bs.drop k).length = 3 := by omega
          have hu : bs.drop k = [0xF4, b1, b2] := by
            have h := congrArg (fun y : ByteString => y.data.toList) hprefix'
            simp only [ByteString.data_toList_take, ByteString.data_toList_literal,
              ByteString.data_toList_cons] at h
            rw [hℓ3] at h
            simpa using h.symm
          exact finish 0xF4 [b1, b2] 4 hu (by simp) (and_C0_eq_C0 (by decide))
            (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption) hneed hlen'


/-- **The gate's verdict implies complete characters.**  A staged document's
bytes are a sequence of complete UTF-8 characters.  The non-whole-block case
pads with at least one zero, which cannot complete a truncated character.  The
whole-block case has no padding, so the DFA's verdict only places one unfinished
character at the end; `kTailComplete` is what excludes it. -/
theorem utf8Chars_of_validPrefix_tailComplete {bs : List UInt8}
    (hv : ValidPrefix (ByteString.literal bs)) (ht : kTailComplete bs = true) :
    Utf8Chars (ByteString.literal bs) := by
  rw [validPrefix_iff] at hv
  rcases hv with hchars | ⟨t, hspans, hpref⟩
  · exact hchars
  · obtain ⟨k, hk⟩ := JsonUtf8Spec.utf8Spans_literal_tail hspans
    subst hk
    have hf := kTailComplete_false_of_utf8PrefixOf hpref
    rw [ht] at hf
    cases hf

/-- The gate's third check, inverted: staging succeeds only after the UTF-8
verdict. -/
theorem stageGate_ok_verdict (l : Limits) (bs : List UInt8)
    (h : stageGate l bs = .ok ()) : kUtf8Verdict bs = true := by
  unfold stageGate at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hc
        cases hv : kUtf8Verdict bs with
        | false => exact absurd (by simp [hv]) hc
        | true => rfl

/-- Staging's third document check: the default gate's UTF-8 verdict holds. -/
theorem stage_ok_kUtf8Verdict (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : kUtf8Verdict bs = true :=
  stageGate_ok_verdict l bs (stage_gate_ok l bs st h)

/-- Staging's length bound: the ABI's input cap is not exceeded. -/
theorem stage_ok_len (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : bs.length < 2 ^ 30 := by
  have h1 := stageGate_ok_first l bs (stage_gate_ok l bs st h)
  omega

/-- Staging's bytes are complete characters. -/
theorem stage_ok_utf8Chars (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : Utf8Chars (ByteString.literal bs) := by
  have hv := stage_ok_kUtf8Verdict l bs st h
  unfold kUtf8Verdict at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨hstage0, htail⟩ := hv
  rw [decide_eq_true_eq] at hstage0
  have hwin : ValidPrefix (ByteString.literal
      (List.replicate 3 0x00 ++ bs ++ List.replicate
        (64 * ((bs.length + 63) / 64) - bs.length) 0x00)) :=
    (JsonUtf8Spec.klErrAll_window_iff bs bs.length ((bs.length + 63) / 64) rfl rfl).mp
      ((JsonUtf8Fused.klStage_eq_zero_iff bs bs.length ((bs.length + 63) / 64) true rfl rfl).mp
        hstage0)
  by_cases hmod : bs.length % 64 = 0
  · have hpad : 64 * ((bs.length + 63) / 64) - bs.length = 0 :=
      JsonUtf8Spec.pad_eq_zero_of_mod (n := bs.length) (nb := (bs.length + 63) / 64) rfl hmod
    rw [hpad, List.replicate_zero, List.append_nil] at hwin
    have hw3 : ValidPrefix (ByteString.literal (0x00 :: 0x00 :: 0x00 :: bs)) := by
      simpa using hwin
    exact utf8Chars_of_validPrefix_tailComplete (JsonUtf8Spec.validPrefix_three_cons hw3) htail
  · have hp : 1 ≤ 64 * ((bs.length + 63) / 64) - bs.length := by
      have hle := JsonUtf8Spec.le_mul_div_sixtyfour bs.length
      by_cases h0 : 64 * ((bs.length + 63) / 64) - bs.length = 0
      · exfalso
        have heq : 64 * ((bs.length + 63) / 64) = bs.length := by omega
        have hz : bs.length % 64 = 0 := by
          rw [← heq]
          exact Nat.mul_mod_right 64 ((bs.length + 63) / 64)
        omega
      · omega
    exact (JsonUtf8Steps.validPrefix_padded_iff_utf8Chars bs
      (64 * ((bs.length + 63) / 64) - bs.length) hp).mp hwin

/-! ### Capacity

The reference's capacity test bounds the token count by `maxTokens`.  The walk
side supplies that bound without spans: a step that conses a record also
advances the entry cursor by one, so the record count never exceeds the entry
count, and the entry count never exceeds the byte count. -/

/-- Every continuing step preserves the record count's bound by the entry
cursor. -/
theorem step_out_length_le (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (ph : Phase) (s : WSt) (ph' : Phase) (s' : WSt),
      step l bs ep xp hi n ph s = .cont ph' s' →
      s.out.length ≤ s.k → s'.out.length ≤ s'.k := by
  intro ph
  cases ph with
  | value =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step, scalarStep] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | objFirst =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | objKey =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | keyBody =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | stringValue =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | expectColon =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | arrFirst =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | afterValue =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | closeObj =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | closeArr =>
      intro s ph' s' h hle
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step] at h
      all_goals try (split at h)
      all_goals try (rcases h with ⟨rfl, rfl⟩)
      all_goals try (dsimp only at *)
      all_goals try (simp only [List.length_cons] at *)
      all_goals try omega
      all_goals cases h
  | accept =>
      intro s ph' s' h hle
      simp only [step] at h
      cases h

/-- Every state in the trace preserves the record count's bound. -/
theorem walkTrace_out_length_le (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (f : Nat) (ph : Phase) (s : WSt),
      s.out.length ≤ s.k →
      ∀ (ps : Phase × WSt), ps ∈ walkTrace l bs ep xp hi n f ph s →
        ps.2.out.length ≤ ps.2.k := by
  intro f
  induction f with
  | zero =>
      intro ph s hle ps hmem
      rw [walkTrace_zero] at hmem
      simp at hmem
  | succ f ih =>
      intro ph s hle ps hmem
      rw [walkTrace_succ_def] at hmem
      split at hmem
      · rename_i ph' s' hstep
        rcases List.mem_cons.mp hmem with hps | hmem'
        · subst hps
          exact hle
        · exact ih ph' s'
            (step_out_length_le l bs ep xp hi n ph s ph' s' hstep hle) ps hmem'
      · rename_i o hstep
        rw [List.mem_singleton] at hmem
        subst hmem
        exact hle

/-- A non-halting iterate preserves the record count's bound. -/
theorem runTo_out_length_le (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (j : Nat) (ph : Phase) (s : WSt) (q : Phase) (t : WSt),
      s.out.length ≤ s.k → runTo l bs ep xp hi n j ph s = .inl (q, t) →
      t.out.length ≤ t.k := by
  intro j
  induction j with
  | zero =>
      intro ph s q t hle h
      simp only [runTo] at h
      injection h with h1
      injection h1 with h1a h1b
      subst h1a; subst h1b
      exact hle
  | succ j ih =>
      intro ph s q t hle h
      simp only [runTo] at h
      split at h
      · rename_i ph' s' hstep
        have hs := runPhase_cont l bs ep xp hi n ph s ph' s' hstep
        exact ih ph' s' q t
          (step_out_length_le l bs ep xp hi n ph s ph' s' hs hle) h
      · cases h

/-- A strictly increasing list of positions below `n` has at most `n` entries.
The running lower bound lets the induction's tail start at `a + 1`. -/
private theorem length_add_le_of_pairwise_lt_aux : ∀ {l : List Nat} {a n : Nat},
    l.Pairwise (· < ·) → (∀ q ∈ l, a ≤ q) → (∀ q ∈ l, q < n) → a ≤ n →
    l.length + a ≤ n
  | [], a, n, _, _, _, ha => by simpa using ha
  | q :: t, a, n, hp, hlo, hlt, _ha => by
      obtain ⟨hall, hpt⟩ := List.pairwise_cons.mp hp
      have hqa : a ≤ q := hlo q (List.mem_cons_self ..)
      have hqn : q < n := hlt q (List.mem_cons_self ..)
      have hlo' : ∀ r ∈ t, q + 1 ≤ r := by
        intro r hr
        have h1 : q < r := hall r hr
        omega
      have hlt' : ∀ r ∈ t, r < n := fun r hr => hlt r (List.mem_cons_of_mem q hr)
      have ih : t.length + (q + 1) ≤ n :=
        length_add_le_of_pairwise_lt_aux hpt hlo' hlt' (by omega)
      simp only [List.length_cons]
      omega

/-- The staged entry stream has at most one entry per document byte. -/
theorem entryPositions_length_le (bs : List UInt8) :
    (entryPositions bs).length ≤ bs.length := by
  have h := length_add_le_of_pairwise_lt_aux (l := entryPositions bs) (a := 0)
    (n := bs.length) (entryPositions_pairwise bs)
    (fun q _ => Nat.zero_le q)
    (fun q hq => ((mem_entryPositions_iff bs q).mp hq).1)
    (Nat.zero_le _)
  simpa using h

/-! ### Container exits at more than one entry

`arrayValue_close` and `objectValue_close` state the terminal close step for the
first element's scope: they require `hiT : iT = pv.next`, one element consumed.  A
container whose tail continues does not reach its close through that step.  The
element-tail simulation stops at the stop state carrying
`ArrayTailResume … t.next t.tokens t.count`; the value simulation then applies
`parseValueRev_array_nonempty_done` (respectively
`parseValueRev_object_nonempty_done`) with the outer `htail`, and performs the
close with `step_afterValue_array_close` / `step_closeArr` (or
`arrayTail_close`) at that stop state. -/

/-! ### Scalar divergence glue

The walk's scalar decision and the reference's scan disagree only in the
`1a`/`truex` class: the reference's value prefix succeeds while the walk refuses
at the same scalar run.  The two lemmas below turn that class into a byte at a
non-space, non-delimiter position strictly inside the document, which is what an
enclosing tail or the top-level trailing-data test consumes.

`numScan_some_of_grammar_none` is the walk's grammar acceptance read back onto
the scanner: with the scalar start outside a string, a well-formed lexeme makes
`numScan` return the scalar run's end.  `numScan_stop_lt_scalarRunEnd` and
`lit_divergence_boundary` give the divergence's boundary byte under the two
refusal witnesses (number grammar, literal comparison). -/

theorem numScan_some_of_grammar_none {bs : List UInt8} {p : Nat}
    (hp : p < bs.length) (hnotQuote : atB bs p ≠ 0x22)
    (hscalar : scalarAt bs p = true)
    (hgram : numGrammar ((bs.drop p).take (scalarRunEnd bs p - p)) = none) :
    numScan (ByteString.literal bs) p = some (scalarRunEnd bs p) := by
  have hinside := alignCarry_inside_false_of_scalarAt hp hnotQuote hscalar
  have hle := numRunFrom_le_scalarRunEnd (Nat.le_of_lt hp) hinside
  have hge := scalarRunEnd_le_numRunFrom (Nat.le_of_lt hp) hgram
  have heq : scalarRunEnd bs p = p + (numRunFrom (ByteString.literal bs) p).length := by omega
  have hlex : numLexB (numRunFrom (ByteString.literal bs) p) = true := by
    have h1 : numLexB (ByteString.literal ((bs.drop p).take (scalarRunEnd bs p - p))) = true :=
      (numGrammar_none_iff_numLexB _).mp hgram
    rw [heq, Nat.add_sub_cancel_left] at h1
    have heqbytes : ByteString.literal ((bs.drop p).take
        (numRunFrom (ByteString.literal bs) p).length) =
        numRunFrom (ByteString.literal bs) p := by
      apply ByteString.eq_of_data_toList_eq
      rw [ByteString.data_toList_literal, numRunFrom_data_eq_take]
    rwa [heqbytes] at h1
  have hlaw := numScan_eq (ByteString.literal bs) p
  rw [if_pos hlex] at hlaw
  rw [hlaw] at *
  rw [heq]

theorem numScan_stop_lt_scalarRunEnd {bs : List UInt8} {p stop ei : Nat}
    (hp : p < bs.length) (hnotQuote : atB bs p ≠ 0x22)
    (hscalar : scalarAt bs p = true)
    (hscan : numScan (ByteString.literal bs) p = some stop)
    (hgram : numGrammar ((bs.drop p).take (scalarRunEnd bs p - p)) = some ei) :
    stop < scalarRunEnd bs p := by
  have hinside := alignCarry_inside_false_of_scalarAt hp hnotQuote hscalar
  have hle := numRunFrom_le_scalarRunEnd (Nat.le_of_lt hp) hinside
  have hstop := numScan_some_eq hscan
  have hne : stop ≠ scalarRunEnd bs p := by
    intro heq
    have hg := numScan_some_grammar_none hscan
    rw [heq] at hg
    rw [hg] at hgram
    cases hgram
  omega

theorem lit_divergence_boundary {bs : List UInt8} {p ln ei : Nat} {lit : List UInt8}
    (hp : p < bs.length) (hnotQuote : atB bs p ≠ 0x22)
    (hscalar : scalarAt bs p = true)
    (hlen : lit.length = ln)
    (hconst : ∀ c ∈ lit, IsQuoteB c = false ∧ IsDelimB c = false ∧ IsSpaceB c = false)
    (hpre : HasPrefixB (ByteString.literal bs) p (ByteString.literal lit) = true)
    (hbad : neLitErr lit ((bs.drop p).take (scalarRunEnd bs p - p)) 0 = some ei) :
    p + ln < scalarRunEnd bs p ∧ p + ln < bs.length ∧
    skipFrom (ByteString.literal bs) (p + ln) = p + ln ∧
    isWsB (atB bs (p + ln)) = false ∧
    ByteAtB (ByteString.literal bs) (p + ln) 0x2C = false ∧
    ByteAtB (ByteString.literal bs) (p + ln) 0x5D = false ∧
    ByteAtB (ByteString.literal bs) (p + ln) 0x7D = false := by
  have htake : (bs.drop p).take lit.length = lit :=
    (hasPrefixB_literal_iff bs lit p).mp hpre
  have hple : p ≤ bs.length := Nat.le_of_lt hp
  have hlnle : ln ≤ bs.length - p := by
    have h := congrArg List.length htake
    rw [List.length_take, List.length_drop, hlen] at h
    omega
  have hconstp : ∀ j, p ≤ j → j < p + ln → atB bs j = lit.getD (j - p) 0 := by
    intro j hpj hj
    have hjlt : j - p < lit.length := by omega
    have h1 : (bs.drop p)[j - p]? = lit[j - p]? := by
      rw [← List.getElem?_take_of_lt (l := bs.drop p) (i := j - p) (j := lit.length) (by omega)]
      rw [htake]
    have h2 : (bs.drop p).getD (j - p) 0 = lit.getD (j - p) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]
    have h3 : atB bs j = (bs.drop p).getD (j - p) 0 := by
      change bs.getD j 0 = (bs.drop p).getD (j - p) 0
      rw [← getD_drop bs p (j - p)]
      congr 1
      omega
    rw [h3, h2]
  have hmemlit : ∀ j, j - p < lit.length → lit.getD (j - p) 0 ∈ lit := by
    intro j hj
    have hg : lit[j - p]? = some lit[j - p] := List.getElem?_eq_getElem hj
    have hd : lit.getD (j - p) 0 = lit[j - p] := by
      rw [List.getD_eq_getElem?_getD, hg]; rfl
    rw [hd]
    exact List.mem_of_getElem? hg
  have hprops : ∀ j, p ≤ j → j < p + ln →
      IsQuoteB (atB bs j) = false ∧ IsDelimB (atB bs j) = false ∧ IsSpaceB (atB bs j) = false := by
    intro j hpj hj
    rw [hconstp j hpj hj]
    exact hconst _ (hmemlit j (by omega))
  have hneq : ∀ t, p ≤ t → t < p + ln → atB bs t ≠ 0x22 := by
    intro t hpt ht hb
    have hq := (hprops t hpt ht).1
    rw [hb] at hq
    exact absurd hq (by decide)
  have hrun : ∀ j, p ≤ j → j < p + ln → scalarAt bs j = true := by
    intro j hpj hj
    have hjlt : j < bs.length := by omega
    have h0 := alignCarry_inside_false_of_scalarAt hp hnotQuote hscalar
    have hin := alignCarry_inside_false_of_run hpj (Nat.le_of_lt hjlt) h0
      (fun t hpt htj => hneq t (by omega) (by omega))
    obtain ⟨hq, hd, hsp⟩ := hprops j hpj hj
    have hb : alignByte bs j = atB bs j := alignByte_eq_atB hjlt
    rw [scalarAt, hb]
    unfold inStringAfter isUnescapedQuote
    rw [hq]
    simp [hin, hd, hsp]
  have hge := scalarRunEnd_ge_of_scalar_before hple (by omega) hrun
  have hstrict : p + ln < scalarRunEnd bs p := by
    rcases Nat.lt_or_ge (p + ln) (scalarRunEnd bs p) with hlt | hge'
    · exact hlt
    · exfalso
      have heq : scalarRunEnd bs p = p + ln := by omega
      have hlit_eq : (bs.drop p).take (scalarRunEnd bs p - p) = lit := by
        rw [heq, Nat.add_sub_cancel_left, ← hlen]
        exact htake
      have hnone : neLitErr lit lit 0 = none := (neLitErr_eq_none_iff lit lit 0).mpr rfl
      rw [hlit_eq] at hbad
      rw [hnone] at hbad
      cases hbad
  have hstop_lt : p + ln < bs.length := by
    have hle := scalarRunEnd_le bs hple
    omega
  have hsat : scalarAt bs (p + ln) = true :=
    scalarRunEnd_scalar_before bs hple (by omega) hstrict
  have hws : isWsB (atB bs (p + ln)) = false :=
    scalarAt_true_isWsB hstop_lt hsat
  have hdelim : JsonScanSpec.IsDelimB (atB bs (p + ln)) = false :=
    scalarAt_true_isDelimB hstop_lt hsat
  obtain ⟨hnc', -, -, hn7D, -, hn5D⟩ := IsDelimB_eq_false hdelim
  refine ⟨hstrict, hstop_lt, skipFrom_eq_self_of_nonspace hstop_lt hws, hws,
    ByteAtB_literal_eq_false hstop_lt hnc', ByteAtB_literal_eq_false hstop_lt hn5D,
    ByteAtB_literal_eq_false hstop_lt hn7D⟩




/-! ### The outside-a-string invariant

Every value and tail call the grammar makes is entered outside a string.  These
lemmas carry that invariant across the two cursor moves the simulation makes:
over whitespace (`outside_of_spaces`, `outside_of_skipFrom`) and across a
closing quote (`outside_after_quote_close`, whose `oddRun = false` premise is
what makes the quote unescaped). -/

open LeanLLVM.Refinement.JsonScanSpec

theorem outside_of_spaces {bs : List UInt8} {p q : Nat}
    (hp : p ≤ q) (hq : q ≤ bs.length)
    (hout : (alignCarry bs p).inside = false)
    (hspace : ∀ k, p ≤ k → k < q → isWsB (atB bs k) = true) :
    (alignCarry bs q).inside = false := by
  have key : ∀ k, p + k ≤ q → (alignCarry bs (p + k)).inside = false := by
    intro k
    induction k with
    | zero => intro _; simpa using hout
    | succ k ih =>
        intro hk
        have hklt : p + k < bs.length := by omega
        have hw := hspace (p + k) (by omega) (by omega)
        have hne : atB bs (p + k) ≠ 0x22 := by
          intro hb
          rw [isWsB_eq_IsSpaceB, hb] at hw
          simp [IsSpaceB] at hw
        rw [show p + (k + 1) = (p + k) + 1 from by omega,
          alignCarry_inside_succ hklt hne]
        exact ih (by omega)
  have h := key (q - p) (by omega)
  rwa [show p + (q - p) = q from by omega] at h

theorem outside_of_skipFrom {bs : List UInt8} {p : Nat}
    (hp : p ≤ bs.length) (hout : (alignCarry bs p).inside = false) :
    (alignCarry bs (skipFrom (ByteString.literal bs) p)).inside = false := by
  have hq : skipFrom (ByteString.literal bs) p ≤ bs.length := by
    have := skipFrom_le_length (ByteString.literal bs) p (by simpa [ByteString.size_literal] using hp)
    simpa [ByteString.size_literal] using this
  have hpq : p ≤ skipFrom (ByteString.literal bs) p := (skipFrom_space (ByteString.literal bs) p).1
  refine outside_of_spaces (p := p) (q := skipFrom (ByteString.literal bs) p) hpq hq hout ?_
  intro k hpk hkq
  have hklt : k < bs.length := by omega
  have hsp := (skipFrom_space (ByteString.literal bs) p).2 k (atB bs k) hpk hkq
    (literal_getElem?_atB hklt)
  rw [isWsB_eq_IsSpaceB]
  exact hsp

theorem classStep_quote_close (st : ClassState) (hin : st.inside = true)
    (hodd : st.oddRun = false) : (classStep st 0x22).inside = false := by
  obtain ⟨ins, odd⟩ := st
  simp only at hin hodd
  subst hin
  subst hodd
  rfl

theorem outside_after_quote_close {bs : List UInt8} {j : Nat}
    (hj : j < bs.length) (hbyte : atB bs j = 0x22)
    (hins : (alignCarry bs j).inside = true)
    (hodd : (alignCarry bs j).oddRun = false) :
    (alignCarry bs (j + 1)).inside = false := by
  rw [alignCarry_succ hj, alignByte_eq_atB hj, hbyte]
  exact classStep_quote_close (alignCarry bs j) hins hodd

/-! ### Glue for the simulation family

Staging exposes its three lists; the entry stream's own membership is readable at
the walk's cursor; and the outside-a-string invariant survives a run with no
unescaped quote (a scalar run's bytes are never quotes). -/

theorem stage_ok_fields (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) :
    st.ep = entryPositions bs ∧ st.xp = stagedEscapes bs ∧ st.hi = anyHi bs := by
  unfold stage at h
  split at h
  · cases h
  · rename_i hgate
    injection h with he
    subst he
    exact ⟨rfl, rfl, rfl⟩

theorem entryAt_of_epAt {bs : List UInt8} {k p : Nat}
    (hp : epAt (entryPositions bs) bs.length k = p) (hpn : p < bs.length) :
    entryAt bs p = true := by
  have hk : k < (entryPositions bs).length := by
    by_cases hlt : k < (entryPositions bs).length
    · exact hlt
    · exfalso
      have hge : (entryPositions bs).length ≤ k := by omega
      have hd : epAt (entryPositions bs) bs.length k = bs.length :=
        (epAt_eq_length_iff bs k).mpr hge
      rw [hd] at hp
      omega
  have hval : (entryPositions bs)[k]'hk = p := by
    rw [← epAt_of_lt_length bs hk]
    exact hp
  have hmem : p ∈ entryPositions bs := by
    rw [← hval]
    exact List.getElem_mem hk
  exact ((mem_entryPositions_iff bs p).mp hmem).2

/-- Inside-the-string is false across a run with no unescaped quote. -/
theorem outside_of_no_unescaped_quote {bs : List UInt8} {i j : Nat}
    (hij : i ≤ j) (hjl : j ≤ bs.length) (h0 : (alignCarry bs i).inside = false)
    (hq : ∀ t, i ≤ t → t < j →
      isUnescapedQuote (alignCarry bs t) (alignByte bs t) = false) :
    (alignCarry bs j).inside = false := by
  have key : ∀ k, i + k ≤ j → (alignCarry bs (i + k)).inside = false := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
        intro hk
        have hkj : i + k < j := by omega
        have hklt : i + k < bs.length := by omega
        have hqk := hq (i + k) (by omega) hkj
        rw [show i + (k + 1) = (i + k) + 1 from by omega, alignCarry_succ_pub bs hklt]
        have hstep : (classStep (alignCarry bs (i + k)) (alignByte bs (i + k))).inside
            = (alignCarry bs (i + k)).inside := by
          unfold classStep inStringAfter
          rw [hqk]
          cases (alignCarry bs (i + k)).inside <;> rfl
        rw [hstep]
        exact ih (by omega)
  have hj : i + (j - i) = j := by omega
  rw [← hj]
  exact key (j - i) (by omega)


/-! ### Reference inversion at a container

`parseValueRev` at `[` or `{` either completes at the empty form or exposes its
first inner call, its completed tail and the close test; the failing forms expose
their origin.  These are the only sources of the recursive calls in the
simulation family. -/

theorem parseValueRev_array_done_inv {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {pv : ParsedRev i}
    (hget : bsL[i]? = some 0x5B) (hdepth : depth ≠ 0)
    (h : parseValueRev bsL i depth acc accCount = .done pv) :
    (ByteAtB bsL (skipFrom bsL (i + 1)) 0x5D = true ∧
      pv.tokens = Token.punct Punct.closeBracket
          ⟨skipFrom bsL (i + 1), skipFrom bsL (i + 1) + 1⟩ ::
        Token.punct Punct.openBracket ⟨i, i + 1⟩ :: acc ∧
      pv.count = accCount + 2 ∧ pv.next = skipFrom bsL (i + 1) + 1)
    ∨ (∃ (pv1 : ParsedRev (skipFrom bsL (i + 1))) (t : ArrayTailRev pv1.next),
        ByteAtB bsL (skipFrom bsL (i + 1)) 0x5D = false ∧
        parseValueRev bsL (skipFrom bsL (i + 1)) (depth - 1)
            (Token.punct Punct.openBracket ⟨i, i + 1⟩ :: acc) (accCount + 1) = .done pv1 ∧
        parseElemsTailRev bsL pv1.next (depth - 1) pv1.tokens pv1.count = .done t ∧
        ByteAtB bsL t.next 0x5D = true ∧
        pv.tokens = Token.punct Punct.closeBracket ⟨t.next, t.next + 1⟩ :: t.tokens ∧
        pv.count = t.count + 1 ∧ pv.next = t.next + 1) := by
  rw [parseValueRev.eq_def] at h
  split at h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    rw [ite_eq_right hdepth] at h
    dsimp only at h
    split at h
    · rename_i hc
      left
      cases h
      exact ⟨hc, rfl, rfl, rfl⟩
    · rename_i hc
      split at h
      · rename_i pv1 hval; cases h
      · rename_i pv1 hval
        split at h
        · rename_i t ht; cases h
        · rename_i t ht
          split at h
          · rename_i hcl
            right
            cases h
            exact ⟨pv1, t, by simpa using hc, hval, ht, hcl, rfl, rfl, rfl⟩
          · cases h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    subst heq
    exfalso
    exact absurd rfl (by assumption)

theorem parseValueRev_array_fail_inv {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError}
    (hget : bsL[i]? = some 0x5B) (hdepth : depth ≠ 0)
    (h : parseValueRev bsL i depth acc accCount = .fail e) :
    (parseValueRev bsL (skipFrom bsL (i + 1)) (depth - 1)
        (Token.punct Punct.openBracket ⟨i, i + 1⟩ :: acc) (accCount + 1) = .fail e)
    ∨ (∃ pv1 : ParsedRev (skipFrom bsL (i + 1)),
        parseValueRev bsL (skipFrom bsL (i + 1)) (depth - 1)
            (Token.punct Punct.openBracket ⟨i, i + 1⟩ :: acc) (accCount + 1) = .done pv1 ∧
        (parseElemsTailRev bsL pv1.next (depth - 1) pv1.tokens pv1.count = .fail e
         ∨ ∃ t : ArrayTailRev pv1.next,
             parseElemsTailRev bsL pv1.next (depth - 1) pv1.tokens pv1.count = .done t ∧
             e = .invalid (.expectedCloseBracket t.next))) := by
  rw [parseValueRev.eq_def] at h
  split at h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    rw [ite_eq_right hdepth] at h
    dsimp only at h
    split at h
    · rename_i hc; cases h
    · rename_i hc
      split at h
      · left
        cases h
        assumption
      · right
        rename_i pv1 hval
        refine ⟨pv1, hval, ?_⟩
        split at h
        · left
          cases h
          assumption
        · right
          rename_i t ht
          refine ⟨t, ht, ?_⟩
          split at h
          · cases h
          · cases h
            rfl
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    subst heq
    exfalso
    exact absurd rfl (by assumption)

theorem parseValueRev_object_done_inv {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {pv : ParsedRev i}
    (hget : bsL[i]? = some 0x7B) (hdepth : depth ≠ 0)
    (h : parseValueRev bsL i depth acc accCount = .done pv) :
    (ByteAtB bsL (skipFrom bsL (i + 1)) 0x7D = true ∧
      pv.tokens = Token.punct Punct.closeBrace
          ⟨skipFrom bsL (i + 1), skipFrom bsL (i + 1) + 1⟩ ::
        Token.punct Punct.openBrace ⟨i, i + 1⟩ :: acc ∧
      pv.count = accCount + 2 ∧ pv.next = skipFrom bsL (i + 1) + 1)
    ∨ (∃ (k : KeyRev (skipFrom bsL (i + 1)))
         (pv1 : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1)))
         (t : ObjectTailRev pv1.next),
        parseKeyRev bsL (skipFrom bsL (i + 1)) = .done k ∧
        ByteAtB bsL (skipFrom bsL k.next) 0x3A = true ∧
        parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) (depth - 1)
            (Token.punct Punct.colon
                ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
              k.token :: Token.punct Punct.openBrace ⟨i, i + 1⟩ :: acc)
            (accCount + 3) = .done pv1 ∧
        parseMembersTailRev bsL pv1.next (depth - 1) pv1.tokens pv1.count = .done t ∧
        ByteAtB bsL t.next 0x7D = true ∧
        pv.tokens = Token.punct Punct.closeBrace ⟨t.next, t.next + 1⟩ :: t.tokens ∧
        pv.count = t.count + 1 ∧ pv.next = t.next + 1) := by
  rw [parseValueRev.eq_def] at h
  split at h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    rw [ite_eq_right hdepth] at h
    dsimp only at h
    split at h
    · rename_i hc
      left
      cases h
      exact ⟨hc, rfl, rfl, rfl⟩
    · rename_i hc
      split at h
      · rename_i he hk; cases h
      · rename_i k hkey
        split at h
        · cases h
        · rename_i hcolon
          split at h
          · cases h
          · rename_i pv1 hval
            split at h
            · cases h
            · rename_i t ht
              split at h
              · rename_i hcl
                right
                cases h
                exact ⟨k, pv1, t, hkey,
                  by cases hb : ByteAtB bsL (skipFrom bsL k.next) 0x3A <;> simp_all,
                  hval, ht, hcl, rfl, rfl, rfl⟩
              · cases h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    subst heq
    exfalso
    exact absurd rfl (by assumption)

theorem parseValueRev_object_fail_inv {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError}
    (hget : bsL[i]? = some 0x7B) (hdepth : depth ≠ 0)
    (h : parseValueRev bsL i depth acc accCount = .fail e) :
    (parseKeyRev bsL (skipFrom bsL (i + 1)) = .fail e)
    ∨ (∃ k : KeyRev (skipFrom bsL (i + 1)),
        parseKeyRev bsL (skipFrom bsL (i + 1)) = .done k ∧
        ((ByteAtB bsL (skipFrom bsL k.next) 0x3A = false ∧
            e = .invalid (.expectedColon (skipFrom bsL k.next)))
         ∨ (parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) (depth - 1)
              (Token.punct Punct.colon
                  ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
                k.token :: Token.punct Punct.openBrace ⟨i, i + 1⟩ :: acc)
              (accCount + 3) = .fail e)
         ∨ (∃ pv1 : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1)),
             parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) (depth - 1)
               (Token.punct Punct.colon
                   ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
                 k.token :: Token.punct Punct.openBrace ⟨i, i + 1⟩ :: acc)
               (accCount + 3) = .done pv1 ∧
             (parseMembersTailRev bsL pv1.next (depth - 1) pv1.tokens pv1.count = .fail e
              ∨ ∃ t : ObjectTailRev pv1.next,
                  parseMembersTailRev bsL pv1.next (depth - 1) pv1.tokens pv1.count = .done t ∧
                  e = .invalid (.expectedCloseBrace t.next))))) := by
  rw [parseValueRev.eq_def] at h
  split at h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    rw [ite_eq_right hdepth] at h
    dsimp only at h
    split at h
    · rename_i hc; cases h
    · rename_i hc
      split at h
      · left
        cases h
        assumption
      · right
        rename_i k hkey
        refine ⟨k, hkey, ?_⟩
        split at h
        · left
          constructor
          · cases hb : ByteAtB bsL (skipFrom bsL k.next) 0x3A <;> simp_all
          · cases h
            rfl
        · rename_i hcolon
          split at h
          · right; left
            cases h
            assumption
          · right; right
            rename_i pv1 hval
            refine ⟨pv1, hval, ?_⟩
            split at h
            · left
              cases h
              assumption
            · right
              rename_i t ht
              refine ⟨t, ht, ?_⟩
              split at h
              · cases h
              · cases h
                rfl
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    subst heq
    exfalso
    exact absurd rfl (by assumption)

/-! ### Halting runs and reach composition

The family states a halt as a reach to the pre-halt state plus the halting step;
these convert that form back to the iterate's `.inr` and bound its index. -/

theorem runPhase_halt_of_step (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) (ph : Phase) (s : WSt) (o : POut)
    (h : step l bs ep xp hi n ph s = .halt o) :
    runPhase l bs ep xp hi n ph s = .halt o := by
  cases ph with
  | accept => simpa [runPhase, step] using h
  | _ => simpa [runPhase] using h

theorem runTo_one_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) (ph : Phase) (s : WSt) (o : POut)
    (hstep : step l bs ep xp hi n ph s = .halt o) :
    runTo l bs ep xp hi n 1 ph s = .inr o := by
  unfold runTo
  rw [runPhase_halt_of_step l bs ep xp hi n ph s o hstep]

theorem runTo_halt_of_reach_step (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n : Nat) :
    ∀ (j : Nat) (ph ph' : Phase) (s s' : WSt) (o : POut),
      runTo l bs ep xp hi n j ph s = .inl (ph', s') →
      step l bs ep xp hi n ph' s' = .halt o →
      runTo l bs ep xp hi n (j + 1) ph s = .inr o := by
  intro j ph ph' s s' o hreach hstep
  rw [runTo_add]
  rw [hreach]
  exact runTo_one_halt l bs ep xp hi n ph' s' o hstep


/-! ### Whitespace-skip idempotence and the reference tails' stop byte -/

theorem spaceRun_drop_own (bs : Bytes) : spaceRun (bs.drop (spaceRun bs)) = 0 := by
  refine ByteString.induction_on (C := fun bs => spaceRun (bs.drop (spaceRun bs)) = 0) bs ?_ ?_
  · rw [spaceRun_empty, ByteString.drop_zero, spaceRun_empty]
  · intro b rest ih
    by_cases hb : IsSpaceB b = true
    · rw [spaceRun_cons, if_pos hb, ByteString.drop_succ_cons]
      exact ih
    · rw [spaceRun_cons, if_neg hb, ByteString.drop_zero, spaceRun_cons, if_neg hb]

theorem skipFrom_idem (bs : Bytes) (i : Nat) : skipFrom bs (skipFrom bs i) = skipFrom bs i := by
  have hzero : spaceRun (bs.drop (skipFrom bs i)) = 0 := by
    rw [skipFrom_def, ← ByteString.drop_drop]
    exact spaceRun_drop_own (bs.drop i)
  calc skipFrom bs (skipFrom bs i)
      = skipFrom bs i + spaceRun (bs.drop (skipFrom bs i)) := skipFrom_def bs (skipFrom bs i)
    _ = skipFrom bs i := by rw [hzero, Nat.add_zero]


theorem elems_tail_done_next_ne_comma (bsL : Bytes) :
    ∀ (m i : Nat), bsL.length - i = m →
      ∀ (depth : Nat) (acc : List Token) (accCount : Nat) (t : ArrayTailRev i),
      parseElemsTailRev bsL i depth acc accCount = .done t →
      ByteAtB bsL t.next 0x2C = false := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
    intro i hm depth acc accCount t h
    rw [parseElemsTailRev.eq_def] at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i pv hpv
        split at h
        · cases h
        · rename_i t0 ht0
          cases h
          have hi_lt : i < bsL.length := by
            have h1 := skipFrom_ge bsL i
            have h2 := length_gt_of_get? hc
            omega
          have hpos : i < pv.next := by
            have hc2 := pv.consumed
            have h1 := skipFrom_ge bsL i
            have h2 := skipFrom_ge bsL (skipFrom bsL i + 1)
            omega
          have hm' : bsL.length - pv.next < m := by omega
          exact ihm (bsL.length - pv.next) hm' pv.next rfl depth pv.tokens pv.count t0 ht0
    · rename_i hnc
      cases h
      unfold ByteAtB
      split
      · rename_i b hb
        by_cases hbc : b = 0x2C
        · exfalso; exact hnc (by rw [hb, hbc])
        · simp [hbc]
      · rfl


theorem members_tail_done_next_ne_comma (bsL : Bytes) :
    ∀ (m i : Nat), bsL.length - i = m →
      ∀ (depth : Nat) (acc : List Token) (accCount : Nat) (t : ObjectTailRev i),
      parseMembersTailRev bsL i depth acc accCount = .done t →
      ByteAtB bsL t.next 0x2C = false := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
    intro i hm depth acc accCount t h
    rw [parseMembersTailRev.eq_def] at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i k hk
        split at h
        · cases h
        · rename_i hcolon
          split at h
          · cases h
          · rename_i pv hpv
            split at h
            · cases h
            · rename_i t0 ht0
              cases h
              have hi_lt : i < bsL.length := by
                have h1 := skipFrom_ge bsL i
                have h2 := length_gt_of_get? hc
                omega
              have hpos : i < pv.next := by
                have hc2 := pv.consumed
                have h1 := skipFrom_ge bsL i
                have h2 := skipFrom_ge bsL (skipFrom bsL k.next + 1)
                have h3 := skipFrom_ge bsL k.next
                have h4 := skipFrom_ge bsL (skipFrom bsL i + 1)
                have h5 := k.consumed
                omega
              have hm' : bsL.length - pv.next < m := by
                rw [← hm]; omega
              exact ihm (bsL.length - pv.next) hm' pv.next rfl depth pv.tokens pv.count t0 ht0
    · rename_i hnc
      cases h
      unfold ByteAtB
      split
      · rename_i b hb
        by_cases hbc : b = 0x2C
        · exfalso; exact hnc (by rw [hb, hbc])
        · simp [hbc]
      · rfl


/-! ### The key-body and string-value bridges -/

abbrev BS (bs : List UInt8) : Bytes := ByteString.literal bs
abbrev D (bs : List UInt8) (p : Nat) : Nat := skipFrom (ByteString.literal bs) p

/-- The key body's one-step bridge: a completed reference key parse makes the
walk step into `expectColon` with the key's record, and the byte after the key
is the colon. -/
structure KeySim (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) : Prop where
  done : ∀ (k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (kr : KeyRev p),
      epAt ep n k0 = p → entryAt bs p = true → atB bs p = 0x22 →
      (alignCarry bs p).inside = false → epAt ep n (k0 + 1) < n →
      parseKeyRev (BS bs) p = .done kr →
      ByteAtB (BS bs) (D bs kr.next) 0x3A = true →
      step Limits.default bs ep xp hi n .keyBody ⟨k0 + 1, sp, frame, stk, p, out⟩
        = .cont .expectColon ⟨k0 + 2, sp, frame, stk, p,
            recWord 10 p (epAt ep n (k0 + 1) + 1) :: out⟩ ∧
      kr.token = Token.string ⟨p, epAt ep n (k0 + 1) + 1⟩ ∧
      kr.next = epAt ep n (k0 + 1) + 1 ∧
      epAt ep n (k0 + 2) = D bs kr.next ∧
      (alignCarry bs (D bs (D bs kr.next + 1))).inside = false
  fail : ∀ (k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (e : ParseError),
      epAt ep n k0 = p → entryAt bs p = true → atB bs p = 0x22 →
      (alignCarry bs p).inside = false →
      parseKeyRev (BS bs) p = .fail e →
      ∃ r, step Limits.default bs ep xp hi n .keyBody
             ⟨k0 + 1, sp, frame, stk, p, out⟩ = .halt (.refused r)

/-- The string value's one-step bridge. -/
structure StringSim (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) : Prop where
  done : ∀ (k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (pv : ParsedRev p),
      epAt ep n k0 = p → entryAt bs p = true → atB bs p = 0x22 →
      (alignCarry bs p).inside = false → epAt ep n (k0 + 1) < n →
      parseStringRev (BS bs) p acc accCount = .done pv →
      step Limits.default bs ep xp hi n .stringValue ⟨k0 + 1, sp, frame, stk, p, out⟩
        = .cont .afterValue ⟨k0 + 2, sp, frame, stk, p,
            recWord 10 p (epAt ep n (k0 + 1) + 1) :: out⟩ ∧
      pv.tokens = Token.string ⟨p, epAt ep n (k0 + 1) + 1⟩ :: acc ∧
      pv.count = accCount + 1 ∧
      pv.next = epAt ep n (k0 + 1) + 1 ∧
      (recWord 10 p (epAt ep n (k0 + 1) + 1) :: out).map recordToken
        = Token.string ⟨p, epAt ep n (k0 + 1) + 1⟩ :: out.map recordToken ∧
      epAt ep n (k0 + 2) = D bs pv.next ∧
      (alignCarry bs (D bs pv.next)).inside = false
  fail : ∀ (k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (e : ParseError),
      epAt ep n k0 = p → entryAt bs p = true → atB bs p = 0x22 →
      (alignCarry bs p).inside = false →
      parseStringRev (BS bs) p acc accCount = .fail e →
      ∃ r, step Limits.default bs ep xp hi n .stringValue
             ⟨k0 + 1, sp, frame, stk, p, out⟩ = .halt (.refused r)

/-- The facts an opening quote at the walk's cursor forces about the next entry:
it is the closing quote, outside on the step past it. -/
theorem quoteClose_facts {bs : List UInt8} {k0 p : Nat}
    (hp : epAt (entryPositions bs) bs.length k0 = p)
    (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hnext : epAt (entryPositions bs) bs.length (k0 + 1) < bs.length) :
    let q := epAt (entryPositions bs) bs.length (k0 + 1);
    p < q ∧ (alignCarry bs q).inside = true ∧
    atB bs q = 0x22 ∧ entryAt bs q = true ∧
    isUnescapedQuote (alignCarry bs q) (alignByte bs q) = true ∧
    (alignCarry bs q).oddRun = false ∧
    (∀ j, p < j → j < q → entryAt bs j = false) ∧
    isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true ∧
    (alignCarry bs (q + 1)).inside = false := by
  have hp_lt : p < bs.length := by
    have h1 := epAt_succ_ge bs k0
    omega
  have hquote : IsQuoteB (alignByte bs p) = true := by
    rw [alignByte_eq_atB hp_lt, hbyte]; decide
  have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hquote houtside
  dsimp only at hs
  obtain ⟨hpq, hnoentry, hcase⟩ := hs
  have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
    isUnescapedQuote_of_entryAt_quote hp_lt hquote hentry
  have hq_lt : epAt (entryPositions bs) bs.length (k0 + 1) < bs.length := hnext
  have hq_case : IsQuoteB (alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1))) = true ∧
      entryAt bs (epAt (entryPositions bs) bs.length (k0 + 1)) = true ∧
      (alignCarry bs (epAt (entryPositions bs) bs.length (k0 + 1))).inside = true := by
    rcases hcase with hqn | hoth
    · omega
    · exact hoth
  obtain ⟨hqb, hqentry, hqins⟩ := hq_case
  have hqbyte : atB bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 := by
    have hh : alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 :=
      of_decide_eq_true hqb
    rwa [alignByte_eq_atB hq_lt] at hh
  have hunescq : isUnescapedQuote (alignCarry bs (epAt (entryPositions bs) bs.length (k0 + 1)))
      (alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1))) = true :=
    isUnescapedQuote_of_entryAt_quote hq_lt hqb hqentry
  have hodd : (alignCarry bs (epAt (entryPositions bs) bs.length (k0 + 1))).oddRun = false := by
    unfold isUnescapedQuote at hunescq
    rw [Bool.and_eq_true] at hunescq
    obtain ⟨-, hnot⟩ := hunescq
    cases h : (alignCarry bs (epAt (entryPositions bs) bs.length (k0 + 1))).oddRun with
    | false => rfl
    | true => simp [h] at hnot
  have hout1 : (alignCarry bs (epAt (entryPositions bs) bs.length (k0 + 1) + 1)).inside = false :=
    outside_after_quote_close hq_lt hqbyte hqins hodd
  exact ⟨hpq, hqins, hqbyte, hqentry, hunescq, hodd, hnoentry, hopen, hout1⟩

/-- The closing quote's scan stop is the next entry plus one. -/
theorem scanStop_eq_epAt_succ {bs : List UInt8} {k0 p : Nat} {cs : List Nat}
    {stop : {m : Nat // m ≤ (ByteString.literal bs).size}}
    (hp : epAt (entryPositions bs) bs.length k0 = p)
    (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hnext : epAt (entryPositions bs) bs.length (k0 + 1) < bs.length)
    (hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop)) :
    stop.val = epAt (entryPositions bs) bs.length (k0 + 1) + 1 := by
  obtain ⟨hpq, hqins, hqbyte, hqentry, hunescq, hodd, hnoentry, hopen, hout1⟩ :=
    quoteClose_facts hp hentry hbyte houtside hnext
  obtain ⟨hstop_gt, hlastbyte, hlast_unesc, hnoq⟩ :=
    scanCharsEnd_stop_first_quote bs p cs stop hopen houtside hscan
  have hstop2 : p + 1 < stop.val := scanCharsEnd_ok_gt hscan
  have hsize : (ByteString.literal bs).size = bs.length := ByteString.size_literal bs
  have hstop_le : stop.val ≤ bs.length := by rw [← hsize]; exact stop.property
  by_cases hlt : stop.val - 1 < epAt (entryPositions bs) bs.length (k0 + 1)
  · exfalso
    have hent : entryAt bs (stop.val - 1) = true := by
      simp [entryAt, hlast_unesc]
    have hf := hnoentry (stop.val - 1) (by omega) hlt
    rw [hent] at hf
    simp at hf
  · by_cases heq : stop.val - 1 = epAt (entryPositions bs) bs.length (k0 + 1)
    · have hpos : 0 < stop.val := by omega
      omega
    · exfalso
      have hgt : epAt (entryPositions bs) bs.length (k0 + 1) < stop.val - 1 := by omega
      have hf := hnoq (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hgt
      rw [hunescq] at hf
      simp at hf

/-- A successful scan at an opening quote puts the next entry inside the
document: the closing quote it finds is an entry-less position before it. -/
theorem quote_next_lt_of_scan {bs : List UInt8} {k0 p : Nat} {cs : List Nat}
    {stop : {m : Nat // m ≤ (ByteString.literal bs).size}}
    (hp : epAt (entryPositions bs) bs.length k0 = p)
    (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop)) :
    epAt (entryPositions bs) bs.length (k0 + 1) < bs.length := by
  by_cases hlt0 : epAt (entryPositions bs) bs.length (k0 + 1) < bs.length
  · exact hlt0
  · exfalso
    have hq_le : epAt (entryPositions bs) bs.length (k0 + 1) ≤ bs.length :=
      epAt_entry_le bs (k0 + 1)
    have hq_eq : epAt (entryPositions bs) bs.length (k0 + 1) = bs.length := by omega
    have hp_lt : p < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
    have hquote : IsQuoteB (alignByte bs p) = true := by
      rw [alignByte_eq_atB hp_lt, hbyte]; decide
    have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hquote houtside
    dsimp only at hs
    obtain ⟨hpq, hnoentry, _hcase⟩ := hs
    have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
      isUnescapedQuote_of_entryAt_quote hp_lt hquote hentry
    obtain ⟨hstop_gt, hlastbyte, hlast_unesc, hnoq⟩ :=
      scanCharsEnd_stop_first_quote bs p cs stop hopen houtside hscan
    have hstop2 : p + 1 < stop.val := scanCharsEnd_ok_gt hscan
    have hsize : (ByteString.literal bs).size = bs.length := ByteString.size_literal bs
    have hstop_le : stop.val ≤ bs.length := by rw [← hsize]; exact stop.property
    have hent : entryAt bs (stop.val - 1) = true := by
      simp [entryAt, hlast_unesc]
    have hlt : stop.val - 1 < epAt (entryPositions bs) bs.length (k0 + 1) := by
      rw [hq_eq]; omega
    have hf := hnoentry (stop.val - 1) (by omega) hlt
    rw [hent] at hf
    simp at hf

/-- Inversion of a completed key parse. -/
theorem parseKeyRev_done_inv {bsL : Bytes} {p : Nat} {kr : KeyRev p}
    (h : parseKeyRev bsL p = .done kr) :
    ∃ (cs : List Nat) (stop : {m : Nat // m ≤ bsL.size}),
      scanCharsEnd bsL (p + 1) 0 = .ok (cs, stop) ∧
      kr.token = Token.string ⟨p, stop.val⟩ ∧ kr.next = stop.val := by
  rw [parseKeyRev.eq_def] at h
  split at h
  · rename_i heq
    split at h
    · cases h
    · rename_i cs stop hscan
      cases h
      exact ⟨cs, stop, hscan, rfl, rfl⟩
  · cases h

/-- The reverse string parse's completed record, read without eliminating the
result value. -/
theorem parseStringRev_done_fields {bsL : Bytes} {p : Nat} {acc : List Token}
    {accCount : Nat} {pv : ParsedRev p}
    (h : parseStringRev bsL p acc accCount = .done pv) :
    ∃ kr : KeyRev p, parseKeyRev bsL p = .done kr ∧
      pv.tokens = kr.token :: acc ∧ pv.count = accCount + 1 ∧ pv.next = kr.next := by
  rw [parseStringRev.eq_def] at h
  split at h
  · cases h
  · rename_i kr hkey
    injection h with he
    exact ⟨kr, hkey, by rw [← he], by rw [← he], by rw [← he]⟩

/-- The key body's bridge. -/
theorem keySim (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hlen : bs.length < 2 ^ 30) (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (BS bs)) : KeySim bs ep xp hi n := by
  subst hep; subst hn
  refine ⟨?_, ?_⟩
  · rintro k0 sp frame stk p out kr hp hentry hbyte houtside hnext hkey hcolon
    have hp_lt : p < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
    have hget : (BS bs)[p]? = some 0x22 := by
      rw [literal_getElem?_eq]
      exact getElem?_eq_some_of_atB_eq hbyte (by decide)
    obtain ⟨cs, stop, hscan, htok, hnx⟩ := parseKeyRev_done_inv hkey
    have hstop := scanStop_eq_epAt_succ hp hentry hbyte houtside hnext hscan
    obtain ⟨hpq, hqins, hqbyte, hqentry, hunescq, hodd, hnoentry, hopen, hout1⟩ :=
      quoteClose_facts hp hentry hbyte houtside hnext
    have hwalk : walkBody bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1)) = .ok () :=
      (walkBody_iff_scanCharsEnd bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1))
        hpq hnext hopen houtside hqbyte hnoentry hxp hhi hutf8).mp
        ⟨cs, stop, hscan, hstop⟩
    obtain ⟨hstep, ⟨kr', hkey', htok', hnx'⟩, hmap', hcursor⟩ :=
      step_keyBody_ok Limits.default bs (entryPositions bs) xp hi bs.length k0 sp frame stk p out
        rfl rfl hlen hp hentry hbyte houtside hnext hxp hhi hutf8 hwalk
    have houtD : (alignCarry bs (D bs kr.next)).inside = false := by
      rw [hnx, hstop]
      exact outside_of_skipFrom (p := epAt (entryPositions bs) bs.length (k0 + 1) + 1)
        (by have := epAt_entry_le bs (k0 + 1); omega) hout1
    have hcolon' : atB bs (D bs kr.next) = 0x3A := by
      have hb := hcolon
      rw [byteAtB_eq_true_iff, literal_getElem?_eq] at hb
      exact atB_eq_of_getElem? hb
    have hcolon_lt : D bs kr.next < bs.length := by
      have hb := hcolon
      rw [byteAtB_eq_true_iff, literal_getElem?_eq] at hb
      exact atB_lt_of_ne_zero (by rw [atB_eq_of_getElem? hb]; decide)
    have houtColon : (alignCarry bs (D bs kr.next + 1)).inside = false := by
      rw [alignCarry_inside_succ hcolon_lt (by rw [hcolon']; decide)]
      exact houtD
    have houtFinal : (alignCarry bs (D bs (D bs kr.next + 1))).inside = false :=
      outside_of_skipFrom (p := D bs kr.next + 1) (by omega) houtColon
    refine ⟨hstep, ?_, ?_, ?_, ?_⟩
    · rw [htok, hstop]
    · rw [hnx, hstop]
    · rw [hcursor, hnx, hstop]
    · exact houtFinal
  · rintro k0 sp frame stk p out e hp hentry hbyte houtside hkf
    have hp_lt : p < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
    have hget : (BS bs)[p]? = some 0x22 := by
      rw [literal_getElem?_eq]
      exact getElem?_eq_some_of_atB_eq hbyte (by decide)
    rw [parseKeyRev.eq_def] at hkf
    split at hkf
    · split at hkf
      · rename_i esc hscan
        by_cases hq : epAt (entryPositions bs) bs.length (k0 + 1) < bs.length
        · obtain ⟨hpq, hqins, hqbyte, hqentry, hunescq, hodd, hnoentry, hopen, hout1⟩ :=
            quoteClose_facts hp hentry hbyte houtside hq
          have hwalkne : walkBody bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1)) ≠ .ok () := by
            intro hok
            have hscanEx := (walkBody_iff_scanCharsEnd bs xp hi p
              (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hq hopen houtside hqbyte
              hnoentry hxp hhi hutf8).mpr hok
            obtain ⟨cs', stop', hscan', -⟩ := hscanEx
            rw [hscan] at hscan'
            cases hscan'
          cases hw : walkBody bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1)) with
          | ok u => exact absurd hw hwalkne
          | error r =>
              exact ⟨r, (step_keyBody_refusal Limits.default bs (entryPositions bs) xp hi
                bs.length k0 sp frame stk p out r (Limits.default.maxDepth - sp) [] 0
                rfl rfl hp hentry hbyte houtside hq hxp hhi hutf8 hw).1⟩
        · have hclen : epAt (entryPositions bs) bs.length (k0 + 1) = bs.length :=
            Nat.le_antisymm (epAt_entry_le bs (k0 + 1)) (by omega)
          exact ⟨_, step_keyBody_ended Limits.default bs (entryPositions bs) xp hi
            bs.length (k0 + 1) sp frame stk p out (by omega)⟩
      · cases hkf
    · exact absurd hget (by assumption)

/-- The string value's bridge. -/
theorem stringSim (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hlen : bs.length < 2 ^ 30) (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (BS bs)) : StringSim bs ep xp hi n := by
  subst hep; subst hn
  refine ⟨?_, ?_⟩
  · rintro k0 sp frame stk p out acc accCount pv hp hentry hbyte houtside hnext hpv
    have hp_lt : p < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
    have hget : (BS bs)[p]? = some 0x22 := by
      rw [literal_getElem?_eq]
      exact getElem?_eq_some_of_atB_eq hbyte (by decide)
    obtain ⟨kr, hkey, htokf, hcntf, hnextf⟩ := parseStringRev_done_fields hpv
    obtain ⟨cs, stop, hscan, htok, hnx⟩ := parseKeyRev_done_inv hkey
    have hstop := scanStop_eq_epAt_succ hp hentry hbyte houtside hnext hscan
    obtain ⟨hpq, hqins, hqbyte, hqentry, hunescq, hodd, hnoentry, hopen, hout1⟩ :=
      quoteClose_facts hp hentry hbyte houtside hnext
    have hwalk : walkBody bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1)) = .ok () :=
      (walkBody_iff_scanCharsEnd bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1))
        hpq hnext hopen houtside hqbyte hnoentry hxp hhi hutf8).mp
        ⟨cs, stop, hscan, hstop⟩
    obtain ⟨hstep, ⟨-, -, -, -, -⟩, hmap', hcursor⟩ :=
      step_stringValue_ok Limits.default bs (entryPositions bs) xp hi bs.length k0 sp frame
        stk p out (Limits.default.maxDepth - sp) acc accCount rfl rfl hlen hp hentry
        hbyte houtside hnext hxp hhi hutf8 hwalk
    have hout' : (alignCarry bs (D bs pv.next)).inside = false := by
      rw [hnextf, hnx, hstop]
      exact outside_of_skipFrom (p := epAt (entryPositions bs) bs.length (k0 + 1) + 1)
        (by have := epAt_entry_le bs (k0 + 1); omega) hout1
    refine ⟨hstep, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htokf, htok, hstop]
    · exact hcntf
    · rw [hnextf, hnx, hstop]
    · exact hmap'
    · rw [hnextf, hnx, hstop]; exact hcursor
    · exact hout'
  · rintro k0 sp frame stk p out acc accCount e hp hentry hbyte houtside hpv
    have hp_lt : p < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
    have hget : (BS bs)[p]? = some 0x22 := by
      rw [literal_getElem?_eq]
      exact getElem?_eq_some_of_atB_eq hbyte (by decide)
    rw [parseStringRev.eq_def] at hpv
    split at hpv
    · rename_i kf hkf
      rw [parseKeyRev.eq_def] at hkf
      split at hkf
      · split at hkf
        · rename_i esc hscan
          by_cases hq : epAt (entryPositions bs) bs.length (k0 + 1) < bs.length
          · obtain ⟨hpq, hqins, hqbyte, hqentry, hunescq, hodd, hnoentry, hopen, hout1⟩ :=
              quoteClose_facts hp hentry hbyte houtside hq
            have hwalkne : walkBody bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1)) ≠ .ok () := by
              intro hok
              have hscanEx := (walkBody_iff_scanCharsEnd bs xp hi p
                (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hq hopen houtside hqbyte
                hnoentry hxp hhi hutf8).mpr hok
              obtain ⟨cs', stop', hscan', -⟩ := hscanEx
              rw [hscan] at hscan'
              cases hscan'
            cases hw : walkBody bs xp hi p (epAt (entryPositions bs) bs.length (k0 + 1)) with
            | ok u => exact absurd hw hwalkne
            | error r =>
                exact ⟨r, (step_stringValue_refusal Limits.default bs (entryPositions bs) xp hi
                  bs.length k0 sp frame stk p out r (Limits.default.maxDepth - sp) acc accCount
                  rfl rfl hp hentry hbyte houtside hq hxp hhi hutf8 hw).1⟩
          · have hclen : epAt (entryPositions bs) bs.length (k0 + 1) = bs.length :=
              Nat.le_antisymm (epAt_entry_le bs (k0 + 1)) (by omega)
            exact ⟨_, (step_stringValue_unterminated Limits.default bs (entryPositions bs) xp hi
              bs.length k0 sp frame stk p out (Limits.default.maxDepth - sp) acc accCount
              rfl rfl hp hentry hbyte houtside (by omega)).1⟩
        · cases hkf
      · exact absurd hget (by assumption)
    · cases hpv




/-! ### Reach and its algebra

`Reach` is the iterate's non-halting form, with composition so a family proof
can chain each step's `step` lemma into one reach. -/

def Reach (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (j : Nat) (ph : Phase) (s : WSt) (q : Phase) (t : WSt) : Prop :=
  runTo Limits.default bs ep xp hi n j ph s = .inl (q, t)

theorem runPhase_eq_step (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (ph : Phase) (s : WSt) :
    runPhase Limits.default bs ep xp hi n ph s = step Limits.default bs ep xp hi n ph s := by
  cases ph <;> rfl

theorem reach_zero (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (ph : Phase) (s : WSt) : Reach bs ep xp hi n 0 ph s ph s := rfl

theorem reach_one (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (ph : Phase) (s : WSt) (q : Phase) (t : WSt)
    (h : step Limits.default bs ep xp hi n ph s = .cont q t) :
    Reach bs ep xp hi n 1 ph s q t := by
  simp only [Reach, runTo, runPhase_eq_step, h]

theorem reach_trans (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    {j i : Nat} {ph : Phase} {s : WSt} {q : Phase} {t : WSt} {r : Phase} {u : WSt}
    (h1 : Reach bs ep xp hi n j ph s q t) (h2 : Reach bs ep xp hi n i q t r u) :
    Reach bs ep xp hi n (j + i) ph s r u := by
  unfold Reach at *
  rw [runTo_add, h1]
  exact h2

theorem halt_of_reach (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    {j : Nat} {ph : Phase} {s : WSt} {q : Phase} {t : WSt} {o : POut}
    (hr : Reach bs ep xp hi n j ph s q t)
    (h : step Limits.default bs ep xp hi n q t = .halt o) :
    runTo Limits.default bs ep xp hi n (j + 1) ph s = .inr o := by
  unfold Reach at hr
  rw [runTo_add, hr]
  have : runTo Limits.default bs ep xp hi n 1 q t = .inr o := by
    simp only [runTo, runPhase_eq_step, h]
  exact this

/-! ### The simulation family

`ValueSim` states both reference outcomes of one value call at cursor `i`;
`ElemsTailSim`/`MembersTailSim` state the two reference outcomes of a tail call
at raw cursor `i`, whose walk cursor is `D i`.  The tails' done form carries the
enclosing close-byte fact (the caller has it from the enclosing value's done
inversion) and the outside invariant at the tail start, returning it at the stop. -/

structure ValueSim (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n i : Nat) : Prop where
  done : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (pv : ParsedRev i),
      epAt ep n k = i →
      (alignCarry bs i).inside = false →
      (sp = 0 → stk = [] ∧ frame = 0) →
      out.map recordToken = acc →
      accCount = acc.length →
      parseValueRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .done pv →
      (∃ j s', Reach bs ep xp hi n j .value ⟨k, sp, frame, stk, p, out⟩ .afterValue s' ∧
               s'.sp = sp ∧ s'.frame = frame ∧ s'.stk = stk ∧
               s'.out.map recordToken = pv.tokens ∧
               epAt ep n s'.k = D bs pv.next ∧
               (alignCarry bs (D bs pv.next)).inside = false)
      ∨ (∃ (j : Nat) (s' : WSt) (r : PRefusal),
          Reach bs ep xp hi n j .value ⟨k, sp, frame, stk, p, out⟩ .value s' ∧
          step Limits.default bs ep xp hi n .value s' = .halt (.refused r) ∧
          D bs pv.next = pv.next ∧ pv.next < bs.length ∧
          ByteAtB (BS bs) pv.next 0x2C = false ∧
          ByteAtB (BS bs) pv.next 0x5D = false ∧
          ByteAtB (BS bs) pv.next 0x7D = false)
  fail : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (e : ParseError),
      epAt ep n k = i →
      (alignCarry bs i).inside = false →
      (sp = 0 → stk = [] ∧ frame = 0) →
      out.map recordToken = acc →
      accCount = acc.length →
      parseValueRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .fail e →
      ∃ (j : Nat) (ph' : Phase) (s' : WSt) (r : PRefusal),
        Reach bs ep xp hi n j .value ⟨k, sp, frame, stk, p, out⟩ ph' s' ∧
        step Limits.default bs ep xp hi n ph' s' = .halt (.refused r)

/-! ### Why the tail family needs a close-false case

A tail's reference parse can be `.done` while the enclosing close test is false:
the tail stops before a token that is neither a comma nor the closing bracket, and
the enclosing container then fails with `expectedCloseBracket`.  `[1,2a]` is the
witness (reference `expectedCloseBracket 4`: the tail stops at `a`, the
enclosing `]` test at 4 is false), and `{"a":1x}` is its object sibling.  The walk
halts at the preceding value's after-value step there, but the `done` member above
requires the close byte to be true and is vacuous, so a *separate* close-false
member carries the halt.  It is additive: no existing conclusion is weakened.

The close-false halt is **not** always at phase `.afterValue`.  `[1,truex`
(`0x5B,0x31,0x2C,0x74,0x72,0x75,0x65,0x78`) is the witness: the gate stages it
(`ep = [0,1,2,3]`), `parseElemsTailRev` at `i = 2` is `.done` with `next = 7`,
and `ByteAtB 7 0x5D = false`, so the hypotheses below hold.  The walk refuses
`rBadLiteral` (reason 3) at offset 7, because the `truex` scalar-prefix divergence
halts at `.value` — the `ValueSim.done` second alternative — and no `.afterValue`
halt exists.  A fixed `.afterValue` phase is therefore false, and the conclusion
is existential in the phase, as `fail` already is.  `[1,2a]`/`{"a":1x}` pass only
through the `.afterValue` number divergence, which is why they did not expose it. -/

structure ElemsTailSim (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n i : Nat) : Prop where
  done : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (t : ArrayTailRev i),
      sp ≠ 0 → frame = 1 →
      epAt ep n k = D bs i →
      (alignCarry bs (D bs i)).inside = false →
      out.map recordToken = acc →
      accCount = acc.length →
      parseElemsTailRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .done t →
      ByteAtB (BS bs) t.next 0x5D = true →
      ∃ j s', Reach bs ep xp hi n j .afterValue ⟨k, sp, frame, stk, p, out⟩ .afterValue s' ∧
               s'.sp = sp ∧ s'.frame = frame ∧ s'.stk = stk ∧
               s'.out.map recordToken = t.tokens ∧
               s'.out.length = t.count ∧
               epAt ep n s'.k = D bs t.next ∧
               (alignCarry bs (D bs t.next)).inside = false
  fail : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (e : ParseError),
      sp ≠ 0 → frame = 1 →
      epAt ep n k = D bs i →
      (alignCarry bs (D bs i)).inside = false →
      out.map recordToken = acc →
      accCount = acc.length →
      parseElemsTailRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .fail e →
      ∃ (j : Nat) (ph' : Phase) (s' : WSt) (r : PRefusal),
        Reach bs ep xp hi n j .afterValue ⟨k, sp, frame, stk, p, out⟩ ph' s' ∧
        step Limits.default bs ep xp hi n ph' s' = .halt (.refused r)
  doneHalt : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (t : ArrayTailRev i),
      sp ≠ 0 → frame = 1 →
      epAt ep n k = D bs i →
      (alignCarry bs (D bs i)).inside = false →
      out.map recordToken = acc →
      accCount = acc.length →
      parseElemsTailRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .done t →
      ByteAtB (BS bs) t.next 0x5D = false →
      ∃ (j : Nat) (ph' : Phase) (s' : WSt) (r : PRefusal),
        Reach bs ep xp hi n j .afterValue ⟨k, sp, frame, stk, p, out⟩ ph' s' ∧
        step Limits.default bs ep xp hi n ph' s' = .halt (.refused r)

structure MembersTailSim (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n i : Nat) : Prop where
  done : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (t : ObjectTailRev i),
      sp ≠ 0 → frame = 0 →
      epAt ep n k = D bs i →
      (alignCarry bs (D bs i)).inside = false →
      out.map recordToken = acc →
      accCount = acc.length →
      parseMembersTailRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .done t →
      ByteAtB (BS bs) t.next 0x7D = true →
      ∃ j s', Reach bs ep xp hi n j .afterValue ⟨k, sp, frame, stk, p, out⟩ .afterValue s' ∧
               s'.sp = sp ∧ s'.frame = frame ∧ s'.stk = stk ∧
               s'.out.map recordToken = t.tokens ∧
               s'.out.length = t.count ∧
               epAt ep n s'.k = D bs t.next ∧
               (alignCarry bs (D bs t.next)).inside = false
  fail : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (e : ParseError),
      sp ≠ 0 → frame = 0 →
      epAt ep n k = D bs i →
      (alignCarry bs (D bs i)).inside = false →
      out.map recordToken = acc →
      accCount = acc.length →
      parseMembersTailRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .fail e →
      ∃ (j : Nat) (ph' : Phase) (s' : WSt) (r : PRefusal),
        Reach bs ep xp hi n j .afterValue ⟨k, sp, frame, stk, p, out⟩ ph' s' ∧
        step Limits.default bs ep xp hi n ph' s' = .halt (.refused r)
  doneHalt : ∀ (k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
           (acc : List Token) (accCount : Nat) (t : ObjectTailRev i),
      sp ≠ 0 → frame = 0 →
      epAt ep n k = D bs i →
      (alignCarry bs (D bs i)).inside = false →
      out.map recordToken = acc →
      accCount = acc.length →
      parseMembersTailRev (BS bs) i (Limits.default.maxDepth - sp) acc accCount = .done t →
      ByteAtB (BS bs) t.next 0x7D = false →
      ∃ (j : Nat) (ph' : Phase) (s' : WSt) (r : PRefusal),
        Reach bs ep xp hi n j .afterValue ⟨k, sp, frame, stk, p, out⟩ ph' s' ∧
        step Limits.default bs ep xp hi n ph' s' = .halt (.refused r)

structure SimAt (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n i : Nat) : Prop where
  value : ValueSim bs ep xp hi n i
  elems : ElemsTailSim bs ep xp hi n i
  members : MembersTailSim bs ep xp hi n i

/-! ### The family's fixed depth arithmetic

The reference depth at a walk state is `maxDepth - sp`; at the default limits
`maxDepth = 128 = depthLimit`, so the walk's bound is the reference's. -/

abbrev depthOf (sp : Nat) : Nat := Limits.default.maxDepth - sp

private theorem depthLimit_default : depthLimit Limits.default = 128 := by decide

private theorem maxDepth_default : Limits.default.maxDepth = 128 := rfl

private theorem depthOf_zero : depthOf 0 = 128 := by
  unfold depthOf
  rw [maxDepth_default]

private theorem depthOf_ne_zero_iff {sp : Nat} : depthOf sp ≠ 0 ↔ sp < 128 := by
  unfold depthOf
  rw [maxDepth_default]
  omega

private theorem depthOf_ne_zero_of_lt {sp : Nat} (h : sp < 128) : depthOf sp ≠ 0 :=
  depthOf_ne_zero_iff.mpr h

private theorem depthOf_lt_of_ne_zero {sp : Nat} (h : depthOf sp ≠ 0) : sp < 128 :=
  depthOf_ne_zero_iff.mp h

private theorem depthOf_succ {sp : Nat} (h : sp < 128) : depthOf (sp + 1) = depthOf sp - 1 := by
  unfold depthOf
  rw [maxDepth_default]
  omega

/-- The `.value` step at end of input refuses with the unexpected-byte word. -/
private theorem step_value_end {bs : List UInt8} {ep xp : List Nat} {hi : Bool} {n : Nat}
    {k sp frame : Nat} {stk : List Nat} {p : Nat} {out : List UInt64}
    (hbn : bs.length ≤ n) (h : n ≤ epAt ep n k) :
    step Limits.default bs ep xp hi n .value ⟨k, sp, frame, stk, p, out⟩ =
      .halt (refAt bs rUnexpectedByte (epAt ep n k)) := by
  have hb : atB bs (epAt ep n k) = 0 := atB_of_le (by omega)
  rw [step_value_p_irrel Limits.default bs ep xp hi n k sp frame stk p (epAt ep n k) out]
  exact step_value_unexpected Limits.default bs ep xp hi n k sp frame stk out
    (epAt ep n k) 0 rfl hb (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem step_value_end_refused {bs : List UInt8} {ep xp : List Nat} {hi : Bool}
    {n : Nat} {k sp frame : Nat} {stk : List Nat} {p : Nat} {out : List UInt64}
    (hbn : bs.length ≤ n) (h : n ≤ epAt ep n k) :
    ∃ r : PRefusal,
      step Limits.default bs ep xp hi n .value ⟨k, sp, frame, stk, p, out⟩ =
        .halt (.refused r) :=
  ⟨_, step_value_end hbn h⟩


private theorem isQuoteB_false_of_isWsB {c : UInt8} (h : isWsB c = true) :
    IsQuoteB c = false := by
  by_cases hq : c = 0x22
  · subst hq
    rw [isWsB_eq_IsSpaceB] at h
    revert h
    decide
  · unfold IsQuoteB
    rw [decide_eq_false_iff_not]
    exact hq

private theorem skipFrom_eq_self_of_ge {bs : Bytes} {i : Nat} (h : bs.size ≤ i) :
    skipFrom bs i = i := by
  rw [skipFrom, Nat.sub_eq_zero_of_le h]
  rfl

private theorem D_eq_self_of_ge {bs : List UInt8} {i : Nat} (h : bs.length ≤ i) :
    D bs i = i := by
  rw [D, skipFrom_eq_self_of_ge]
  simpa [ByteString.size_literal] using h

private theorem D_eq_self_of_atB {bs : List UInt8} {p : Nat} {c : UInt8}
    (hp : p < bs.length) (hb : atB bs p = c) (hw : isWsB c = false) : D bs p = p :=
  skipFrom_eq_self_of_nonspace hp (by rw [hb]; exact hw)

private theorem atB_of_byteAtB_true {bs : List UInt8} {p : Nat} {c : UInt8}
    (h : ByteAtB (ByteString.literal bs) p c = true) : atB bs p = c := by
  rw [byteAtB_eq_true_iff, literal_getElem?_eq] at h
  exact atB_eq_of_getElem? h

private theorem lt_of_byteAtB_true {bs : List UInt8} {p : Nat} {c : UInt8}
    (h : ByteAtB (ByteString.literal bs) p c = true) : p < bs.length := by
  rw [byteAtB_eq_true_iff] at h
  have := length_gt_of_get? h
  simpa [ByteString.size_literal] using this

private theorem not_some_of_byteAtB_false {bs : List UInt8} {p : Nat} {c : UInt8}
    (h : ByteAtB (ByteString.literal bs) p c = false) :
    (ByteString.literal bs)[p]? ≠ some c := by
  rw [byteAtB_eq_false_iff] at h
  exact h

private theorem outside_step_nonquote {bs : List UInt8} {j : Nat} (hj : j < bs.length)
    (hb : IsQuoteB (alignByte bs j) = false) (h : (alignCarry bs j).inside = false) :
    (alignCarry bs (j + 1)).inside = false := by
  rw [alignCarry_succ_pub bs hj]
  simp only [classStep, inStringAfter, isUnescapedQuote, hb, Bool.false_and, Bool.xor_false]
  exact h

private theorem outside_step_delim {bs : List UInt8} {j : Nat} {c : UInt8}
    (hj : j < bs.length) (hbyte : atB bs j = c) (hc : IsQuoteB c = false)
    (h : (alignCarry bs j).inside = false) : (alignCarry bs (j + 1)).inside = false := by
  refine outside_step_nonquote hj ?_ h
  rw [alignByte_eq_atB hj, hbyte]
  exact hc

private theorem recordToken_recWord_string {p q : Nat} (h0 : p < 2 ^ 30) (h1 : q < 2 ^ 30) :
    recordToken (recWord 10 p q) = Token.string ⟨p, q⟩ := by
  rw [recordToken_recWord (by decide) h0 h1]
  rfl

private theorem parseLiteralRev_done_rec {bsL : Bytes} {i : Nat} {lit : Bytes} {tag : LitTag}
    {hlit : 0 < lit.length} {acc : List Token} {accCount : Nat} {pv : ParsedRev i}
    (h : parseLiteralRev bsL i lit tag hlit acc accCount = .done pv) :
    HasPrefixB bsL i lit = true ∧ pv.next = i + ByteString.length lit ∧
      pv.count = accCount + 1 := by
  unfold parseLiteralRev at h
  split at h
  · rename_i hp
    injection h with hpv
    subst hpv
    exact ⟨hp, rfl, rfl⟩
  · cases h

private theorem parseValueRev_true_done_rec {bsL : Bytes} {i depth : Nat}
    {acc : List Token} {accCount : Nat} {pv : ParsedRev i}
    (hget : bsL[i]? = some 0x74)
    (h : parseValueRev bsL i depth acc accCount = .done pv) :
    HasPrefixB bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = true ∧
      pv.next = i + 4 ∧ pv.count = accCount + 1 := by
  rw [parseValueRev.eq_def] at h
  split at h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq
    obtain ⟨hp, hn, hc⟩ := parseLiteralRev_done_rec h
    exact ⟨hp, by simpa [ByteString.size_literal] using hn, hc⟩
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq
    simp only [Option.some.injEq] at heq
    rw [← heq] at h
    rw [if_neg (by decide)] at h
    cases h

private theorem parseValueRev_false_done_rec {bsL : Bytes} {i depth : Nat}
    {acc : List Token} {accCount : Nat} {pv : ParsedRev i}
    (hget : bsL[i]? = some 0x66)
    (h : parseValueRev bsL i depth acc accCount = .done pv) :
    HasPrefixB bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = true ∧
      pv.next = i + 5 ∧ pv.count = accCount + 1 := by
  rw [parseValueRev.eq_def] at h
  split at h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq
    obtain ⟨hp, hn, hc⟩ := parseLiteralRev_done_rec h
    exact ⟨hp, by simpa [ByteString.size_literal] using hn, hc⟩
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq
    simp only [Option.some.injEq] at heq
    rw [← heq] at h
    rw [if_neg (by decide)] at h
    cases h

private theorem parseValueRev_null_done_rec {bsL : Bytes} {i depth : Nat}
    {acc : List Token} {accCount : Nat} {pv : ParsedRev i}
    (hget : bsL[i]? = some 0x6E)
    (h : parseValueRev bsL i depth acc accCount = .done pv) :
    HasPrefixB bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = true ∧
      pv.next = i + 4 ∧ pv.count = accCount + 1 := by
  rw [parseValueRev.eq_def] at h
  split at h
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq; rw [hget] at heq; exact absurd (Option.some.inj heq) (by decide)
  · rename_i heq
    obtain ⟨hp, hn, hc⟩ := parseLiteralRev_done_rec h
    exact ⟨hp, by simpa [ByteString.size_literal] using hn, hc⟩
  · rename_i heq; rw [hget] at heq
    simp only [Option.some.injEq] at heq
    rw [← heq] at h
    rw [if_neg (by decide)] at h
    cases h

private theorem parseValueRev_number_done_scan {bsL : Bytes} {i depth : Nat}
    {acc : List Token} {accCount : Nat} {pv : ParsedRev i} {b : UInt8}
    (hget : bsL[i]? = some b) (hclass : (decide (b = 0x2D) || IsDigitB b) = true)
    (h : parseValueRev bsL i depth acc accCount = .done pv) :
    ∃ stop, numScan bsL i = some stop := by
  by_cases hsome : ∃ stop, numScan bsL i = some stop
  · obtain ⟨stop, hstop⟩ := hsome
    exact ⟨stop, hstop⟩
  · have hnone : numScan bsL i = none := by
      cases hv : numScan bsL i with
      | none => rfl
      | some stop => exact absurd ⟨stop, hv⟩ hsome
    have hfail : parseValueRev bsL i depth acc accCount = .fail (.invalid (.badNumber i)) :=
      parseValueRev_number_fail (b := b) hget hclass hnone
    rw [hfail] at h
    cases h


private theorem isQuoteB_false_of_digit {b : UInt8} (h : IsDigitB b = true) :
    IsQuoteB b = false := by
  unfold IsDigitB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold IsQuoteB
  rw [decide_eq_false_iff_not]
  intro hb
  rw [hb] at h1
  exact absurd h1 (by decide)

private theorem isDelimB_false_of_digit {b : UInt8} (h : IsDigitB b = true) :
    IsDelimB b = false := by
  unfold IsDigitB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hc1 : decide (b = 0x2C) = false := by
    rw [decide_eq_false_iff_not]; intro hb; rw [hb] at h1; exact absurd h1 (by decide)
  have hc2 : decide (b = 0x3A) = false := by
    rw [decide_eq_false_iff_not]; intro hb; rw [hb] at h2; exact absurd h2 (by decide)
  have hc3 : decide (b = 0x7B) = false := by
    rw [decide_eq_false_iff_not]; intro hb; rw [hb] at h2; exact absurd h2 (by decide)
  have hc4 : decide (b = 0x7D) = false := by
    rw [decide_eq_false_iff_not]; intro hb; rw [hb] at h2; exact absurd h2 (by decide)
  have hc5 : decide (b = 0x5B) = false := by
    rw [decide_eq_false_iff_not]; intro hb; rw [hb] at h2; exact absurd h2 (by decide)
  have hc6 : decide (b = 0x5D) = false := by
    rw [decide_eq_false_iff_not]; intro hb; rw [hb] at h2; exact absurd h2 (by decide)
  unfold IsDelimB
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  rfl

private theorem outside_of_scalarRunEnd {bs : List UInt8} {p : Nat}
    (hp : p < bs.length) (hout : (alignCarry bs p).inside = false) :
    (alignCarry bs (D bs (scalarRunEnd bs p))).inside = false := by
  have hple : p ≤ bs.length := Nat.le_of_lt hp
  have hre_le : scalarRunEnd bs p ≤ bs.length := scalarRunEnd_le bs hple
  have hge : p ≤ scalarRunEnd bs p := scalarRunEnd_ge bs p
  have hq : ∀ t, p ≤ t → t < scalarRunEnd bs p →
      isUnescapedQuote (alignCarry bs t) (alignByte bs t) = false := by
    intro t hpt htr
    have hst := scalarRunEnd_scalar_before bs hple hpt htr
    have hh := hst
    simp [scalarAt] at hh
    exact hh.1.1.1
  have houtr : (alignCarry bs (scalarRunEnd bs p)).inside = false :=
    outside_of_no_unescaped_quote hge hre_le hout hq
  exact outside_of_skipFrom hre_le houtr



private theorem parseKeyRev_done_quote {bsL : Bytes} {p : Nat} {kr : KeyRev p}
    (h : parseKeyRev bsL p = .done kr) : bsL[p]? = some 0x22 := by
  unfold parseKeyRev at h
  split at h
  · rename_i hb; exact hb
  · cases h

private theorem parseLiteralRev_fail_prefix {bsL : Bytes} {i : Nat} {lit : Bytes} {tag : LitTag}
    {hlit : 0 < lit.length} {acc : List Token} {accCount : Nat} {e : ParseError}
    (h : parseLiteralRev bsL i lit tag hlit acc accCount = .fail e) :
    HasPrefixB bsL i lit = false := by
  unfold parseLiteralRev at h
  split at h
  · cases h
  · rename_i hp; exact hp

private theorem parseValueRev_true_fail_prefix {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError} (hget : bsL[i]? = some 0x74)
    (h : parseValueRev bsL i depth acc accCount = .fail e) :
    HasPrefixB bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = false := by
  by_cases hpre : HasPrefixB bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = true
  · obtain ⟨pv, hdone, _, _, _⟩ := parseValueRev_true_done hget hpre
    rw [hdone] at h
    cases h
  · cases hv : HasPrefixB bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) with
    | true => exact absurd hv hpre
    | false => rfl
private theorem parseValueRev_false_fail_prefix {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError} (hget : bsL[i]? = some 0x66)
    (h : parseValueRev bsL i depth acc accCount = .fail e) :
    HasPrefixB bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = false := by
  by_cases hpre : HasPrefixB bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = true
  · obtain ⟨pv, hdone, _, _, _⟩ := parseValueRev_false_done hget hpre
    rw [hdone] at h
    cases h
  · cases hv : HasPrefixB bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) with
    | true => exact absurd hv hpre
    | false => rfl
private theorem parseValueRev_null_fail_prefix {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError} (hget : bsL[i]? = some 0x6E)
    (h : parseValueRev bsL i depth acc accCount = .fail e) :
    HasPrefixB bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = false := by
  by_cases hpre : HasPrefixB bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = true
  · obtain ⟨pv, hdone, _, _, _⟩ := parseValueRev_null_done hget hpre
    rw [hdone] at h
    cases h
  · cases hv : HasPrefixB bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) with
    | true => exact absurd hv hpre
    | false => rfl
private theorem literal_byte_ne_quote {bs : List UInt8} {p ln : Nat} {lit : List UInt8}
    (hlen : lit.length = ln) (hnq : ∀ c ∈ lit, c ≠ 0x22)
    (hpre : HasPrefixB (ByteString.literal bs) p (ByteString.literal lit) = true)
    {j : Nat} (hpj : p ≤ j) (hjn : j < p + ln) : atB bs j ≠ 0x22 := by
  intro hbj
  have htake : (bs.drop p).take ln = lit := by
    rw [← hlen]
    exact (hasPrefixB_literal_iff bs lit p).mp hpre
  have hj : j - p < ln := by omega
  have hget : (bs.drop p)[j - p]? = some 0x22 := by
    rw [List.getElem?_drop]
    rw [show p + (j - p) = j from by omega]
    exact getElem?_eq_some_of_atB_eq hbj (by decide)
  have h1 : lit[j - p]? = some 0x22 := by
    rw [← htake, List.getElem?_take, if_pos hj]
    exact hget
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h1
  have hmem : (0x22 : UInt8) ∈ lit := by
    rw [← heq]
    exact List.getElem_mem hlt
  exact hnq 0x22 hmem rfl

private theorem valueSim_aux (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs)) (i : Nat)
    (ih : ∀ i', n - i' < n - i → SimAt bs ep xp hi n i') :
    ValueSim bs ep xp hi n i := by
  subst hep
  subst hn
  refine ⟨?_, ?_⟩
  · rintro k sp frame stk p out acc accCount pv hp hout hinv hacc hcnt hdone
    subst i
    by_cases hi_lt : epAt (entryPositions bs) bs.length k < bs.length
    · obtain ⟨b, hb⟩ : ∃ b : UInt8, bs[epAt (entryPositions bs) bs.length k]? = some b :=
        ⟨_, List.getElem?_eq_getElem hi_lt⟩
      have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = b := atB_eq_of_getElem? hb
      have hbL : (ByteString.literal bs)[epAt (entryPositions bs) bs.length k]? = some b := by
        rw [literal_getElem?_eq]; exact hb
      have hentry : entryAt bs (epAt (entryPositions bs) bs.length k) = true :=
        entryAt_of_epAt rfl hi_lt
      by_cases hquote : b = 0x22
      · subst hquote
        obtain ⟨hstep, hstrEq⟩ :=
          value_phase_string (l := Limits.default) bs (entryPositions bs) xp hi bs.length k sp
            frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp)
            acc accCount rfl rfl rfl hbyte
        rw [hstrEq] at hdone
        obtain ⟨kr, hkey, htkf, hcntf, hnextf⟩ := parseStringRev_done_fields hdone
        obtain ⟨cs, stop, hscan, htok, hnx⟩ := parseKeyRev_done_inv hkey
        have hnext : epAt (entryPositions bs) bs.length (k + 1) < bs.length :=
          quote_next_lt_of_scan rfl hentry hbyte hout hscan
        have hsim := stringSim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8
        obtain ⟨hstep2, htok2, hcnt2, hnext2, hmap2, hcursor2, hout2⟩ :=
          hsim.done k sp frame stk (epAt (entryPositions bs) bs.length k) out acc accCount pv
            rfl hentry hbyte hout hnext hdone
        refine Or.inl ⟨2, ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length k,
            recWord 10 (epAt (entryPositions bs) bs.length k)
              (epAt (entryPositions bs) bs.length (k + 1) + 1) :: out⟩,
          ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · have h1 : Reach bs (entryPositions bs) xp hi bs.length 1 .value
              ⟨k, sp, frame, stk, p, out⟩ .stringValue
              ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k, out⟩ := by
            apply reach_one
            rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
              k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
            exact hstep
          have h2 : Reach bs (entryPositions bs) xp hi bs.length 1 .stringValue
              ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k, out⟩
              .afterValue ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length k,
                recWord 10 (epAt (entryPositions bs) bs.length k)
                  (epAt (entryPositions bs) bs.length (k + 1) + 1) :: out⟩ :=
            reach_one _ _ _ _ _ _ _ _ _ hstep2
          exact reach_trans _ _ _ _ _ h1 h2
        · rw [htok2, ← hacc]
          exact hmap2
        · exact hcursor2
        · exact hout2
      · by_cases hbracket : b = 0x5B
        · subst hbracket
          have hdepthRef : Limits.default.maxDepth - sp ≠ 0 := by
            intro h0
            have hf := parseValueRev_depth_bracket (bsL := ByteString.literal bs) (i := epAt (entryPositions bs) bs.length k)
              (depth := Limits.default.maxDepth - sp) (acc := acc) (accCount := accCount) hbL h0
            rw [hf] at hdone
            cases hdone
          have hdepth : sp < depthLimit Limits.default := by
            rw [depthLimit_default]
            exact depthOf_lt_of_ne_zero hdepthRef
          obtain ⟨hstep1, hmap1, hsucc⟩ :=
            value_phase_open_bracket (l := Limits.default) bs (entryPositions bs) xp hi bs.length
              k sp frame stk out (epAt (entryPositions bs) bs.length k) rfl rfl hlen rfl hbyte hdepth
          have houtE1 : (alignCarry bs (D bs (epAt (entryPositions bs) bs.length k + 1))).inside = false := by
            have h1 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
              outside_step_delim hi_lt hbyte (by decide) hout
            exact outside_of_skipFrom (by omega) h1
          have hstep1' : step Limits.default bs (entryPositions bs) xp hi bs.length .value
              ⟨k, sp, frame, stk, p, out⟩ =
              .cont .arrFirst ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
                epAt (entryPositions bs) bs.length k, recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
            rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
              k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
            exact hstep1
          rcases parseValueRev_array_done_inv (bsL := ByteString.literal bs) (i := epAt (entryPositions bs) bs.length k)
              (depth := Limits.default.maxDepth - sp) (acc := acc) (accCount := accCount)
              (pv := pv) hbL hdepthRef hdone with
            ⟨hclose0, htkv, hcntv, hnxv⟩ |
            ⟨pv1, t, hopen0, hinner, htail, hclose, htkpv, hcntpv, hnxpv⟩
          · have hcloseAtB : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = 0x5D := atB_of_byteAtB_true hclose0
            have hclose : atB bs (epAt (entryPositions bs) bs.length (k + 1)) = 0x5D := by
              rw [hsucc]; exact hcloseAtB
            have hstk0 : sp = 0 → stk = [] := fun h => (hinv h).1
            have hframe0 : sp = 0 → frame = 0 := fun h => (hinv h).2
            obtain ⟨_, hstep2, hstep3, ⟨pv', hdr, htkp, hcntp, hnxp⟩, hsucc2⟩ :=
              value_phase_empty_array (l := Limits.default) bs (entryPositions bs) xp hi bs.length
                k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc accCount rfl rfl hlen
                rfl hbyte hdepth hdepthRef hstk0 hframe0 hclose
            rw [hdr] at hdone
            injection hdone with hpv
            subst hpv
            have hb0 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by omega
            have hb1 : epAt (entryPositions bs) bs.length k + 1 < 2 ^ 30 := by omega
            have hcloseLt : epAt (entryPositions bs) bs.length (k + 1) < bs.length := by
              rw [hsucc]; exact lt_of_byteAtB_true hclose0
            have hc0 : epAt (entryPositions bs) bs.length (k + 1) < 2 ^ 30 := by omega
            have hc1 : epAt (entryPositions bs) bs.length (k + 1) + 1 < 2 ^ 30 := by omega
            refine Or.inl ⟨3, ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 1 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩,
              ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
            · have hA : Reach bs (entryPositions bs) xp hi bs.length 1 .value
                  ⟨k, sp, frame, stk, p, out⟩ .arrFirst
                  ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length k,
                    recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := reach_one _ _ _ _ _ _ _ _ _ hstep1'
              have hB : Reach bs (entryPositions bs) xp hi bs.length 1 .arrFirst
                  ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length k,
                    recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ .closeArr
                  ⟨k + 2, sp + 1, 1, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length (k + 1),
                    recWord 1 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
                reach_one _ _ _ _ _ _ _ _ _ hstep2
              have hC : Reach bs (entryPositions bs) xp hi bs.length 1 .closeArr
                  ⟨k + 2, sp + 1, 1, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length (k + 1),
                    recWord 1 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
                  .afterValue ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length (k + 1),
                    recWord 1 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
                reach_one _ _ _ _ _ _ _ _ _ hstep3
              exact reach_trans _ _ _ _ _ (reach_trans _ _ _ _ _ hA hB) hC
            · simp only [List.map_cons, htkp, hacc,
                recordToken_recWord_closeBracket hc0 hc1,
                recordToken_openBracket hb0 hb1]
            · rw [hnxp]; exact hsucc2
            · rw [hnxp]
              have houtClose : (alignCarry bs (epAt (entryPositions bs) bs.length (k + 1) + 1)).inside = false :=
                outside_step_nonquote hcloseLt
                  (by rw [alignByte_eq_atB hcloseLt, hsucc, hcloseAtB]; decide)
                  (by rw [hsucc]; exact houtE1)
              exact outside_of_skipFrom (by omega) houtClose
          · have hnotClose : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) ≠ 0x5D := by
              intro hbb
              have htrue : ByteAtB (ByteString.literal bs) (D bs (epAt (entryPositions bs) bs.length k + 1)) 0x5D = true := by
                rw [byteAtB_eq_true_iff, literal_getElem?_eq]
                exact getElem?_eq_some_of_atB_eq hbb (by decide)
              have htrue' : ByteAtB (ByteString.literal bs)
                  (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x5D = true := htrue
              rw [hopen0] at htrue'
              cases htrue'
            have hout1 : (alignCarry bs (D bs (epAt (entryPositions bs) bs.length k + 1))).inside = false := houtE1
            have hlt1 : bs.length - D bs (epAt (entryPositions bs) bs.length k + 1) < bs.length - epAt (entryPositions bs) bs.length k := by
              have h1 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
              have h2 := skipFrom_le_length (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) (by rw [literal_length]; omega)
              change bs.length - skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < bs.length - epAt (entryPositions bs) bs.length k
              omega
            have hsim1 := ih (D bs (epAt (entryPositions bs) bs.length k + 1)) hlt1
            have hrunc := hsim1.value.done (k + 1) (sp + 1) 1
              (if sp = 0 then stk else frame :: stk) (D bs (epAt (entryPositions bs) bs.length k + 1))
              (recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
              (Token.punct Punct.openBracket ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc) (accCount + 1) pv1
              hsucc hout1 (by intro h; omega)
              (by rw [hmap1, hacc])
              (by rw [List.length_cons, hcnt])
              hinner
            have hpv1count : pv1.count = pv1.tokens.length := by
              refine parseValueRev_count (ByteString.literal bs) (D bs (epAt (entryPositions bs) bs.length k + 1))
                ((Limits.default.maxDepth - sp) - 1) (Token.punct Punct.openBracket ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc) pv1 ?_
              rw [List.length_cons, ← hcnt]
              exact hinner
            rcases hrunc with
              ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
              ⟨j1, S2, _r, _hreach, _hstep, hDid, _hlt, hcommaD, hbrD, hbrcD⟩
            · have hltT : bs.length - pv1.next < bs.length - epAt (entryPositions bs) bs.length k := by
                have h1 : skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < pv1.next := pv1.consumed
                have h2 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
                omega
              have hsimT := ih pv1.next hltT
              obtain ⟨jT, S3, hreachT, hsp3, hframe3, hstk3, hmap3, hlen3, hcur3, hout3⟩ :=
                hsimT.elems.done S2.k (sp + 1) 1 (if sp = 0 then stk else frame :: stk) S2.p
                  S2.out pv1.tokens pv1.count t (by omega) rfl hcur2 hout2 hmap2 hpv1count htail hclose
              rw [← hsp2, ← hframe2, ← hstk2] at hreachT
              have ht_lt : t.next < bs.length := lt_of_byteAtB_true hclose
              have hatB : atB bs t.next = 0x5D := atB_of_byteAtB_true hclose
              have hDt : D bs t.next = t.next := D_eq_self_of_atB ht_lt hatB (by decide)
              have hcurB' : epAt (entryPositions bs) bs.length S3.k = D bs t.next := hcur3
              have hbyteClose : atB bs (epAt (entryPositions bs) bs.length S3.k) = 0x5D := by
                rw [hcurB', hDt]; exact hatB
              have hsp3' : S3.sp ≠ 0 := by rw [hsp3]; omega
              have hframe3' : S3.frame ≠ 0 := by rw [hframe3]; decide
              have hstepClose1 : step Limits.default bs (entryPositions bs) xp hi bs.length
                  .afterValue ⟨S3.k, S3.sp, S3.frame, S3.stk, S3.p, S3.out⟩ =
                  .cont .closeArr ⟨S3.k + 1, S3.sp, S3.frame, S3.stk,
                    epAt (entryPositions bs) bs.length S3.k,
                    recWord 1 (epAt (entryPositions bs) bs.length S3.k)
                      (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩ :=
                step_afterValue_array_close Limits.default bs (entryPositions bs) xp hi bs.length
                  S3.k S3.sp S3.frame S3.stk S3.p S3.out hsp3' hframe3' hbyteClose
              have hstepClose2 : step Limits.default bs (entryPositions bs) xp hi bs.length
                  .closeArr ⟨S3.k + 1, S3.sp, S3.frame, S3.stk,
                    epAt (entryPositions bs) bs.length S3.k,
                    recWord 1 (epAt (entryPositions bs) bs.length S3.k)
                      (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩ =
                  .cont .afterValue ⟨S3.k + 1, S3.sp - 1, S3.stk.headD 0, S3.stk.tail,
                    epAt (entryPositions bs) bs.length S3.k,
                    recWord 1 (epAt (entryPositions bs) bs.length S3.k)
                      (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩ :=
                step_closeArr Limits.default bs (entryPositions bs) xp hi bs.length (S3.k + 1)
                  S3.sp S3.frame S3.stk (epAt (entryPositions bs) bs.length S3.k)
                  (recWord 1 (epAt (entryPositions bs) bs.length S3.k)
                    (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out) hsp3'
              have hhead : (if sp = 0 then stk else frame :: stk).headD 0 = frame := by
                by_cases hsp0 : sp = 0
                · subst hsp0
                  rw [ite_eq_left rfl, (hinv rfl).1, (hinv rfl).2]
                  rfl
                · rw [ite_eq_right hsp0]; rfl
              have htail' : (if sp = 0 then stk else frame :: stk).tail = stk := by
                by_cases hsp0 : sp = 0
                · subst hsp0
                  rw [ite_eq_left rfl, (hinv rfl).1]
                  rfl
                · rw [ite_eq_right hsp0]; rfl
              have hdelim : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length S3.k)) = true := by
                rw [alignByte_eq_atB (by omega), hbyteClose]; decide
              have hsuccC := epAt_succ_of_delim bs S3.k (epAt (entryPositions bs) bs.length S3.k) rfl hdelim
              refine Or.inl ⟨1 + 1 + j1 + jT + 1 + 1,
                ⟨S3.k + 1, S3.sp - 1, S3.stk.headD 0, S3.stk.tail,
                  epAt (entryPositions bs) bs.length S3.k,
                  recWord 1 (epAt (entryPositions bs) bs.length S3.k)
                    (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have hA1 := reach_one _ _ _ _ _ _ _ _ _ hstep1'
                have hA2 : Reach bs (entryPositions bs) xp hi bs.length 1 .arrFirst
                    ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
                      epAt (entryPositions bs) bs.length k,
                      recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
                    .value ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
                      D bs (epAt (entryPositions bs) bs.length k + 1),
                      recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
                  apply reach_one
                  have h := step_arrFirst_value Limits.default bs (entryPositions bs) xp hi bs.length
                    (k + 1) (sp + 1) 1 (if sp = 0 then stk else frame :: stk) (epAt (entryPositions bs) bs.length k)
                    (recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                    (by rw [hsucc]; exact hnotClose)
                  rw [hsucc] at h
                  exact h
                have hA3 := reach_trans _ _ _ _ _ hA1 hA2
                have hA4 := reach_trans _ _ _ _ _ hA3 hreach
                have hA5 := reach_trans _ _ _ _ _ hA4 hreachT
                have hA6 := reach_trans _ _ _ _ _ hA5 (reach_one _ _ _ _ _ _ _ _ _ hstepClose1)
                exact reach_trans _ _ _ _ _ hA6 (reach_one _ _ _ _ _ _ _ _ _ hstepClose2)
              · simp only [hsp3]
                omega
              · simp only [hstk3, hhead]
              · simp only [hstk3, htail']
              · have hrecEq : recWord 1 (epAt (entryPositions bs) bs.length S3.k)
                    (epAt (entryPositions bs) bs.length S3.k + 1) =
                    recWord 1 t.next (t.next + 1) := by rw [hcurB', hDt]
                simp only [List.map_cons, hrecEq, hmap3, htkpv,
                  recordToken_recWord_closeBracket (p := t.next) (by omega) (by omega)]
              · rw [hnxpv]
                rw [hcurB', hDt] at hsuccC
                exact hsuccC
              · rw [hnxpv]
                have hbyteC : atB bs (D bs t.next) = 0x5D := by rw [hDt]; exact hatB
                have hstepC : (alignCarry bs (D bs t.next + 1)).inside = false :=
                  outside_step_nonquote (by rw [hDt]; exact ht_lt)
                    (by rw [alignByte_eq_atB (by rw [hDt]; exact ht_lt), hbyteC]; decide)
                    hout3
                exact outside_of_skipFrom (by omega) (by rw [← hDt]; exact hstepC)
            · have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) pv1.next]? ≠ some 0x2C := by
                rw [show skipFrom (ByteString.literal bs) pv1.next = pv1.next from hDid]
                exact not_some_of_byteAtB_false hcommaD
              have hstop := parseElemsTailRev_stop (ByteString.literal bs) pv1.next
                ((Limits.default.maxDepth - sp) - 1) pv1.tokens pv1.count hnc t htail
              rw [hstop.2.2, show skipFrom (ByteString.literal bs) pv1.next = pv1.next from hDid] at hclose
              rw [hbrD] at hclose
              cases hclose
        · by_cases hbrace : b = 0x7B
          · subst hbrace
            have hdepthRef : Limits.default.maxDepth - sp ≠ 0 := by
              intro h0
              have hf := parseValueRev_depth_brace (bsL := ByteString.literal bs) (i := epAt (entryPositions bs) bs.length k)
                (depth := Limits.default.maxDepth - sp) (acc := acc) (accCount := accCount) hbL h0
              rw [hf] at hdone
              cases hdone
            have hdepth : sp < depthLimit Limits.default := by
              rw [depthLimit_default]
              exact depthOf_lt_of_ne_zero hdepthRef
            obtain ⟨hstep1, hmap1, hsucc⟩ :=
              value_phase_open_brace (l := Limits.default) bs (entryPositions bs) xp hi bs.length
                k sp frame stk out (epAt (entryPositions bs) bs.length k) rfl rfl hlen rfl hbyte hdepth
            have houtE1 : (alignCarry bs (D bs (epAt (entryPositions bs) bs.length k + 1))).inside = false := by
              have h1 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
                outside_step_delim hi_lt hbyte (by decide) hout
              exact outside_of_skipFrom (by omega) h1
            have hstep1' : step Limits.default bs (entryPositions bs) xp hi bs.length .value
                ⟨k, sp, frame, stk, p, out⟩ =
                .cont .objFirst ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                  epAt (entryPositions bs) bs.length k, recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
              rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
                k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
              exact hstep1
            rcases parseValueRev_object_done_inv (bsL := ByteString.literal bs) (i := epAt (entryPositions bs) bs.length k)
                (depth := Limits.default.maxDepth - sp) (acc := acc) (accCount := accCount)
                (pv := pv) hbL hdepthRef hdone with
              ⟨hclose0, htkv, hcntv, hnxv⟩ |
              ⟨kr, pv1, t, hkeyR, hcolonR, hinner, htail, hclose, htkpv, hcntpv, hnxpv⟩
            · have hcloseAtB : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = 0x7D := atB_of_byteAtB_true hclose0
              have hclose : atB bs (epAt (entryPositions bs) bs.length (k + 1)) = 0x7D := by
                rw [hsucc]; exact hcloseAtB
              have hstk0 : sp = 0 → stk = [] := fun h => (hinv h).1
              have hframe0 : sp = 0 → frame = 0 := fun h => (hinv h).2
              obtain ⟨_, hstep2, hstep3, ⟨pv', hdr, htkp, hcntp, hnxp⟩, hsucc2⟩ :=
                value_phase_empty_object (l := Limits.default) bs (entryPositions bs) xp hi bs.length
                  k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc accCount rfl rfl hlen
                  rfl hbyte hdepth hdepthRef hstk0 hframe0 hclose
              rw [hdr] at hdone
              injection hdone with hpv
              subst hpv
              have hb0 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by omega
              have hb1 : epAt (entryPositions bs) bs.length k + 1 < 2 ^ 30 := by omega
              have hcloseLt : epAt (entryPositions bs) bs.length (k + 1) < bs.length := by
                rw [hsucc]; exact lt_of_byteAtB_true hclose0
              have hc0 : epAt (entryPositions bs) bs.length (k + 1) < 2 ^ 30 := by omega
              have hc1 : epAt (entryPositions bs) bs.length (k + 1) + 1 < 2 ^ 30 := by omega
              refine Or.inl ⟨3, ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length (k + 1),
                  recWord 3 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩,
                ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
              · have hA : Reach bs (entryPositions bs) xp hi bs.length 1 .value
                    ⟨k, sp, frame, stk, p, out⟩ .objFirst
                    ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length k,
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := reach_one _ _ _ _ _ _ _ _ _ hstep1'
                have hB : Reach bs (entryPositions bs) xp hi bs.length 1 .objFirst
                    ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length k,
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ .closeObj
                    ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length (k + 1),
                      recWord 3 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
                  reach_one _ _ _ _ _ _ _ _ _ hstep2
                have hC : Reach bs (entryPositions bs) xp hi bs.length 1 .closeObj
                    ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length (k + 1),
                      recWord 3 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
                    .afterValue ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length (k + 1),
                      recWord 3 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
                  reach_one _ _ _ _ _ _ _ _ _ hstep3
                exact reach_trans _ _ _ _ _ (reach_trans _ _ _ _ _ hA hB) hC
              · simp only [List.map_cons, htkp, hacc,
                  recordToken_recWord_closeBrace hc0 hc1,
                  recordToken_openBrace hb0 hb1]
              · rw [hnxp]; exact hsucc2
              · rw [hnxp]
                have houtClose : (alignCarry bs (epAt (entryPositions bs) bs.length (k + 1) + 1)).inside = false :=
                  outside_step_nonquote hcloseLt
                    (by rw [alignByte_eq_atB hcloseLt, hsucc, hcloseAtB]; decide)
                    (by rw [hsucc]; exact houtE1)
                exact outside_of_skipFrom (by omega) houtClose
            · have hquote : (ByteString.literal bs)[D bs (epAt (entryPositions bs) bs.length k + 1)]? = some 0x22 :=
                parseKeyRev_done_quote hkeyR
              have hquoteL : bs[D bs (epAt (entryPositions bs) bs.length k + 1)]? = some 0x22 := by
                rwa [literal_getElem?_eq] at hquote
              have hatBq : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = 0x22 := atB_eq_of_getElem? hquoteL
              have hnotClose7D : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) ≠ 0x7D := by rw [hatBq]; decide
              have hstep2 : step Limits.default bs (entryPositions bs) xp hi bs.length .objFirst
                  ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), epAt (entryPositions bs) bs.length k,
                    recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
                  .cont .keyBody ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                    D bs (epAt (entryPositions bs) bs.length k + 1), recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
                have h := step_objFirst_key Limits.default bs (entryPositions bs) xp hi bs.length (k + 1)
                  (sp + 1) 0 (if sp = 0 then stk else frame :: stk) (epAt (entryPositions bs) bs.length k)
                  (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out) (by rw [hsucc]; exact hnotClose7D) (by rw [hsucc]; exact hatBq)
                rw [hsucc] at h
                simpa using h
              obtain ⟨cs, stop, hscan, htok, hkrNextv⟩ := parseKeyRev_done_inv hkeyR
              have hkrnext_le : kr.next ≤ bs.length := by
                rw [hkrNextv]
                simpa [ByteString.size_literal] using stop.2
              have hfirst_lt : D bs (epAt (entryPositions bs) bs.length k + 1) < bs.length := by
                have h1 : skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < kr.next := kr.consumed
                change skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < bs.length
                omega
              have htryK : entryAt bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = true :=
                entryAt_of_epAt hsucc hfirst_lt
              have hnextK : epAt (entryPositions bs) bs.length (k + 2) < bs.length :=
                quote_next_lt_of_scan hsucc htryK hatBq houtE1 hscan
              have hksim := keySim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8
              obtain ⟨hkeyStep, hkrTok, _, hkrCursor, hkrOut⟩ :=
                hksim.done (k + 1) (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                  (D bs (epAt (entryPositions bs) bs.length k + 1)) (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out) kr hsucc htryK hatBq
                  houtE1 hnextK hkeyR hcolonR
              have hcolonAtB : atB bs (epAt (entryPositions bs) bs.length (k + 3)) = 0x3A := by
                rw [hkrCursor]; exact atB_of_byteAtB_true hcolonR
              have hcolonLt : epAt (entryPositions bs) bs.length (k + 3) < bs.length := by
                rw [hkrCursor]; exact lt_of_byteAtB_true hcolonR
              have hdelimColon : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length (k + 3))) = true := by
                rw [alignByte_eq_atB hcolonLt, hcolonAtB]; decide
              have hstep3 : step Limits.default bs (entryPositions bs) xp hi bs.length .expectColon
                  ⟨k + 3, sp + 1, 0, (if sp = 0 then stk else frame :: stk), D bs (epAt (entryPositions bs) bs.length k + 1),
                    recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
                  .cont .value ⟨k + 4, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                    epAt (entryPositions bs) bs.length (k + 3),
                    recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                      recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
                exact step_expectColon Limits.default bs (entryPositions bs) xp hi bs.length
                  (k + 3) (sp + 1) 0 (if sp = 0 then stk else frame :: stk) (D bs (epAt (entryPositions bs) bs.length k + 1))
                  (recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                    recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out) hcolonAtB
              have hsucc34 := epAt_succ_of_delim bs (k + 3) (epAt (entryPositions bs) bs.length (k + 3)) rfl hdelimColon
              rw [hkrCursor] at hsucc34
              have hkeyTok : recordToken (recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1)) =
                  kr.token := by
                rw [hkrTok]
                exact recordToken_recWord_string (by omega) (by omega)
              have hcolonTok : recordToken (recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1)) =
                  Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ :=
                recordToken_recWord_colon (by omega) (by omega)
              have hopenTok : recordToken (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1)) =
                  Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :=
                recordToken_openBrace (i := epAt (entryPositions bs) bs.length k)
                  (stop := epAt (entryPositions bs) bs.length k + 1) (by omega) (by omega)
              have hacc4 : (recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                  recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out).map recordToken =
                  Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                    kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc := by
                simp only [List.map_cons, hcolonTok, hkeyTok, hopenTok, hacc]
              have hcnt4 : accCount + 3 =
                  (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                    kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length := by
                simp only [List.length_cons]
                omega
              have hltV : bs.length - D bs (D bs kr.next + 1) < bs.length - epAt (entryPositions bs) bs.length k := by
                have h1 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
                have h2 : skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < kr.next := kr.consumed
                have h3 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
                have h4 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                    skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
                  skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
                change bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) <
                  bs.length - epAt (entryPositions bs) bs.length k
                omega
              have hsimV := ih (D bs (D bs kr.next + 1)) hltV
              obtain ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
                ⟨j1, S2, _r, _hreach, _hstep, hDid, _hlt, hcommaD, _hbr5D, hbrcD⟩ :=
                hsimV.value.done (k + 4) (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                  (epAt (entryPositions bs) bs.length (k + 3))
                  (recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                    recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                    recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                  (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                    kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                  (accCount + 3) pv1 hsucc34 hkrOut (by intro h; omega) hacc4 hcnt4 (by simpa [D, hkrCursor, Nat.sub_sub] using hinner)
              · have hpv1cnt : pv1.count = pv1.tokens.length := by
                  refine parseValueRev_count (ByteString.literal bs) (D bs (D bs kr.next + 1))
                    ((Limits.default.maxDepth - sp) - 1)
                    (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                      kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc) pv1 ?_
                  rw [show (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                        kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length =
                      accCount + 3 from by
                    simp only [List.length_cons]; omega]
                  simpa [D, hkrCursor, Nat.sub_sub] using hinner
                have hltT : bs.length - pv1.next < bs.length - epAt (entryPositions bs) bs.length k := by
                  have h1 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < pv1.next := pv1.consumed
                  have h2 : skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < kr.next := kr.consumed
                  have h3 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
                  have h4 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
                  have h5 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                      skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
                    skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
                  omega
                have hsimT := ih pv1.next hltT
                obtain ⟨jT, S3, hreachT, hsp3, hframe3, hstk3, hmap3, hlen3, hcur3, hout3⟩ :=
                  hsimT.members.done S2.k (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                    S2.p S2.out pv1.tokens pv1.count t (by omega) rfl hcur2 hout2 hmap2
                    hpv1cnt htail hclose
                have hS2 : (⟨S2.k, sp + 1, 0, (if sp = 0 then stk else frame :: stk), S2.p, S2.out⟩ : WSt) = S2 := by
                  cases S2
                  simp_all
                rw [hS2] at hreachT
                have ht_lt : t.next < bs.length := lt_of_byteAtB_true hclose
                have hatB : atB bs t.next = 0x7D := atB_of_byteAtB_true hclose
                have hDt : D bs t.next = t.next := D_eq_self_of_atB ht_lt hatB (by decide)
                have hcurB' : epAt (entryPositions bs) bs.length S3.k = D bs t.next := hcur3
                have hbyteClose : atB bs (epAt (entryPositions bs) bs.length S3.k) = 0x7D := by
                  rw [hcurB', hDt]; exact hatB
                have hsp3' : S3.sp ≠ 0 := by rw [hsp3]; omega
                have hstepClose1 : step Limits.default bs (entryPositions bs) xp hi bs.length
                    .afterValue ⟨S3.k, S3.sp, S3.frame, S3.stk, S3.p, S3.out⟩ =
                    .cont .closeObj ⟨S3.k + 1, S3.sp, S3.frame, S3.stk,
                      epAt (entryPositions bs) bs.length S3.k,
                      recWord 3 (epAt (entryPositions bs) bs.length S3.k) (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩ :=
                  step_afterValue_object_close Limits.default bs (entryPositions bs) xp hi
                    bs.length S3.k S3.sp S3.frame S3.stk S3.p S3.out hsp3' hframe3 hbyteClose
                have hstepClose2 : step Limits.default bs (entryPositions bs) xp hi bs.length
                    .closeObj ⟨S3.k + 1, S3.sp, S3.frame, S3.stk, epAt (entryPositions bs) bs.length S3.k,
                      recWord 3 (epAt (entryPositions bs) bs.length S3.k) (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩ =
                    .cont .afterValue ⟨S3.k + 1, S3.sp - 1, S3.stk.headD 0, S3.stk.tail,
                      epAt (entryPositions bs) bs.length S3.k, recWord 3 (epAt (entryPositions bs) bs.length S3.k) (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩ :=
                  step_closeObj Limits.default bs (entryPositions bs) xp hi bs.length (S3.k + 1)
                    S3.sp S3.frame S3.stk (epAt (entryPositions bs) bs.length S3.k)
                    (recWord 3 (epAt (entryPositions bs) bs.length S3.k) (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out) hsp3'
                have hhead : (if sp = 0 then stk else frame :: stk).headD 0 = frame := by
                  by_cases hsp0 : sp = 0
                  · subst hsp0
                    rw [ite_eq_left rfl, (hinv rfl).1, (hinv rfl).2]
                    rfl
                  · rw [ite_eq_right hsp0]; rfl
                have htail' : (if sp = 0 then stk else frame :: stk).tail = stk := by
                  by_cases hsp0 : sp = 0
                  · subst hsp0
                    rw [ite_eq_left rfl, (hinv rfl).1]
                    rfl
                  · rw [ite_eq_right hsp0]; rfl
                have hdelim : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length S3.k)) = true := by
                  rw [alignByte_eq_atB (by omega), hbyteClose]; decide
                have hsuccC := epAt_succ_of_delim bs S3.k (epAt (entryPositions bs) bs.length S3.k) rfl hdelim
                refine Or.inl ⟨1 + 1 + 1 + 1 + j1 + jT + 1 + 1,
                  ⟨S3.k + 1, S3.sp - 1, S3.stk.headD 0, S3.stk.tail,
                    epAt (entryPositions bs) bs.length S3.k,
                    recWord 3 (epAt (entryPositions bs) bs.length S3.k)
                      (epAt (entryPositions bs) bs.length S3.k + 1) :: S3.out⟩,
                  ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · have hB1 := reach_one _ _ _ _ _ _ _ _ _ hstep1'
                  have hB2 := reach_one _ _ _ _ _ _ _ _ _ hstep2
                  have hB3 := reach_one _ _ _ _ _ _ _ _ _ hkeyStep
                  have hB4 := reach_one _ _ _ _ _ _ _ _ _ hstep3
                  have hB5 := reach_trans _ _ _ _ _ hB1 hB2
                  have hB6 := reach_trans _ _ _ _ _ hB5 hB3
                  have hB7 := reach_trans _ _ _ _ _ hB6 hB4
                  have hB8 := reach_trans _ _ _ _ _ hB7 hreach
                  have hB9 := reach_trans _ _ _ _ _ hB8 hreachT
                  have hB10 := reach_trans _ _ _ _ _ hB9 (reach_one _ _ _ _ _ _ _ _ _ hstepClose1)
                  exact reach_trans _ _ _ _ _ hB10 (reach_one _ _ _ _ _ _ _ _ _ hstepClose2)
                · simp only [hsp3]
                  omega
                · simp only [hstk3, hhead]
                · simp only [hstk3, htail']
                · have hrecEq : recWord 3 (epAt (entryPositions bs) bs.length S3.k)
                      (epAt (entryPositions bs) bs.length S3.k + 1) =
                      recWord 3 t.next (t.next + 1) := by rw [hcurB', hDt]
                  simp only [List.map_cons, hrecEq, hmap3, htkpv,
                    recordToken_recWord_closeBrace (p := t.next) (by omega) (by omega)]
                · rw [hnxpv]
                  rw [hcurB', hDt] at hsuccC
                  exact hsuccC
                · rw [hnxpv]
                  have hbyteC : atB bs (D bs t.next) = 0x7D := by rw [hDt]; exact hatB
                  have hstepC : (alignCarry bs (D bs t.next + 1)).inside = false :=
                    outside_step_nonquote (by rw [hDt]; exact ht_lt)
                      (by rw [alignByte_eq_atB (by rw [hDt]; exact ht_lt), hbyteC]; decide)
                      hout3
                  exact outside_of_skipFrom (by omega) (by rw [← hDt]; exact hstepC)
              · have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) pv1.next]? ≠ some 0x2C := by
                  rw [show skipFrom (ByteString.literal bs) pv1.next = pv1.next from hDid]
                  exact not_some_of_byteAtB_false hcommaD
                have hstop := parseMembersTailRev_stop (ByteString.literal bs) pv1.next
                  ((Limits.default.maxDepth - sp) - 1) pv1.tokens pv1.count hnc t htail
                rw [hstop.2.2, show skipFrom (ByteString.literal bs) pv1.next = pv1.next from hDid] at hclose
                rw [hbrcD] at hclose
                cases hclose
          · by_cases htrue : b = 0x74
            · subst htrue
              have hbq : IsQuoteB 0x74 = false := by decide
              have hbd : IsDelimB 0x74 = false := by decide
              have hscalar : scalarAt bs (epAt (entryPositions bs) bs.length k) = true :=
                scalarAt_of_entryAt hentry
                  (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbq)
                  (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbd)
              obtain ⟨hpreL, hnxt, hcntv⟩ := parseValueRev_true_done_rec hbL hdone
              have hlenLit : ([0x74, 0x72, 0x75, 0x65] : List UInt8).length = 4 := by decide
              have hposle : epAt (entryPositions bs) bs.length k + 4 ≤ bs.length := by
                have hprefixP : HasPrefix (ByteString.literal bs) (epAt (entryPositions bs) bs.length k) (ByteString.literal [0x74, 0x72, 0x75, 0x65]) :=
                  hasPrefixB_iff.mp hpreL
                have hle := hasPrefix_le (bs := ByteString.literal bs) (i := epAt (entryPositions bs) bs.length k)
                  (p := ByteString.literal [0x74, 0x72, 0x75, 0x65]) hprefixP (by rw [literal_length]; decide)
                rw [literal_length, hlenLit, literal_length] at hle
                exact hle
              by_cases hg : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                  (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x74, 0x72, 0x75, 0x65] 0 = none
              · have hgram : neLitErr [0x74, 0x72, 0x75, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = none := by
                  rw [neLitErr_comm]; exact hg
                obtain ⟨hstep, ⟨pv', hdr, htk, hct, hnx⟩, hmap, hsucc⟩ :=
                  value_phase_true (l := Limits.default) bs (entryPositions bs) xp hi bs.length k sp
                    frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc accCount rfl rfl
                    hlen rfl hscalar hbyte hgram
                rw [hdr] at hdone
                injection hdone with hpv
                subst hpv
                have houtD : (alignCarry bs (D bs pv'.next)).inside = false := by
                  rw [hnxt]
                  have hq : ∀ t, epAt (entryPositions bs) bs.length k ≤ t → t < epAt (entryPositions bs) bs.length k + 4 →
                      isUnescapedQuote (alignCarry bs t) (alignByte bs t) = false := by
                    intro t hit hlt
                    have hne : atB bs t ≠ 0x22 :=
                      literal_byte_ne_quote (p := epAt (entryPositions bs) bs.length k) (ln := 4) (lit := [0x74, 0x72, 0x75, 0x65]) hlenLit
                        (by decide) hpreL hit (by omega)
                    have hqB : IsQuoteB (alignByte bs t) = false := by
                      rw [alignByte_eq_atB (by omega)]
                      unfold IsQuoteB
                      rw [decide_eq_false_iff_not]
                      exact hne
                    unfold isUnescapedQuote
                    rw [hqB]
                    simp
                  have hout14 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 4)).inside = false :=
                    outside_of_no_unescaped_quote (Nat.le_add_right _ _) hposle hout hq
                  exact outside_of_skipFrom hposle hout14
                refine Or.inl ⟨1, ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k,
                    recWord 7 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 4) :: out⟩, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
                · apply reach_one
                  rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                    bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                  exact hstep
                · rw [htk, ← hacc]
                  exact hmap
                · rw [hnxt]
                  exact hsucc
                · exact houtD
              · obtain ⟨ei, hei0⟩ : ∃ ei, neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x74, 0x72, 0x75, 0x65] 0 = some ei := by
                  cases h : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x74, 0x72, 0x75, 0x65] 0 with
                  | none => exact absurd h hg
                  | some ei => exact ⟨ei, rfl⟩
                have hei : neLitErr [0x74, 0x72, 0x75, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                  rw [neLitErr_comm]; exact hei0
                have hkey : keywordOf (atB bs (epAt (entryPositions bs) bs.length k)) = some ([0x74, 0x72, 0x75, 0x65], 4, 1) := by
                  rw [hbyte]; rfl
                obtain ⟨hstep, -⟩ :=
                  value_phase_literal_refusal (l := Limits.default) bs (entryPositions bs) xp
                    hi bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc
                    accCount [0x74, 0x72, 0x75, 0x65] 4 1 ei rfl rfl rfl hkey hei
                have hse : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) = scalarRunEnd bs (epAt (entryPositions bs) bs.length k) :=
                  scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs)
                    (n := bs.length) (k := k) (p := epAt (entryPositions bs) bs.length k) (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl rfl rfl hscalar
                have hbadR : neLitErr [0x74, 0x72, 0x75, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarRunEnd bs (epAt (entryPositions bs) bs.length k) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                  rw [← hse]; exact hei
                have hconst : ∀ c ∈ [0x74, 0x72, 0x75, 0x65], IsQuoteB c = false ∧ IsDelimB c = false ∧ IsSpaceB c = false := by decide
                obtain ⟨hgap, hltb, hD, hws, hcomma, hbr, hbrc⟩ :=
                  lit_divergence_boundary hi_lt (by rw [hbyte]; exact hquote) hscalar hlenLit
                    hconst hpreL hbadR
                refine Or.inr ⟨0, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadLiteral, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := literalOf bs (epAt (entryPositions bs) bs.length k + ei), count := 0 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                    ⟨k, sp, frame, stk, p, out⟩
                · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                    bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                  exact hstep
                · rw [hnxt]; exact hD
                · rw [hnxt]; exact hltb
                · rw [hnxt]; exact hcomma
                · rw [hnxt]; exact hbr
                · rw [hnxt]; exact hbrc
            · by_cases hfalse : b = 0x66
              · subst hfalse
                have hbq : IsQuoteB 0x66 = false := by decide
                have hbd : IsDelimB 0x66 = false := by decide
                have hscalar : scalarAt bs (epAt (entryPositions bs) bs.length k) = true :=
                  scalarAt_of_entryAt hentry
                    (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbq)
                    (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbd)
                obtain ⟨hpreL, hnxt, hcntv⟩ := parseValueRev_false_done_rec hbL hdone
                have hlenLit : ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8).length = 5 := by decide
                have hposle : epAt (entryPositions bs) bs.length k + 5 ≤ bs.length := by
                  have hprefixP : HasPrefix (ByteString.literal bs) (epAt (entryPositions bs) bs.length k) (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) :=
                    hasPrefixB_iff.mp hpreL
                  have hle := hasPrefix_le (bs := ByteString.literal bs) (i := epAt (entryPositions bs) bs.length k)
                    (p := ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) hprefixP (by rw [literal_length]; decide)
                  rw [literal_length, hlenLit, literal_length] at hle
                  exact hle
                by_cases hg : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x66, 0x61, 0x6C, 0x73, 0x65] 0 = none
                · have hgram : neLitErr [0x66, 0x61, 0x6C, 0x73, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = none := by
                    rw [neLitErr_comm]; exact hg
                  obtain ⟨hstep, ⟨pv', hdr, htk, hct, hnx⟩, hmap, hsucc⟩ :=
                    value_phase_false (l := Limits.default) bs (entryPositions bs) xp hi bs.length k sp
                      frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc accCount rfl rfl
                      hlen rfl hscalar hbyte hgram
                  rw [hdr] at hdone
                  injection hdone with hpv
                  subst hpv
                  have houtD : (alignCarry bs (D bs pv'.next)).inside = false := by
                    rw [hnxt]
                    have hq : ∀ t, epAt (entryPositions bs) bs.length k ≤ t → t < epAt (entryPositions bs) bs.length k + 5 →
                        isUnescapedQuote (alignCarry bs t) (alignByte bs t) = false := by
                      intro t hit hlt
                      have hne : atB bs t ≠ 0x22 :=
                        literal_byte_ne_quote (p := epAt (entryPositions bs) bs.length k) (ln := 5) (lit := [0x66, 0x61, 0x6C, 0x73, 0x65]) hlenLit
                          (by decide) hpreL hit (by omega)
                      have hqB : IsQuoteB (alignByte bs t) = false := by
                        rw [alignByte_eq_atB (by omega)]
                        unfold IsQuoteB
                        rw [decide_eq_false_iff_not]
                        exact hne
                      unfold isUnescapedQuote
                      rw [hqB]
                      simp
                    have hout14 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 5)).inside = false :=
                      outside_of_no_unescaped_quote (Nat.le_add_right _ _) hposle hout hq
                    exact outside_of_skipFrom hposle hout14
                  refine Or.inl ⟨1, ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k,
                      recWord 8 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 5) :: out⟩, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
                  · apply reach_one
                    rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                      bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                    exact hstep
                  · rw [htk, ← hacc]
                    exact hmap
                  · rw [hnxt]
                    exact hsucc
                  · exact houtD
                · obtain ⟨ei, hei0⟩ : ∃ ei, neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x66, 0x61, 0x6C, 0x73, 0x65] 0 = some ei := by
                    cases h : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x66, 0x61, 0x6C, 0x73, 0x65] 0 with
                    | none => exact absurd h hg
                    | some ei => exact ⟨ei, rfl⟩
                  have hei : neLitErr [0x66, 0x61, 0x6C, 0x73, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                    rw [neLitErr_comm]; exact hei0
                  have hkey : keywordOf (atB bs (epAt (entryPositions bs) bs.length k)) = some ([0x66, 0x61, 0x6C, 0x73, 0x65], 5, 2) := by
                    rw [hbyte]; rfl
                  obtain ⟨hstep, -⟩ :=
                    value_phase_literal_refusal (l := Limits.default) bs (entryPositions bs) xp
                      hi bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc
                      accCount [0x66, 0x61, 0x6C, 0x73, 0x65] 5 2 ei rfl rfl rfl hkey hei
                  have hse : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) = scalarRunEnd bs (epAt (entryPositions bs) bs.length k) :=
                    scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs)
                      (n := bs.length) (k := k) (p := epAt (entryPositions bs) bs.length k) (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl rfl rfl hscalar
                  have hbadR : neLitErr [0x66, 0x61, 0x6C, 0x73, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarRunEnd bs (epAt (entryPositions bs) bs.length k) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                    rw [← hse]; exact hei
                  have hconst : ∀ c ∈ [0x66, 0x61, 0x6C, 0x73, 0x65], IsQuoteB c = false ∧ IsDelimB c = false ∧ IsSpaceB c = false := by decide
                  obtain ⟨hgap, hltb, hD, hws, hcomma, hbr, hbrc⟩ :=
                    lit_divergence_boundary hi_lt (by rw [hbyte]; exact hquote) hscalar hlenLit
                      hconst hpreL hbadR
                  refine Or.inr ⟨0, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadLiteral, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := literalOf bs (epAt (entryPositions bs) bs.length k + ei), count := 0 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                      ⟨k, sp, frame, stk, p, out⟩
                  · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                      bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                    exact hstep
                  · rw [hnxt]; exact hD
                  · rw [hnxt]; exact hltb
                  · rw [hnxt]; exact hcomma
                  · rw [hnxt]; exact hbr
                  · rw [hnxt]; exact hbrc
              · by_cases hnull : b = 0x6E
                · subst hnull
                  have hbq : IsQuoteB 0x6E = false := by decide
                  have hbd : IsDelimB 0x6E = false := by decide
                  have hscalar : scalarAt bs (epAt (entryPositions bs) bs.length k) = true :=
                    scalarAt_of_entryAt hentry
                      (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbq)
                      (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbd)
                  obtain ⟨hpreL, hnxt, hcntv⟩ := parseValueRev_null_done_rec hbL hdone
                  have hlenLit : ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).length = 4 := by decide
                  have hposle : epAt (entryPositions bs) bs.length k + 4 ≤ bs.length := by
                    have hprefixP : HasPrefix (ByteString.literal bs) (epAt (entryPositions bs) bs.length k) (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) :=
                      hasPrefixB_iff.mp hpreL
                    have hle := hasPrefix_le (bs := ByteString.literal bs) (i := epAt (entryPositions bs) bs.length k)
                      (p := ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) hprefixP (by rw [literal_length]; decide)
                    rw [literal_length, hlenLit, literal_length] at hle
                    exact hle
                  by_cases hg : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x6E, 0x75, 0x6C, 0x6C] 0 = none
                  · have hgram : neLitErr [0x6E, 0x75, 0x6C, 0x6C] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = none := by
                      rw [neLitErr_comm]; exact hg
                    obtain ⟨hstep, ⟨pv', hdr, htk, hct, hnx⟩, hmap, hsucc⟩ :=
                      value_phase_null (l := Limits.default) bs (entryPositions bs) xp hi bs.length k sp
                        frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc accCount rfl rfl
                        hlen rfl hscalar hbyte hgram
                    rw [hdr] at hdone
                    injection hdone with hpv
                    subst hpv
                    have houtD : (alignCarry bs (D bs pv'.next)).inside = false := by
                      rw [hnxt]
                      have hq : ∀ t, epAt (entryPositions bs) bs.length k ≤ t → t < epAt (entryPositions bs) bs.length k + 4 →
                          isUnescapedQuote (alignCarry bs t) (alignByte bs t) = false := by
                        intro t hit hlt
                        have hne : atB bs t ≠ 0x22 :=
                          literal_byte_ne_quote (p := epAt (entryPositions bs) bs.length k) (ln := 4) (lit := [0x6E, 0x75, 0x6C, 0x6C]) hlenLit
                            (by decide) hpreL hit (by omega)
                        have hqB : IsQuoteB (alignByte bs t) = false := by
                          rw [alignByte_eq_atB (by omega)]
                          unfold IsQuoteB
                          rw [decide_eq_false_iff_not]
                          exact hne
                        unfold isUnescapedQuote
                        rw [hqB]
                        simp
                      have hout14 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 4)).inside = false :=
                        outside_of_no_unescaped_quote (Nat.le_add_right _ _) hposle hout hq
                      exact outside_of_skipFrom hposle hout14
                    refine Or.inl ⟨1, ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k,
                        recWord 6 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 4) :: out⟩, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
                    · apply reach_one
                      rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                        bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                      exact hstep
                    · rw [htk, ← hacc]
                      exact hmap
                    · rw [hnxt]
                      exact hsucc
                    · exact houtD
                  · obtain ⟨ei, hei0⟩ : ∃ ei, neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x6E, 0x75, 0x6C, 0x6C] 0 = some ei := by
                      cases h : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                          (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x6E, 0x75, 0x6C, 0x6C] 0 with
                      | none => exact absurd h hg
                      | some ei => exact ⟨ei, rfl⟩
                    have hei : neLitErr [0x6E, 0x75, 0x6C, 0x6C] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                      rw [neLitErr_comm]; exact hei0
                    have hkey : keywordOf (atB bs (epAt (entryPositions bs) bs.length k)) = some ([0x6E, 0x75, 0x6C, 0x6C], 4, 0) := by
                      rw [hbyte]; rfl
                    obtain ⟨hstep, -⟩ :=
                      value_phase_literal_refusal (l := Limits.default) bs (entryPositions bs) xp
                        hi bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc
                        accCount [0x6E, 0x75, 0x6C, 0x6C] 4 0 ei rfl rfl rfl hkey hei
                    have hse : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) = scalarRunEnd bs (epAt (entryPositions bs) bs.length k) :=
                      scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs)
                        (n := bs.length) (k := k) (p := epAt (entryPositions bs) bs.length k) (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl rfl rfl hscalar
                    have hbadR : neLitErr [0x6E, 0x75, 0x6C, 0x6C] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarRunEnd bs (epAt (entryPositions bs) bs.length k) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                      rw [← hse]; exact hei
                    have hconst : ∀ c ∈ [0x6E, 0x75, 0x6C, 0x6C], IsQuoteB c = false ∧ IsDelimB c = false ∧ IsSpaceB c = false := by decide
                    obtain ⟨hgap, hltb, hD, hws, hcomma, hbr, hbrc⟩ :=
                      lit_divergence_boundary hi_lt (by rw [hbyte]; exact hquote) hscalar hlenLit
                        hconst hpreL hbadR
                    refine Or.inr ⟨0, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadLiteral, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := literalOf bs (epAt (entryPositions bs) bs.length k + ei), count := 0 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                        ⟨k, sp, frame, stk, p, out⟩
                    · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                        bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                      exact hstep
                    · rw [hnxt]; exact hD
                    · rw [hnxt]; exact hltb
                    · rw [hnxt]; exact hcomma
                    · rw [hnxt]; exact hbr
                    · rw [hnxt]; exact hbrc
                · by_cases hnum : (b = 0x2D || IsDigitB b) = true
                  · have hnumSplit : decide (b = 0x2D) = true ∨ IsDigitB b = true := by
                      simpa only [Bool.or_eq_true] using hnum
                    have hbq : IsQuoteB b = false := by
                      rcases hnumSplit with h | h
                      · rw [decide_eq_true_eq] at h
                        rw [h]
                        decide
                      · exact isQuoteB_false_of_digit h
                    have hbd : IsDelimB b = false := by
                      rcases hnumSplit with h | h
                      · rw [decide_eq_true_eq] at h
                        rw [h]
                        decide
                      · exact isDelimB_false_of_digit h
                    have hscalar : scalarAt bs (epAt (entryPositions bs) bs.length k) = true :=
                      scalarAt_of_entryAt hentry
                        (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbq)
                        (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbd)
                    have hnotQuote : atB bs (epAt (entryPositions bs) bs.length k) ≠ 0x22 := by
                      rw [hbyte]; exact hquote
                    have hclass : (atB bs (epAt (entryPositions bs) bs.length k) = 0x2D ||
                        IsDigitB (atB bs (epAt (entryPositions bs) bs.length k))) = true := by
                      rw [hbyte]; exact hnum
                    obtain ⟨stop, hscan⟩ :=
                      parseValueRev_number_done_scan (b := b) hbL hnum hdone
                    have hse : scalarEnd bs (epAt (entryPositions bs) bs.length k)
                        (epAt (entryPositions bs) bs.length (k + 1)) =
                        scalarRunEnd bs (epAt (entryPositions bs) bs.length k) :=
                      scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs)
                        (n := bs.length) (k := k) (p := epAt (entryPositions bs) bs.length k)
                        (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl rfl rfl hscalar
                    by_cases hgram : numGrammar ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k)
                          (epAt (entryPositions bs) bs.length (k + 1)) -
                          epAt (entryPositions bs) bs.length k)) = none
                    · have hleaf : NumLeaf bs (epAt (entryPositions bs) bs.length k)
                          (epAt (entryPositions bs) bs.length (k + 1)) :=
                        numLeaf_of_number_start (bs := bs) (ep := entryPositions bs)
                          (n := bs.length) (k := k) (p := epAt (entryPositions bs) bs.length k)
                          (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl rfl rfl
                          hi_lt hclass hscalar hgram
                      obtain ⟨hstep, ⟨pv', hdr, htk, hct, hnx⟩, hmap, hsucc⟩ :=
                        value_phase_number (l := Limits.default) bs (entryPositions bs) xp hi
                          bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k)
                          (Limits.default.maxDepth - sp) acc accCount stop rfl rfl hlen rfl
                          hscalar hclass hleaf hscan
                      rw [hdr] at hdone
                      injection hdone with hpv
                      subst hpv
                      have hstopEq : stop = scalarRunEnd bs (epAt (entryPositions bs) bs.length k) :=
                        hleaf.span stop hscan
                      have houtD : (alignCarry bs (D bs pv'.next)).inside = false := by
                        rw [hnx, hstopEq]
                        exact outside_of_scalarRunEnd hi_lt hout
                      refine Or.inl ⟨1, ⟨k + 1, sp, frame, stk,
                          epAt (entryPositions bs) bs.length k,
                          recWord 9 (epAt (entryPositions bs) bs.length k) stop :: out⟩,
                        ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
                      · apply reach_one
                        rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                          bs.length k sp frame stk p
                          (epAt (entryPositions bs) bs.length k) out]
                        exact hstep
                      · rw [htk, ← hacc]
                        exact hmap
                      · rw [hnx]
                        exact hsucc
                      · exact houtD
                    · obtain ⟨ei, hei⟩ : ∃ ei, numGrammar ((bs.drop
                          (epAt (entryPositions bs) bs.length k)).take
                          (scalarEnd bs (epAt (entryPositions bs) bs.length k)
                            (epAt (entryPositions bs) bs.length (k + 1)) -
                            epAt (entryPositions bs) bs.length k)) = some ei := by
                        cases h : numGrammar ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                            (scalarEnd bs (epAt (entryPositions bs) bs.length k)
                              (epAt (entryPositions bs) bs.length (k + 1)) -
                              epAt (entryPositions bs) bs.length k)) with
                        | none => exact absurd h hgram
                        | some ei => exact ⟨ei, rfl⟩
                      obtain ⟨hstep, ⟨pv', hdr, htk, hct, hnx⟩⟩ :=
                        value_phase_number_grammar_refusal (l := Limits.default) bs
                          (entryPositions bs) xp hi bs.length k sp frame stk out
                          (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp)
                          acc accCount stop ei rfl hclass hscan hei
                      rw [hdr] at hdone
                      injection hdone with hpv
                      subst hpv
                      have hgramR : numGrammar ((bs.drop
                          (epAt (entryPositions bs) bs.length k)).take
                          (scalarRunEnd bs (epAt (entryPositions bs) bs.length k) -
                            epAt (entryPositions bs) bs.length k)) = some ei := by
                        rw [← hse]; exact hei
                      have hrunLt := numScan_stop_lt_scalarRunEnd hi_lt hnotQuote hscalar
                        hscan hgramR
                      obtain ⟨hltb, hD, hws, hcomma, hbr, hbrc⟩ :=
                        number_divergence_boundary hscan hrunLt
                      refine Or.inr ⟨0, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadNumber, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := 0, count := 0 }, ?_, ?_, ?_, ?_, ?_,
                        ?_, ?_⟩
                      · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                          ⟨k, sp, frame, stk, p, out⟩
                      · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                          bs.length k sp frame stk p
                          (epAt (entryPositions bs) bs.length k) out]
                        exact hstep
                      · rw [hnx]; exact hD
                      · rw [hnx]; exact hltb
                      · rw [hnx]; exact hcomma
                      · rw [hnx]; exact hbr
                      · rw [hnx]; exact hbrc
                  · -- unexpected byte
                    have hkw : keywordOf b = none := by
                      unfold keywordOf
                      rw [if_neg htrue, if_neg hfalse, if_neg hnull]
                    have hbrace' : b ≠ 0x7B := hbrace
                    have hbracket' : b ≠ 0x5B := hbracket
                    obtain ⟨hstep, hfailEq⟩ :=
                      value_phase_unexpected (l := Limits.default) bs (entryPositions bs) xp hi
                        bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k)
                        (Limits.default.maxDepth - sp) acc accCount b rfl rfl rfl hbL hbrace'
                        hbracket' hquote hkw (by simpa using hnum)
                    rw [hfailEq] at hdone
                    cases hdone
    · have hge : bs.length ≤ epAt (entryPositions bs) bs.length k := Nat.le_of_not_lt hi_lt
      have hnone : (ByteString.literal bs)[epAt (entryPositions bs) bs.length k]? = none := by
        rw [literal_getElem?_eq]
        exact List.getElem?_eq_none hge
      have hfailEq : parseValueRev (ByteString.literal bs)
          (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc accCount =
          .fail (.invalid (.unexpectedEnd (epAt (entryPositions bs) bs.length k))) :=
        parseValueRev_unexpectedEnd hnone
      rw [hfailEq] at hdone
      cases hdone
  · rintro k sp frame stk p out acc accCount e hp hout hinv hacc hcnt hfail
    subst i
    by_cases hi_lt : epAt (entryPositions bs) bs.length k < bs.length
    · obtain ⟨b, hb⟩ : ∃ b : UInt8, bs[epAt (entryPositions bs) bs.length k]? = some b :=
        ⟨_, List.getElem?_eq_getElem hi_lt⟩
      have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = b := atB_eq_of_getElem? hb
      have hbL : (ByteString.literal bs)[epAt (entryPositions bs) bs.length k]? = some b := by
        rw [literal_getElem?_eq]; exact hb
      have hentry : entryAt bs (epAt (entryPositions bs) bs.length k) = true :=
        entryAt_of_epAt rfl hi_lt
      by_cases hquote : b = 0x22
      · subst hquote
        obtain ⟨hstep, hstrEq⟩ :=
          value_phase_string (l := Limits.default) bs (entryPositions bs) xp hi bs.length k sp
            frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp)
            acc accCount rfl rfl rfl hbyte
        rw [hstrEq] at hfail
        have hsim := stringSim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8
        obtain ⟨r, hstepHalt⟩ :=
          hsim.fail k sp frame stk (epAt (entryPositions bs) bs.length k) out acc accCount e
            rfl hentry hbyte hout hfail
        refine ⟨1, .stringValue, ⟨k + 1, sp, frame, stk,
          epAt (entryPositions bs) bs.length k, out⟩, r, ?_, hstepHalt⟩
        apply reach_one
        rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
          k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
        exact hstep
      · by_cases hbracket : b = 0x5B
        · subst hbracket
          by_cases hdepthZero : Limits.default.maxDepth - sp = 0
          · -- the reference refuses at its depth bound; so does the walk
            have hdepthLimit : depthLimit Limits.default ≤ sp := by
              have h1 : depthLimit Limits.default = 128 := depthLimit_default
              have h2 : Limits.default.maxDepth = 128 := maxDepth_default
              omega
            obtain ⟨hstepD, -⟩ :=
              value_phase_depth_bracket Limits.default bs (entryPositions bs) xp hi bs.length
                k sp frame stk out (epAt (entryPositions bs) bs.length k)
                (Limits.default.maxDepth - sp) acc accCount rfl rfl rfl hbyte hdepthLimit hdepthZero
            refine ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩,
              { status := statusDepthExceeded, reason := 0,
                offset := epAt (entryPositions bs) bs.length k },
              reach_zero bs (entryPositions bs) xp hi bs.length .value
                ⟨k, sp, frame, stk, p, out⟩, ?_⟩
            rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
              k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
            exact hstepD
          · have hdepthRef : Limits.default.maxDepth - sp ≠ 0 := hdepthZero
            have hdepth : sp < depthLimit Limits.default := by
              rw [depthLimit_default]
              exact depthOf_lt_of_ne_zero hdepthRef
            have hdepthSucc : Limits.default.maxDepth - (sp + 1) =
                (Limits.default.maxDepth - sp) - 1 := by
              rw [maxDepth_default]
              omega
            obtain ⟨hstep1, hmap1, hsucc⟩ :=
              value_phase_open_bracket (l := Limits.default) bs (entryPositions bs) xp hi bs.length
                k sp frame stk out (epAt (entryPositions bs) bs.length k) rfl rfl hlen rfl hbyte hdepth
            have houtE1 : (alignCarry bs (D bs (epAt (entryPositions bs) bs.length k + 1))).inside = false := by
              have h1 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
                outside_step_delim hi_lt hbyte (by decide) hout
              exact outside_of_skipFrom (by omega) h1
            have hnotCloseRef : ByteAtB (ByteString.literal bs)
                (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x5D = false := by
              by_cases hc : ByteAtB (ByteString.literal bs)
                  (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x5D = true
              · exfalso
                obtain ⟨pv0, hdone0, -, -, -⟩ :=
                  parseValueRev_openBracket_done hbL hdepthRef hc
                rw [hdone0] at hfail
                cases hfail
              · cases hb' : ByteAtB (ByteString.literal bs)
                    (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x5D with
                | false => rfl
                | true => exact absurd hb' hc
            have hnotClose : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) ≠ 0x5D := by
              intro h5
              have hltD : D bs (epAt (entryPositions bs) bs.length k + 1) < bs.length :=
                atB_lt_of_ne_zero (by rw [h5]; decide)
              have hget := literal_getElem?_atB (bs := bs)
                (i := D bs (epAt (entryPositions bs) bs.length k + 1)) hltD
              rw [h5] at hget
              have htrue : ByteAtB (ByteString.literal bs)
                  (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x5D = true := by
                rw [byteAtB_eq_true_iff]
                exact hget
              rw [htrue] at hnotCloseRef
              cases hnotCloseRef
            have hstep1' : step Limits.default bs (entryPositions bs) xp hi bs.length .value
                ⟨k, sp, frame, stk, p, out⟩ =
                .cont .arrFirst ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
                  epAt (entryPositions bs) bs.length k,
                  recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
              rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
                k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
              exact hstep1
            have hlt1 : bs.length - D bs (epAt (entryPositions bs) bs.length k + 1) <
                bs.length - epAt (entryPositions bs) bs.length k := by
              have h1 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
              have h2 := skipFrom_le_length (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
                (by rw [literal_length]; omega)
              change bs.length - skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) <
                bs.length - epAt (entryPositions bs) bs.length k
              omega
            have hreach2 : Reach bs (entryPositions bs) xp hi bs.length 1 .arrFirst
                ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
                  epAt (entryPositions bs) bs.length k,
                  recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
                .value ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
                  D bs (epAt (entryPositions bs) bs.length k + 1),
                  recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
              apply reach_one
              have h := step_arrFirst_value Limits.default bs (entryPositions bs) xp hi bs.length
                (k + 1) (sp + 1) 1 (if sp = 0 then stk else frame :: stk)
                (epAt (entryPositions bs) bs.length k)
                (recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                (by rw [hsucc]; exact hnotClose)
              rw [hsucc] at h
              exact h
            rcases parseValueRev_array_fail_inv (bsL := ByteString.literal bs)
                (i := epAt (entryPositions bs) bs.length k)
                (depth := Limits.default.maxDepth - sp) (acc := acc) (accCount := accCount)
                (e := e) hbL hdepthRef hfail with
              hinnerFail | ⟨pv1, hinner, htailOr⟩
            · have hsim1 := ih (D bs (epAt (entryPositions bs) bs.length k + 1)) hlt1
              obtain ⟨j1, ph1, S2, r1, hreachV, hstepHalt⟩ :=
                hsim1.value.fail (k + 1) (sp + 1) 1 (if sp = 0 then stk else frame :: stk)
                  (D bs (epAt (entryPositions bs) bs.length k + 1))
                  (recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                  (Token.punct Punct.openBracket
                    ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                  (accCount + 1) e hsucc houtE1 (by intro h; omega)
                  (by rw [hmap1, hacc])
                  (by rw [List.length_cons]; omega)
                  (by
                    rw [hdepthSucc]
                    exact hinnerFail)
              refine ⟨1 + 1 + j1, ph1, S2, r1, ?_, hstepHalt⟩
              exact reach_trans _ _ _ _ _
                (reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstep1') hreach2) hreachV
            · have hpv1count : pv1.count = pv1.tokens.length := by
                refine parseValueRev_count (ByteString.literal bs)
                  (D bs (epAt (entryPositions bs) bs.length k + 1))
                  ((Limits.default.maxDepth - sp) - 1)
                  (Token.punct Punct.openBracket
                    ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc) pv1 ?_
                rw [List.length_cons, ← hcnt]
                exact hinner
              have hsimV := ih (D bs (epAt (entryPositions bs) bs.length k + 1)) hlt1
              have hreachSteps : Reach bs (entryPositions bs) xp hi bs.length (1 + 1) .value
                  ⟨k, sp, frame, stk, p, out⟩ .value
                  ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
                    D bs (epAt (entryPositions bs) bs.length k + 1),
                    recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
                reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstep1') hreach2
              rcases hsimV.value.done (k + 1) (sp + 1) 1 (if sp = 0 then stk else frame :: stk)
                  (D bs (epAt (entryPositions bs) bs.length k + 1))
                  (recWord 0 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                  (Token.punct Punct.openBracket
                    ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                  (accCount + 1) pv1 hsucc houtE1 (by intro h; omega)
                  (by rw [hmap1, hacc]) (by rw [List.length_cons]; omega)
                  (by rw [hdepthSucc]; exact hinner) with
                ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
                ⟨j1, S2, r0, hreach, hstep0, -, -, -, -, -⟩
              · have hltT : bs.length - pv1.next < bs.length - epAt (entryPositions bs) bs.length k := by
                  have h1 : skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < pv1.next := pv1.consumed
                  have h2 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
                  omega
                have hsimT := ih pv1.next hltT
                rcases htailOr with htailFail | ⟨t, htail, he⟩
                · obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
                    hsimT.elems.fail S2.k (sp + 1) 1 (if sp = 0 then stk else frame :: stk)
                      S2.p S2.out pv1.tokens pv1.count e (by omega) rfl hcur2 hout2 hmap2
                      hpv1count (by rw [hdepthSucc]; exact htailFail)
                  rw [← hsp2, ← hframe2, ← hstk2] at hreachT
                  refine ⟨1 + 1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
                  exact reach_trans _ _ _ _ _
                    (reach_trans _ _ _ _ _ hreachSteps hreach) hreachT
                · have hcloseFalse : ByteAtB (ByteString.literal bs) t.next 0x5D = false := by
                    by_cases hc : ByteAtB (ByteString.literal bs) t.next 0x5D = true
                    · exfalso
                      obtain ⟨pv0, hdone0, -, -, -⟩ :=
                        parseValueRev_array_nonempty_done hbL hdepthRef hinner htail hc hnotCloseRef
                      rw [hdone0] at hfail
                      cases hfail
                    · cases hb' : ByteAtB (ByteString.literal bs) t.next 0x5D with
                      | false => rfl
                      | true => exact absurd hb' hc
                  obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
                    hsimT.elems.doneHalt S2.k (sp + 1) 1 (if sp = 0 then stk else frame :: stk)
                      S2.p S2.out pv1.tokens pv1.count t (by omega) rfl hcur2 hout2 hmap2
                      hpv1count (by rw [hdepthSucc]; exact htail) hcloseFalse
                  rw [← hsp2, ← hframe2, ← hstk2] at hreachT
                  refine ⟨1 + 1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
                  exact reach_trans _ _ _ _ _
                    (reach_trans _ _ _ _ _ hreachSteps hreach) hreachT
              · refine ⟨1 + 1 + j1, .value, S2, r0, ?_, hstep0⟩
                exact reach_trans _ _ _ _ _ hreachSteps hreach
        · by_cases hbrace : b = 0x7B
          · subst hbrace
            by_cases hdepthZero : Limits.default.maxDepth - sp = 0
            · have hdepthLimit : depthLimit Limits.default ≤ sp := by
                have h1 : depthLimit Limits.default = 128 := depthLimit_default
                have h2 : Limits.default.maxDepth = 128 := maxDepth_default
                omega
              obtain ⟨hstepD, -⟩ :=
                value_phase_depth_brace Limits.default bs (entryPositions bs) xp hi bs.length
                  k sp frame stk out (epAt (entryPositions bs) bs.length k)
                  (Limits.default.maxDepth - sp) acc accCount rfl rfl rfl hbyte hdepthLimit hdepthZero
              refine ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩,
                { status := statusDepthExceeded, reason := 0,
                  offset := epAt (entryPositions bs) bs.length k },
                reach_zero bs (entryPositions bs) xp hi bs.length .value
                  ⟨k, sp, frame, stk, p, out⟩, ?_⟩
              rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
                k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
              exact hstepD
            · have hdepthRef : Limits.default.maxDepth - sp ≠ 0 := hdepthZero
              have hdepth : sp < depthLimit Limits.default := by
                rw [depthLimit_default]
                exact depthOf_lt_of_ne_zero hdepthRef
              have hdepthSucc : Limits.default.maxDepth - (sp + 1) =
                  (Limits.default.maxDepth - sp) - 1 := by
                rw [maxDepth_default]
                omega
              obtain ⟨hstep1, hmap1, hsucc⟩ :=
                value_phase_open_brace (l := Limits.default) bs (entryPositions bs) xp hi bs.length
                  k sp frame stk out (epAt (entryPositions bs) bs.length k) rfl rfl hlen rfl hbyte hdepth
              have houtE1 : (alignCarry bs (D bs (epAt (entryPositions bs) bs.length k + 1))).inside = false := by
                have h1 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
                  outside_step_delim hi_lt hbyte (by decide) hout
                exact outside_of_skipFrom (by omega) h1
              have hnotCloseRef : ByteAtB (ByteString.literal bs)
                  (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x7D = false := by
                by_cases hc : ByteAtB (ByteString.literal bs)
                    (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x7D = true
                · exfalso
                  obtain ⟨pv0, hdone0, -, -, -⟩ :=
                    parseValueRev_openBrace_done hbL hdepthRef hc
                  rw [hdone0] at hfail
                  cases hfail
                · cases hb' : ByteAtB (ByteString.literal bs)
                      (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x7D with
                  | false => rfl
                  | true => exact absurd hb' hc
              have hnotClose : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) ≠ 0x7D := by
                intro h7
                have hltD : D bs (epAt (entryPositions bs) bs.length k + 1) < bs.length :=
                  atB_lt_of_ne_zero (by rw [h7]; decide)
                have hget := literal_getElem?_atB (bs := bs)
                  (i := D bs (epAt (entryPositions bs) bs.length k + 1)) hltD
                rw [h7] at hget
                have htrue : ByteAtB (ByteString.literal bs)
                    (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x7D = true := by
                  rw [byteAtB_eq_true_iff]
                  exact hget
                rw [htrue] at hnotCloseRef
                cases hnotCloseRef
              have hstep1' : step Limits.default bs (entryPositions bs) xp hi bs.length .value
                  ⟨k, sp, frame, stk, p, out⟩ =
                  .cont .objFirst ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                    epAt (entryPositions bs) bs.length k,
                    recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
                rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
                  k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                exact hstep1
              rcases parseValueRev_object_fail_inv (bsL := ByteString.literal bs)
                  (i := epAt (entryPositions bs) bs.length k)
                  (depth := Limits.default.maxDepth - sp) (acc := acc) (accCount := accCount)
                  (e := e) hbL hdepthRef hfail with
                hkeyFail | ⟨kr, hkey, hcase⟩
              · by_cases hq : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = 0x22
                · have hnotClose7D : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) ≠ 0x7D := by
                    rw [hq]; decide
                  have hstep2 : step Limits.default bs (entryPositions bs) xp hi bs.length .objFirst
                      ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                        epAt (entryPositions bs) bs.length k,
                        recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
                      .cont .keyBody ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                        D bs (epAt (entryPositions bs) bs.length k + 1),
                        recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
                    have h := step_objFirst_key Limits.default bs (entryPositions bs) xp hi bs.length (k + 1)
                      (sp + 1) 0 (if sp = 0 then stk else frame :: stk) (epAt (entryPositions bs) bs.length k)
                      (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                      (by rw [hsucc]; exact hnotClose7D) (by rw [hsucc]; exact hq)
                    rw [hsucc] at h
                    simpa using h
                  obtain ⟨r1, hstepHalt⟩ :=
                    (keySim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8).fail
                      (k + 1) (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                      (D bs (epAt (entryPositions bs) bs.length k + 1))
                      (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                      e hsucc (entryAt_of_epAt hsucc (atB_lt_of_ne_zero (by rw [hq]; decide)))
                      hq houtE1 hkeyFail
                  refine ⟨1 + 1, .keyBody, ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                    D bs (epAt (entryPositions bs) bs.length k + 1),
                    recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩,
                    r1, ?_, hstepHalt⟩
                  exact reach_trans _ _ _ _ _
                    (reach_one _ _ _ _ _ _ _ _ _ hstep1') (reach_one _ _ _ _ _ _ _ _ _ hstep2)
                · by_cases hc7 : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = 0x7D
                  · exfalso
                    have hlt7 : D bs (epAt (entryPositions bs) bs.length k + 1) < bs.length :=
                      atB_lt_of_ne_zero (by rw [hc7]; decide)
                    have hget7 := literal_getElem?_atB (bs := bs)
                      (i := D bs (epAt (entryPositions bs) bs.length k + 1)) hlt7
                    rw [hc7] at hget7
                    have hc7Ref : ByteAtB (ByteString.literal bs)
                        (skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)) 0x7D = true := by
                      rw [byteAtB_eq_true_iff]
                      exact hget7
                    obtain ⟨pv0, hdone0, -, -, -⟩ :=
                      parseValueRev_openBrace_done hbL hdepthRef hc7Ref
                    rw [hdone0] at hfail
                    cases hfail
                  · have hstep2halt : step Limits.default bs (entryPositions bs) xp hi bs.length .objFirst
                        ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                          epAt (entryPositions bs) bs.length k,
                          recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
                        .halt (.refused { status := statusInvalid, reason := rUnexpectedByte, offset := D bs (epAt (entryPositions bs) bs.length k + 1), found := (atB bs (D bs (epAt (entryPositions bs) bs.length k + 1))).toNat }) := by
                      simp [step, refAt, hsucc, hc7, hq]
                      all_goals (intro h; exact absurd h (by decide))
                    refine ⟨1, .objFirst, ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                      epAt (entryPositions bs) bs.length k,
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩,
                      { status := statusInvalid, reason := rUnexpectedByte, offset := D bs (epAt (entryPositions bs) bs.length k + 1), found := (atB bs (D bs (epAt (entryPositions bs) bs.length k + 1))).toNat },
                      reach_one _ _ _ _ _ _ _ _ _ hstep1', hstep2halt⟩
              · have hquote : (ByteString.literal bs)[D bs (epAt (entryPositions bs) bs.length k + 1)]? = some 0x22 :=
                  parseKeyRev_done_quote hkey
                have hquoteL : bs[D bs (epAt (entryPositions bs) bs.length k + 1)]? = some 0x22 := by
                  rwa [literal_getElem?_eq] at hquote
                have hatBq : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = 0x22 :=
                  atB_eq_of_getElem? hquoteL
                have hnotClose7D : atB bs (D bs (epAt (entryPositions bs) bs.length k + 1)) ≠ 0x7D := by
                  rw [hatBq]; decide
                have hstep2 : step Limits.default bs (entryPositions bs) xp hi bs.length .objFirst
                    ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                      epAt (entryPositions bs) bs.length k,
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
                    .cont .keyBody ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                      D bs (epAt (entryPositions bs) bs.length k + 1),
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
                  have h := step_objFirst_key Limits.default bs (entryPositions bs) xp hi bs.length (k + 1)
                    (sp + 1) 0 (if sp = 0 then stk else frame :: stk) (epAt (entryPositions bs) bs.length k)
                    (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                    (by rw [hsucc]; exact hnotClose7D) (by rw [hsucc]; exact hatBq)
                  rw [hsucc] at h
                  simpa using h
                have hstep2reach : Reach bs (entryPositions bs) xp hi bs.length 1 .objFirst
                    ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                      epAt (entryPositions bs) bs.length k,
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
                    .keyBody ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                      D bs (epAt (entryPositions bs) bs.length k + 1),
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
                  reach_one _ _ _ _ _ _ _ _ _ hstep2
                have hltK : D bs (epAt (entryPositions bs) bs.length k + 1) < bs.length :=
                  atB_lt_of_ne_zero (by rw [hatBq]; decide)
                have htryK : entryAt bs (D bs (epAt (entryPositions bs) bs.length k + 1)) = true :=
                  entryAt_of_epAt hsucc hltK
                obtain ⟨cs, stop, hscan, htok, hnx⟩ := parseKeyRev_done_inv hkey
                have hnextK : epAt (entryPositions bs) bs.length (k + 2) < bs.length :=
                  quote_next_lt_of_scan hsucc htryK hatBq houtE1 hscan
                by_cases hcolon : ByteAtB (ByteString.literal bs)
                    (skipFrom (ByteString.literal bs) kr.next) 0x3A = true
                · obtain ⟨hkeyStep, hkrTok, _, hkrCursor, hkrOut⟩ :=
                    (keySim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8).done
                      (k + 1) (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                      (D bs (epAt (entryPositions bs) bs.length k + 1))
                      (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                      kr hsucc htryK hatBq houtE1 hnextK hkey hcolon
                  have hcolonAtB : atB bs (epAt (entryPositions bs) bs.length (k + 3)) = 0x3A := by
                    rw [hkrCursor]
                    exact atB_of_byteAtB_true hcolon
                  have hcolonLt : epAt (entryPositions bs) bs.length (k + 3) < bs.length := by
                    rw [hkrCursor]
                    exact lt_of_byteAtB_true hcolon
                  have hdelimColon : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length (k + 3))) = true := by
                    rw [alignByte_eq_atB hcolonLt, hcolonAtB]; decide
                  have hstep3 := step_expectColon Limits.default bs (entryPositions bs) xp hi bs.length
                    (k + 3) (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                    (D bs (epAt (entryPositions bs) bs.length k + 1))
                    (recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                    hcolonAtB
                  have hsucc34 := epAt_succ_of_delim bs (k + 3) (epAt (entryPositions bs) bs.length (k + 3)) rfl hdelimColon
                  rw [hkrCursor] at hsucc34
                  have hkeyTok : recordToken (recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1)) = kr.token := by
                    rw [hkrTok]
                    exact recordToken_recWord_string (by omega) (by omega)
                  have hcolonTok : recordToken (recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1)) =
                      Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ :=
                    recordToken_recWord_colon (by omega) (by omega)
                  have hopenTok : recordToken (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1)) =
                      Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :=
                    recordToken_openBrace (i := epAt (entryPositions bs) bs.length k)
                      (stop := epAt (entryPositions bs) bs.length k + 1) (by omega) (by omega)
                  have hacc4 : (recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                      recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                      recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out).map recordToken =
                      Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                        kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc := by
                    simp only [List.map_cons, hcolonTok, hkeyTok, hopenTok, hacc]
                  have hcnt4 : accCount + 3 =
                      (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                        kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length := by
                    simp only [List.length_cons]
                    omega
                  have hltV : bs.length - D bs (D bs kr.next + 1) <
                      bs.length - epAt (entryPositions bs) bs.length k := by
                    have h1 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
                    have h2 : skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < kr.next := kr.consumed
                    have h3 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
                    have h4 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                        skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
                      skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
                    change bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) <
                      bs.length - epAt (entryPositions bs) bs.length k
                    omega
                  have hsimV := ih (D bs (D bs kr.next + 1)) hltV
                  have rv1 := reach_one _ _ _ _ _ _ _ _ _ hstep1'
                  have rv2 := reach_trans _ _ _ _ _ rv1 hstep2reach
                  have rv3 := reach_trans _ _ _ _ _ rv2 (reach_one _ _ _ _ _ _ _ _ _ hkeyStep)
                  have rv4 := reach_trans _ _ _ _ _ rv3 (reach_one _ _ _ _ _ _ _ _ _ hstep3)
                  rcases hcase with ⟨hcolonFalse, he⟩ | hinnerFail | ⟨pv1, hinner, htailOr⟩
                  · rw [hcolon] at hcolonFalse
                    cases hcolonFalse
                  · obtain ⟨j1, ph1, S2, r1, hreach, hstepHalt⟩ :=
                      hsimV.value.fail (k + 4) (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                        (epAt (entryPositions bs) bs.length (k + 3))
                        (recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                          recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                          recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                        (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                          kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                        (accCount + 3) e hsucc34 hkrOut (by intro h; omega) hacc4 hcnt4
                        (by rw [hdepthSucc]; simpa [D, hkrCursor, Nat.sub_sub] using hinnerFail)
                    refine ⟨1 + 1 + 1 + 1 + j1, ph1, S2, r1, ?_, hstepHalt⟩
                    exact reach_trans _ _ _ _ _ rv4 hreach
                  · obtain ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
                      ⟨j1, S2, r0, hreach, hstep0, -, -, -, -, -⟩ :=
                      hsimV.value.done (k + 4) (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                        (epAt (entryPositions bs) bs.length (k + 3))
                        (recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                          recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                          recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                        (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                          kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                        (accCount + 3) pv1 hsucc34 hkrOut (by intro h; omega) hacc4 hcnt4
                        (by rw [hdepthSucc]; simpa [D, hkrCursor, Nat.sub_sub] using hinner)
                    · have hpv1cnt : pv1.count = pv1.tokens.length := by
                        refine parseValueRev_count (ByteString.literal bs) (D bs (D bs kr.next + 1))
                          ((Limits.default.maxDepth - sp) - 1)
                          (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                            kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc) pv1 ?_
                        rw [show (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3), epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                              kr.token :: Token.punct Punct.openBrace ⟨epAt (entryPositions bs) bs.length k, epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length =
                            accCount + 3 from by
                          simp only [List.length_cons]; omega]
                        simpa [D, hkrCursor, Nat.sub_sub] using hinner
                      have hltT : bs.length - pv1.next < bs.length - epAt (entryPositions bs) bs.length k := by
                        have h1 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < pv1.next := pv1.consumed
                        have h2 : skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1) < kr.next := kr.consumed
                        have h3 := skipFrom_ge (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1)
                        have h4 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
                        have h5 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                            skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
                          skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
                        omega
                      have hsimT := ih pv1.next hltT
                      rcases htailOr with htailFail | ⟨t, htail, he⟩
                      · obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
                          hsimT.members.fail S2.k S2.sp S2.frame S2.stk S2.p S2.out
                            pv1.tokens pv1.count e (by rw [hsp2]; omega) hframe2 hcur2 hout2 hmap2
                            hpv1cnt (by rw [hsp2, hdepthSucc]; exact htailFail)
                        have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
                          cases S2
                          rfl
                        rw [hS2] at hreachT
                        refine ⟨1 + 1 + 1 + 1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
                        exact reach_trans _ _ _ _ _ (reach_trans _ _ _ _ _ rv4 hreach) hreachT
                      · have hcloseFalse : ByteAtB (ByteString.literal bs) t.next 0x7D = false := by
                          by_cases hc : ByteAtB (ByteString.literal bs) t.next 0x7D = true
                          · exfalso
                            obtain ⟨pv0, hdone0, -, -, -⟩ :=
                              parseValueRev_object_nonempty_done hbL hdepthRef hkey hcolon hinner htail hc hnotCloseRef
                            rw [hdone0] at hfail
                            cases hfail
                          · cases hb' : ByteAtB (ByteString.literal bs) t.next 0x7D with
                            | false => rfl
                            | true => exact absurd hb' hc
                        obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
                          hsimT.members.doneHalt S2.k S2.sp S2.frame S2.stk S2.p S2.out
                            pv1.tokens pv1.count t (by rw [hsp2]; omega) hframe2 hcur2 hout2 hmap2
                            hpv1cnt (by rw [hsp2, hdepthSucc]; exact htail) hcloseFalse
                        have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
                          cases S2
                          rfl
                        rw [hS2] at hreachT
                        refine ⟨1 + 1 + 1 + 1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
                        exact reach_trans _ _ _ _ _ (reach_trans _ _ _ _ _ rv4 hreach) hreachT
                    · refine ⟨1 + 1 + 1 + 1 + j1, .value, S2, r0, ?_, hstep0⟩
                      exact reach_trans _ _ _ _ _ rv4 hreach
                · have hstop := scanStop_eq_epAt_succ hsucc htryK hatBq houtE1 hnextK hscan
                  obtain ⟨hpq, hqins, hqbyte, hqentry, hunescq, hodd, hnoentry, hopen, hout1⟩ :=
                    quoteClose_facts hsucc htryK hatBq houtE1 hnextK
                  have hwalk : walkBody bs xp hi (D bs (epAt (entryPositions bs) bs.length k + 1))
                      (epAt (entryPositions bs) bs.length (k + 2)) = .ok () :=
                    (walkBody_iff_scanCharsEnd bs xp hi (D bs (epAt (entryPositions bs) bs.length k + 1))
                      (epAt (entryPositions bs) bs.length (k + 2)) hpq hnextK hopen houtE1 hqbyte hnoentry
                      hxp hhi hutf8).mp ⟨cs, stop, hscan, hstop⟩
                  obtain ⟨hkeyStep', -, -, hcurKB⟩ :=
                    step_keyBody_ok Limits.default bs (entryPositions bs) xp hi bs.length (k + 1)
                      (sp + 1) 0 (if sp = 0 then stk else frame :: stk)
                      (D bs (epAt (entryPositions bs) bs.length k + 1))
                      (recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
                      rfl rfl hlen hsucc htryK hatBq houtE1 hnextK hxp hhi hutf8 hwalk
                  have hkrCursor : epAt (entryPositions bs) bs.length (k + 3) = D bs kr.next := by
                    rw [hcurKB, ← hstop, ← hnx]
                  have hcolonFalseB : ByteAtB (ByteString.literal bs)
                      (skipFrom (ByteString.literal bs) kr.next) 0x3A = false := by
                    cases hb : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next) 0x3A with
                    | false => rfl
                    | true => exact absurd hb hcolon
                  have hcolonFalseAtB : atB bs (D bs kr.next) ≠ 0x3A := by
                    intro h3
                    have hsome : (ByteString.literal bs)[skipFrom (ByteString.literal bs) kr.next]? = some 0x3A := by
                      rw [literal_getElem?_eq]
                      exact getElem?_eq_some_of_atB_eq h3 (by decide)
                    exact not_some_of_byteAtB_false hcolonFalseB hsome
                  have hstepCH : step Limits.default bs (entryPositions bs) xp hi bs.length .expectColon
                      ⟨k + 3, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
                        D bs (epAt (entryPositions bs) bs.length k + 1),
                        recWord 10 (D bs (epAt (entryPositions bs) bs.length k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                          recWord 2 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
                      .halt (.refused { status := statusInvalid, reason := rExpectedColon, offset := D bs kr.next }) := by
                    simp [step, refAt, hkrCursor, hcolonFalseAtB]
                    refine ⟨?_, ?_⟩ <;> (intro h; exact absurd h (by decide))
                  rcases hcase with ⟨-, -⟩ | - | ⟨-, -, -⟩
                  all_goals
                    have rv3' := reach_trans _ _ _ _ _
                      (reach_trans _ _ _ _ _
                        (reach_one _ _ _ _ _ _ _ _ _ hstep1') hstep2reach)
                      (reach_one _ _ _ _ _ _ _ _ _ hkeyStep')
                    exact ⟨3, .expectColon, _, { status := statusInvalid, reason := rExpectedColon, offset := D bs kr.next }, rv3', hstepCH⟩
          · by_cases htrue : b = 0x74
            · subst htrue
              have hpreFalse := parseValueRev_true_fail_prefix hbL hfail
              have hlenLit : ([0x74, 0x72, 0x75, 0x65] : List UInt8).length = 4 := by decide
              by_cases hg : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                  (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x74, 0x72, 0x75, 0x65] 0 = none
              · exfalso
                have hbody : (bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k)) = [0x74, 0x72, 0x75, 0x65] :=
                  (neLitErr_eq_none_iff [0x74, 0x72, 0x75, 0x65] _ 0).mp (by rw [neLitErr_comm]; exact hg)
                have hlenEq : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k) = 4 := by
                  have h1 := congrArg List.length hbody
                  rw [List.length_take, List.length_drop] at h1
                  have hE1 : epAt (entryPositions bs) bs.length (k + 1) ≤ bs.length := epAt_entry_le bs (k + 1)
                  have hE : epAt (entryPositions bs) bs.length k ≤ epAt (entryPositions bs) bs.length (k + 1) := epAt_succ_ge bs k
                  have hsel : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) ≤ bs.length :=
                    Nat.le_trans (scalarEnd_le hE) hE1
                  have hmin : min (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))
                      (bs.length - (epAt (entryPositions bs) bs.length k)) = scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k) :=
                    Nat.min_eq_left (by omega)
                  rw [hmin, hlenLit] at h1
                  exact h1
                have htake : (bs.drop (epAt (entryPositions bs) bs.length k)).take (([0x74, 0x72, 0x75, 0x65] : List UInt8)).length = [0x74, 0x72, 0x75, 0x65] := by
                  rw [hlenLit, ← hlenEq]
                  exact hbody
                have hpreTrue : HasPrefixB (ByteString.literal bs) (epAt (entryPositions bs) bs.length k)
                    (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = true :=
                  (hasPrefixB_literal_iff bs [0x74, 0x72, 0x75, 0x65] (epAt (entryPositions bs) bs.length k)).mpr htake
                rw [hpreTrue] at hpreFalse
                exact absurd hpreFalse (by decide)
              · obtain ⟨ei, hei0⟩ : ∃ ei, neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x74, 0x72, 0x75, 0x65] 0 = some ei := by
                  cases h : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x74, 0x72, 0x75, 0x65] 0 with
                  | none => exact absurd h hg
                  | some ei => exact ⟨ei, rfl⟩
                have hei : neLitErr [0x74, 0x72, 0x75, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                  rw [neLitErr_comm]; exact hei0
                have hkey : keywordOf (atB bs (epAt (entryPositions bs) bs.length k)) = some ([0x74, 0x72, 0x75, 0x65], 4, 1) := by
                  rw [hbyte]; rfl
                obtain ⟨hstep, -⟩ :=
                  value_phase_literal_refusal (l := Limits.default) bs (entryPositions bs) xp
                    hi bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc
                    accCount [0x74, 0x72, 0x75, 0x65] 4 1 ei rfl rfl rfl hkey hei
                refine ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadLiteral, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := literalOf bs (epAt (entryPositions bs) bs.length k + ei), count := 0 }, ?_, ?_⟩
                · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                    ⟨k, sp, frame, stk, p, out⟩
                · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                    bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                  exact hstep
            · by_cases hfalse : b = 0x66
              · subst hfalse
                have hpreFalse := parseValueRev_false_fail_prefix hbL hfail
                have hlenLit : ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8).length = 5 := by decide
                by_cases hg : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                    (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x66, 0x61, 0x6C, 0x73, 0x65] 0 = none
                · exfalso
                  have hbody : (bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k)) = [0x66, 0x61, 0x6C, 0x73, 0x65] :=
                    (neLitErr_eq_none_iff [0x66, 0x61, 0x6C, 0x73, 0x65] _ 0).mp (by rw [neLitErr_comm]; exact hg)
                  have hlenEq : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k) = 5 := by
                    have h1 := congrArg List.length hbody
                    rw [List.length_take, List.length_drop] at h1
                    have hE1 : epAt (entryPositions bs) bs.length (k + 1) ≤ bs.length := epAt_entry_le bs (k + 1)
                    have hE : epAt (entryPositions bs) bs.length k ≤ epAt (entryPositions bs) bs.length (k + 1) := epAt_succ_ge bs k
                    have hsel : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) ≤ bs.length :=
                      Nat.le_trans (scalarEnd_le hE) hE1
                    have hmin : min (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))
                        (bs.length - (epAt (entryPositions bs) bs.length k)) = scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k) :=
                      Nat.min_eq_left (by omega)
                    rw [hmin, hlenLit] at h1
                    exact h1
                  have htake : (bs.drop (epAt (entryPositions bs) bs.length k)).take (([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8)).length = [0x66, 0x61, 0x6C, 0x73, 0x65] := by
                    rw [hlenLit, ← hlenEq]
                    exact hbody
                  have hpreTrue : HasPrefixB (ByteString.literal bs) (epAt (entryPositions bs) bs.length k)
                      (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = true :=
                    (hasPrefixB_literal_iff bs [0x66, 0x61, 0x6C, 0x73, 0x65] (epAt (entryPositions bs) bs.length k)).mpr htake
                  rw [hpreTrue] at hpreFalse
                  exact absurd hpreFalse (by decide)
                · obtain ⟨ei, hei0⟩ : ∃ ei, neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x66, 0x61, 0x6C, 0x73, 0x65] 0 = some ei := by
                    cases h : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x66, 0x61, 0x6C, 0x73, 0x65] 0 with
                    | none => exact absurd h hg
                    | some ei => exact ⟨ei, rfl⟩
                  have hei : neLitErr [0x66, 0x61, 0x6C, 0x73, 0x65] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                    rw [neLitErr_comm]; exact hei0
                  have hkey : keywordOf (atB bs (epAt (entryPositions bs) bs.length k)) = some ([0x66, 0x61, 0x6C, 0x73, 0x65], 5, 2) := by
                    rw [hbyte]; rfl
                  obtain ⟨hstep, -⟩ :=
                    value_phase_literal_refusal (l := Limits.default) bs (entryPositions bs) xp
                      hi bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc
                      accCount [0x66, 0x61, 0x6C, 0x73, 0x65] 5 2 ei rfl rfl rfl hkey hei
                  refine ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadLiteral, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := literalOf bs (epAt (entryPositions bs) bs.length k + ei), count := 0 }, ?_, ?_⟩
                  · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                      ⟨k, sp, frame, stk, p, out⟩
                  · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                      bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                    exact hstep
              · by_cases hnull : b = 0x6E
                · subst hnull
                  have hpreFalse := parseValueRev_null_fail_prefix hbL hfail
                  have hlenLit : ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).length = 4 := by decide
                  by_cases hg : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                      (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x6E, 0x75, 0x6C, 0x6C] 0 = none
                  · exfalso
                    have hbody : (bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k)) = [0x6E, 0x75, 0x6C, 0x6C] :=
                      (neLitErr_eq_none_iff [0x6E, 0x75, 0x6C, 0x6C] _ 0).mp (by rw [neLitErr_comm]; exact hg)
                    have hlenEq : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k) = 4 := by
                      have h1 := congrArg List.length hbody
                      rw [List.length_take, List.length_drop] at h1
                      have hE1 : epAt (entryPositions bs) bs.length (k + 1) ≤ bs.length := epAt_entry_le bs (k + 1)
                      have hE : epAt (entryPositions bs) bs.length k ≤ epAt (entryPositions bs) bs.length (k + 1) := epAt_succ_ge bs k
                      have hsel : scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) ≤ bs.length :=
                        Nat.le_trans (scalarEnd_le hE) hE1
                      have hmin : min (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))
                          (bs.length - (epAt (entryPositions bs) bs.length k)) = scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k) :=
                        Nat.min_eq_left (by omega)
                      rw [hmin, hlenLit] at h1
                      exact h1
                    have htake : (bs.drop (epAt (entryPositions bs) bs.length k)).take (([0x6E, 0x75, 0x6C, 0x6C] : List UInt8)).length = [0x6E, 0x75, 0x6C, 0x6C] := by
                      rw [hlenLit, ← hlenEq]
                      exact hbody
                    have hpreTrue : HasPrefixB (ByteString.literal bs) (epAt (entryPositions bs) bs.length k)
                        (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = true :=
                      (hasPrefixB_literal_iff bs [0x6E, 0x75, 0x6C, 0x6C] (epAt (entryPositions bs) bs.length k)).mpr htake
                    rw [hpreTrue] at hpreFalse
                    exact absurd hpreFalse (by decide)
                  · obtain ⟨ei, hei0⟩ : ∃ ei, neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x6E, 0x75, 0x6C, 0x6C] 0 = some ei := by
                      cases h : neLitErr ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                          (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) [0x6E, 0x75, 0x6C, 0x6C] 0 with
                      | none => exact absurd h hg
                      | some ei => exact ⟨ei, rfl⟩
                    have hei : neLitErr [0x6E, 0x75, 0x6C, 0x6C] ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length (k + 1)) - (epAt (entryPositions bs) bs.length k))) 0 = some ei := by
                      rw [neLitErr_comm]; exact hei0
                    have hkey : keywordOf (atB bs (epAt (entryPositions bs) bs.length k)) = some ([0x6E, 0x75, 0x6C, 0x6C], 4, 0) := by
                      rw [hbyte]; rfl
                    obtain ⟨hstep, -⟩ :=
                      value_phase_literal_refusal (l := Limits.default) bs (entryPositions bs) xp
                        hi bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp) acc
                        accCount [0x6E, 0x75, 0x6C, 0x6C] 4 0 ei rfl rfl rfl hkey hei
                    refine ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadLiteral, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := literalOf bs (epAt (entryPositions bs) bs.length k + ei), count := 0 }, ?_, ?_⟩
                    · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                        ⟨k, sp, frame, stk, p, out⟩
                    · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                        bs.length k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
                      exact hstep
                · by_cases hnum : (b = 0x2D || IsDigitB b) = true
                  · have hnumSplit : decide (b = 0x2D) = true ∨ IsDigitB b = true := by
                      simpa only [Bool.or_eq_true] using hnum
                    have hbq : IsQuoteB b = false := by
                      rcases hnumSplit with h | h
                      · rw [decide_eq_true_eq] at h; rw [h]; decide
                      · exact isQuoteB_false_of_digit h
                    have hbd : IsDelimB b = false := by
                      rcases hnumSplit with h | h
                      · rw [decide_eq_true_eq] at h; rw [h]; decide
                      · exact isDelimB_false_of_digit h
                    have hscalar : scalarAt bs (epAt (entryPositions bs) bs.length k) = true :=
                      scalarAt_of_entryAt hentry
                        (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbq)
                        (by rw [alignByte_eq_atB hi_lt, hbyte]; exact hbd)
                    have hclass : (atB bs (epAt (entryPositions bs) bs.length k) = 0x2D ||
                        IsDigitB (atB bs (epAt (entryPositions bs) bs.length k))) = true := by
                      rw [hbyte]; exact hnum
                    have hscan : numScan (ByteString.literal bs)
                        (epAt (entryPositions bs) bs.length k) = none := by
                      by_cases hsome : ∃ stop, numScan (ByteString.literal bs)
                          (epAt (entryPositions bs) bs.length k) = some stop
                      · obtain ⟨stop, hstop⟩ := hsome
                        obtain ⟨pv', hdr, htk, hct, hnx⟩ :=
                          parseValueRev_number hbL (by rw [← hbyte]; exact hclass) hstop
                        rw [hdr] at hfail
                        cases hfail
                      · cases hv : numScan (ByteString.literal bs)
                            (epAt (entryPositions bs) bs.length k) with
                        | none => rfl
                        | some stop => exact absurd ⟨stop, hv⟩ hsome
                    have hse : scalarEnd bs (epAt (entryPositions bs) bs.length k)
                        (epAt (entryPositions bs) bs.length (k + 1)) =
                        scalarRunEnd bs (epAt (entryPositions bs) bs.length k) :=
                      scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs)
                        (n := bs.length) (k := k) (p := epAt (entryPositions bs) bs.length k)
                        (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl rfl rfl hscalar
                    by_cases hgram : numGrammar ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                        (scalarEnd bs (epAt (entryPositions bs) bs.length k)
                          (epAt (entryPositions bs) bs.length (k + 1)) -
                          epAt (entryPositions bs) bs.length k)) = none
                    · exfalso
                      have hsome := numScan_some_of_grammar_none hi_lt (by rw [hbyte]; exact hquote)
                        hscalar (by rw [← hse]; exact hgram)
                      rw [hscan] at hsome
                      cases hsome
                    · obtain ⟨ei, hei⟩ : ∃ ei, numGrammar ((bs.drop
                          (epAt (entryPositions bs) bs.length k)).take
                          (scalarEnd bs (epAt (entryPositions bs) bs.length k)
                            (epAt (entryPositions bs) bs.length (k + 1)) -
                            epAt (entryPositions bs) bs.length k)) = some ei := by
                        cases h : numGrammar ((bs.drop (epAt (entryPositions bs) bs.length k)).take
                            (scalarEnd bs (epAt (entryPositions bs) bs.length k)
                              (epAt (entryPositions bs) bs.length (k + 1)) -
                              epAt (entryPositions bs) bs.length k)) with
                        | none => exact absurd h hgram
                        | some ei => exact ⟨ei, rfl⟩
                      obtain ⟨hstep, hbadEq⟩ :=
                        value_phase_number_refusal (l := Limits.default) bs (entryPositions bs)
                          xp hi bs.length k sp frame stk out
                          (epAt (entryPositions bs) bs.length k) (Limits.default.maxDepth - sp)
                          acc accCount ei rfl rfl rfl hclass hscan hei
                      refine ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rBadNumber, offset := epAt (entryPositions bs) bs.length k + ei, found := 0, lit := 0, count := 0 }, ?_, ?_⟩
                      · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                          ⟨k, sp, frame, stk, p, out⟩
                      · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                          bs.length k sp frame stk p
                          (epAt (entryPositions bs) bs.length k) out]
                        exact hstep
                  · -- unexpected byte
                    have hkw : keywordOf b = none := by
                      unfold keywordOf
                      rw [if_neg htrue, if_neg hfalse, if_neg hnull]
                    obtain ⟨hstep, hfailEq⟩ :=
                      value_phase_unexpected (l := Limits.default) bs (entryPositions bs) xp hi
                        bs.length k sp frame stk out (epAt (entryPositions bs) bs.length k)
                        (Limits.default.maxDepth - sp) acc accCount b rfl rfl rfl hbL hbrace
                        hbracket hquote hkw (by simpa using hnum)
                    refine ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩, { status := statusInvalid, reason := rUnexpectedByte, offset := epAt (entryPositions bs) bs.length k, found := (atB bs (epAt (entryPositions bs) bs.length k)).toNat, lit := 0, count := 0 }, ?_, ?_⟩
                    · exact reach_zero bs (entryPositions bs) xp hi bs.length .value
                        ⟨k, sp, frame, stk, p, out⟩
                    · rw [step_value_p_irrel Limits.default bs (entryPositions bs) xp hi
                        bs.length k sp frame stk p
                        (epAt (entryPositions bs) bs.length k) out]
                      exact hstep
    · have hge : bs.length ≤ epAt (entryPositions bs) bs.length k := Nat.le_of_not_lt hi_lt
      obtain ⟨r, hr⟩ := step_value_end_refused (bs := bs) (ep := entryPositions bs)
        (xp := xp) (hi := hi) (n := bs.length) (k := k) (sp := sp) (frame := frame)
        (stk := stk) (p := p) (out := out) (Nat.le_refl bs.length) hge
      exact ⟨0, .value, ⟨k, sp, frame, stk, p, out⟩, r,
        reach_zero bs (entryPositions bs) xp hi bs.length .value ⟨k, sp, frame, stk, p, out⟩, hr⟩

private theorem parseMembersTailRev_fail_inv {bsL : Bytes} {i depth : Nat}
    {acc : List Token} {accCount : Nat} (h : ∃ e, parseMembersTailRev bsL i depth acc accCount = .fail e) :
    bsL[skipFrom bsL i]? = some 0x2C ∧
      ((∃ e0, parseKeyRev bsL (skipFrom bsL (skipFrom bsL i + 1)) = .fail e0)
       ∨ ∃ k : KeyRev (skipFrom bsL (skipFrom bsL i + 1)),
            parseKeyRev bsL (skipFrom bsL (skipFrom bsL i + 1)) = .done k ∧
            (ByteAtB bsL (skipFrom bsL k.next) 0x3A = false
             ∨ (ByteAtB bsL (skipFrom bsL k.next) 0x3A = true ∧
                ((∃ e0, parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) depth
                    (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
                      k.token :: Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
                    (accCount + 3) = .fail e0)
                 ∨ ∃ pv : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1)),
                    parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) depth
                      (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
                        k.token :: Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
                      (accCount + 3) = .done pv ∧
                    ∃ e0, parseMembersTailRev bsL pv.next depth pv.tokens pv.count = .fail e0)))) := by
  obtain ⟨e, h⟩ := h
  rw [parseMembersTailRev.eq_def] at h
  split at h
  · rename_i hc
    split at h
    · rename_i e0 he0
      exact ⟨hc, Or.inl ⟨e0, he0⟩⟩
    · rename_i k hkey
      split at h
      · rename_i hbad
        have hcolonF : ByteAtB bsL (skipFrom bsL k.next) 0x3A = false := by
          cases hb : ByteAtB bsL (skipFrom bsL k.next) 0x3A with
          | false => rfl
          | true => rw [hb] at hbad; cases hbad
        exact ⟨hc, Or.inr ⟨k, hkey, Or.inl hcolonF⟩⟩
      · rename_i hcolonOk
        have hcolonT : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true := by
          cases hb : ByteAtB bsL (skipFrom bsL k.next) 0x3A with
          | false =>
              exfalso
              apply hcolonOk
              rw [hb]
              rfl
          | true => rfl
        split at h
        · rename_i e0 he0
          exact ⟨hc, Or.inr ⟨k, hkey, Or.inr ⟨hcolonT, Or.inl ⟨e0, he0⟩⟩⟩⟩
        · rename_i pv hval
          split at h
          · rename_i e0 ht0
            exact ⟨hc, Or.inr ⟨k, hkey, Or.inr ⟨hcolonT, Or.inr ⟨pv, hval, e0, ht0⟩⟩⟩⟩
          · cases h
  · cases h

private theorem tail_sub_lt_of_comma {bs : List UInt8} {i : Nat}
    (h1 : skipFrom (ByteString.literal bs) i < bs.length) :
    bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < bs.length - i := by
  have h2 : i ≤ skipFrom (ByteString.literal bs) i := skipFrom_ge _ i
  have h3 : i < skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) := by
    have h4 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
    omega
  have h5 : i < bs.length := by omega
  by_cases hs : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) ≤ bs.length
  · omega
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    omega

private theorem tail_sub_lt_of_value {bs : List UInt8} {i next : Nat}
    (h1 : skipFrom (ByteString.literal bs) i < bs.length)
    (h2 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < next) :
    bs.length - next < bs.length - i := by
  have h3 : i < next := by
    have h4 := skipFrom_ge (ByteString.literal bs) i
    have h5 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
    omega
  have h6 : i < bs.length := by
    have h4 := skipFrom_ge (ByteString.literal bs) i
    omega
  by_cases hs : next ≤ bs.length
  · omega
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    omega

private theorem parseElemsTailRev_fail_inv {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError}
    (h : parseElemsTailRev bsL i depth acc accCount = .fail e) :
    bsL[skipFrom bsL i]? = some 0x2C ∧
      ((parseValueRev bsL (skipFrom bsL (skipFrom bsL i + 1)) depth
          (Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc) (accCount + 1) = .fail e)
       ∨ ∃ pv : ParsedRev (skipFrom bsL (skipFrom bsL i + 1)),
          parseValueRev bsL (skipFrom bsL (skipFrom bsL i + 1)) depth
            (Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc) (accCount + 1) = .done pv ∧
          parseElemsTailRev bsL pv.next depth pv.tokens pv.count = .fail e) := by
  rw [parseElemsTailRev.eq_def] at h
  split at h
  · rename_i hc
    split at h
    · rename_i e0 he0
      exact ⟨hc, Or.inl (by rw [he0]; simpa using h)⟩
    · rename_i pv hval
      split at h
      · rename_i e0 ht0
        exact ⟨hc, Or.inr ⟨pv, hval, by rw [ht0]; simpa using h⟩⟩
      · cases h
  · cases h

/-- The object member's key-to-value walk: from the `.objKey` state after the comma
record, through the key body and colon, to the `.value` state.  The member-tail
`done` and `doneHalt` cases share it; the key and colon positions are fixed by the
reference key's next cursor. -/
private structure MemberKeyValueWalk (bs : List UInt8) (xp : List Nat) (hi : Bool)
    (k sp : Nat) (stk : List Nat) (out : List UInt64) (i : Nat)
    (kr : KeyRev (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))) : Prop where
  step0 : step Limits.default bs (entryPositions bs) xp hi bs.length .objKey
      ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
        recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
      .cont .keyBody ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
  step1 : step Limits.default bs (entryPositions bs) xp hi bs.length .keyBody
      ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
      .cont .expectColon ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
          recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
  step2 : step Limits.default bs (entryPositions bs) xp hi bs.length .expectColon
      ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
          recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
      .cont .value ⟨k + 4, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 3),
        recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
          recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
          recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩
  cursor : epAt (entryPositions bs) bs.length (k + 4) = D bs (D bs kr.next + 1)
  keyCursor : epAt (entryPositions bs) bs.length (k + 3) = D bs kr.next
  outside : (alignCarry bs (D bs (D bs kr.next + 1))).inside = false
  keyTok : recordToken (recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
      (epAt (entryPositions bs) bs.length (k + 2) + 1)) = kr.token

private theorem memberKeyValueWalk
    {bs : List UInt8} {xp : List Nat} {hi : Bool}
    (hlen : bs.length < 2 ^ 30) (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    {k sp : Nat} {stk : List Nat} {out : List UInt64} {i : Nat}
    {kr : KeyRev (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))}
    (hkey : parseKeyRev (ByteString.literal bs)
        (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) = .done kr)
    (hcolonT : ByteAtB (ByteString.literal bs) (D bs kr.next) 0x3A = true)
    (hskipC : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) =
      skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length k + 1))
    (hklt : epAt (entryPositions bs) bs.length k < bs.length)
    (hbyte : atB bs (epAt (entryPositions bs) bs.length k) = 0x2C)
    (houtV : (alignCarry bs (skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) i + 1))).inside = false) :
    MemberKeyValueWalk bs xp hi k sp stk out i kr := by
  have hkeyStart : epAt (entryPositions bs) bs.length (k + 1) =
      skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) := by
    have hdelim : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length k)) = true := by
      rw [alignByte_eq_atB hklt, hbyte]; decide
    have hs := epAt_succ_of_delim bs k (epAt (entryPositions bs) bs.length k) rfl hdelim
    rw [hs, ← hskipC]
  have hqRef : (ByteString.literal bs)[skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)]? = some 0x22 :=
    parseKeyRev_done_quote hkey
  have hqL : bs[skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)]? = some 0x22 := by
    rwa [literal_getElem?_eq] at hqRef
  have hatBq : atB bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) = 0x22 :=
    atB_eq_of_getElem? hqL
  have hqAt : atB bs (epAt (entryPositions bs) bs.length (k + 1)) = 0x22 := by
    rw [hkeyStart]; exact hatBq
  have hqLt : epAt (entryPositions bs) bs.length (k + 1) < bs.length :=
    atB_lt_of_ne_zero (by rw [hqAt]; decide)
  have hentryK : entryAt bs (epAt (entryPositions bs) bs.length (k + 1)) = true :=
    entryAt_of_epAt rfl hqLt
  obtain ⟨_, _, hscan, _, _⟩ := parseKeyRev_done_inv hkey
  have hentryK' : entryAt bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) = true := by
    rw [← hkeyStart]; exact hentryK
  have hnextK : epAt (entryPositions bs) bs.length (k + 2) < bs.length :=
    quote_next_lt_of_scan hkeyStart hentryK' hatBq houtV hscan
  have hstepK0 : step Limits.default bs (entryPositions bs) xp hi bs.length .objKey
      ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
        recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
      .cont .keyBody ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
    simpa using step_objKey_quote Limits.default bs (entryPositions bs) xp hi bs.length
      (k + 1) sp 0 stk (epAt (entryPositions bs) bs.length k)
      (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out) hqAt
  have hksim := keySim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8
  obtain ⟨hkeyStep, hkrTok, _, hkrCursor, hkrOut⟩ :=
    hksim.done (k + 1) sp 0 stk (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
      (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
      kr hkeyStart hentryK' hatBq houtV hnextK hkey hcolonT
  have hkeyStep' : step Limits.default bs (entryPositions bs) xp hi bs.length .keyBody
      ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
      .cont .expectColon ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
          recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
    simpa [hkeyStart] using hkeyStep
  have hcolonAt : atB bs (epAt (entryPositions bs) bs.length (k + 3)) = 0x3A := by
    rw [hkrCursor]; exact atB_of_byteAtB_true hcolonT
  have hcolonLt : epAt (entryPositions bs) bs.length (k + 3) < bs.length := by
    rw [hkrCursor]; exact lt_of_byteAtB_true hcolonT
  have hdelimColon : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length (k + 3))) = true := by
    rw [alignByte_eq_atB hcolonLt, hcolonAt]; decide
  have hstepColon : step Limits.default bs (entryPositions bs) xp hi bs.length .expectColon
      ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
          recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
      .cont .value ⟨k + 4, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 3),
        recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
          recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
          recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
    step_expectColon Limits.default bs (entryPositions bs) xp hi bs.length
      (k + 3) sp 0 stk (epAt (entryPositions bs) bs.length (k + 1))
      (recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
        recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
      hcolonAt
  have hcolonSucc : epAt (entryPositions bs) bs.length (k + 4) =
      skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length (k + 3) + 1) :=
    epAt_succ_of_delim bs (k + 3) (epAt (entryPositions bs) bs.length (k + 3)) rfl hdelimColon
  have hpvCursor : epAt (entryPositions bs) bs.length (k + 4) = D bs (D bs kr.next + 1) := by
    rw [hcolonSucc, hkrCursor]
  have hkeyTok : recordToken (recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
      (epAt (entryPositions bs) bs.length (k + 2) + 1)) = kr.token := by
    rw [hkrTok, hkeyStart]
    exact recordToken_recWord_string (by omega) (by omega)
  exact ⟨hstepK0, hkeyStep', hstepColon, hpvCursor, hkrCursor, hkrOut, hkeyTok⟩

private theorem simFamily_step (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs)) (i : Nat)
    (ih : ∀ i', n - i' < n - i → SimAt bs ep xp hi n i') :
    SimAt bs ep xp hi n i := by
  subst hep
  subst hn
  refine ⟨valueSim_aux bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8 i ih, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro k sp frame stk p out acc accCount t hsp hframe hk hout hacc hcnt hdone hclose
      have hres : ArrayTailResume bs (entryPositions bs) bs.length k i out acc accCount :=
        ⟨hk, hacc, hcnt, rfl⟩
      have hp30 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by
        have := epAt_entry_le bs k
        omega
      by_cases hcomma : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? = some 0x2C
      · have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = 0x2C := by
          rw [hk]
          have hc := hcomma
          rw [literal_getElem?_eq] at hc
          exact atB_eq_of_getElem? hc
        have hklt : epAt (entryPositions bs) bs.length k < bs.length :=
          atB_lt_of_ne_zero (by rw [hbyte]; decide)
        have houtK : (alignCarry bs (epAt (entryPositions bs) bs.length k)).inside = false := by
          rw [hk]; exact hout
        have houtV : (alignCarry bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))).inside = false := by
          have hstep : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
            outside_step_delim hklt hbyte (by decide) houtK
          rw [hk] at hstep
          exact outside_of_skipFrom (by
            have hg := length_gt_of_get? hcomma
            rw [literal_length] at hg
            omega) hstep
        have hframe0 : frame ≠ 0 := by rw [hframe]; decide
        obtain ⟨hstep, hmap, hskip, hinv⟩ :=
          arrayTail_comma Limits.default bs (entryPositions bs) xp hi bs.length k sp frame stk out i
            (Limits.default.maxDepth - sp) acc accCount hres hsp hframe0 hbyte hp30 (by omega)
        obtain ⟨pv, t0, hval, htail, htoks, htcnt, hnextT⟩ := hinv t hdone
        have hsk : skipFrom (ByteString.literal bs) i = epAt (entryPositions bs) bs.length k := hk.symm
        have hi'eq : epAt (entryPositions bs) bs.length (k + 1) =
            skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) := by
          have hdelim : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length k)) = true := by
            rw [alignByte_eq_atB hklt, hbyte]; decide
          have hs := epAt_succ_of_delim bs k (epAt (entryPositions bs) bs.length k) rfl hdelim
          rw [hs, ← hskip]
        have hstepP : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
            ⟨k, sp, frame, stk, p, out⟩ =
            .cont .value ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k,
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
          rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
            k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
          exact hstep
        have hltV : bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < bs.length - i :=
          tail_sub_lt_of_comma (by
            have hg := length_gt_of_get? hcomma
            rwa [literal_length] at hg)
        have hsimV := ih (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) hltV
        have hpow : pv.count = pv.tokens.length := by
          refine parseValueRev_count (ByteString.literal bs)
            (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
            (Limits.default.maxDepth - sp)
            (Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) i, skipFrom (ByteString.literal bs) i + 1⟩ :: acc) pv ?_
          rw [List.length_cons, ← hcnt]
          exact hval
        rcases hsimV.value.done (k + 1) sp frame stk (epAt (entryPositions bs) bs.length k)
            (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
            (Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) i, skipFrom (ByteString.literal bs) i + 1⟩ :: acc)
            (accCount + 1) pv hi'eq houtV (by intro h; exact absurd h hsp)
            (by rw [hmap, hsk]) (by rw [List.length_cons, ← hcnt]) hval with
          ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
          ⟨j1, S2, r0, hreach, hstep0, hDid, hlt2, hcommaD, hbrD, hbrcD⟩
        · have hltT : bs.length - pv.next < bs.length - i :=
            tail_sub_lt_of_value (by
              have hg := length_gt_of_get? hcomma
              rwa [literal_length] at hg) pv.consumed
          have hsimT := ih pv.next hltT
          have hclose0 : ByteAtB (ByteString.literal bs) t0.next 0x5D = true := by
            rw [← hnextT]; exact hclose
          obtain ⟨jT, S3, hreachT, hsp3, hframe3, hstk3, hmap3, hlen3, hcur3, hout3⟩ :=
            hsimT.elems.done S2.k S2.sp S2.frame S2.stk S2.p S2.out pv.tokens pv.count t0
              (by rw [hsp2]; exact hsp) (by rw [hframe2]; exact hframe) hcur2 hout2 hmap2 hpow
              (by rw [hsp2]; exact htail) hclose0
          have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
            cases S2
            rfl
          rw [hS2] at hreachT
          refine ⟨1 + j1 + jT, S3, ?_, (by rw [hsp3, hsp2]), (by rw [hframe3, hframe2]), (by rw [hstk3, hstk2]), ?_, ?_, ?_, ?_⟩
          · exact reach_trans _ _ _ _ _
              (reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstepP) hreach) hreachT
          · rw [htoks]; exact hmap3
          · rw [htcnt]; exact hlen3
          · rw [hnextT]; exact hcur3
          · rw [hnextT]; exact hout3
        · exfalso
          have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) pv.next]? ≠ some 0x2C := by
            rw [show skipFrom (ByteString.literal bs) pv.next = pv.next from hDid]
            exact not_some_of_byteAtB_false hcommaD
          have hstop := parseElemsTailRev_stop (ByteString.literal bs) pv.next
            (Limits.default.maxDepth - sp) pv.tokens pv.count hnc t0 htail
          rw [hnextT, hstop.2.2, show skipFrom (ByteString.literal bs) pv.next = pv.next from hDid] at hclose
          rw [hbrD] at hclose
          cases hclose
      · have hstop := parseElemsTailRev_stop (ByteString.literal bs) i
          (Limits.default.maxDepth - sp) acc accCount hcomma t hdone
        have hdidem : D bs (skipFrom (ByteString.literal bs) i) = D bs i := by
          change skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i) = skipFrom (ByteString.literal bs) i
          exact skipFrom_idem (ByteString.literal bs) i
        have hlenout : out.length = acc.length := by
          rw [← hacc, List.length_map]
        refine ⟨0, ⟨k, sp, frame, stk, p, out⟩, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact reach_zero bs (entryPositions bs) xp hi bs.length .afterValue ⟨k, sp, frame, stk, p, out⟩
        · rw [hstop.1]; exact hacc
        · rw [hstop.2.1, hcnt]; exact hlenout
        · rw [hstop.2.2, hdidem]; exact hk
        · rw [hstop.2.2, hdidem]; exact hout
    · rintro k sp frame stk p out acc accCount e hsp hframe hk hout hacc hcnt hf
      have hres : ArrayTailResume bs (entryPositions bs) bs.length k i out acc accCount :=
        ⟨hk, hacc, hcnt, rfl⟩
      have hp30 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by
        have := epAt_entry_le bs k
        omega
      obtain ⟨hcomma, hcases⟩ := parseElemsTailRev_fail_inv (bsL := ByteString.literal bs)
        (i := i) (depth := Limits.default.maxDepth - sp) (acc := acc) (accCount := accCount) (e := e) hf
      have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = 0x2C := by
        rw [hk]
        have hc := hcomma
        rw [literal_getElem?_eq] at hc
        exact atB_eq_of_getElem? hc
      have hklt : epAt (entryPositions bs) bs.length k < bs.length :=
        atB_lt_of_ne_zero (by rw [hbyte]; decide)
      have houtK : (alignCarry bs (epAt (entryPositions bs) bs.length k)).inside = false := by
        rw [hk]; exact hout
      have houtV : (alignCarry bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))).inside = false := by
        have hstep : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
          outside_step_delim hklt hbyte (by decide) houtK
        rw [hk] at hstep
        exact outside_of_skipFrom (by
          have hg := length_gt_of_get? hcomma
          rw [literal_length] at hg
          omega) hstep
      have hframe0 : frame ≠ 0 := by rw [hframe]; decide
      obtain ⟨hstep, hmap, hskip, -⟩ :=
        arrayTail_comma Limits.default bs (entryPositions bs) xp hi bs.length k sp frame stk out i
          (Limits.default.maxDepth - sp) acc accCount hres hsp hframe0 hbyte hp30 (by omega)
      have hsk : skipFrom (ByteString.literal bs) i = epAt (entryPositions bs) bs.length k := hk.symm
      have hi'eq : epAt (entryPositions bs) bs.length (k + 1) =
          skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) := by
        have hdelim : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length k)) = true := by
          rw [alignByte_eq_atB hklt, hbyte]; decide
        have hs := epAt_succ_of_delim bs k (epAt (entryPositions bs) bs.length k) rfl hdelim
        rw [hs, ← hskip]
      have hstepP : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
          ⟨k, sp, frame, stk, p, out⟩ =
          .cont .value ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k,
            recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
        rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
          k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
        exact hstep
      have hltV : bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < bs.length - i :=
        tail_sub_lt_of_comma (by
          have hg := length_gt_of_get? hcomma
          rwa [literal_length] at hg)
      rcases hcases with hinnerFail | ⟨pv, hval, htailFail⟩
      · have hsimV := ih (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) hltV
        obtain ⟨j1, ph1, S2, r1, hreach, hstepHalt⟩ :=
          hsimV.value.fail (k + 1) sp frame stk (epAt (entryPositions bs) bs.length k)
            (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
            (Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) i, skipFrom (ByteString.literal bs) i + 1⟩ :: acc)
            (accCount + 1) e hi'eq houtV (by intro h; exact absurd h hsp)
            (by rw [hmap, hsk]) (by rw [List.length_cons, ← hcnt]) hinnerFail
        refine ⟨1 + j1, ph1, S2, r1, ?_, hstepHalt⟩
        exact reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstepP) hreach
      · have hsimV := ih (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) hltV
        have hpow : pv.count = pv.tokens.length := by
          refine parseValueRev_count (ByteString.literal bs)
            (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
            (Limits.default.maxDepth - sp)
            (Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) i, skipFrom (ByteString.literal bs) i + 1⟩ :: acc) pv ?_
          rw [List.length_cons, ← hcnt]
          exact hval
        rcases hsimV.value.done (k + 1) sp frame stk (epAt (entryPositions bs) bs.length k)
            (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
            (Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) i, skipFrom (ByteString.literal bs) i + 1⟩ :: acc)
            (accCount + 1) pv hi'eq houtV (by intro h; exact absurd h hsp)
            (by rw [hmap, hsk]) (by rw [List.length_cons, ← hcnt]) hval with
          ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
          ⟨j1, S2, r0, hreach, hstep0, hDid, hlt2, hcommaD, hbrD, hbrcD⟩
        · have hltT : bs.length - pv.next < bs.length - i :=
            tail_sub_lt_of_value (by
              have hg := length_gt_of_get? hcomma
              rwa [literal_length] at hg) pv.consumed
          have hsimT := ih pv.next hltT
          obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
            hsimT.elems.fail S2.k S2.sp S2.frame S2.stk S2.p S2.out pv.tokens pv.count e
              (by rw [hsp2]; exact hsp) (by rw [hframe2]; exact hframe) hcur2 hout2 hmap2 hpow
              (by rw [hsp2]; exact htailFail)
          have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
            cases S2
            rfl
          rw [hS2] at hreachT
          refine ⟨1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
          exact reach_trans _ _ _ _ _
            (reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstepP) hreach) hreachT
        · refine ⟨1 + j1, .value, S2, r0, ?_, hstep0⟩
          exact reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstepP) hreach
    · rintro k sp frame stk p out acc accCount t hsp hframe hk hout hacc hcnt hdone hcloseF
      have hres : ArrayTailResume bs (entryPositions bs) bs.length k i out acc accCount :=
        ⟨hk, hacc, hcnt, rfl⟩
      have hp30 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by
        have := epAt_entry_le bs k
        omega
      by_cases hcomma : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? = some 0x2C
      · have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = 0x2C := by
          rw [hk]
          have hc := hcomma
          rw [literal_getElem?_eq] at hc
          exact atB_eq_of_getElem? hc
        have hklt : epAt (entryPositions bs) bs.length k < bs.length :=
          atB_lt_of_ne_zero (by rw [hbyte]; decide)
        have houtK : (alignCarry bs (epAt (entryPositions bs) bs.length k)).inside = false := by
          rw [hk]; exact hout
        have houtV : (alignCarry bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))).inside = false := by
          have hstep : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
            outside_step_delim hklt hbyte (by decide) houtK
          rw [hk] at hstep
          exact outside_of_skipFrom (by
            have hg := length_gt_of_get? hcomma
            rw [literal_length] at hg
            omega) hstep
        have hframe0 : frame ≠ 0 := by rw [hframe]; decide
        obtain ⟨hstep, hmap, hskip, hinv⟩ :=
          arrayTail_comma Limits.default bs (entryPositions bs) xp hi bs.length k sp frame stk out i
            (Limits.default.maxDepth - sp) acc accCount hres hsp hframe0 hbyte hp30 (by omega)
        obtain ⟨pv, t0, hval, htail, htoks, htcnt, hnextT⟩ := hinv t hdone
        have hsk : skipFrom (ByteString.literal bs) i = epAt (entryPositions bs) bs.length k := hk.symm
        have hi'eq : epAt (entryPositions bs) bs.length (k + 1) =
            skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) := by
          have hdelim : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length k)) = true := by
            rw [alignByte_eq_atB hklt, hbyte]; decide
          have hs := epAt_succ_of_delim bs k (epAt (entryPositions bs) bs.length k) rfl hdelim
          rw [hs, ← hskip]
        have hstepP : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
            ⟨k, sp, frame, stk, p, out⟩ =
            .cont .value ⟨k + 1, sp, frame, stk, epAt (entryPositions bs) bs.length k,
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
          rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
            k sp frame stk p (epAt (entryPositions bs) bs.length k) out]
          exact hstep
        have hltV : bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < bs.length - i :=
          tail_sub_lt_of_comma (by
            have hg := length_gt_of_get? hcomma
            rwa [literal_length] at hg)
        have hsimV := ih (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) hltV
        have hpow : pv.count = pv.tokens.length := by
          refine parseValueRev_count (ByteString.literal bs)
            (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
            (Limits.default.maxDepth - sp)
            (Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) i, skipFrom (ByteString.literal bs) i + 1⟩ :: acc) pv ?_
          rw [List.length_cons, ← hcnt]
          exact hval
        rcases hsimV.value.done (k + 1) sp frame stk (epAt (entryPositions bs) bs.length k)
            (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
            (Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) i, skipFrom (ByteString.literal bs) i + 1⟩ :: acc)
            (accCount + 1) pv hi'eq houtV (by intro h; exact absurd h hsp)
            (by rw [hmap, hsk]) (by rw [List.length_cons, ← hcnt]) hval with
          ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
          ⟨j1, S2, r0, hreach, hstep0, hDid, hlt2, hcommaD, hbrD, hbrcD⟩
        · have hltT : bs.length - pv.next < bs.length - i :=
            tail_sub_lt_of_value (by
              have hg := length_gt_of_get? hcomma
              rwa [literal_length] at hg) pv.consumed
          have hsimT := ih pv.next hltT
          have hcloseF0 : ByteAtB (ByteString.literal bs) t0.next 0x5D = false := by
            rw [← hnextT]; exact hcloseF
          obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
            hsimT.elems.doneHalt S2.k S2.sp S2.frame S2.stk S2.p S2.out pv.tokens pv.count t0
              (by rw [hsp2]; exact hsp) (by rw [hframe2]; exact hframe) hcur2 hout2 hmap2 hpow
              (by rw [hsp2]; exact htail) hcloseF0
          have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
            cases S2
            rfl
          rw [hS2] at hreachT
          refine ⟨1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
          exact reach_trans _ _ _ _ _
            (reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstepP) hreach) hreachT
        · refine ⟨1 + j1, .value, S2, r0, ?_, hstep0⟩
          exact reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstepP) hreach
      · have hstop := parseElemsTailRev_stop (ByteString.literal bs) i
          (Limits.default.maxDepth - sp) acc accCount hcomma t hdone
        have hep : epAt (entryPositions bs) bs.length k = t.next := by
          rw [hstop.2.2]; exact hk
        have hopen : atB bs (epAt (entryPositions bs) bs.length k) ≠ 0x5D := by
          intro h5
          rw [hep] at h5
          have htrue : ByteAtB (ByteString.literal bs) t.next 0x5D = true := by
            rw [byteAtB_eq_true_iff, literal_getElem?_eq]
            exact getElem?_eq_some_of_atB_eq h5 (by decide)
          rw [htrue] at hcloseF
          cases hcloseF
        have hcommaAt : atB bs (epAt (entryPositions bs) bs.length k) ≠ 0x2C := by
          intro h2
          rw [hep] at h2
          have hsome : (ByteString.literal bs)[t.next]? = some 0x2C := by
            rw [literal_getElem?_eq]
            exact getElem?_eq_some_of_atB_eq h2 (by decide)
          rw [hstop.2.2] at hsome
          exact hcomma hsome
        have hstepHalt : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
            ⟨k, sp, frame, stk, p, out⟩ =
            .halt (.refused { status := statusInvalid, reason := rExpectedComma, offset := epAt (entryPositions bs) bs.length k }) := by
          have hh : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
              ⟨k, sp, frame, stk, epAt (entryPositions bs) bs.length k, out⟩ =
              .halt (refAt bs rExpectedComma (epAt (entryPositions bs) bs.length k)) :=
            step_afterValue_array_halt Limits.default bs (entryPositions bs) xp hi bs.length
              k sp frame stk (epAt (entryPositions bs) bs.length k) out
              hsp (by rw [hframe]; decide) hopen hcommaAt
          rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
            k sp frame stk p (epAt (entryPositions bs) bs.length k) out, hh]
          rw [show refAt bs rExpectedComma (epAt (entryPositions bs) bs.length k) =
            .refused { status := statusInvalid, reason := rExpectedComma, offset := epAt (entryPositions bs) bs.length k } from rfl]
        exact ⟨0, .afterValue, ⟨k, sp, frame, stk, p, out⟩,
          { status := statusInvalid, reason := rExpectedComma, offset := epAt (entryPositions bs) bs.length k },
          reach_zero bs (entryPositions bs) xp hi bs.length .afterValue ⟨k, sp, frame, stk, p, out⟩,
          hstepHalt⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro k sp frame stk p out acc accCount t hsp hframe hk hout hacc hcnt hdone hclose
      have hres : ArrayTailResume bs (entryPositions bs) bs.length k i out acc accCount :=
        ⟨hk, hacc, hcnt, rfl⟩
      have hp30 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by
        have := epAt_entry_le bs k
        omega
      by_cases hcomma : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? = some 0x2C
      · have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = 0x2C := by
          rw [hk]
          have hc := hcomma
          rw [literal_getElem?_eq] at hc
          exact atB_eq_of_getElem? hc
        have hklt : epAt (entryPositions bs) bs.length k < bs.length :=
          atB_lt_of_ne_zero (by rw [hbyte]; decide)
        have houtK : (alignCarry bs (epAt (entryPositions bs) bs.length k)).inside = false := by
          rw [hk]; exact hout
        have houtV : (alignCarry bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))).inside = false := by
          have hstep : (alignCarry bs (skipFrom (ByteString.literal bs) i + 1)).inside = false := by
            have h1 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
              outside_step_delim hklt hbyte (by decide) houtK
            rwa [hk] at h1
          exact outside_of_skipFrom (by
            have hg := length_gt_of_get? hcomma
            rw [literal_length] at hg
            omega) hstep
        have hp31 : epAt (entryPositions bs) bs.length k + 1 < 2 ^ 30 := by omega
        obtain ⟨hstepC, _, hskipC, hinv⟩ :=
          objectTail_comma Limits.default bs (entryPositions bs) xp hi bs.length k sp stk out i
            (Limits.default.maxDepth - sp) acc accCount hres hsp hbyte hp30 hp31
        obtain ⟨kr, pv, t0, hkey, hcolonT, hval, htail, htoks, htcnt, hnextT⟩ := hinv t hdone
        have hstepP : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
            ⟨k, sp, frame, stk, p, out⟩ =
            .cont .objKey ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
          rw [hframe]
          rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
            k sp 0 stk p (epAt (entryPositions bs) bs.length k) out]
          exact hstepC
        have hwalk := memberKeyValueWalk (bs := bs) (xp := xp) (hi := hi) (k := k) (sp := sp)
          (stk := stk) (out := out) (i := i) hlen hxp hhi hutf8 hkey hcolonT hskipC hklt hbyte houtV
        have hstepK0 := hwalk.step0
        have hkeyStep' := hwalk.step1
        have hstepColon := hwalk.step2
        have hpvCursor := hwalk.cursor
        have hkrOut := hwalk.outside
        have hkeyTok := hwalk.keyTok
        have hkrCursor := hwalk.keyCursor
        have hltV : bs.length - D bs (D bs kr.next + 1) < bs.length - i := by
          have h1 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
          have h2 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < kr.next := kr.consumed
          have h3 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
          have h4 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
              skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
            skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
          have h5 : i ≤ skipFrom (ByteString.literal bs) i := skipFrom_ge (ByteString.literal bs) i
          have h6 : skipFrom (ByteString.literal bs) i + 1 ≤
              skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) :=
            skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
          have hkrLe : kr.next ≤ bs.length := by
            obtain ⟨_, stop, _, _, hkrNext⟩ := parseKeyRev_done_inv hkey
            rw [hkrNext]
            simpa [ByteString.size_literal] using stop.2
          change bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < bs.length - i
          omega
        have hsimV := ih (D bs (D bs kr.next + 1)) hltV
        have hcolonLt : epAt (entryPositions bs) bs.length (k + 3) < bs.length := by
          rw [hwalk.keyCursor]; exact lt_of_byteAtB_true hcolonT
        have hcolonTok : recordToken (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
            (epAt (entryPositions bs) bs.length (k + 3) + 1)) =
            Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
              epAt (entryPositions bs) bs.length (k + 3) + 1⟩ :=
          recordToken_recWord_colon (by omega) (by omega)
        have hcommaTok : recordToken (recWord 4 (epAt (entryPositions bs) bs.length k)
            (epAt (entryPositions bs) bs.length k + 1)) =
            Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
              epAt (entryPositions bs) bs.length k + 1⟩ :=
          recordToken_recWord_comma (by omega) (by omega)
        have hmap' : (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
              (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
            recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
              (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
            recWord 4 (epAt (entryPositions bs) bs.length k)
              (epAt (entryPositions bs) bs.length k + 1) :: out).map recordToken =
            Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc := by
          simp only [List.map_cons, hcolonTok, hkeyTok, hcommaTok, hacc]
        have hcnt' : accCount + 3 =
            (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length := by
          simp only [List.length_cons]
          omega
        have hval' : parseValueRev (ByteString.literal bs) (D bs (D bs kr.next + 1))
            (Limits.default.maxDepth - sp)
            (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
            (accCount + 3) = .done pv := by
          simpa [D, hkrCursor, hk] using hval
        rcases hsimV.value.done (k + 4) sp 0 stk (epAt (entryPositions bs) bs.length (k + 3))
            (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
                (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
              recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
                (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
              recWord 4 (epAt (entryPositions bs) bs.length k)
                (epAt (entryPositions bs) bs.length k + 1) :: out)
            (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
            (accCount + 3) pv hpvCursor hkrOut (by intro h; exact absurd h hsp) hmap' hcnt' hval' with
          ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
          ⟨j1, S2, r0, hreach, hstep0, hDid, hlt2, hcommaD, hbr5D, hbrcD⟩
        · have hpvCnt : pv.count = pv.tokens.length := by
            refine parseValueRev_count (ByteString.literal bs) (D bs (D bs kr.next + 1))
              (Limits.default.maxDepth - sp)
              (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                  epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                kr.token ::
                Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                  epAt (entryPositions bs) bs.length k + 1⟩ :: acc) pv ?_
            rw [show (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                  epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                kr.token ::
                Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                  epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length =
              accCount + 3 from by
              simp only [List.length_cons]; omega]
            exact hval'
          have hltT : bs.length - pv.next < bs.length - i := by
            have h1 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < pv.next := pv.consumed
            have h2 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < kr.next := kr.consumed
            have h3 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
            have h4 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
            have h5 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
              skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
            have h6 : i ≤ skipFrom (ByteString.literal bs) i := skipFrom_ge (ByteString.literal bs) i
            have h7 : skipFrom (ByteString.literal bs) i + 1 ≤
                skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) :=
              skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
            omega
          have hsimT := ih pv.next hltT
          have hclose0 : ByteAtB (ByteString.literal bs) t0.next 0x7D = true := by
            rw [← hnextT]; exact hclose
          obtain ⟨jT, S3, hreachT, hsp3, hframe3, hstk3, hmap3, hlen3, hcur3, hout3⟩ :=
            hsimT.members.done S2.k S2.sp S2.frame S2.stk S2.p S2.out pv.tokens pv.count t0
              (by rw [hsp2]; exact hsp) (by rw [hframe2]) hcur2 hout2 hmap2 hpvCnt
              (by rw [hsp2]; exact htail) hclose0
          have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
            cases S2
            rfl
          rw [hS2] at hreachT
          refine ⟨1 + 1 + 1 + 1 + j1 + jT, S3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact reach_trans _ _ _ _ _
              (reach_trans _ _ _ _ _
                (reach_trans _ _ _ _ _
                  (reach_trans _ _ _ _ _
                    (reach_trans _ _ _ _ _ (reach_one _ _ _ _ _ _ _ _ _ hstepP)
                      (reach_one _ _ _ _ _ _ _ _ _ hstepK0))
                    (reach_one _ _ _ _ _ _ _ _ _ hkeyStep'))
                  (reach_one _ _ _ _ _ _ _ _ _ hstepColon))
                hreach)
              hreachT
          · rw [hsp3, hsp2]
          · rw [hframe3, hframe2, hframe]
          · rw [hstk3, hstk2]
          · rw [htoks]; exact hmap3
          · rw [htcnt]; exact hlen3
          · rw [hnextT]; exact hcur3
          · rw [hnextT]; exact hout3
        · exfalso
          have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) pv.next]? ≠ some 0x2C := by
            rw [show skipFrom (ByteString.literal bs) pv.next = pv.next from hDid]
            exact not_some_of_byteAtB_false hcommaD
          have hstopT := parseMembersTailRev_stop (ByteString.literal bs) pv.next
            (Limits.default.maxDepth - sp) pv.tokens pv.count hnc t0 htail
          rw [hnextT, hstopT.2.2, show skipFrom (ByteString.literal bs) pv.next = pv.next from hDid] at hclose
          rw [hbrcD] at hclose
          cases hclose
      · have hstop := parseMembersTailRev_stop (ByteString.literal bs) i
          (Limits.default.maxDepth - sp) acc accCount hcomma t hdone
        have hdidem : D bs (skipFrom (ByteString.literal bs) i) = D bs i := by
          change skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i) = skipFrom (ByteString.literal bs) i
          exact skipFrom_idem (ByteString.literal bs) i
        have hlenout : out.length = acc.length := by
          rw [← hacc, List.length_map]
        refine ⟨0, ⟨k, sp, frame, stk, p, out⟩, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact reach_zero bs (entryPositions bs) xp hi bs.length .afterValue ⟨k, sp, frame, stk, p, out⟩
        · rw [hstop.1]; exact hacc
        · rw [hstop.2.1, hcnt]; exact hlenout
        · rw [hstop.2.2, hdidem]; exact hk
        · rw [hstop.2.2, hdidem]; exact hout
    · rintro k sp frame stk p out acc accCount e hsp hframe hk hout hacc hcnt hf
      have hres : ArrayTailResume bs (entryPositions bs) bs.length k i out acc accCount :=
        ⟨hk, hacc, hcnt, rfl⟩
      have hp30 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by
        have := epAt_entry_le bs k
        omega
      obtain ⟨hcomma, hcases⟩ := parseMembersTailRev_fail_inv (h := ⟨e, hf⟩)
      have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = 0x2C := by
        rw [hk]
        have hc := hcomma
        rw [literal_getElem?_eq] at hc
        exact atB_eq_of_getElem? hc
      have hklt : epAt (entryPositions bs) bs.length k < bs.length :=
        atB_lt_of_ne_zero (by rw [hbyte]; decide)
      have houtK : (alignCarry bs (epAt (entryPositions bs) bs.length k)).inside = false := by
        rw [hk]; exact hout
      have houtV : (alignCarry bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))).inside = false := by
        have hstep : (alignCarry bs (skipFrom (ByteString.literal bs) i + 1)).inside = false := by
          have h1 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
            outside_step_delim hklt hbyte (by decide) houtK
          rwa [hk] at h1
        exact outside_of_skipFrom (by
          have hg := length_gt_of_get? hcomma
          rw [literal_length] at hg
          exact Nat.succ_le_of_lt hg) hstep
      have hp31 : epAt (entryPositions bs) bs.length k + 1 < 2 ^ 30 := by omega
      obtain ⟨hstepC, -, hskipC, -⟩ :=
        objectTail_comma Limits.default bs (entryPositions bs) xp hi bs.length k sp stk out i
          (Limits.default.maxDepth - sp) acc accCount hres hsp hbyte hp30 hp31
      have hstepP : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
          ⟨k, sp, frame, stk, p, out⟩ =
          .cont .objKey ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
            recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
        rw [hframe]
        rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
          k sp 0 stk p (epAt (entryPositions bs) bs.length k) out]
        exact hstepC
      have hkeyStart : epAt (entryPositions bs) bs.length (k + 1) =
          skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) := by
        have hdelim : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length k)) = true := by
          rw [alignByte_eq_atB hklt, hbyte]; decide
        have hs := epAt_succ_of_delim bs k (epAt (entryPositions bs) bs.length k) rfl hdelim
        rw [hs, ← hskipC]
      rcases hcases with hkeyFail | ⟨kr, hkey, hcase⟩
      · obtain ⟨e0, hkeyFail'⟩ := hkeyFail
        by_cases hq : atB bs (epAt (entryPositions bs) bs.length (k + 1)) = 0x22
        · have hstepK0 : step Limits.default bs (entryPositions bs) xp hi bs.length .objKey
              ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
              .cont .keyBody ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
            simpa using step_objKey_quote Limits.default bs (entryPositions bs) xp hi bs.length
              (k + 1) sp 0 stk (epAt (entryPositions bs) bs.length k)
              (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out) hq
          have hqLt : epAt (entryPositions bs) bs.length (k + 1) < bs.length :=
            atB_lt_of_ne_zero (by rw [hq]; decide)
          have hqStart : atB bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) = 0x22 := by
            rw [← hkeyStart]; exact hq
          have hentryK : entryAt bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) = true := by
            rw [← hkeyStart]
            exact entryAt_of_epAt rfl hqLt
          obtain ⟨r1, hstepHalt⟩ :=
            (keySim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8).fail
              (k + 1) sp 0 stk (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
              (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
              e0 hkeyStart hentryK hqStart houtV hkeyFail'
          have hstepHalt' : step Limits.default bs (entryPositions bs) xp hi bs.length .keyBody
              ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
              .halt (.refused r1) := by
            simpa [hkeyStart] using hstepHalt
          refine ⟨1 + 1, .keyBody, ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩,
            r1, ?_, hstepHalt'⟩
          exact reach_trans _ _ _ _ _
            (reach_one _ _ _ _ _ _ _ _ _ hstepP) (reach_one _ _ _ _ _ _ _ _ _ hstepK0)
        · have hstepHalt : step Limits.default bs (entryPositions bs) xp hi bs.length .objKey
              ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
              .halt (refAt bs rUnexpectedByte (epAt (entryPositions bs) bs.length (k + 1))) := by
            simp [step, hq]
          refine ⟨1, .objKey, ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩,
            _, ?_, hstepHalt⟩
          exact reach_one _ _ _ _ _ _ _ _ _ hstepP
      · have hqRef : (ByteString.literal bs)[skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)]? = some 0x22 :=
          parseKeyRev_done_quote hkey
        have hqL : bs[skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)]? = some 0x22 := by
          rwa [literal_getElem?_eq] at hqRef
        have hatBq : atB bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) = 0x22 :=
          atB_eq_of_getElem? hqL
        have hqAt : atB bs (epAt (entryPositions bs) bs.length (k + 1)) = 0x22 := by
          rw [hkeyStart]; exact hatBq
        have hqLt : epAt (entryPositions bs) bs.length (k + 1) < bs.length :=
          atB_lt_of_ne_zero (by rw [hqAt]; decide)
        have hentryK : entryAt bs (epAt (entryPositions bs) bs.length (k + 1)) = true :=
          entryAt_of_epAt rfl hqLt
        have hentryK' : entryAt bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) = true := by
          rw [← hkeyStart]; exact hentryK
        obtain ⟨cs, stop, hscan, _, hkrNext⟩ := parseKeyRev_done_inv hkey
        have hnextK : epAt (entryPositions bs) bs.length (k + 2) < bs.length :=
          quote_next_lt_of_scan hkeyStart hentryK' hatBq houtV hscan
        have hstepK0 : step Limits.default bs (entryPositions bs) xp hi bs.length .objKey
            ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
            .cont .keyBody ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
          simpa using step_objKey_quote Limits.default bs (entryPositions bs) xp hi bs.length
            (k + 1) sp 0 stk (epAt (entryPositions bs) bs.length k)
            (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out) hqAt
        rcases hcase with hcolonF | ⟨hcolonT, hcase2⟩
        · have hstop := scanStop_eq_epAt_succ hkeyStart hentryK' hatBq houtV hnextK hscan
          obtain ⟨hpq, _, hqbyte, _, _, _, hnoentry, hopen, _⟩ :=
            quoteClose_facts hkeyStart hentryK' hatBq houtV hnextK
          have hwalk : walkBody bs xp hi (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
              (epAt (entryPositions bs) bs.length (k + 2)) = .ok () :=
            (walkBody_iff_scanCharsEnd bs xp hi (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
              (epAt (entryPositions bs) bs.length (k + 2)) hpq hnextK hopen houtV hqbyte hnoentry hxp hhi hutf8).mp
              ⟨cs, stop, hscan, hstop⟩
          obtain ⟨hkeyStep0, -, -, hkeyCur⟩ :=
            step_keyBody_ok Limits.default bs (entryPositions bs) xp hi bs.length (k + 1) sp 0 stk
              (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
              (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
              rfl rfl hlen hkeyStart hentryK' hatBq houtV hnextK hxp hhi hutf8 hwalk
          have hkeyStep' : step Limits.default bs (entryPositions bs) xp hi bs.length .keyBody
              ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
              .cont .expectColon ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
            simpa [hkeyStart] using hkeyStep0
          have hcursor : epAt (entryPositions bs) bs.length (k + 3) = D bs kr.next := by
            rw [hkeyCur, ← hstop, hkrNext]
          have hcolonAtF : atB bs (epAt (entryPositions bs) bs.length (k + 3)) ≠ 0x3A := by
            intro h3
            have hsome : (ByteString.literal bs)[D bs kr.next]? = some 0x3A := by
              rw [literal_getElem?_eq]
              exact getElem?_eq_some_of_atB_eq (by rw [← hcursor]; exact h3) (by decide)
            exact (not_some_of_byteAtB_false hcolonF) hsome
          have hstepHalt : step Limits.default bs (entryPositions bs) xp hi bs.length .expectColon
              ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
              .halt (refAt bs rExpectedColon (epAt (entryPositions bs) bs.length (k + 3))) := by
            simp [step, hcolonAtF]
          refine ⟨1 + 1 + 1, .expectColon, ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
              recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩,
            _, ?_, hstepHalt⟩
          exact reach_trans _ _ _ _ _
            (reach_trans _ _ _ _ _
              (reach_one _ _ _ _ _ _ _ _ _ hstepP) (reach_one _ _ _ _ _ _ _ _ _ hstepK0))
            (reach_one _ _ _ _ _ _ _ _ _ hkeyStep')
        · have hksim := keySim bs (entryPositions bs) xp hi bs.length rfl rfl hlen hxp hhi hutf8
          obtain ⟨hkeyStep, hkrTok, _, hkrCursor, hkrOut⟩ :=
            hksim.done (k + 1) sp 0 stk (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
              (recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
              kr hkeyStart hentryK' hatBq houtV hnextK hkey hcolonT
          have hkeyStep' : step Limits.default bs (entryPositions bs) xp hi bs.length .keyBody
              ⟨k + 2, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
              .cont .expectColon ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
            simpa [hkeyStart] using hkeyStep
          have hcolonAt : atB bs (epAt (entryPositions bs) bs.length (k + 3)) = 0x3A := by
            rw [hkrCursor]; exact atB_of_byteAtB_true hcolonT
          have hcolonLt : epAt (entryPositions bs) bs.length (k + 3) < bs.length := by
            rw [hkrCursor]; exact lt_of_byteAtB_true hcolonT
          have hdelimColon : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length (k + 3))) = true := by
            rw [alignByte_eq_atB hcolonLt, hcolonAt]; decide
          have hstepColon : step Limits.default bs (entryPositions bs) xp hi bs.length .expectColon
              ⟨k + 3, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 1),
                recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ =
              .cont .value ⟨k + 4, sp, 0, stk, epAt (entryPositions bs) bs.length (k + 3),
                recWord 5 (epAt (entryPositions bs) bs.length (k + 3)) (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                  recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ :=
            step_expectColon Limits.default bs (entryPositions bs) xp hi bs.length
              (k + 3) sp 0 stk (epAt (entryPositions bs) bs.length (k + 1))
              (recWord 10 (epAt (entryPositions bs) bs.length (k + 1)) (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out)
              hcolonAt
          have hcolonSucc : epAt (entryPositions bs) bs.length (k + 4) =
              skipFrom (ByteString.literal bs) (epAt (entryPositions bs) bs.length (k + 3) + 1) :=
            epAt_succ_of_delim bs (k + 3) (epAt (entryPositions bs) bs.length (k + 3)) rfl hdelimColon
          have hpvCursor : epAt (entryPositions bs) bs.length (k + 4) = D bs (D bs kr.next + 1) := by
            rw [hcolonSucc, hkrCursor]
          have hltV : bs.length - D bs (D bs kr.next + 1) < bs.length - i := by
            have h1 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
            have h2 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < kr.next := kr.consumed
            have h3 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
            have h4 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
              skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
            have h5 : i ≤ skipFrom (ByteString.literal bs) i := skipFrom_ge (ByteString.literal bs) i
            have h6 : skipFrom (ByteString.literal bs) i + 1 ≤
                skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) :=
              skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
            change bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < bs.length - i
            omega
          have hsimV := ih (D bs (D bs kr.next + 1)) hltV
          have hkeyTok : recordToken (recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
              (epAt (entryPositions bs) bs.length (k + 2) + 1)) = kr.token := by
            rw [hkrTok, hkeyStart]
            exact recordToken_recWord_string (by omega) (by omega)
          have hcolonTok : recordToken (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
              (epAt (entryPositions bs) bs.length (k + 3) + 1)) =
              Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ :=
            recordToken_recWord_colon (by omega) (by omega)
          have hcommaTok : recordToken (recWord 4 (epAt (entryPositions bs) bs.length k)
              (epAt (entryPositions bs) bs.length k + 1)) =
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :=
            recordToken_recWord_comma (by omega) (by omega)
          have hmap' : (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
                (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
              recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
                (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
              recWord 4 (epAt (entryPositions bs) bs.length k)
                (epAt (entryPositions bs) bs.length k + 1) :: out).map recordToken =
              Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                  epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                kr.token ::
                Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                  epAt (entryPositions bs) bs.length k + 1⟩ :: acc := by
            simp only [List.map_cons, hcolonTok, hkeyTok, hcommaTok, hacc]
          have hcnt' : accCount + 3 =
              (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                  epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                kr.token ::
                Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                  epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length := by
            simp only [List.length_cons]
            omega
          rcases hcase2 with hvalFail | ⟨pv, hvalDone, htailFail⟩
          · obtain ⟨e1, hvalFail'⟩ := hvalFail
            have hval' : parseValueRev (ByteString.literal bs) (D bs (D bs kr.next + 1))
                (Limits.default.maxDepth - sp)
                (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                    epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                  kr.token ::
                  Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                    epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                (accCount + 3) = .fail e1 := by
              simpa [D, hkrCursor, hk] using hvalFail'
            obtain ⟨j1, ph1, S2, r1, hreach, hstepHalt⟩ :=
              hsimV.value.fail (k + 4) sp 0 stk (epAt (entryPositions bs) bs.length (k + 3))
                (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
                    (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                  recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
                    (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 4 (epAt (entryPositions bs) bs.length k)
                    (epAt (entryPositions bs) bs.length k + 1) :: out)
                (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                    epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                  kr.token ::
                  Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                    epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                (accCount + 3) e1 hpvCursor hkrOut (by intro h; exact absurd h hsp) hmap' hcnt' hval'
            refine ⟨1 + 1 + 1 + 1 + j1, ph1, S2, r1, ?_, hstepHalt⟩
            have r1 := reach_one _ _ _ _ _ _ _ _ _ hstepP
            have r2 := reach_one _ _ _ _ _ _ _ _ _ hstepK0
            have r3 := reach_one _ _ _ _ _ _ _ _ _ hkeyStep'
            have r4 := reach_one _ _ _ _ _ _ _ _ _ hstepColon
            have r12 := reach_trans _ _ _ _ _ r1 r2
            have r123 := reach_trans _ _ _ _ _ r12 r3
            exact reach_trans _ _ _ _ _ (reach_trans _ _ _ _ _ r123 r4) hreach
          · have hpvCnt : pv.count = pv.tokens.length := by
              refine parseValueRev_count (ByteString.literal bs) (D bs (D bs kr.next + 1))
                (Limits.default.maxDepth - sp)
                (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                    epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                  kr.token ::
                  Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                    epAt (entryPositions bs) bs.length k + 1⟩ :: acc) pv ?_
              rw [show (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                    epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                  kr.token ::
                  Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                    epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length =
                accCount + 3 from by
                simp only [List.length_cons]; omega]
              simpa [D, hkrCursor, hk] using hvalDone
            have hltT : bs.length - pv.next < bs.length - i := by
              have h1 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < pv.next := pv.consumed
              have h2 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < kr.next := kr.consumed
              have h3 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
              have h4 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
              have h5 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                  skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
                skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
              have h6 : i ≤ skipFrom (ByteString.literal bs) i := skipFrom_ge (ByteString.literal bs) i
              have h7 : skipFrom (ByteString.literal bs) i + 1 ≤
                  skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) :=
                skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
              omega
            have hsimT := ih pv.next hltT
            obtain ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
              ⟨j1, S2, r0, hreach, hstep0, hDid, hlt2, hcommaD, hbr5D, hbrcD⟩ :=
              hsimV.value.done (k + 4) sp 0 stk (epAt (entryPositions bs) bs.length (k + 3))
                (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
                    (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
                  recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
                    (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
                  recWord 4 (epAt (entryPositions bs) bs.length k)
                    (epAt (entryPositions bs) bs.length k + 1) :: out)
                (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                    epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                  kr.token ::
                  Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                    epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
                (accCount + 3) pv hpvCursor hkrOut (by intro h; exact absurd h hsp) hmap' hcnt'
                (by simpa [D, hkrCursor, hk] using hvalDone)
            · obtain ⟨e0, htailFail'⟩ := htailFail
              obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
                hsimT.members.fail S2.k S2.sp S2.frame S2.stk S2.p S2.out pv.tokens pv.count e0
                  (by rw [hsp2]; exact hsp) (by rw [hframe2]) hcur2 hout2 hmap2 hpvCnt
                  (by rw [hsp2]; exact htailFail')
              have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
                cases S2
                rfl
              rw [hS2] at hreachT
              refine ⟨1 + 1 + 1 + 1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
              have r1 := reach_one _ _ _ _ _ _ _ _ _ hstepP
              have r2 := reach_one _ _ _ _ _ _ _ _ _ hstepK0
              have r3 := reach_one _ _ _ _ _ _ _ _ _ hkeyStep'
              have r4 := reach_one _ _ _ _ _ _ _ _ _ hstepColon
              have r12 := reach_trans _ _ _ _ _ r1 r2
              have r123 := reach_trans _ _ _ _ _ r12 r3
              have r1234 := reach_trans _ _ _ _ _ r123 r4
              exact reach_trans _ _ _ _ _ (reach_trans _ _ _ _ _ r1234 hreach) hreachT
            · refine ⟨1 + 1 + 1 + 1 + j1, .value, S2, r0, ?_, hstep0⟩
              have r1 := reach_one _ _ _ _ _ _ _ _ _ hstepP
              have r2 := reach_one _ _ _ _ _ _ _ _ _ hstepK0
              have r3 := reach_one _ _ _ _ _ _ _ _ _ hkeyStep'
              have r4 := reach_one _ _ _ _ _ _ _ _ _ hstepColon
              have r12 := reach_trans _ _ _ _ _ r1 r2
              have r123 := reach_trans _ _ _ _ _ r12 r3
              have r1234 := reach_trans _ _ _ _ _ r123 r4
              exact reach_trans _ _ _ _ _ r1234 hreach
    · rintro k sp frame stk p out acc accCount t hsp hframe hk hout hacc hcnt hdone hcloseF
      have hres : ArrayTailResume bs (entryPositions bs) bs.length k i out acc accCount :=
        ⟨hk, hacc, hcnt, rfl⟩
      have hp30 : epAt (entryPositions bs) bs.length k < 2 ^ 30 := by
        have := epAt_entry_le bs k
        omega
      by_cases hcomma : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? = some 0x2C
      · have hbyte : atB bs (epAt (entryPositions bs) bs.length k) = 0x2C := by
          rw [hk]
          have hc := hcomma
          rw [literal_getElem?_eq] at hc
          exact atB_eq_of_getElem? hc
        have hklt : epAt (entryPositions bs) bs.length k < bs.length :=
          atB_lt_of_ne_zero (by rw [hbyte]; decide)
        have houtK : (alignCarry bs (epAt (entryPositions bs) bs.length k)).inside = false := by
          rw [hk]; exact hout
        have houtV : (alignCarry bs (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))).inside = false := by
          have hstep : (alignCarry bs (skipFrom (ByteString.literal bs) i + 1)).inside = false := by
            have h1 : (alignCarry bs (epAt (entryPositions bs) bs.length k + 1)).inside = false :=
              outside_step_delim hklt hbyte (by decide) houtK
            rwa [hk] at h1
          exact outside_of_skipFrom (by
            have hg := length_gt_of_get? hcomma
            rw [literal_length] at hg
            omega) hstep
        have hp31 : epAt (entryPositions bs) bs.length k + 1 < 2 ^ 30 := by omega
        obtain ⟨hstepC, _, hskipC, hinv⟩ :=
          objectTail_comma Limits.default bs (entryPositions bs) xp hi bs.length k sp stk out i
            (Limits.default.maxDepth - sp) acc accCount hres hsp hbyte hp30 hp31
        obtain ⟨kr, pv, t0, hkey, hcolonT, hval, htail, _, _, hnextT⟩ := hinv t hdone
        have hstepP : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
            ⟨k, sp, frame, stk, p, out⟩ =
            .cont .objKey ⟨k + 1, sp, 0, stk, epAt (entryPositions bs) bs.length k,
              recWord 4 (epAt (entryPositions bs) bs.length k) (epAt (entryPositions bs) bs.length k + 1) :: out⟩ := by
          rw [hframe]
          rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
            k sp 0 stk p (epAt (entryPositions bs) bs.length k) out]
          exact hstepC
        have hwalk := memberKeyValueWalk (bs := bs) (xp := xp) (hi := hi) (k := k) (sp := sp)
          (stk := stk) (out := out) (i := i) hlen hxp hhi hutf8 hkey hcolonT hskipC hklt hbyte houtV
        have hstepK0 := hwalk.step0
        have hkeyStep' := hwalk.step1
        have hstepColon := hwalk.step2
        have hpvCursor := hwalk.cursor
        have hkrOut := hwalk.outside
        have hkeyTok := hwalk.keyTok
        have hkrCursor := hwalk.keyCursor
        have hltV : bs.length - D bs (D bs kr.next + 1) < bs.length - i := by
          have h1 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
          have h2 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < kr.next := kr.consumed
          have h3 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
          have h4 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
              skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
            skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
          have h5 : i ≤ skipFrom (ByteString.literal bs) i := skipFrom_ge (ByteString.literal bs) i
          have h6 : skipFrom (ByteString.literal bs) i + 1 ≤
              skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) :=
            skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
          have hkrLe : kr.next ≤ bs.length := by
            obtain ⟨_, stop, _, _, hkrNext⟩ := parseKeyRev_done_inv hkey
            rw [hkrNext]
            simpa [ByteString.size_literal] using stop.2
          change bs.length - skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < bs.length - i
          omega
        have hsimV := ih (D bs (D bs kr.next + 1)) hltV
        have hcolonLt : epAt (entryPositions bs) bs.length (k + 3) < bs.length := by
          rw [hwalk.keyCursor]; exact lt_of_byteAtB_true hcolonT
        have hcolonTok : recordToken (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
            (epAt (entryPositions bs) bs.length (k + 3) + 1)) =
            Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
              epAt (entryPositions bs) bs.length (k + 3) + 1⟩ :=
          recordToken_recWord_colon (by omega) (by omega)
        have hcommaTok : recordToken (recWord 4 (epAt (entryPositions bs) bs.length k)
            (epAt (entryPositions bs) bs.length k + 1)) =
            Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
              epAt (entryPositions bs) bs.length k + 1⟩ :=
          recordToken_recWord_comma (by omega) (by omega)
        have hmap' : (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
              (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
            recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
              (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
            recWord 4 (epAt (entryPositions bs) bs.length k)
              (epAt (entryPositions bs) bs.length k + 1) :: out).map recordToken =
            Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc := by
          simp only [List.map_cons, hcolonTok, hkeyTok, hcommaTok, hacc]
        have hcnt' : accCount + 3 =
            (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length := by
          simp only [List.length_cons]
          omega
        have hval' : parseValueRev (ByteString.literal bs) (D bs (D bs kr.next + 1))
            (Limits.default.maxDepth - sp)
            (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
            (accCount + 3) = .done pv := by
          simpa [D, hkrCursor, hk] using hval
        rcases hsimV.value.done (k + 4) sp 0 stk (epAt (entryPositions bs) bs.length (k + 3))
            (recWord 5 (epAt (entryPositions bs) bs.length (k + 3))
                (epAt (entryPositions bs) bs.length (k + 3) + 1) ::
              recWord 10 (epAt (entryPositions bs) bs.length (k + 1))
                (epAt (entryPositions bs) bs.length (k + 2) + 1) ::
              recWord 4 (epAt (entryPositions bs) bs.length k)
                (epAt (entryPositions bs) bs.length k + 1) :: out)
            (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
              kr.token ::
              Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                epAt (entryPositions bs) bs.length k + 1⟩ :: acc)
            (accCount + 3) pv hpvCursor hkrOut (by intro h; exact absurd h hsp) hmap' hcnt' hval' with
          ⟨j1, S2, hreach, hsp2, hframe2, hstk2, hmap2, hcur2, hout2⟩ |
          ⟨j1, S2, r0, hreach, hstep0, hDid, hlt2, hcommaD, hbr5D, hbrcD⟩
        · have hpvCnt : pv.count = pv.tokens.length := by
            refine parseValueRev_count (ByteString.literal bs) (D bs (D bs kr.next + 1))
              (Limits.default.maxDepth - sp)
              (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                  epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                kr.token ::
                Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                  epAt (entryPositions bs) bs.length k + 1⟩ :: acc) pv ?_
            rw [show (Token.punct Punct.colon ⟨epAt (entryPositions bs) bs.length (k + 3),
                  epAt (entryPositions bs) bs.length (k + 3) + 1⟩ ::
                kr.token ::
                Token.punct Punct.comma ⟨epAt (entryPositions bs) bs.length k,
                  epAt (entryPositions bs) bs.length k + 1⟩ :: acc).length =
              accCount + 3 from by
              simp only [List.length_cons]; omega]
            exact hval'
          have hltT : bs.length - pv.next < bs.length - i := by
            have h1 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) < pv.next := pv.consumed
            have h2 : skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) < kr.next := kr.consumed
            have h3 := skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
            have h4 : kr.next ≤ skipFrom (ByteString.literal bs) kr.next := skipFrom_ge (ByteString.literal bs) kr.next
            have h5 : skipFrom (ByteString.literal bs) kr.next + 1 ≤
                skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1) :=
              skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) kr.next + 1)
            have h6 : i ≤ skipFrom (ByteString.literal bs) i := skipFrom_ge (ByteString.literal bs) i
            have h7 : skipFrom (ByteString.literal bs) i + 1 ≤
                skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) :=
              skipFrom_ge (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
            omega
          have hsimT := ih pv.next hltT
          have hcloseF0 : ByteAtB (ByteString.literal bs) t0.next 0x7D = false := by
            rw [← hnextT]; exact hcloseF
          obtain ⟨jT, phT, S3, rT, hreachT, hstepT⟩ :=
            hsimT.members.doneHalt S2.k S2.sp S2.frame S2.stk S2.p S2.out pv.tokens pv.count t0
              (by rw [hsp2]; exact hsp) (by rw [hframe2]) hcur2 hout2 hmap2 hpvCnt
              (by rw [hsp2]; exact htail) hcloseF0
          have hS2 : (⟨S2.k, S2.sp, S2.frame, S2.stk, S2.p, S2.out⟩ : WSt) = S2 := by
            cases S2
            rfl
          rw [hS2] at hreachT
          refine ⟨1 + 1 + 1 + 1 + j1 + jT, phT, S3, rT, ?_, hstepT⟩
          have r1 := reach_one _ _ _ _ _ _ _ _ _ hstepP
          have r2 := reach_one _ _ _ _ _ _ _ _ _ hstepK0
          have r3 := reach_one _ _ _ _ _ _ _ _ _ hkeyStep'
          have r4 := reach_one _ _ _ _ _ _ _ _ _ hstepColon
          have r12 := reach_trans _ _ _ _ _ r1 r2
          have r123 := reach_trans _ _ _ _ _ r12 r3
          have r1234 := reach_trans _ _ _ _ _ r123 r4
          exact reach_trans _ _ _ _ _ (reach_trans _ _ _ _ _ r1234 hreach) hreachT
        · refine ⟨1 + 1 + 1 + 1 + j1, .value, S2, r0, ?_, hstep0⟩
          have r1 := reach_one _ _ _ _ _ _ _ _ _ hstepP
          have r2 := reach_one _ _ _ _ _ _ _ _ _ hstepK0
          have r3 := reach_one _ _ _ _ _ _ _ _ _ hkeyStep'
          have r4 := reach_one _ _ _ _ _ _ _ _ _ hstepColon
          have r12 := reach_trans _ _ _ _ _ r1 r2
          have r123 := reach_trans _ _ _ _ _ r12 r3
          have r1234 := reach_trans _ _ _ _ _ r123 r4
          exact reach_trans _ _ _ _ _ r1234 hreach
      · have hstop := parseMembersTailRev_stop (ByteString.literal bs) i
          (Limits.default.maxDepth - sp) acc accCount hcomma t hdone
        have hep : epAt (entryPositions bs) bs.length k = t.next := by
          rw [hstop.2.2]; exact hk
        have hopen : atB bs (epAt (entryPositions bs) bs.length k) ≠ 0x7D := by
          intro h7
          rw [hep] at h7
          have htrue : ByteAtB (ByteString.literal bs) t.next 0x7D = true := by
            rw [byteAtB_eq_true_iff, literal_getElem?_eq]
            exact getElem?_eq_some_of_atB_eq h7 (by decide)
          rw [htrue] at hcloseF
          cases hcloseF
        have hcommaAt : atB bs (epAt (entryPositions bs) bs.length k) ≠ 0x2C := by
          intro h2
          rw [hep] at h2
          have hsome : (ByteString.literal bs)[t.next]? = some 0x2C := by
            rw [literal_getElem?_eq]
            exact getElem?_eq_some_of_atB_eq h2 (by decide)
          rw [hstop.2.2] at hsome
          exact hcomma hsome
        have hstepHalt : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
            ⟨k, sp, frame, stk, p, out⟩ =
            .halt (.refused { status := statusInvalid, reason := rExpectedComma, offset := epAt (entryPositions bs) bs.length k }) := by
          have hh : step Limits.default bs (entryPositions bs) xp hi bs.length .afterValue
              ⟨k, sp, frame, stk, epAt (entryPositions bs) bs.length k, out⟩ =
              .halt (refAt bs rExpectedComma (epAt (entryPositions bs) bs.length k)) :=
            step_afterValue_object_halt Limits.default bs (entryPositions bs) xp hi bs.length
              k sp frame stk (epAt (entryPositions bs) bs.length k) out
              hsp hframe hopen hcommaAt
          rw [step_afterValue_p_irrel Limits.default bs (entryPositions bs) xp hi bs.length
            k sp frame stk p (epAt (entryPositions bs) bs.length k) out, hh]
          rw [show refAt bs rExpectedComma (epAt (entryPositions bs) bs.length k) =
            .refused { status := statusInvalid, reason := rExpectedComma, offset := epAt (entryPositions bs) bs.length k } from rfl]
        refine ⟨0, .afterValue, ⟨k, sp, frame, stk, p, out⟩,
          { status := statusInvalid, reason := rExpectedComma, offset := epAt (entryPositions bs) bs.length k },
          reach_zero bs (entryPositions bs) xp hi bs.length .afterValue ⟨k, sp, frame, stk, p, out⟩,
          hstepHalt⟩

/-- **The simulation family.**  Every reference call at a reachable cursor has a
walk counterpart: a completed value reaches the after-value state with the
reference's tokens, a completed element or member tail reaches its stop, and each
failing form reaches a halting step.  The recursion is on `n - i`, since every
call the reference makes moves the cursor strictly forward. -/
theorem simFamily (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs)) (i : Nat) : SimAt bs ep xp hi n i := by
  have H : ∀ m i, n - i = m → SimAt bs ep xp hi n i := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihm =>
      intro i hm
      exact simFamily_step bs ep xp hi n hep hn hlen hxp hhi hutf8 i
        (fun i' hlt => ihm (n - i') (by omega) i' rfl)
  exact H (n - i) i rfl

open LeanLLVM.JSON.Refinement

/-- The staged specialization of the simulation family. -/
theorem simFamily_strong (bs : List UInt8) (st : Staged)
    (hstage : stage Limits.default bs = .ok st) (i : Nat) :
    SimAt bs st.ep st.xp st.hi bs.length i := by
  obtain ⟨hep, hxp, hhi⟩ := stage_ok_fields Limits.default bs st hstage
  rw [hep, hxp, hhi]
  exact simFamily bs (entryPositions bs) (stagedEscapes bs) (anyHi bs) bs.length
    rfl rfl (stage_ok_len _ _ _ hstage) rfl rfl (stage_ok_utf8Chars _ _ _ hstage) i

/-- A reach followed by a halting step is the walk's halt. -/
private theorem walkRun_eq_halt_of_reach {bs : List UInt8} {st : Staged}
    {j : Nat} {q : Phase} {t : WSt} {o : POut}
    (hreach : Reach bs st.ep st.xp st.hi bs.length j .value {} q t)
    (hstep : step Limits.default bs st.ep st.xp st.hi bs.length q t = .halt o) :
    walkRun Limits.default bs st = o := by
  have hr := halt_of_reach bs st.ep st.xp st.hi bs.length hreach hstep
  rw [walkRun_eq_walkGo]
  refine walkGo_of_runTo_halt Limits.default bs st.ep st.xp st.hi bs.length
    (j + 1) (2 * st.ep.length + 1) .value {} o hr ?_
  have hrank := runTo_rank Limits.default bs st.ep st.xp st.hi bs.length j
    .value {} q t (by simp) (Nat.le_refl _) (by simp [fuelRank]) hreach
  simp only [fuelRank, Nat.sub_zero] at hrank
  omega

/-- At the first reference cursor the carry is outside a string. -/
private theorem outside_first (bs : List UInt8) :
    (alignCarry bs (skipFrom (ByteString.literal bs) 0)).inside = false := by
  have h0 : (alignCarry bs 0).inside = false := rfl
  exact outside_of_skipFrom (bs := bs) (p := 0) (Nat.zero_le _) h0

/-- Acceptance constructs the top-level value-resume premise. -/
theorem valueResume_of_accept (bs : List UInt8) (st : Staged)
    (hstage : stage Limits.default bs = .ok st) {ws : List UInt64}
    (hok : walkRun Limits.default bs st = .ok ws) :
    ∃ (j : Nat) (s : WSt) (pv : ParsedRev (skipFrom (ByteString.literal bs) 0)),
      ValueResume Limits.default bs st j s pv := by
  obtain ⟨hep, hxp, hhi⟩ := stage_ok_fields Limits.default bs st hstage
  have hnotlong := stage_ok_not_tooLong Limits.default bs st hstage
  have hbom := stage_ok_hasBOMB_false Limits.default bs st hstage
  have hutf8 := stage_ok_utf8Chars Limits.default bs st hstage
  have hsim := simFamily_strong bs st hstage (skipFrom (ByteString.literal bs) 0)
  have hfirst : epAt st.ep bs.length 0 = skipFrom (ByteString.literal bs) 0 := by
    rw [hep]; exact epAt_zero_eq_skipFrom_zero bs
  have hout0 := outside_first bs
  cases hparse : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) 0) Limits.default.maxDepth [] 0 with
  | fail e =>
      exfalso
      obtain ⟨j, ph', s', r, hreach, hstep⟩ := hsim.value.fail 0 0 0 [] 0 [] [] 0 e
        hfirst hout0 (by intro _; exact ⟨rfl, rfl⟩) (by simp) (by simp) hparse
      have h := walkRun_eq_halt_of_reach (st := st) (j := j) hreach hstep
      rw [h] at hok
      cases hok
  | done pv =>
      rcases hsim.value.done 0 0 0 [] 0 [] [] 0 pv hfirst hout0
          (by intro _; exact ⟨rfl, rfl⟩) (by simp) (by simp) hparse with
        ⟨j, s', hreach, hsp', hframe', hstk', hout', hcur', houtinv⟩ |
        ⟨j, s', r, hreach, hstep, hD, hlt, hc1, hc2, hc3⟩
      · refine ⟨j, s', pv, hfirst, ?_, hsp', hparse, hout', ?_, ?_⟩
        · have hjF : j < 2 * st.ep.length + 1 := by
            have hrank := runTo_rank Limits.default bs st.ep st.xp st.hi bs.length j
              .value {} .afterValue s' (by simp)
              (Nat.le_refl _) (by simp [fuelRank]) hreach
            simp only [fuelRank, Nat.sub_zero] at hrank
            omega
          exact runTo_trace Limits.default bs st.ep st.xp st.hi bs.length
            (2 * st.ep.length + 1) j .value {} .afterValue s' hjF hreach
        · simpa [D] using hcur'
        · have hlintrace : (.afterValue, s') ∈
              walkTrace Limits.default bs st.ep st.xp st.hi bs.length
                (2 * st.ep.length + 1) .value {} := by
            have hjF : j < 2 * st.ep.length + 1 := by
              have hrank := runTo_rank Limits.default bs st.ep st.xp st.hi bs.length j
                .value {} .afterValue s' (by simp)
                (Nat.le_refl _) (by simp [fuelRank]) hreach
              simp only [fuelRank, Nat.sub_zero] at hrank
              omega
            have htr := runTo_trace Limits.default bs st.ep st.xp st.hi bs.length
              (2 * st.ep.length + 1) j .value {} .afterValue s' hjF hreach
            exact (List.mem_iff_getElem?).mpr ⟨j, htr⟩
          have houtle : s'.out.length ≤ s'.k :=
            walkTrace_out_length_le Limits.default bs st.ep st.xp st.hi bs.length
              (2 * st.ep.length + 1) .value {} (by simp) (.afterValue, s') hlintrace
          have hkle : s'.k ≤ st.ep.length :=
            runTo_k_le Limits.default bs st.ep st.xp st.hi bs.length j .value
              {} .afterValue s' (by simp) (Nat.le_refl _) hreach
          have heple : st.ep.length ≤ bs.length := by
            rw [hep]; exact entryPositions_length_le bs
          have hm : ¬ bs.length > Limits.default.maxInput := by
            simpa [Limits.default, literal_length] using hnotlong
          have hlenmax : bs.length ≤ Limits.default.maxTokens := by
            simp [Limits.default] at hm ⊢
            omega
          have hcount : pv.tokens.length = s'.out.length := by
            rw [← hout', List.length_map]
          omega
      · exfalso
        have h := walkRun_eq_halt_of_reach (st := st) (j := j) hreach hstep
        rw [h] at hok
        cases hok

/-- A refused walk is a reference document error. -/
theorem walkRun_refused_parseBytes_error_default (bs : List UInt8) (st : Staged)
    (hstage : stage Limits.default bs = .ok st) {r : PRefusal}
    (hr : walkRun Limits.default bs st = .refused r) :
    ∃ e : ParseError, parseBytes Limits.default (ByteString.literal bs) = .error e := by
  obtain ⟨hep, hxp, hhi⟩ := stage_ok_fields Limits.default bs st hstage
  have hnotlong := stage_ok_not_tooLong Limits.default bs st hstage
  have hbom := stage_ok_hasBOMB_false Limits.default bs st hstage
  have hsim := simFamily_strong bs st hstage (skipFrom (ByteString.literal bs) 0)
  have hfirst : epAt st.ep bs.length 0 = skipFrom (ByteString.literal bs) 0 := by
    rw [hep]; exact epAt_zero_eq_skipFrom_zero bs
  have hout0 := outside_first bs
  cases hparse : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) 0) Limits.default.maxDepth [] 0 with
  | fail e =>
      refine ⟨e, ?_⟩
      rw [← parseBytesRev_eq]
      unfold parseBytesRev
      rw [if_neg hnotlong]
      simp [hbom, hparse]
  | done pv =>
      rcases hsim.value.done 0 0 0 [] 0 [] [] 0 pv hfirst hout0
          (by intro _; exact ⟨rfl, rfl⟩) (by simp) (by simp) hparse with
        ⟨j, s', hreach, hsp', hframe', hstk', hout', hcur', houtinv⟩ |
        ⟨j, s', r, hreach, hstep, hD, hlt, hc1, hc2, hc3⟩
      · obtain ⟨k, sp, frame, stk, p, out⟩ := s'
        simp only at hsp'
        subst hsp'
        have hcurD : epAt st.ep bs.length k = skipFrom (ByteString.literal bs) pv.next := by
          simpa [D] using hcur'
        have hltk : epAt st.ep bs.length k < bs.length := by
          by_cases hc : epAt st.ep bs.length k < bs.length
          · exact hc
          · exfalso
            have hstep : step Limits.default bs st.ep st.xp st.hi bs.length
                .afterValue ⟨k, 0, frame, stk, p, out⟩ = .halt (.ok out.reverse) := by
              rw [step_afterValue_zero, if_neg hc]
            have hr' := halt_of_reach bs st.ep st.xp st.hi bs.length hreach hstep
            have hjF : j + 1 ≤ 2 * st.ep.length + 1 := by
              have hrank := runTo_rank Limits.default bs st.ep st.xp st.hi bs.length j
                .value {} .afterValue ⟨k, 0, frame, stk, p, out⟩ (by simp)
                (Nat.le_refl _) (by simp [fuelRank]) hreach
              simp only [fuelRank, Nat.sub_zero] at hrank
              omega
            rw [walkRun_eq_walkGo] at hr
            have hok := walkGo_of_runTo_halt Limits.default bs st.ep st.xp st.hi bs.length
              (j + 1) (2 * st.ep.length + 1) .value {} (.ok out.reverse) hr' hjF
            rw [hok] at hr
            cases hr
        have hltD : skipFrom (ByteString.literal bs) pv.next <
            (ByteString.literal bs).length := by
          rw [← hcurD]
          simpa [literal_length] using hltk
        refine ⟨.invalid (.trailingData (skipFrom (ByteString.literal bs) pv.next)), ?_⟩
        rw [parseBytes_eq_boundary Limits.default bs pv hnotlong hbom hparse,
          if_pos hltD]
      · have hD' : skipFrom (ByteString.literal bs) pv.next = pv.next := by
          simpa [D] using hD
        have hltD : skipFrom (ByteString.literal bs) pv.next <
            (ByteString.literal bs).length := by
          rw [hD']
          simpa [literal_length] using hlt
        refine ⟨.invalid (.trailingData (skipFrom (ByteString.literal bs) pv.next)), ?_⟩
        rw [parseBytes_eq_boundary Limits.default bs pv hnotlong hbom hparse,
          if_pos hltD]

/-- Walk acceptance implies reference document acceptance. -/
theorem parseBytes_ok_of_walkRun_ok_default (bs : List UInt8) (st : Staged)
    (hstage : stage Limits.default bs = .ok st) {ws : List UInt64}
    (hok : walkRun Limits.default bs st = .ok ws) :
    ∃ t : Tape, parseBytes Limits.default (ByteString.literal bs) = .ok t := by
  obtain ⟨j, s, pv, hres⟩ := valueResume_of_accept bs st hstage hok
  exact (walkRun_ok_iff_of_valueResume Limits.default bs st hstage j s pv hres).1.1 ⟨ws, hok⟩

/-- Reference document acceptance implies walk acceptance. -/
theorem walkRun_ok_of_parseBytes_ok_default (bs : List UInt8) (st : Staged)
    (hstage : stage Limits.default bs = .ok st)
    {t : Tape} (ht : parseBytes Limits.default (ByteString.literal bs) = .ok t) :
    ∃ ws : List UInt64, walkRun Limits.default bs st = .ok ws := by
  cases h : walkRun Limits.default bs st with
  | ok ws => exact ⟨ws, rfl⟩
  | refused r =>
      obtain ⟨e, he⟩ := walkRun_refused_parseBytes_error_default bs st hstage h
      rw [ht] at he
      cases he

/-- At the default limits the walk decides the reference's documents. -/
theorem walkDecidesLikeReference_default :
    LeanLLVM.JSON.Refinement.WalkDecidesLikeReference Limits.default := by
  intro bs st hstage
  exact ⟨fun ⟨ws, hok⟩ => parseBytes_ok_of_walkRun_ok_default bs st hstage hok,
    fun ⟨t, ht⟩ => walkRun_ok_of_parseBytes_ok_default bs st hstage ht⟩

/-- Accepted producer records decode to the reference tape's tokens at the default limits. -/
theorem stagedTokensAgree_default :
    LeanLLVM.JSON.Refinement.StagedTokensAgree Limits.default := by
  intro bs ws hp
  unfold producer at hp
  cases hst : stage Limits.default bs with
  | error r =>
      rw [hst] at hp
      cases hp
  | ok st =>
      rw [hst] at hp
      obtain ⟨j, s, pv, hres⟩ := valueResume_of_accept bs st hst hp
      exact (walkRun_ok_iff_of_valueResume Limits.default bs st hst j s pv hres).2 ws hp

end LeanLLVM.Refinement
