/-
The walk model's body scan is the kernel scan, and the slice law at the walk's
own scan.

`JsonTapeProducer.bodyScan` is its own transcription of
`kernel/json/tape_bodyscan.h`; `JsonTapeBodyScan.twBodyScan` is the transcription
this development has already refined to the reading.  This module proves the two
are the same scan, then transports the slice law of `JsonTapePolicyScan` to the
walk's scan.

The simulation is indexed: the model's `bodyScanGo p f i acc` reads `p` from `i`,
while the transcription's `scanFrom (p.drop i) i found nc` reads the dropped
tail.  `bodyScanGo`'s `findCand` returns the first byte at or above `0xED`, which
is where `scanFrom`'s one-byte skips arrive (`scanFrom_skip_to`); the branch
arithmetic is `cp3`/`cp4` by `rfl`.  The fuel bound `p.length - i + 1 ≤ f` is the
one `bodyScan` itself uses.

The two transcriptions part company at one shape: an overlong four-byte
surrogate.  `F0 8D A0 80` masks to `cp4 = 0xD800`, so the model records
`sur := some 0` and keeps scanning, while `scanFrom` returns the surrogate
terminal.  `[0xF0,0x8D,0xA0,0x80,0xEF,0xBF,0xBE]` then leaves the model with
`nc = some 4` and the transcription with `nonchar = false`.  That byte string is
not valid UTF-8, and the dispatch's gate (`tape_flat.c`'s UTF-8 validation before
the scan guard) rejects it; the equivalence below therefore carries the
transcription's no-surrogate bit as a hypothesis, which is exactly that exclusion
at the scan.  The unguarded form is refuted by the `#guard`s at the foot.
-/
import LeanLLVM.JSON.Refinement.JsonTapePolicyScan

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

set_option autoImplicit false
set_option maxRecDepth 8000

/-! ### The model's branches at a candidate

`bodyScanGo` checks the candidate's tail with the same length tests the
transcription uses; these are the branch shapes the simulation needs. -/

/-- The `0xED` branch of the model at a candidate with one remembered byte. -/
private theorem bsg_ed_sur1 {p : List UInt8} {j f : Nat} {acc : ProducerBodyScan}
    {b1 : UInt8} {t1 : List UInt8}
    (hdrop : p.drop j = 0xED :: b1 :: t1)
    (h1 : (0xA0 : UInt8) ≤ b1) (h2 : b1 ≤ (0xBF : UInt8)) :
    bodyScanGo p (f + 1) j acc = { acc with sur := some j } := by
  have hin : j < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hin1 : j + 1 < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p j = 0xED := atB_eq_of_drop_cons hdrop
  have hdrop1 : p.drop (j + 1) = b1 :: t1 := atB_drop_succ hdrop
  have hatb1 : atB p (j + 1) = b1 := atB_eq_of_drop_cons hdrop1
  have hfind : findCand p j p.length = j := findCand_eq_self (by rw [hatb]; decide) p.length
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hatb1, hin1, h1, h2]

/-- The `0xED` branch of the model at a candidate whose one remembered byte is
not a surrogate continuation: the scan advances three bytes. -/
private theorem bsg_ed_nosur1 {p : List UInt8} {j f : Nat} {acc : ProducerBodyScan}
    {b1 : UInt8} {t1 : List UInt8}
    (hdrop : p.drop j = 0xED :: b1 :: t1)
    (hne : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8))) :
    bodyScanGo p (f + 1) j acc = bodyScanGo p f (j + 3) acc := by
  have hin : j < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hin1 : j + 1 < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p j = 0xED := atB_eq_of_drop_cons hdrop
  have hdrop1 : p.drop (j + 1) = b1 :: t1 := atB_drop_succ hdrop
  have hatb1 : atB p (j + 1) = b1 := atB_eq_of_drop_cons hdrop1
  have hfind : findCand p j p.length = j := findCand_eq_self (by rw [hatb]; decide) p.length
  have hcond : ¬ ((decide (j + 1 < p.length) && decide ((0xA0 : UInt8) ≤ b1) &&
      decide (b1 ≤ (0xBF : UInt8))) = true) := by
    simp [hin1, hne]
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hatb1, hcond]

/-- The `0xED` branch of the model at the last byte: no tail, advances three. -/
private theorem bsg_ed_end {p : List UInt8} {j f : Nat} {acc : ProducerBodyScan}
    (hdrop : p.drop j = [(0xED : UInt8)]) :
    bodyScanGo p (f + 1) j acc = bodyScanGo p f (j + 3) acc := by
  have hin : j < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hge : p.length ≤ j + 1 := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt : ¬ j + 1 < p.length := Nat.not_lt.mpr hge
  have hatb : atB p j = 0xED := atB_eq_of_drop_cons hdrop
  have hfind : findCand p j p.length = j := findCand_eq_self (by rw [hatb]; decide) p.length
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hlt]

/-- The three-byte branch of the model when its continuation is short. -/
private theorem bsg_three_short {p : List UInt8} {j f : Nat} {acc : ProducerBodyScan}
    {b0 : UInt8} {t : List UInt8}
    (hdrop : p.drop j = b0 :: t)
    (hne : b0 ≠ (0xED : UInt8)) (hge : (0xED : UInt8) ≤ b0) (hlt : b0 < (0xF0 : UInt8))
    (hshort : ¬ j + 2 < p.length) :
    bodyScanGo p (f + 1) j acc = bodyScanGo p f (j + 3) acc := by
  have hin : j < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p j = b0 := atB_eq_of_drop_cons hdrop
  have hfind : findCand p j p.length = j :=
    findCand_eq_self (by rw [hatb]; exact Nat.not_lt.mpr hge) p.length
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hne, hlt, hshort]

/-- The four-byte branch of the model when its continuation is short. -/
private theorem bsg_four_short {p : List UInt8} {j f : Nat} {acc : ProducerBodyScan}
    {b0 : UInt8} {t : List UInt8}
    (hdrop : p.drop j = b0 :: t)
    (hne : b0 ≠ (0xED : UInt8)) (hf0 : ¬ b0 < (0xF0 : UInt8)) (hlt : b0 < (0xF5 : UInt8))
    (hshort : ¬ j + 3 < p.length) :
    bodyScanGo p (f + 1) j acc = bodyScanGo p f (j + 4) acc := by
  have hin : j < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p j = b0 := atB_eq_of_drop_cons hdrop
  have hge : (0xED : UInt8) ≤ b0 :=
    UInt8.le_trans (by decide) (Nat.not_lt.mp hf0)
  have hfind : findCand p j p.length = j :=
    findCand_eq_self (by rw [hatb]; exact Nat.not_lt.mpr hge) p.length
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hne, hf0, hlt, hshort]

/-- The `0xF5..0xFF` branch of the model: skip a byte. -/
private theorem bsg_five {p : List UInt8} {j f : Nat} {acc : ProducerBodyScan}
    {b0 : UInt8} {t : List UInt8}
    (hdrop : p.drop j = b0 :: t)
    (hne : b0 ≠ (0xED : UInt8)) (hf0 : ¬ b0 < (0xF0 : UInt8)) (hf5 : ¬ b0 < (0xF5 : UInt8)) :
    bodyScanGo p (f + 1) j acc = bodyScanGo p f (j + 1) acc := by
  have hin : j < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p j = b0 := atB_eq_of_drop_cons hdrop
  have hge : (0xED : UInt8) ≤ b0 :=
    UInt8.le_trans (by decide) (Nat.not_lt.mp hf0)
  have hfind : findCand p j p.length = j :=
    findCand_eq_self (by rw [hatb]; exact Nat.not_lt.mpr hge) p.length
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hne, hf0, hf5]

/-! ### The simulation

The model's `nc` slot, read as a bit, is the transcription's accumulated
noncharacter bit at the same cursor, while the transcription never stops at a
surrogate.  The fuel bound covers the finder's jumps: each loop iteration
advances the cursor past where it started. -/

private theorem bodyScanGo_nc_aux_sur (p : List UInt8) :
    ∀ (f : Nat) (found : Bool) (nc0 i : Nat) (acc : ProducerBodyScan),
      acc.nc.isSome = found → p.length - i + 1 ≤ f →
      (scanFrom (p.drop i) i found nc0).surrogate = false →
      (bodyScanGo p f i acc).nc.isSome =
        (scanFrom (p.drop i) i found nc0).nonchar := by
  intro f
  induction f with
  | zero =>
      intro found nc0 i acc hnc hfuel hsur
      have h1 : 1 ≤ p.length - i + 1 := Nat.succ_le_succ (Nat.zero_le _)
      omega
  | succ f ih =>
      intro found nc0 i acc hnc hfuel hsur
      by_cases hin : i < p.length
      · let j := findCand p i p.length
        have hspec : i ≤ j ∧ j ≤ p.length ∧
            (∀ k, i ≤ k → k < j → atB p k < (0xED : UInt8)) ∧
            (j = p.length ∨ (0xED : UInt8) ≤ atB p j) :=
          findCand_spec p p.length i (Nat.le_of_lt hin) (Nat.sub_le _ _)
        obtain ⟨hji, hjn, hlo, hhi⟩ := hspec
        have hskipS : scanFrom (p.drop i) i found nc0 =
            scanFrom (p.drop j) j found nc0 := by
          have h := scanFrom_skip_to p (j - i) i found nc0 (fun k hk1 hk2 => by
            have hk : k < j := by omega
            simpa only [bodyAt, atB] using hlo k hk1 hk)
          simpa [show i + (j - i) = j from by omega] using h
        have hsurj : (scanFrom (p.drop j) j found nc0).surrogate = false := by
          rw [← hskipS]; exact hsur
        by_cases hjlt : j < p.length
        · have hcand : (0xED : UInt8) ≤ atB p j := by
            rcases hhi with h | h
            · omega
            · exact h
          have hfindj : findCand p j p.length = j :=
            findCand_eq_self (Nat.not_lt.mpr hcand) p.length
          have hskipG : bodyScanGo p (f + 1) i acc = bodyScanGo p (f + 1) j acc :=
            bodyScanGo_skip (Eq.trans (show findCand p i p.length = j from rfl) hfindj.symm)
          rw [hskipG]
          rw [hskipS]
          have hdrop : p.drop j = atB p j :: p.drop (j + 1) := by
            rw [List.drop_eq_getElem_cons hjlt, atB_eq_getElem hjlt]
          by_cases hced : atB p j = (0xED : UInt8)
          · -- the surrogate candidate
            have hdropED : p.drop j = (0xED : UInt8) :: p.drop (j + 1) := by
              rw [hdrop, hced]
            cases ht : p.drop (j + 1) with
            | nil =>
                have hd : p.drop j = [(0xED : UInt8)] := by rw [hdropED, ht]
                have hge1 : p.length ≤ j + 1 := by
                  have := congrArg List.length hd; simp at this; omega
                have hcond : ¬ (j + 1 < p.length ∧ (0xA0 : UInt8) ≤ bodyAt p (j + 1) ∧
                    bodyAt p (j + 1) ≤ (0xBF : UInt8)) :=
                  fun hh => Nat.not_lt.mpr hge1 hh.1
                rw [bsg_ed_end hd,
                  scanFrom_candidate_ed p j found nc0 hjlt
                    (by simpa only [bodyAt, atB] using hced), if_neg hcond]
                rw [scanFrom_candidate_ed p j found nc0 hjlt
                    (by simpa only [bodyAt, atB] using hced), if_neg hcond] at hsurj
                exact ih found nc0 (j + 3) acc hnc (by omega) hsurj
            | cons b1 t1 =>
                have hd : p.drop j = (0xED : UInt8) :: b1 :: t1 := by rw [hdropED, ht]
                have hlen : j + 1 < p.length := by
                  have := congrArg List.length hd; simp at this; omega
                have hd1 : p.drop (j + 1) = b1 :: t1 := atB_drop_succ hd
                have hb1 : bodyAt p (j + 1) = b1 := atB_eq_of_drop_cons hd1
                by_cases hsurb : (0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)
                · have hcond : j + 1 < p.length ∧ (0xA0 : UInt8) ≤ bodyAt p (j + 1) ∧
                      bodyAt p (j + 1) ≤ (0xBF : UInt8) := by
                    refine ⟨hlen, ?_, ?_⟩
                    · rw [hb1]; exact hsurb.1
                    · rw [hb1]; exact hsurb.2
                  rw [bsg_ed_sur1 hd hsurb.1 hsurb.2,
                    scanFrom_candidate_ed p j found nc0 hjlt
                      (by simpa only [bodyAt, atB] using hced), if_pos hcond]
                  exact hnc
                · have hcond : ¬ (j + 1 < p.length ∧ (0xA0 : UInt8) ≤ bodyAt p (j + 1) ∧
                      bodyAt p (j + 1) ≤ (0xBF : UInt8)) := by
                    intro hh
                    have h2a : (0xA0 : UInt8) ≤ b1 := by
                      have h := hh.2.1; rwa [hb1] at h
                    have h2b : b1 ≤ (0xBF : UInt8) := by
                      have h := hh.2.2; rwa [hb1] at h
                    exact hsurb ⟨h2a, h2b⟩
                  rw [bsg_ed_nosur1 hd hsurb,
                    scanFrom_candidate_ed p j found nc0 hjlt
                      (by simpa only [bodyAt, atB] using hced), if_neg hcond]
                  rw [scanFrom_candidate_ed p j found nc0 hjlt
                      (by simpa only [bodyAt, atB] using hced), if_neg hcond] at hsurj
                  exact ih found nc0 (j + 3) acc hnc (by omega) hsurj
          · by_cases hlt2 : atB p j < (0xF0 : UInt8)
            · -- the three-byte candidate
              by_cases h2 : j + 2 < p.length
              · have hdrop1 : p.drop (j + 1) = atB p (j + 1) :: p.drop (j + 2) := by
                  rw [List.drop_eq_getElem_cons (by omega), atB_eq_getElem (by omega)]
                have hdrop2 : p.drop (j + 2) = atB p (j + 2) :: p.drop (j + 3) := by
                  rw [List.drop_eq_getElem_cons h2, atB_eq_getElem h2]
                have hdrop3 : p.drop j =
                    atB p j :: atB p (j + 1) :: atB p (j + 2) :: p.drop (j + 3) := by
                  rw [hdrop, hdrop1, hdrop2]
                rw [bsg_three hdrop3 hced hcand hlt2,
                  scanFrom_candidate_three p j found nc0 hjlt
                    (by simpa only [bodyAt, atB] using hcand) hced hlt2,
                  if_pos h2]
                dsimp only
                by_cases hncP : ((producerCp3 (atB p j) (atB p (j + 1)) (atB p (j + 2)) ≥ 0xFDD0 &&
                    producerCp3 (atB p j) (atB p (j + 1)) (atB p (j + 2)) ≤ 0xFDEF) ||
                    ((producerCp3 (atB p j) (atB p (j + 1)) (atB p (j + 2)) &&& 0xFFFE) =
                      0xFFFE)) = true
                · have hncI : IsNoncharacter
                      (cp3 (bodyAt p j) (bodyAt p (j + 1)) (bodyAt p (j + 2))) = true :=
                    (nonchar_test_c_true
                      (producerCp3 (atB p j) (atB p (j + 1)) (atB p (j + 2)))).mp hncP
                  rw [if_pos hncP]
                  by_cases hf : found = true
                  · have hacc : acc.nc.isSome = true := by rw [hnc, hf]
                    rw [if_pos hacc, if_pos hncI, if_pos hf]
                    rw [scanFrom_candidate_three p j found nc0 hjlt
                        (by simpa only [bodyAt, atB] using hcand) hced hlt2] at hsurj
                    dsimp only at hsurj
                    rw [if_pos h2, if_pos hncI, if_pos hf] at hsurj
                    exact ih found nc0 (j + 3) acc hnc (by omega) hsurj
                  · have hf' : found = false := by
                      cases found with
                      | false => rfl
                      | true => exact absurd rfl hf
                    have hacc : ¬ (acc.nc.isSome = true) := by rw [hnc, hf']; simp
                    rw [if_neg hacc, if_pos hncI, if_neg hf]
                    rw [scanFrom_candidate_three p j found nc0 hjlt
                        (by simpa only [bodyAt, atB] using hcand) hced hlt2] at hsurj
                    dsimp only at hsurj
                    rw [if_pos h2, if_pos hncI, if_neg hf] at hsurj
                    exact ih true j (j + 3) { acc with nc := some j } (by simp) (by omega) hsurj
                · have hncI : ¬ (IsNoncharacter
                      (cp3 (bodyAt p j) (bodyAt p (j + 1)) (bodyAt p (j + 2))) = true) :=
                    fun hh => hncP ((nonchar_test_c_true
                      (producerCp3 (atB p j) (atB p (j + 1)) (atB p (j + 2)))).mpr hh)
                  rw [if_neg hncP, if_neg hncI]
                  rw [scanFrom_candidate_three p j found nc0 hjlt
                      (by simpa only [bodyAt, atB] using hcand) hced hlt2] at hsurj
                  dsimp only at hsurj
                  rw [if_pos h2, if_neg hncI] at hsurj
                  exact ih found nc0 (j + 3) acc hnc (by omega) hsurj
              · rw [bsg_three_short hdrop hced hcand hlt2 h2,
                  scanFrom_candidate_three p j found nc0 hjlt
                    (by simpa only [bodyAt, atB] using hcand) hced hlt2, if_neg h2]
                rw [scanFrom_candidate_three p j found nc0 hjlt
                    (by simpa only [bodyAt, atB] using hcand) hced hlt2, if_neg h2] at hsurj
                exact ih found nc0 (j + 3) acc hnc (by omega) hsurj
            · by_cases hlt3 : atB p j < (0xF5 : UInt8)
              · -- the four-byte candidate
                by_cases h3 : j + 3 < p.length
                · have hd1 : p.drop (j + 1) = atB p (j + 1) :: p.drop (j + 2) := by
                    rw [List.drop_eq_getElem_cons (by omega), atB_eq_getElem (by omega)]
                  have hd2 : p.drop (j + 2) = atB p (j + 2) :: p.drop (j + 3) := by
                    rw [List.drop_eq_getElem_cons (by omega), atB_eq_getElem (by omega)]
                  have hd3 : p.drop (j + 3) = atB p (j + 3) :: p.drop (j + 4) := by
                    rw [List.drop_eq_getElem_cons h3, atB_eq_getElem h3]
                  have hdrop4 : p.drop j = atB p j :: atB p (j + 1) :: atB p (j + 2) ::
                      atB p (j + 3) :: p.drop (j + 4) := by
                    rw [hdrop, hd1, hd2, hd3]
                  rw [bsg_four hdrop4 hced hlt2 hlt3,
                    scanFrom_candidate_four p j found nc0 hjlt
                      (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3,
                    if_pos h3]
                  dsimp only
                  by_cases hsurP : (decide (0xD800 ≤ producerCp4 (atB p j) (atB p (j + 1))
                        (atB p (j + 2)) (atB p (j + 3))) &&
                      decide (producerCp4 (atB p j) (atB p (j + 1)) (atB p (j + 2))
                        (atB p (j + 3)) ≤ 0xDFFF)) = true
                  · -- the overlong four-byte surrogate: the hypothesis excludes it
                    have hsurI : IsSurrogateCp (cp4 (bodyAt p j) (bodyAt p (j + 1))
                        (bodyAt p (j + 2)) (bodyAt p (j + 3))) = true := hsurP
                    rw [if_pos hsurP, if_pos hsurI]
                    rw [scanFrom_candidate_four p j found nc0 hjlt
                        (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3] at hsurj
                    dsimp only at hsurj
                    rw [if_pos h3, if_pos hsurI] at hsurj
                    exact absurd hsurj (by simp)
                  · have hsurI : ¬ (IsSurrogateCp (cp4 (bodyAt p j) (bodyAt p (j + 1))
                        (bodyAt p (j + 2)) (bodyAt p (j + 3))) = true) := hsurP
                    rw [if_neg hsurP, if_neg hsurI]
                    by_cases hncP : ((producerCp4 (atB p j) (atB p (j + 1))
                          (atB p (j + 2)) (atB p (j + 3)) ≥ 0xFDD0 &&
                        producerCp4 (atB p j) (atB p (j + 1)) (atB p (j + 2))
                          (atB p (j + 3)) ≤ 0xFDEF) ||
                        ((producerCp4 (atB p j) (atB p (j + 1)) (atB p (j + 2))
                          (atB p (j + 3)) &&& 0xFFFE) = 0xFFFE)) = true
                    · have hncI : IsNoncharacter (cp4 (bodyAt p j) (bodyAt p (j + 1))
                          (bodyAt p (j + 2)) (bodyAt p (j + 3))) = true :=
                        (nonchar_test_c_true (producerCp4 (atB p j) (atB p (j + 1))
                          (atB p (j + 2)) (atB p (j + 3)))).mp hncP
                      rw [if_pos hncP]
                      by_cases hf : found = true
                      · have hacc : acc.nc.isSome = true := by rw [hnc, hf]
                        rw [if_pos hacc, if_pos hncI, if_pos hf]
                        rw [scanFrom_candidate_four p j found nc0 hjlt
                            (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3] at hsurj
                        dsimp only at hsurj
                        rw [if_pos h3, if_neg hsurI, if_pos hncI, if_pos hf] at hsurj
                        exact ih found nc0 (j + 4) acc hnc (by omega) hsurj
                      · have hf' : found = false := by
                          cases found with
                          | false => rfl
                          | true => exact absurd rfl hf
                        have hacc : ¬ (acc.nc.isSome = true) := by rw [hnc, hf']; simp
                        rw [if_neg hacc, if_pos hncI, if_neg hf]
                        rw [scanFrom_candidate_four p j found nc0 hjlt
                            (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3] at hsurj
                        dsimp only at hsurj
                        rw [if_pos h3, if_neg hsurI, if_pos hncI, if_neg hf] at hsurj
                        exact ih true j (j + 4) { acc with nc := some j } (by simp) (by omega) hsurj
                    · have hncI : ¬ (IsNoncharacter (cp4 (bodyAt p j) (bodyAt p (j + 1))
                          (bodyAt p (j + 2)) (bodyAt p (j + 3))) = true) :=
                        fun hh => hncP ((nonchar_test_c_true (producerCp4 (atB p j)
                          (atB p (j + 1)) (atB p (j + 2)) (atB p (j + 3)))).mpr hh)
                      rw [if_neg hncP, if_neg hncI]
                      rw [scanFrom_candidate_four p j found nc0 hjlt
                          (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3] at hsurj
                      dsimp only at hsurj
                      rw [if_pos h3, if_neg hsurI, if_neg hncI] at hsurj
                      exact ih found nc0 (j + 4) acc hnc (by omega) hsurj
                · rw [bsg_four_short hdrop hced hlt2 hlt3 h3,
                    scanFrom_candidate_four p j found nc0 hjlt
                      (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3, if_neg h3]
                  rw [scanFrom_candidate_four p j found nc0 hjlt
                      (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3, if_neg h3] at hsurj
                  exact ih found nc0 (j + 4) acc hnc (by omega) hsurj
              · -- the `0xF5..0xFF` candidate
                rw [bsg_five hdrop hced hlt2 hlt3,
                  scanFrom_candidate_five p j found nc0 hjlt
                    (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3]
                rw [scanFrom_candidate_five p j found nc0 hjlt
                    (by simpa only [bodyAt, atB] using hcand) hced hlt2 hlt3] at hsurj
                exact ih found nc0 (j + 1) acc hnc (by omega) hsurj
        · -- the finder reached the end of the list
          have hjeq : j = p.length := by omega
          have hfindj : findCand p j p.length = j := by
            rw [hjeq]; exact findCand_eq_of_le (Nat.le_refl _) p.length
          have hskipG : bodyScanGo p (f + 1) i acc = bodyScanGo p (f + 1) j acc :=
            bodyScanGo_skip (Eq.trans (show findCand p i p.length = j from rfl) hfindj.symm)
          rw [hskipG]
          rw [hskipS]
          have hd : p.drop j = [] := by
            rw [hjeq]; exact List.drop_eq_nil_iff.mpr (Nat.le_refl _)
          rw [hd, scanFrom_nil]
          have hmodel : bodyScanGo p (f + 1) j acc = acc := by
            have hlt : ¬ j < p.length := by omega
            rw [bodyScanGo.eq_2, hfindj]
            simp [hlt]
          rw [hmodel]
          exact hnc
      · -- the cursor is already past the list
        have hge : p.length ≤ i := Nat.not_lt.mp hin
        have hfind : findCand p i p.length = i := findCand_eq_of_le hge p.length
        have hlt : ¬ i < p.length := Nat.not_lt.mpr hge
        have hmodel : bodyScanGo p (f + 1) i acc = acc := by
          rw [bodyScanGo.eq_2, hfind]
          simp [hlt]
        rw [hmodel]
        have hd : p.drop i = [] := List.drop_eq_nil_iff.mpr hge
        rw [hd, scanFrom_nil]
        exact hnc

/-- **The model scan is the kernel scan, on a surrogate-free scan.**  At the
empty `nc` slot the model's indexed `bodyScanGo` reports a noncharacter exactly
when the transcription's `scanFrom` on the dropped tail does, provided the
transcription reaches no surrogate.  The condition excludes the overlong
four-byte surrogate at which the model keeps scanning and `scanFrom` stops, which
is exactly the shape the dispatch's UTF-8 gate rejects. -/
theorem bodyScanGo_nc_eq_scanFrom_of_no_surrogate (p : List UInt8) :
    ∀ (i f : Nat) (acc : ProducerBodyScan),
      i ≤ p.length → acc.nc = none → p.length - i + 1 ≤ f →
      (scanFrom (p.drop i) i false 0).surrogate = false →
      (bodyScanGo p f i acc).nc.isSome =
        (scanFrom (p.drop i) i false 0).nonchar := by
  intro i f acc hi hnc hfuel hsur
  have hacc : acc.nc.isSome = false := by rw [hnc]; rfl
  exact bodyScanGo_nc_aux_sur p f false 0 i acc hacc hfuel hsur

/-- **The two scans agree, on a surrogate-free scan.**  The document-level
premise the compiled dispatch checks with `tw_body_scan` is the walk model's own
scan; the no-surrogate bit is the scan's side of the dispatch's UTF-8 gate. -/
theorem bodyScan_nc_none_iff_twBodyScan_clean_of_no_surrogate (p : List UInt8)
    (hsur : (twBodyScan p).surrogate = false) :
    (bodyScan p).nc = none ↔ (twBodyScan p).nonchar = false := by
  have h := bodyScanGo_nc_eq_scanFrom_of_no_surrogate p 0 (p.length + 4) {}
    (by omega) rfl (by omega) (by simpa only [twBodyScan, List.drop_zero] using hsur)
  simp only [twBodyScan, List.drop_zero] at h
  simp only [bodyScan]
  constructor
  · intro hnc
    have hf : (bodyScanGo p (p.length + 4) 0 {}).nc.isSome = false := by
      rw [hnc]; rfl
    rw [h] at hf
    exact hf
  · intro hnc
    have hf : (bodyScanGo p (p.length + 4) 0 {}).nc.isSome = false := by
      rw [h]; exact hnc
    cases hv : (bodyScanGo p (p.length + 4) 0 {}).nc with
    | none => rfl
    | some v => simp [hv] at hf

/-- **Claim 1 at the walk's scan.**  A clean model scan over a valid document
leaves every raw slice with no noncharacter, so `walkBody`'s guarded branch
cannot refuse on a slice the policy-free walk would pass. -/
theorem bodyScan_slice_nc_none {bs : List UInt8}
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hclean : (bodyScan bs).nc = none) :
    ∀ (i k : Nat), (bodyScan ((bs.drop i).take k)).nc = none := by
  intro i k
  rw [bodyScan_nc_none_iff_twBodyScan_clean_of_no_surrogate ((bs.drop i).take k)
    (twBodyScan_slice_sur_false hutf8 i k)]
  apply twBodyScan_slice_nonchar_false hutf8
  rwa [← bodyScan_nc_none_iff_twBodyScan_clean_of_no_surrogate bs
    (twBodyScan_sur_false_of_utf8Chars hutf8)]

-- The bridge at the pinned bodies: the model's scan and the kernel's agree on
-- the raw noncharacter, the escaped-body decoded noncharacter is not a source
-- noncharacter, and a continuation-byte prefilter hit is clean.
#guard (bodyScan [0xEF, 0xBF, 0xBE]).nc.isSome = true
#guard (twBodyScan [0xEF, 0xBF, 0xBE]).nonchar = true
#guard (bodyScan [0x5C, 0x75, 0x46, 0x46, 0x46, 0x46]).nc.isSome = false
#guard (twBodyScan [0x5C, 0x75, 0x46, 0x46, 0x46, 0x46]).nonchar = false
#guard (bodyScan [0xC3, 0xB7]).nc.isSome = false

/-! ### The counterexample the gate excludes

`F0 8D A0 80` is an overlong four-byte encoding of the surrogate `U+D800`:
`cp4` masks its lead to zero, so the model records `sur := some 0` and keeps
scanning to the `EF BF BE` noncharacter, while `scanFrom` returns the surrogate
terminal with `nonchar = false`.  The document is not valid UTF-8, which is why
the equivalence above carries the no-surrogate premise. -/
#guard (bodyScanGo [0xF0, 0x8D, 0xA0, 0x80, 0xEF, 0xBF, 0xBE] 8 0 {}).sur = some 0
#guard (bodyScanGo [0xF0, 0x8D, 0xA0, 0x80, 0xEF, 0xBF, 0xBE] 8 0 {}).nc = some 4
#guard (twBodyScan [0xF0, 0x8D, 0xA0, 0x80, 0xEF, 0xBF, 0xBE]).surrogate = true
#guard (twBodyScan [0xF0, 0x8D, 0xA0, 0x80, 0xEF, 0xBF, 0xBE]).nonchar = false
#guard kUtf8Verdict [0xF0, 0x8D, 0xA0, 0x80, 0xEF, 0xBF, 0xBE] = false

/-- `["÷","\uFFFF"]` in the dispatch's shape (`JsonTapePolicyDispatch.docEscaped`):
the `B7` continuation byte is an ordinary prefilter hit, and the raw bytes hold
no surrogate anywhere, including across every slice. -/
private def noSurrogateDoc : List UInt8 :=
  [0x5B, 0x22, 0xC3, 0xB7, 0x22, 0x2C, 0x22, 0x5C, 0x75,
   0x46, 0x46, 0x46, 0x46, 0x22, 0x5D]

#guard (twBodyScan noSurrogateDoc).surrogate = false
#guard (twBodyScan noSurrogateDoc).nonchar = false
#guard (bodyScan noSurrogateDoc).nc = none
#guard (twBodyScan ((noSurrogateDoc.drop 3).take 5)).surrogate = false
#guard (twBodyScan ((noSurrogateDoc.drop 6).take 6)).surrogate = false

/-- info: 'LeanLLVM.Refinement.bodyScanGo_nc_eq_scanFrom_of_no_surrogate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.bodyScanGo_nc_eq_scanFrom_of_no_surrogate
/-- info: 'LeanLLVM.Refinement.bodyScan_nc_none_iff_twBodyScan_clean_of_no_surrogate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.bodyScan_nc_none_iff_twBodyScan_clean_of_no_surrogate

end LeanLLVM.Refinement
