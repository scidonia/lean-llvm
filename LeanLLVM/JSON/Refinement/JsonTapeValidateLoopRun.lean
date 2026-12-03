/-
The validate-only body's loop run: the per-arm step bundle, the induction that
turns it into the repaired arms obligation, and the concrete `%inc` tie.

`JsonTapeValidateBodyIR` states the body's remaining loop obligation as
`FlatValidateBodyArmsObligation` and proves the `cleanup131` transitions it
consumes: the continue edge into the next `while.body` head and the exhausted
exit through `cleanup134`.  What it does not do is run the loop: from a head at
cursor `k` the obligation asks for the exit at the same cursor, and the loop
visits every entry of the list between the two.

This module supplies that run as an induction over a frozen bundle of per-arm
steps, and proves the bundle's fields.  Each field of `FlatValidateBodyArms` is
one arm the pinned
`while.body` dispatch can take, keyed by the model's own per-entry outcome at
the head cursor:

* the two accepting arms hand `cleanup131` the successor cursor (`k + 1` for a
  two-character or lone `\u` escape, `k + 2` for a joined surrogate pair), the
  run that reaches it, and the model's step law that makes the prefix invariant
  advance;
* the four refusing arms reach the exit at their own cursor with the model's
  refusal.

All six fields are proved here: the control field `flatValidateBody_arm_control`
below, and the other five in the closing section from the classifier
decompositions and the body's per-arm executions.  The induction consumes any
bundle: strong induction on `ps.length - k`, the `cleanup131` continue edge for
an intermediate cursor, the exhausted exit for the last one, and the prefix
residue that carries the model's answer from the head cursor to the entry
cursor.  The closing section also packages the six fields as
`flatValidateBody_arms`, discharges `FlatValidateBodyArmsObligation` and
`flatValidateBody_refines`, and states the emitted-level theorem conditional on
the artifact relation `FlatValidateBodyArtifact`.  The closing part also records
the switch lowering as `flatValidateBody_switchLowering`.

The concrete `%inc` tie is here too.  `cleanup131`'s phi selects `%inc` from the
eight simple-escape leaves, and `%inc` is `%k.0267 + 1` from the `if.end` block;
`flatValidateBody_inc_step` evaluates that instruction, `flatValidateBody_inc_tie`
reads the phi's cursor as the entry cursor's successor, and
`flatValidateBody_single_entry_exit` connects the last entry's exit to the entry
cursor it started from.

`tests/tape-loop-run.lean` exhibits a reachable head for each of the six fields,
so no field is vacuous; the unconditional instantiated theorem is
`flatValidateBody_refines_proof`, and `flatValidateBody_refines_emitted` carries
`FlatValidateBodyArtifact emit` as its only premise beyond the refinement's own
hypotheses.  The switch tables are packaged as `flatValidateBody_switchLowering`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValidateBodyIR

set_option autoImplicit false

namespace LeanLLVM.Refinement.JsonTapeValidateLoopRun

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonTapeValidateIR
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonTapeValidateBodyIR

/-! ### The arm at the head of the list

The pinned `while.body` dispatch decides one entry per iteration: the control
byte, the escape's code point, the surrogate range and the noncharacter range,
in the order `validatePositions` tests them.  `flatValidateBodyArmAt` is that
order over the caller's remaining positions, so the bundle below can be keyed by
a value rather than by a prose condition, and the induction can branch on it
without unfolding the model. -/

/-- The model's per-entry outcome, as the pinned dispatch groups it.  `acceptOne`
covers the two-character escape and the lone `\u` escape that is neither
surrogate nor noncharacter (both advance the list cursor by one); `acceptPair`
is the joined surrogate pair (it advances by two); the four refusals are the
model's own classes.  `exhausted` is the empty list, which a head below
`ps.length` cannot reach. -/
inductive FlatValidateBodyArmClass where
  | acceptOne
  | acceptPair
  | control
  | badEscape
  | unpairedSurrogate
  | noncharacter
  | exhausted
deriving DecidableEq, Repr

/-- The arm the pinned dispatch takes at the front of the caller's remaining
position list.  The order is `validatePositions`'s: a control byte; the escape's
code point absent; a surrogate code unit; a noncharacter; otherwise an accepting
escape, whose list advance is two exactly for the joined pair.  `none` is the
absent body byte, which the arm hypotheses' list contract excludes at a listed
position. -/
def flatValidateBodyArmAt (bs : List UInt8) (pos0 : Nat) :
    List Nat → Option FlatValidateBodyArmClass
  | [] => some .exhausted
  | q :: _ =>
      match bs[q - pos0]? with
      | none => none
      | some b =>
          if IsControlB b then some .control
          else
            match escapeAtCp bs (q - pos0) with
            | none => some .badEscape
            | some (cp, adv) =>
                if IsSurrogateCp cp then some .unpairedSurrogate
                else if IsNoncharacter cp then some .noncharacter
                else if adv = 12 then some .acceptPair else some .acceptOne

/-- A nonempty list never classifies as exhausted. -/
theorem flatValidateBodyArmAt_cons_ne_exhausted (bs : List UInt8) (pos0 : Nat)
    (q : Nat) (qs : List Nat) :
    flatValidateBodyArmAt bs pos0 (q :: qs) ≠ some .exhausted := by
  intro h
  simp only [flatValidateBodyArmAt] at h
  repeat' split at h
  all_goals simp_all

/-- A listed position whose body byte is present never classifies as absent. -/
theorem flatValidateBodyArmAt_cons_ne_none (bs : List UInt8) (pos0 q : Nat)
    (qs : List Nat) (b : UInt8) (hb : bs[q - pos0]? = some b) :
    flatValidateBodyArmAt bs pos0 (q :: qs) ≠ none := by
  intro h
  simp only [flatValidateBodyArmAt, hb] at h
  repeat' split at h
  all_goals simp_all

/-! ### The per-arm step bundle

Each field is one arm: from a head and its hypotheses it runs to the next
`cleanup131` entry or to the exit.  The successor slot is existential because a
joined pair's second `flat_hex4` rewrites the staged four-byte slot.  No field
mentions `FlatValidateBodyArmsObligation`, and the refusing fields conclude the
exit at the head's own cursor, not the entry's.  The model's step laws are
separate lemmas (`validatePositions_drop_acceptOne` and its companions), not
bundle conjuncts, so a field is a body-execution claim. -/

/-- **The loop's per-arm step bundle.**  Six implications, one per arm of
`flatValidateBodyArmAt`, each from a `FlatValidateBodyHead` and its
`FlatValidateBodyArmHyps`:

* `acceptOne`: the run reaches a `cleanup131` entry at `k + 1` in `f` steps,
  `f + 1 ≤ 256`, with slot content `sl'` (the simple-escape and lone-`\u`
  paths write no memory, so `sl' = sl` is available);
* `acceptPair`: the same at `k + 2`;
* `control`, `badEscape`, `unpairedSurrogate`, `noncharacter`: the run reaches
  the refusal exit at `k` in `f ≤ 256` steps with the body's zero verdict.

The bundle is an interface, not an assumption of truth: the arm proofs inhabit
the fields, and each field's hypotheses are reachable, as
`tests/tape-loop-run.lean` shows for all six. -/
def FlatValidateBodyArms : Prop :=
  (∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
      (p xp xj reason off pos0 next sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptOne →
    ∃ (f : Nat) (sl' : Nat) (s' : State),
      f + 1 ≤ 256 ∧
      (∀ n, runFuel flatValidateCalls (f + n) flatValidateBodyBody s =
        runFuel flatValidateCalls n flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl'
        (k + 1) s') ∧
  (∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
      (p xp xj reason off pos0 next sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptPair →
    ∃ (f : Nat) (sl' : Nat) (s' : State),
      f + 1 ≤ 256 ∧
      (∀ n, runFuel flatValidateCalls (f + n) flatValidateBodyBody s =
        runFuel flatValidateCalls n flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl'
        (k + 2) s') ∧
  (∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
      (p xp xj reason off pos0 next sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    flatValidateBodyArmAt bs pos0 (ps.drop k) = some .control →
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M') ∧
  (∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
      (p xp xj reason off pos0 next sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    flatValidateBodyArmAt bs pos0 (ps.drop k) = some .badEscape →
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M') ∧
  (∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
      (p xp xj reason off pos0 next sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    flatValidateBodyArmAt bs pos0 (ps.drop k) = some .unpairedSurrogate →
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M') ∧
  (∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
      (p xp xj reason off pos0 next sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    flatValidateBodyArmAt bs pos0 (ps.drop k) = some .noncharacter →
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M')

/-! ### The model's accepting step

The two accepting arms consume one and two list entries.  `validatePositions`
and `validateCursor` recurse on the entries the escape consumes, so the verdict
at the head cursor is the verdict at the successor and the cursor advances by
exactly that many entries.  These are the pure model laws the induction threads
into the prefix; they execute no body step. -/

/-- The classifier's `.acceptOne` decision, as the byte facts it tests. -/
private theorem armAt_acceptOne_facts {bs : List UInt8} {pos0 q : Nat}
    {qs : List Nat}
    (h : flatValidateBodyArmAt bs pos0 (q :: qs) = some .acceptOne) :
    ∃ b cp adv, bs[q - pos0]? = some b ∧ IsControlB b = false ∧
      escapeAtCp bs (q - pos0) = some (cp, adv) ∧ IsSurrogateCp cp = false ∧
      IsNoncharacter cp = false ∧ adv ≠ 12 := by
  have hb : ∃ b, bs[q - pos0]? = some b := by
    cases hx : bs[q - pos0]? with
    | none => exact absurd h (by simp [flatValidateBodyArmAt, hx])
    | some b => exact ⟨b, rfl⟩
  obtain ⟨b, hb⟩ := hb
  have hctl : IsControlB b = false := by
    cases hx : IsControlB b with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hx])
  have hesc : ∃ cp adv, escapeAtCp bs (q - pos0) = some (cp, adv) := by
    cases hx : escapeAtCp bs (q - pos0) with
    | none => exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hx])
    | some pr => exact ⟨pr.1, pr.2, rfl⟩
  obtain ⟨cp, adv, hesc⟩ := hesc
  have hsur : IsSurrogateCp cp = false := by
    cases hx : IsSurrogateCp cp with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hesc, hx])
  have hnc : IsNoncharacter cp = false := by
    cases hx : IsNoncharacter cp with
    | false => rfl
    | true =>
        exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hesc, hsur, hx])
  have h12 : adv ≠ 12 := by
    intro hx
    exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hesc, hsur, hnc, hx])
  exact ⟨b, cp, adv, hb, hctl, hesc, hsur, hnc, h12⟩

/-- The classifier's `.acceptPair` decision, as the byte facts it tests. -/
private theorem armAt_acceptPair_facts {bs : List UInt8} {pos0 q : Nat}
    {qs : List Nat}
    (h : flatValidateBodyArmAt bs pos0 (q :: qs) = some .acceptPair) :
    ∃ b cp adv, bs[q - pos0]? = some b ∧ IsControlB b = false ∧
      escapeAtCp bs (q - pos0) = some (cp, adv) ∧ IsSurrogateCp cp = false ∧
      IsNoncharacter cp = false ∧ adv = 12 := by
  have hb : ∃ b, bs[q - pos0]? = some b := by
    cases hx : bs[q - pos0]? with
    | none => exact absurd h (by simp [flatValidateBodyArmAt, hx])
    | some b => exact ⟨b, rfl⟩
  obtain ⟨b, hb⟩ := hb
  have hctl : IsControlB b = false := by
    cases hx : IsControlB b with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hx])
  have hesc : ∃ cp adv, escapeAtCp bs (q - pos0) = some (cp, adv) := by
    cases hx : escapeAtCp bs (q - pos0) with
    | none => exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hx])
    | some pr => exact ⟨pr.1, pr.2, rfl⟩
  obtain ⟨cp, adv, hesc⟩ := hesc
  have hsur : IsSurrogateCp cp = false := by
    cases hx : IsSurrogateCp cp with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hesc, hx])
  have hnc : IsNoncharacter cp = false := by
    cases hx : IsNoncharacter cp with
    | false => rfl
    | true =>
        exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hesc, hsur, hx])
  have h12 : adv = 12 := by
    by_cases hx : adv = 12
    · exact hx
    · exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hesc, hsur, hnc, hx])
  exact ⟨b, cp, adv, hb, hctl, hesc, hsur, hnc, h12⟩

/-- The shifted head's byte, its bounds and the branch facts, ready for the
model's unfolding. -/
private theorem validatePositions_cons_accept {bs : List UInt8} {pos0 q : Nat}
    {qs : List Nat} {b : UInt8} {cp adv : Nat}
    (hb : bs[q - pos0]? = some b) (hctl : IsControlB b = false)
    (hesc : escapeAtCp bs (q - pos0) = some (cp, adv))
    (hsur : IsSurrogateCp cp = false) (hnc : IsNoncharacter cp = false) :
    ¬ bs.length ≤ q - pos0 ∧
      validatePositions bs ((q - pos0) :: qs) =
        validatePositions bs (if adv = 12 then qs.drop 1 else qs) := by
  have hlt : q - pos0 < bs.length := (List.getElem?_eq_some_iff.mp hb).1
  have hle : ¬ bs.length ≤ q - pos0 := by omega
  refine ⟨hle, ?_⟩
  simp [validatePositions, hle, hb, hctl, hesc, hsur, hnc]

/-- An accepting one-entry step leaves the model's verdict unchanged. -/
theorem validatePositions_drop_acceptOne
    {bs : List UInt8} {ps : List Nat} {pos0 k : Nat}
    (hk : k < ps.length)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptOne) :
    validatePositions bs ((ps.drop k).map fun q => q - pos0) =
      validatePositions bs ((ps.drop (k + 1)).map fun q => q - pos0) := by
  have hdrop : ps.drop k = ps[k] :: ps.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  obtain ⟨b, cp, adv, hb, hctl, hesc, hsur, hnc, h12⟩ :=
    armAt_acceptOne_facts (by rwa [hdrop] at hcls)
  rw [hdrop]
  simp only [List.map_cons]
  rw [(validatePositions_cons_accept hb hctl hesc hsur hnc).2]
  rw [if_neg h12]

/-- An accepting one-entry step advances the model's cursor by exactly one. -/
theorem validateCursor_drop_acceptOne
    {bs : List UInt8} {ps : List Nat} {pos0 k : Nat}
    (hk : k < ps.length)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptOne) :
    (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2 =
      1 + (validateCursor bs ((ps.drop (k + 1)).map fun q => q - pos0)).2 := by
  have hdrop : ps.drop k = ps[k] :: ps.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  obtain ⟨b, cp, adv, hb, hctl, hesc, hsur, hnc, h12⟩ :=
    armAt_acceptOne_facts (by rwa [hdrop] at hcls)
  have hlt : ps[k] - pos0 < bs.length := (List.getElem?_eq_some_iff.mp hb).1
  have hle : ¬ bs.length ≤ ps[k] - pos0 := by omega
  rw [hdrop]
  simp only [List.map_cons]
  simp [validateCursor, hle, hb, hctl, hesc, hsur, hnc, h12]

/-- A joined-pair step leaves the model's verdict unchanged. -/
theorem validatePositions_drop_acceptPair
    {bs : List UInt8} {ps : List Nat} {pos0 k : Nat}
    (hk : k < ps.length)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptPair) :
    validatePositions bs ((ps.drop k).map fun q => q - pos0) =
      validatePositions bs ((ps.drop (k + 2)).map fun q => q - pos0) := by
  have hdrop : ps.drop k = ps[k] :: ps.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  obtain ⟨b, cp, adv, hb, hctl, hesc, hsur, hnc, h12⟩ :=
    armAt_acceptPair_facts (by rwa [hdrop] at hcls)
  have htail : ((ps.drop (k + 1)).map fun q => q - pos0).drop 1 =
      (ps.drop (k + 2)).map fun q => q - pos0 := by
    rw [List.map_drop, List.drop_drop, ← List.map_drop]
  rw [hdrop]
  simp only [List.map_cons]
  rw [(validatePositions_cons_accept hb hctl hesc hsur hnc).2]
  rw [if_pos h12, htail]

/-- A joined-pair step advances the model's cursor by exactly two. -/
theorem validateCursor_drop_acceptPair
    {bs : List UInt8} {ps : List Nat} {pos0 k : Nat}
    (hk : k < ps.length)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptPair) :
    (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2 =
      2 + (validateCursor bs ((ps.drop (k + 2)).map fun q => q - pos0)).2 := by
  have hdrop : ps.drop k = ps[k] :: ps.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  obtain ⟨b, cp, adv, hb, hctl, hesc, hsur, hnc, h12⟩ :=
    armAt_acceptPair_facts (by rwa [hdrop] at hcls)
  have htail : ((ps.drop (k + 1)).map fun q => q - pos0).drop 1 =
      (ps.drop (k + 2)).map fun q => q - pos0 := by
    rw [List.map_drop, List.drop_drop, ← List.map_drop]
  have hlt : ps[k] - pos0 < bs.length := (List.getElem?_eq_some_iff.mp hb).1
  have hle : ¬ bs.length ≤ ps[k] - pos0 := by omega
  rw [hdrop]
  simp only [List.map_cons]
  simp only [validateCursor, hle, hb, hctl, hesc, hsur, hnc, h12]
  rw [htail]
  simp

/-! ### The prefix residue

The exit relation is stated at the head's cursor.  The run starts at the entry
cursor, so the exit the obligation asks for is the same run re-read at the
entry: the prefix carries the verdict forward and adds the entries the body
consumed to the cursor. -/

/-- The prefix advances by one arm's step: the model's verdict is unchanged and
the cursor equation composes with the arm's own. -/
theorem flatValidateBodyPrefix_step {bs : List UInt8} {ps : List Nat} {pos0 k0 k c : Nat}
    (h : FlatValidateBodyPrefix bs ps pos0 k0 k)
    (hres : validatePositions bs ((ps.drop k).map fun q => q - pos0) =
      validatePositions bs ((ps.drop (k + c)).map fun q => q - pos0))
    (hcur : (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2 =
      c + (validateCursor bs ((ps.drop (k + c)).map fun q => q - pos0)).2) :
    FlatValidateBodyPrefix bs ps pos0 k0 (k + c) := by
  obtain ⟨hle, hver, hc⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · rw [hver, hres]
  · rw [hc, hcur]
    omega

/-- An exit at the head's cursor is an exit at the entry cursor under the
prefix: the verdict is the prefix's equality and the stored cursor is the
prefix's addition. -/
theorem flatValidateBodyExit_of_prefix {mem0 : Mem} {next : Nat} {bs : List UInt8}
    {ps : List Nat} {pos0 reason off xj k0 k : Nat} {v : Value} {M' : Mem}
    (hpre : FlatValidateBodyPrefix bs ps pos0 k0 k)
    (h : FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k v M') :
    FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 v M' := by
  obtain ⟨hle, hver, hcur⟩ := hpre
  have harg : k0 + (validateCursor bs ((ps.drop k0).map fun q => q - pos0)).2
      = k + (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2 := by
    rw [hcur]
    omega
  cases h with
  | accept M' hres hxj hframe =>
      exact .accept M' (by rw [hver]; exact hres) (by rw [harg]; exact hxj) hframe
  | stopped M' j q hj hge hres hxj hframe =>
      exact .stopped M' j q hj hge (by rw [hver]; exact hres) hxj hframe
  | control M' qb hres hxj hreason hoff hframe =>
      exact .control M' qb (by rw [hver]; exact hres) (by rw [harg]; exact hxj)
        hreason hoff hframe
  | badEscape M' qb hres hxj hreason hoff hframe =>
      exact .badEscape M' qb (by rw [hver]; exact hres) (by rw [harg]; exact hxj)
        hreason hoff hframe
  | unpairedSurrogate M' qb hres hxj hreason hoff hframe =>
      exact .unpairedSurrogate M' qb (by rw [hver]; exact hres)
        (by rw [harg]; exact hxj) hreason hoff hframe
  | noncharacter M' qb hres hxj hreason hoff hframe =>
      exact .noncharacter M' qb (by rw [hver]; exact hres)
        (by rw [harg]; exact hxj) hreason hoff hframe

/-- The arm hypotheses at a later cursor: only the cursor bound changes. -/
theorem flatValidateBodyArmHyps_forward {mem : Mem} {next : Nat} {bs : List UInt8}
    {ps : List Nat} {p xp xj reason off pos0 k j : Nat}
    (h : FlatValidateBodyArmHyps mem next bs ps p xp xj reason off pos0 k)
    (hj : j < ps.length) :
    FlatValidateBodyArmHyps mem next bs ps p xp xj reason off pos0 j := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24⟩ := h
  exact ⟨h1, h2, h3, h4, h5, hj, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24⟩

/-- The eight simple-escape leaves whose `cleanup131` edge selects `%inc`. -/
def flatValidateBodyCleanup131Leaves : List String :=
  ["LeafBlock", "LeafBlock1", "LeafBlock3", "LeafBlock5", "LeafBlock11",
   "LeafBlock13", "LeafBlock17", "NodeBlock21"]

/-- The `cleanup131` phi's incoming list, restated so the leaf selection can be
stated without the body module's private copy. -/
def flatValidateBodyCleanup131Incoming : List (String × Operand) :=
  [("LeafBlock", Operand.reg "%inc"), ("LeafBlock1", Operand.reg "%inc"),
   ("LeafBlock3", Operand.reg "%inc"), ("LeafBlock5", Operand.reg "%inc"),
   ("LeafBlock11", Operand.reg "%inc"), ("LeafBlock13", Operand.reg "%inc"),
   ("LeafBlock17", Operand.reg "%inc"), ("NodeBlock21", Operand.reg "%inc"),
   ("if.end106", Operand.reg "%k.3")]

/-- A control step, written out for the pinned body. -/
private theorem step_of_loop (s : State) (name : String) (b : Block) (s' : State)
    (hpc : s.pc = name)
    (hfind : flatValidateBodyBody.findBlock name = some b)
    (hbody : denoteCode flatValidateCalls b.instrs s = some s') :
    step flatValidateCalls flatValidateBodyBody s = execTerm s' b.term := by
  simp [step, hpc, hfind, hbody]

/-- The `cleanup131` block's instruction list, with the phi's incoming list named. -/
theorem cleanup131LoopInstrs_eq :
    flatValidateBodyCleanup131Instrs =
      [Instr.phi "%k.7" (Ty.int 64) flatValidateBodyCleanup131Incoming,
       Instr.icmp "%cmp" .ult 64 (Operand.reg "%k.7") (Operand.reg "%nxp")] := rfl

/-- The `cleanup131` phi's cursor from the `if.end106` predecessor. -/
theorem phiIncoming_cleanup131_sink :
    phiIncoming "if.end106" flatValidateBodyCleanup131Incoming =
      some (Operand.reg "%k.3") := by decide

/-- The `cleanup131` phi's cursor from the eight simple-escape leaves. -/
theorem phiIncoming_cleanup131_inc {L : String}
    (hL : L ∈ flatValidateBodyCleanup131Leaves) :
    phiIncoming L flatValidateBodyCleanup131Incoming = some (Operand.reg "%inc") := by
  simp only [flatValidateBodyCleanup131Leaves, List.mem_cons, List.not_mem_nil,
    or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The unsigned compare of two 64-bit readings is false when the naturals are not
below one another. -/
theorem icmp_ult_ofNat64_false (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : ¬ x < y) :
    evalICmp .ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = (0 : BitVec 1) := by
  have hult : BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = false := by
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    exact decide_eq_false h
  simp only [evalICmp]
  rw [hult]
  rfl

/-- **The exhausted-list exit past the list's end.**  A joined surrogate pair at
the last listed position advances the cursor by two, past `ps.length`: the
`cleanup131` compare is still false (the cursor is not below `%nxp`), and the
edge enters `cleanup134`, whose phis select the cursor and `1`, whose store
writes the cursor word at `%xj`, and whose `ret` returns `1`.  The proof is the
`j = ps.length` transition's, read at `ps.length ≤ j`: the accept exit's residue
is the prefix, and the suffix list at `j` is empty either way. -/
theorem flatValidateBody_cleanup131_past_end
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl j k0 : Nat} {s : State}
    (h : FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s)
    (hps : ps.length < 2 ^ 63) (hle : ps.length ≤ j) (hj64 : j < 2 ^ 64)
    (hprefix : FlatValidateBodyPrefix bs ps pos0 k0 j) :
    ∃ M', runFuel flatValidateCalls 2 flatValidateBodyBody s
        = some (.ret (some (.int 32 1)) M') ∧
      M' = writeBytes s.mem xj (wordBytes 8 j) ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 (.int 32 1) M' := by
  obtain ⟨hpc, hmem, hnext, hdisj, hnxp, hxjv, hpv, hxpv, hreasonv, hoffv, hlov,
    hpos0v, hlenv, haddv⟩ := h
  have hsel : phiSelect s flatValidateBodyCleanup131Incoming = some (.int 64 (BitVec.ofNat 64 j)) := by
    rcases hdisj with ⟨hp, hv⟩ | ⟨⟨L, hL, hp⟩, hv⟩
    · refine phiSelect_eq hp phiIncoming_cleanup131_sink ?_
      exact LeanLLVM.evalOperand_reg_of hv
    · refine phiSelect_eq hp (phiIncoming_cleanup131_inc hL) ?_
      exact LeanLLVM.evalOperand_reg_of hv
  have hcmp : evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)
      = (0 : BitVec 1) :=
    icmp_ult_ofNat64_false j ps.length hj64 (by omega) (by omega)
  let vk : Value := .int 64 (BitVec.ofNat 64 j)
  let s1 : State := s.bind "%k.7" vk
  let s2 : State := s1.bind "%cmp"
    (.int 1 (evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)))
  have hcode : denoteCode flatValidateCalls flatValidateBodyCleanup131Instrs s = some s2 := by
    rw [cleanup131LoopInstrs_eq]
    simp only [denoteCode, denoteRun, hsel, List.nil_append, State.bindAll]
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp (x := BitVec.ofNat 64 j) (y := BitVec.ofNat 64 ps.length)
      (ha := by simp [evalOperand, State.bind])
      (hb := by
        have hb : lookupName s1.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
          simp only [s1, State.bind]
          rw [lookupName_cons_ne _ _ (by decide)]
          exact hnxp
        exact LeanLLVM.evalOperand_reg_of hb)]
  let s3 : State := { s2 with pc := "cleanup134", pre := some "cleanup131" }
  have hstep1 : step flatValidateCalls flatValidateBodyBody s = .jump s3 := by
    rw [step_of_loop s "cleanup131"
      ⟨"cleanup131", flatValidateBodyCleanup131Instrs,
        Term.condbr (Operand.reg "%cmp") "while.body" "cleanup134"⟩ s2 hpc
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup131 hcode]
    have hlook : evalOperand s2 (.reg "%cmp") = some (.int 1 (0 : BitVec 1)) := by
      simp [evalOperand, s2, s1, State.bind, hcmp]
    have hpc2 : s2.pc = "cleanup131" := by simp [s2, s1, State.bind, hpc]
    simp only [execTerm]
    rw [hlook]
    simp [s3, hpc2]
  -- the cleanup134 block: two phis, the cursor store, the return
  have hlook34 (n : String) (hn1 : "%cmp" ≠ n) (hn2 : "%k.7" ≠ n) :
      lookupName s3.env n = lookupName s.env n := by
    simp only [s3, s2, s1, State.bind]
    rw [lookupName_cons_ne _ _ hn1, lookupName_cons_ne _ _ hn2]
  have hk7_3 : lookupName s3.env "%k.7" = some vk := by
    simp only [s3, s2, s1, State.bind]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
  have hxj_3 : lookupName s3.env "%xj" = some (.ptr xj) := by
    rw [hlook34 "%xj" (by decide) (by decide)]; exact hxjv
  have hopk : evalOperand s3 (.reg "%k.7") = some vk := by
    simp [evalOperand, hk7_3, vk]
  have hopxj : evalOperand s3 (.reg "%xj") = some (.ptr xj) := by
    simp [evalOperand, hxj_3]
  have hsel1 : phiSelect s3
      [("entry", Operand.reg "%0"),
       ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
       ("while.body", Operand.reg "%k.0267"),
       ("cleanup131", Operand.reg "%k.7")] = some vk := by
    exact phiSelect_eq (p := "cleanup131") (by simp only [s3]) (by decide) hopk
  have hsel2 : phiSelect s3
      [("entry", Operand.imm (Const.int 32 0x00000001#32)),
       ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
       ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
       ("while.body", Operand.imm (Const.int 32 0x00000001#32))]
      = some (.int 32 (1 : BitVec 32)) := by
    have hinc : phiIncoming "cleanup131"
        [("entry", Operand.imm (Const.int 32 0x00000001#32)),
         ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
         ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
         ("while.body", Operand.imm (Const.int 32 0x00000001#32))] =
      some (Operand.imm (Const.int 32 0x00000001#32)) := by decide
    exact phiSelect_eq (p := "cleanup131") (by simp only [s3]) hinc
      (by simp [evalOperand, Const.toValue])
  let pd : List (String × Value) :=
    [("%inc.lcssa288.sink", vk), ("%retval.7", .int 32 (1 : BitVec 32))]
  let s4 : State := s3.bindAll pd
  let M' : Mem := writeBytes s.mem xj (wordBytes 8 j)
  let s5 : State := { s4 with mem := M' }
  have hopInc : evalOperand s4 (.reg "%inc.lcssa288.sink") = some vk := by
    have h : lookupName s4.env "%inc.lcssa288.sink" = some vk := by
      simp only [s4, s3, pd, State.bindAll, State.bind]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
    simp [evalOperand, h]
  have hopXj4 : evalOperand s4 (.reg "%xj") = some (.ptr xj) := by
    have h : lookupName s4.env "%xj" = some (.ptr xj) := by
      simp only [s4, s3, s2, s1, pd, State.bindAll, State.bind]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
        lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
      exact hxjv
    simp [evalOperand, h]
  have hs : storeValue s4 (.int 64) vk xj = some s5 := by
    simp only [storeValue, vk, s5, M', JsonEntrySteps.toNat_ofNat64 j hj64,
      Nat.reduceAdd, Nat.reduceDiv, wordBytes]
    simp [s4, s3, s2, s1, pd, State.bindAll, State.bind]
  have hstoreEval : evalInstr flatValidateCalls s4
      (.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s5 :=
    LeanLLVM.Refinement.BlockSemantics.evalInstr_store hopInc hopXj4 hs
  have hstoreEval' : evalInstr flatValidateCalls
      ((s3.bind "%inc.lcssa288.sink" vk).bind "%retval.7" (.int 32 (1 : BitVec 32)))
      (.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s5 := by
    simpa [s4, pd, State.bindAll] using hstoreEval
  have hcode2 : denoteCode flatValidateCalls flatValidateBodyCleanup134Instrs s3 = some s5 := by
    rw [show flatValidateBodyCleanup134Instrs =
        Instr.phi "%inc.lcssa288.sink" (Ty.int 64)
          [("entry", Operand.reg "%0"),
           ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
           ("while.body", Operand.reg "%k.0267"),
           ("cleanup131", Operand.reg "%k.7")] ::
        Instr.phi "%retval.7" (Ty.int 32)
          [("entry", Operand.imm (Const.int 32 0x00000001#32)),
           ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
           ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
           ("while.body", Operand.imm (Const.int 32 0x00000001#32))] ::
        [Instr.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")]
        from rfl]
    simp only [denoteCode, denoteRun, hsel1, hsel2, hstoreEval',
      List.nil_append, List.cons_append, State.bindAll]
  have hstep2 : step flatValidateCalls flatValidateBodyBody s3
      = .ret (some (.int 32 1)) s5 := by
    rw [step_of_loop s3 "cleanup134"
      ⟨"cleanup134", flatValidateBodyCleanup134Instrs,
        Term.ret (Ty.int 32) (some (Operand.reg "%retval.7"))⟩ s5 rfl
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup134 hcode2]
    have hRet : lookupName s5.env "%retval.7" = some (.int 32 (1 : BitVec 32)) := by
      simp only [s5, s4, s3, pd, State.bindAll, State.bind]
      rw [lookupName_cons_self]
    have hret : evalOperand s5 (.reg "%retval.7") = some (.int 32 (1 : BitVec 32)) := by
      simp [evalOperand, hRet]
    simp only [execTerm]
    rw [hret]
  have hrun : runFuel flatValidateCalls 2 flatValidateBodyBody s
      = some (.ret (some (.int 32 1)) M') := by
    simp only [runFuel, hstep1, hstep2, s5]
  refine ⟨M', hrun, ?_, ?_⟩
  · simp [M']
  · -- the accept exit
    obtain ⟨hk0j, hres, hcur⟩ := hprefix
    have hdrop : ps.drop j = [] := List.drop_eq_nil_of_le hle
    refine FlatValidateBodyExit.accept M' ?_ ?_ ?_
    · rw [hres, hdrop]
      simp [validatePositions]
    · have h1 : readBytes (writeBytes s.mem xj (wordBytes 8 j)) xj 8
          = some (wordBytes 8 j) := readBytes_writeBytes_same s.mem (wordBytes 8 j)
      have hcur0 : (validateCursor bs ((ps.drop j).map fun q => q - pos0)).2 = 0 := by
        rw [hdrop]; simp [validateCursor]
      have hc : k0 + (validateCursor bs ((ps.drop k0).map fun q => q - pos0)).2 = j := by
        rw [hcur, hcur0]
        omega
      rw [hc]
      exact h1
    · -- frame
      have hstage : UnchangedOutside mem0 (writeBytes mem0 next (wordBytes 4 sl))
          [(xj, 8), (next, 4)] :=
        UnchangedOutside.write_le (w := 4) (UnchangedOutside.refl' mem0 _)
          ⟨(next, 4), by simp, Nat.le_refl next,
            by simp [wordBytes, natToBytes_length]⟩
          (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length])
      have hsm : s.mem = writeBytes mem0 next (wordBytes 4 sl) := hmem
      rw [show M' = writeBytes s.mem xj (wordBytes 8 j) from rfl, hsm]
      exact UnchangedOutside.write_le (w := 8) hstage
        ⟨(xj, 8), by simp, Nat.le_refl xj, by simp [wordBytes, natToBytes_length]⟩
        (bs := wordBytes 8 j) (by simp [wordBytes, natToBytes_length])


/-! ### The induction

At every head the model's per-entry outcome picks exactly one field.  An
accepting field hands `cleanup131` the successor cursor; the continue edge then
gives the next head and the induction runs again with one fewer entry, and the
exhausted edge gives the exit at the entry cursor.  A refusing field gives the
exit at the head's cursor, and the prefix re-reads it at the entry. -/

/-- **The loop-run induction.**  From the per-arm bundle, the repaired arms
obligation: every head at a cursor below the list's length reaches the exit at
that cursor within the loop budget, consuming the `cleanup131` continue and
exhausted transitions and the prefix residue. -/
theorem flatValidateBody_armsObligation_of_steps (harms : FlatValidateBodyArms) :
    FlatValidateBodyArmsObligation := by
  intro mem0 bs ps p xp xj reason off pos0 next sl k s hhead hhyps
  obtain ⟨hAccOne, hAccPair, hCtrl, hBad, hSur, hNon⟩ := harms
  let motive : Nat → Prop := fun n =>
    ∀ (k0 kc slc : Nat) (sc : State),
      ps.length - kc = n →
      FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next slc kc sc →
      FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 kc →
      FlatValidateBodyPrefix bs ps pos0 k0 kc →
      ∃ (v : Value) (M' : Mem),
        runFuel flatValidateCalls (flatValidateBodyLoopBudget (ps.length - kc))
          flatValidateBodyBody sc = some (.ret (some v) M') ∧
        FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 v M'
  have main : ∀ n, motive n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k0 kc slc sc hn hhead hhyps hpref
      obtain ⟨h1, h2, h3, h4, h5, hklt, h7, h8, hps63, h10, h11, h12, h13, h14,
        hxjnext, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩ := hhyps
      have hhypsc : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 kc :=
        ⟨h1, h2, h3, h4, h5, hklt, h7, h8, hps63, h10, h11, h12, h13, h14,
          hxjnext, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
      -- the head's own list entry and its body byte
      have hdrop : ps.drop kc = ps[kc] :: ps.drop (kc + 1) :=
        List.drop_eq_getElem_cons hklt
      have hqmem : ps[kc] ∈ ps := List.getElem_mem hklt
      obtain ⟨b, hb, -⟩ := h4 (ps[kc]) hqmem
      -- the arm is classified, and cannot be exhausted
      have hnone : flatValidateBodyArmAt bs pos0 (ps.drop kc) ≠ none := by
        rw [hdrop]
        exact flatValidateBodyArmAt_cons_ne_none bs pos0 (ps[kc]) (ps.drop (kc + 1)) b hb
      have harm : ∃ cls, flatValidateBodyArmAt bs pos0 (ps.drop kc) = some cls := by
        cases h : flatValidateBodyArmAt bs pos0 (ps.drop kc) with
        | none => exact absurd h hnone
        | some cls => exact ⟨cls, rfl⟩
      obtain ⟨cls, hcls⟩ := harm
      cases cls with
      | exhausted =>
          exact absurd hcls (by
            rw [hdrop]
            exact flatValidateBodyArmAt_cons_ne_exhausted bs pos0 (ps[kc])
              (ps.drop (kc + 1)))
      | control =>
          obtain ⟨f, M', hf, hrun, hexit⟩ :=
            hCtrl mem0 bs ps p xp xj reason off pos0 next slc kc sc hhead hhypsc hcls
          have hbound : f ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
            unfold flatValidateBodyLoopBudget
            omega
          exact ⟨.int 32 0, M', runFuel_mono_le hbound hrun,
            flatValidateBodyExit_of_prefix hpref hexit⟩
      | badEscape =>
          obtain ⟨f, M', hf, hrun, hexit⟩ :=
            hBad mem0 bs ps p xp xj reason off pos0 next slc kc sc hhead hhypsc hcls
          have hbound : f ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
            unfold flatValidateBodyLoopBudget
            omega
          exact ⟨.int 32 0, M', runFuel_mono_le hbound hrun,
            flatValidateBodyExit_of_prefix hpref hexit⟩
      | unpairedSurrogate =>
          obtain ⟨f, M', hf, hrun, hexit⟩ :=
            hSur mem0 bs ps p xp xj reason off pos0 next slc kc sc hhead hhypsc hcls
          have hbound : f ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
            unfold flatValidateBodyLoopBudget
            omega
          exact ⟨.int 32 0, M', runFuel_mono_le hbound hrun,
            flatValidateBodyExit_of_prefix hpref hexit⟩
      | noncharacter =>
          obtain ⟨f, M', hf, hrun, hexit⟩ :=
            hNon mem0 bs ps p xp xj reason off pos0 next slc kc sc hhead hhypsc hcls
          have hbound : f ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
            unfold flatValidateBodyLoopBudget
            omega
          exact ⟨.int 32 0, M', runFuel_mono_le hbound hrun,
            flatValidateBodyExit_of_prefix hpref hexit⟩
      | acceptOne =>
          obtain ⟨f, sl', s', hf, hrun, hclean⟩ :=
            hAccOne mem0 bs ps p xp xj reason off pos0 next slc kc sc hhead hhypsc hcls
          have hres : validatePositions bs ((ps.drop kc).map fun q => q - pos0) =
              validatePositions bs ((ps.drop (kc + 1)).map fun q => q - pos0) :=
            validatePositions_drop_acceptOne hklt hcls
          have hcur : (validateCursor bs ((ps.drop kc).map fun q => q - pos0)).2 =
              1 + (validateCursor bs ((ps.drop (kc + 1)).map fun q => q - pos0)).2 :=
            validateCursor_drop_acceptOne hklt hcls
          have hpref' : FlatValidateBodyPrefix bs ps pos0 k0 (kc + 1) :=
            flatValidateBodyPrefix_step hpref hres hcur
          by_cases hlt : kc + 1 < ps.length
          · obtain ⟨s'', hfuel, hhead'⟩ :=
              flatValidateBody_cleanup131_continue hclean hps63 hlt
            have hhyps' : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off
                pos0 (kc + 1) := flatValidateBodyArmHyps_forward hhypsc hlt
            obtain ⟨v, M', hrun2, hexit⟩ :=
              ih (ps.length - (kc + 1)) (by omega) k0 (kc + 1) sl' s'' rfl hhead'
                hhyps' hpref'
            have hbound : f + 1 + flatValidateBodyLoopBudget (ps.length - (kc + 1))
                ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
              unfold flatValidateBodyLoopBudget
              omega
            have hrunAll : runFuel flatValidateCalls
                (f + 1 + flatValidateBodyLoopBudget (ps.length - (kc + 1)))
                flatValidateBodyBody sc = some (.ret (some v) M') := by
              rw [show f + 1 + flatValidateBodyLoopBudget (ps.length - (kc + 1))
                  = f + (1 + flatValidateBodyLoopBudget (ps.length - (kc + 1)))
                  by omega]
              rw [hrun]
              exact (hfuel _).trans hrun2
            exact ⟨v, M', runFuel_mono_le hbound hrunAll, hexit⟩
          · have hle1 : kc + 1 ≤ ps.length := by omega
            have hjeq : kc + 1 = ps.length := Nat.le_antisymm hle1 (Nat.le_of_not_lt hlt)
            obtain ⟨M', hrun2, -, hexit⟩ :=
              flatValidateBody_cleanup131_exhausted hclean hps63 hjeq hpref'
            have hbound : f + 2 ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
              unfold flatValidateBodyLoopBudget
              omega
            have hrunAll : runFuel flatValidateCalls (f + 2) flatValidateBodyBody sc
                = some (.ret (some (.int 32 1)) M') := by
              rw [show f + 2 = f + 2 from rfl, hrun 2]
              exact hrun2
            exact ⟨.int 32 1, M', runFuel_mono_le hbound hrunAll, hexit⟩
      | acceptPair =>
          obtain ⟨f, sl', s', hf, hrun, hclean⟩ :=
            hAccPair mem0 bs ps p xp xj reason off pos0 next slc kc sc hhead hhypsc hcls
          have hres : validatePositions bs ((ps.drop kc).map fun q => q - pos0) =
              validatePositions bs ((ps.drop (kc + 2)).map fun q => q - pos0) :=
            validatePositions_drop_acceptPair hklt hcls
          have hcur : (validateCursor bs ((ps.drop kc).map fun q => q - pos0)).2 =
              2 + (validateCursor bs ((ps.drop (kc + 2)).map fun q => q - pos0)).2 :=
            validateCursor_drop_acceptPair hklt hcls
          have hpref' : FlatValidateBodyPrefix bs ps pos0 k0 (kc + 2) :=
            flatValidateBodyPrefix_step hpref hres hcur
          by_cases hlt : kc + 2 < ps.length
          · obtain ⟨s'', hfuel, hhead'⟩ :=
              flatValidateBody_cleanup131_continue hclean hps63 hlt
            have hhyps' : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off
                pos0 (kc + 2) := flatValidateBodyArmHyps_forward hhypsc hlt
            obtain ⟨v, M', hrun2, hexit⟩ :=
              ih (ps.length - (kc + 2)) (by omega) k0 (kc + 2) sl' s'' rfl hhead'
                hhyps' hpref'
            have hbound : f + 1 + flatValidateBodyLoopBudget (ps.length - (kc + 2))
                ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
              unfold flatValidateBodyLoopBudget
              omega
            have hrunAll : runFuel flatValidateCalls
                (f + 1 + flatValidateBodyLoopBudget (ps.length - (kc + 2)))
                flatValidateBodyBody sc = some (.ret (some v) M') := by
              rw [show f + 1 + flatValidateBodyLoopBudget (ps.length - (kc + 2))
                  = f + (1 + flatValidateBodyLoopBudget (ps.length - (kc + 2)))
                  by omega]
              rw [hrun]
              exact (hfuel _).trans hrun2
            exact ⟨v, M', runFuel_mono_le hbound hrunAll, hexit⟩
          · have hle2 : ps.length ≤ kc + 2 := Nat.le_of_not_lt hlt
            by_cases heq : kc + 2 = ps.length
            · obtain ⟨M', hrun2, -, hexit⟩ :=
                flatValidateBody_cleanup131_exhausted hclean hps63 heq hpref'
              have hbound : f + 2 ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
                unfold flatValidateBodyLoopBudget
                omega
              have hrunAll : runFuel flatValidateCalls (f + 2) flatValidateBodyBody sc
                  = some (.ret (some (.int 32 1)) M') := by
                rw [show f + 2 = f + 2 from rfl, hrun 2]
                exact hrun2
              exact ⟨.int 32 1, M', runFuel_mono_le hbound hrunAll, hexit⟩
            · have hgt : ps.length < kc + 2 := Nat.lt_of_le_of_ne hle2 (Ne.symm heq)
              have hj64 : kc + 2 < 2 ^ 64 := by omega
              obtain ⟨M', hrun2, -, hexit⟩ :=
                flatValidateBody_cleanup131_past_end hclean hps63 hle2 hj64 hpref'
              have hbound : f + 2 ≤ flatValidateBodyLoopBudget (ps.length - kc) := by
                unfold flatValidateBodyLoopBudget
                omega
              have hrunAll : runFuel flatValidateCalls (f + 2) flatValidateBodyBody sc
                  = some (.ret (some (.int 32 1)) M') := by
                rw [show f + 2 = f + 2 from rfl, hrun 2]
                exact hrun2
              exact ⟨.int 32 1, M', runFuel_mono_le hbound hrunAll, hexit⟩
  exact main (ps.length - k) k k sl s rfl hhead hhyps
    (FlatValidateBodyPrefix.refl bs ps pos0 k)

/-! ### The concrete `%inc` tie

`cleanup131` is the loop's join: its phi carries the cursor from the eight
simple-escape leaves as `%inc`, and `%inc` is the `if.end` block's
`%k.0267 + 1`.  The statements below are gep-free: the increment
instruction's own value, the phi's selection, and the last entry's exit read at
the entry cursor. -/

/-- `ofNat` at a sum of two `ofNat` values is the sum's `ofNat`: the reading the
`%inc` instruction's `BitVec` addition lands on. -/
theorem ofNat64_add (x y : Nat) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat) =
      BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The emitted `%inc` is the `if.end` block's own first instruction. -/
theorem flatValidateBodyIfEndInstrs_head :
    flatValidateBodyIfEndInstrs.head? =
      some (Instr.binop "%inc" BinOp.add 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000001#64))) := rfl

/-- **The `%inc` instruction.**  The `if.end` block's increment reads the cursor
from `%k.0267` and binds `%inc` to its successor. -/
theorem flatValidateBody_inc_step (s : State) (k : Nat)
    (hk : lookupName s.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k))) :
    ∃ s', evalInstr flatValidateCalls s
        (Instr.binop "%inc" BinOp.add 64 (Operand.reg "%k.0267")
          (Operand.imm (Const.int 64 0x0000000000000001#64))) = some s' ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
  have hop : evalOperand s (.reg "%k.0267") =
      some (.int 64 (BitVec.ofNat 64 k)) := by
    simp [evalOperand, hk]
  have hop1 : evalOperand s (Operand.imm (Const.int 64 0x0000000000000001#64)) =
      some (.int 64 (BitVec.ofNat 64 1)) := by
    simp [evalOperand, Const.toValue]
  refine ⟨s.bind "%inc" (.int 64 (BitVec.ofNat 64
      (BitVec.ofNat 64 k + BitVec.ofNat 64 1).toNat)), ?_, ?_⟩
  · have hr : evalBinopNat BinOp.add 64 (BitVec.ofNat 64 k).toNat
        (BitVec.ofNat 64 1).toNat
        = some (BitVec.ofNat 64 k + BitVec.ofNat 64 1).toNat := by
      simp [evalBinopNat, evalBinop]
    exact LeanLLVM.Refinement.BlockSemantics.evalInstr_binop
      (r := (BitVec.ofNat 64 k + BitVec.ofNat 64 1).toNat) hop hop1 hr
  · rw [ofNat64_add]
    simp [State.bind, lookupName_cons_self]

/-- The `cleanup131` phi selects `%inc` from any of the eight simple-escape
leaves, so the entry's cursor is the increment's value. -/
theorem flatValidateBody_cleanup131_inc {s : State} {j : Nat}
    (hleaf : ∃ pre ∈ flatValidateBodyCleanup131Leaves, s.pre = some pre)
    (hinc : lookupName s.env "%inc" = some (.int 64 (BitVec.ofNat 64 j))) :
    phiSelect s flatValidateBodyCleanup131Incoming =
      some (.int 64 (BitVec.ofNat 64 j)) := by
  obtain ⟨pre, hpre, hsp⟩ := hleaf
  refine phiSelect_eq hsp ?_ (LeanLLVM.evalOperand_reg_of hinc)
  simp only [flatValidateBodyCleanup131Leaves, List.mem_cons, List.not_mem_nil,
    or_false] at hpre
  rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Two 64-bit `ofNat` readings that agree are the naturals themselves. -/
theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h'
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

/-- **The concrete `%inc` tie.**  A `cleanup131` entry from a simple-escape leaf
whose `%inc` is the successor of `k` is the entry at cursor `k + 1`: the phi
selects `%inc`, so the head's `j` is `k + 1`, and the `cleanup131` entry is the
same state read at that cursor. -/
theorem flatValidateBody_inc_tie {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k j : Nat} {s : State}
    (h : FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s)
    (hleaf : ∃ pre ∈ flatValidateBodyCleanup131Leaves, s.pre = some pre)
    (hinc : lookupName s.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hj64 : j < 2 ^ 64) (hk64 : k + 1 < 2 ^ 64) :
    j = k + 1 ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl
        (k + 1) s := by
  obtain ⟨hpc, hmem, hnext, hdisj, hnxp, hxjv, hpv, hxpv, hreasonv, hoffv, hlov,
    hpos0v, hlenv, haddv⟩ := h
  rcases hdisj with ⟨p106, -⟩ | ⟨hleaf', hincj⟩
  · obtain ⟨pre, hpre, hsp⟩ := hleaf
    have hpeq : pre = "if.end106" := Option.some.inj (hsp.symm.trans p106)
    rw [hpeq] at hpre
    exact absurd hpre (by decide)
  · have hjeq : j = k + 1 := by
      have h' := congrArg (fun (o : Option Value) => o.bind fun v => v.intToNat 64)
        (hincj.symm.trans hinc)
      simp [Value.intToNat, BitVec.toNat_ofNat] at h'
      omega
    rw [hjeq]
    exact ⟨rfl, ⟨hpc, hmem, hnext, Or.inr ⟨hleaf', hinc⟩, hnxp, hxjv, hpv, hxpv,
      hreasonv, hoffv, hlov, hpos0v, hlenv, haddv⟩⟩

/-- **The single-entry exit.**  When the arm's successor cursor is the list's
length, the `cleanup131` exhausted exit stores `k + 1` and returns at the entry
cursor `k`: the tie's last step, through the proved exhausted transition. -/
theorem flatValidateBody_single_entry_exit {mem0 : Mem} {bs : List UInt8}
    {ps : List Nat} {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (h : FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl
      (k + 1) s)
    (hps : ps.length < 2 ^ 63) (hlast : k + 1 = ps.length)
    (hpre : FlatValidateBodyPrefix bs ps pos0 k (k + 1)) :
    ∃ M', runFuel flatValidateCalls 2 flatValidateBodyBody s =
        some (.ret (some (.int 32 1)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 1) M' := by
  obtain ⟨M', hrun, -, hexit⟩ :=
    flatValidateBody_cleanup131_exhausted h hps hlast hpre
  exact ⟨M', hrun, hexit⟩

/-! ### Pins

Every public declaration this module adds is pinned at the refinement layer's
ceiling; the proof-internal helpers are `private`.
The bundle is a `Prop` and the model laws are pure list recursion; the control
field's body execution does execute a `gep`, so its proof carries
`Classical.choice`, and the pin below records that observed footprint rather
than assuming its absence.  A `sorry`, or a carrier the pin does not name, fails
the build rather than passing unobserved. -/

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.FlatValidateBodyArmClass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatValidateBodyArmClass

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyArmAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyArmAt

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyCleanup131Leaves' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyCleanup131Leaves

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyCleanup131Incoming' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyCleanup131Incoming

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.FlatValidateBodyArms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatValidateBodyArms

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyArmAt_cons_ne_exhausted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyArmAt_cons_ne_exhausted

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyArmAt_cons_ne_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyArmAt_cons_ne_none

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.validatePositions_drop_acceptOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validatePositions_drop_acceptOne

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.validateCursor_drop_acceptOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validateCursor_drop_acceptOne

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.validatePositions_drop_acceptPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validatePositions_drop_acceptPair

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.validateCursor_drop_acceptPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validateCursor_drop_acceptPair

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyPrefix_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyPrefix_step

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyArmHyps_forward' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyArmHyps_forward

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyExit_of_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyExit_of_prefix

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.cleanup131LoopInstrs_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms cleanup131LoopInstrs_eq

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.phiIncoming_cleanup131_sink' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms phiIncoming_cleanup131_sink

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.phiIncoming_cleanup131_inc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms phiIncoming_cleanup131_inc

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.icmp_ult_ofNat64_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms icmp_ult_ofNat64_false

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_cleanup131_past_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_cleanup131_past_end

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_armsObligation_of_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_armsObligation_of_steps

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBodyIfEndInstrs_head' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBodyIfEndInstrs_head

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.ofNat64_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ofNat64_add

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_inc_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_inc_step

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_cleanup131_inc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_cleanup131_inc

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.ofNat64_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ofNat64_inj

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_inc_tie' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_inc_tie

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_single_entry_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_single_entry_exit


/-! ### Classifier decompositions at a dropped position

The bundle's fields are keyed by an entry index `k`; the classifier reads the
entry `ps[k]`, so each arm's byte and escape facts are stated at the dropped
suffix `ps.drop k`.  These are the pure `flatValidateBodyArmAt` unfoldings, one
per arm, together with the two `escapeAtCp` decompositions and the code-point
facts the noncharacter arm consumes.  Nothing here executes a body step or
mentions the bundle.

The `armAt_drop_*` lemmas and the two `escapeAtCp_*_facts` decompositions are
the classifier interface for the arms: they classify a head entry's dispatch and
an escape's shape.  The control arm below consumes `armAt_drop_control`, and the
five arm fields in the closing section consume the rest. -/

/-- **`escapeAtCp` at a refusal.**  A `none` answer is one of three shapes: no
byte after the backslash, a byte that is neither a simple escape nor `u`, or a
`u` whose four digits are absent or not hexadecimal. -/
private theorem escapeAtCp_none_facts {bs : List UInt8} {off : Nat}
    (h : escapeAtCp bs off = none) :
    bs[off + 1]? = none ∨
      (∃ c1 : UInt8, bs[off + 1]? = some c1 ∧ simpleEscape c1 = none ∧ c1 ≠ 0x75) ∨
      (bs[off + 1]? = some 0x75 ∧ hex4 bs (off + 2) = none) := by
  by_cases h1 : bs[off + 1]? = none
  · exact Or.inl h1
  · obtain ⟨c1, hc1⟩ := Option.ne_none_iff_exists'.mp h1
    unfold escapeAtCp at h
    simp only [hc1] at h
    by_cases hs : simpleEscape c1 = none
    · simp only [hs] at h
      by_cases hc : c1 = 0x75
      · simp only [if_pos hc] at h
        have hx : hex4 bs (off + 2) = none := by
          by_cases hh : hex4 bs (off + 2) = none
          · exact hh
          · obtain ⟨cp, hcp⟩ := Option.ne_none_iff_exists'.mp hh
            exfalso
            simp only [hcp] at h
            cases hy : surrogateTail bs off cp with
            | none => simp [hy] at h
            | some pr => obtain ⟨cp', adv⟩ := pr; simp [hy] at h
        refine Or.inr (Or.inr ⟨by rw [← hc]; exact hc1, hx⟩)
      · exact Or.inr (Or.inl ⟨c1, hc1, hs, hc⟩)
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hs
      simp [he] at h

/-- **`escapeAtCp` at an escape.**  A `some` answer is a two-character escape's
byte with advance `2`, a lone `\u` unit with advance `6`, or a joined surrogate
pair with advance `12` and the pair's code point.  The second and third shapes
carry the `hex4` read and, for the pair, its second escape's bytes. -/
private theorem escapeAtCp_some_facts {bs : List UInt8} {off cp adv : Nat}
    (h : escapeAtCp bs off = some (cp, adv)) :
    ∃ c1 : UInt8, bs[off + 1]? = some c1 ∧
      ((∃ e : UInt8, simpleEscape c1 = some e ∧ cp = e.toNat ∧ adv = 2) ∨
       (c1 = 0x75 ∧
          ((∃ hi : Nat, hex4 bs (off + 2) = some hi ∧
              surrogateTail bs off hi = none ∧ cp = hi ∧ adv = 6) ∨
           (∃ (hi lo : Nat), hex4 bs (off + 2) = some hi ∧ 0xD800 ≤ hi ∧
              hi ≤ 0xDBFF ∧ bs[off + 6]? = some 0x5C ∧ bs[off + 7]? = some 0x75 ∧
              hex4 bs (off + 8) = some lo ∧ 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF ∧
              cp = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) ∧ adv = 12)))) := by
  by_cases h1 : bs[off + 1]? = none
  · unfold escapeAtCp at h
    simp [h1] at h
  · obtain ⟨c1, hc1⟩ := Option.ne_none_iff_exists'.mp h1
    unfold escapeAtCp at h
    simp only [hc1] at h
    by_cases hs : simpleEscape c1 = none
    · simp only [hs] at h
      by_cases hc : c1 = 0x75
      · simp only [if_pos hc] at h
        by_cases hh : hex4 bs (off + 2) = none
        · simp [hh] at h
        · obtain ⟨hi, hhi⟩ := Option.ne_none_iff_exists'.mp hh
          simp only [hhi] at h
          refine ⟨c1, hc1, Or.inr ⟨hc, ?_⟩⟩
          by_cases ht : surrogateTail bs off hi = none
          · simp only [ht] at h
            simp only [Option.some.injEq] at h
            have hcp : hi = cp := by simpa using congrArg Prod.fst h
            have hadv : 6 = adv := by simpa using congrArg Prod.snd h
            exact Or.inl ⟨hi, hhi, ht, hcp.symm, hadv.symm⟩
          · obtain ⟨pr, hpr⟩ := Option.ne_none_iff_exists'.mp ht
            obtain ⟨cp', adv'⟩ := pr
            have hcond : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF ∧ off + 12 ≤ bs.length ∧
                bs[off + 6]? = some 0x5C ∧ bs[off + 7]? = some 0x75 := by
              by_contra hc'
              unfold surrogateTail at hpr
              rw [if_neg hc'] at hpr
              exact absurd hpr (by simp)
            have htail : ∃ lo, hex4 bs (off + 8) = some lo ∧
                0xDC00 ≤ lo ∧ lo ≤ 0xDFFF := by
              by_contra hno
              have hval : surrogateTail bs off hi = none := by
                by_cases hz : hex4 bs (off + 8) = none
                · simp [surrogateTail, hcond, hz]
                · obtain ⟨lo, hlo⟩ := Option.ne_none_iff_exists'.mp hz
                  have hnb : ¬ (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) := by
                    intro hb
                    exact hno ⟨lo, hlo, hb.1, hb.2⟩
                  simp [surrogateTail, hcond, hlo, hnb]
              rw [hval] at hpr
              simp at hpr
            obtain ⟨lo, hlo, hlo1, hlo2⟩ := htail
            have hval : surrogateTail bs off hi =
                some (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00), 12) := by
              simp [surrogateTail, hcond, hlo, hlo1, hlo2]
            simp only [hval] at h
            simp only [Option.some.injEq] at h
            have hcp : 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) = cp := by
              simpa using congrArg Prod.fst h
            have hadv : 12 = adv := by simpa using congrArg Prod.snd h
            exact Or.inr ⟨hi, lo, hhi, hcond.1, hcond.2.1, hcond.2.2.2.1,
              hcond.2.2.2.2, hlo, hlo1, hlo2, hcp.symm, hadv.symm⟩
      · simp [hc] at h
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hs
      simp only [he] at h
      simp only [Option.some.injEq] at h
      have hcp : e.toNat = cp := by simpa using congrArg Prod.fst h
      have hadv : 2 = adv := by simpa using congrArg Prod.snd h
      exact ⟨c1, hc1, Or.inl ⟨e, he, hcp.symm, hadv.symm⟩⟩

/-- A two-character escape's code unit is ASCII, so no simple escape is a
noncharacter.  (The body's own copy is private to its module.) -/
private theorem simpleEscape_not_noncharacter {c e : UInt8}
    (h : simpleEscape c = some e) : IsNoncharacter e.toNat = false := by
  unfold simpleEscape at h
  repeat' split at h
  all_goals first
    | (injection h with he; subst he; decide)
    | exact absurd h (by simp)

/-- Four hexadecimal digits spell a code unit below `0x10000`. -/
private theorem hex4_lt_0x10000 {bs : List UInt8} {off cp : Nat}
    (h : hex4 bs off = some cp) : cp < 0x10000 := by
  have hle := hex4_le bs off h
  omega

/-- The `.control` arm at a dropped position: the entry's byte is a control
byte. -/
private theorem armAt_drop_control {bs : List UInt8} {ps : List Nat} {pos0 k q : Nat}
    {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (h : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .control) :
    IsControlB b = true := by
  obtain ⟨hk, hq'⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.drop_eq_getElem_cons hk, hq'] at h
  cases hc : IsControlB b with
  | true => rfl
  | false =>
    exfalso
    have hne : (match escapeAtCp bs (q - pos0) with
        | none => some FlatValidateBodyArmClass.badEscape
        | some (cp, adv) =>
            if IsSurrogateCp cp then some FlatValidateBodyArmClass.unpairedSurrogate
            else if IsNoncharacter cp then some FlatValidateBodyArmClass.noncharacter
            else if adv = 12 then some FlatValidateBodyArmClass.acceptPair
            else some FlatValidateBodyArmClass.acceptOne) ≠
        some FlatValidateBodyArmClass.control := by
      cases he : escapeAtCp bs (q - pos0) with
      | none => simp
      | some pr =>
        obtain ⟨cp, adv⟩ := pr
        cases hs : IsSurrogateCp cp with
        | true => simp [hs]
        | false =>
          cases hn : IsNoncharacter cp with
          | true => simp [hs, hn]
          | false =>
            by_cases h12 : adv = 12 <;> simp [hs, hn, h12]
    exact hne (by simpa [flatValidateBodyArmAt, hb, hc] using h)

/-- The `.badEscape` arm at a dropped position: a non-control byte whose escape
is refused. -/
private theorem armAt_drop_badEscape {bs : List UInt8} {ps : List Nat} {pos0 k q : Nat}
    {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (h : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .badEscape) :
    IsControlB b = false ∧ escapeAtCp bs (q - pos0) = none := by
  obtain ⟨hk, hq'⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.drop_eq_getElem_cons hk, hq'] at h
  have hctl : IsControlB b = false := by
    cases hc : IsControlB b with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hc])
  refine ⟨hctl, ?_⟩
  by_cases he : escapeAtCp bs (q - pos0) = none
  · exact he
  · obtain ⟨pr, hpr⟩ := Option.ne_none_iff_exists'.mp he
    obtain ⟨cp, adv⟩ := pr
    exfalso
    have hne : (if IsSurrogateCp cp then some FlatValidateBodyArmClass.unpairedSurrogate
        else if IsNoncharacter cp then some FlatValidateBodyArmClass.noncharacter
        else if adv = 12 then some FlatValidateBodyArmClass.acceptPair
        else some FlatValidateBodyArmClass.acceptOne) ≠
        some FlatValidateBodyArmClass.badEscape := by
      cases hs : IsSurrogateCp cp with
      | true => simp [hs]
      | false =>
        cases hn : IsNoncharacter cp with
        | true => simp [hs, hn]
        | false =>
          by_cases h12 : adv = 12 <;> simp [hs, hn, h12]
    exact hne (by simpa [flatValidateBodyArmAt, hb, hctl, hpr] using h)

/-- The `.unpairedSurrogate` arm at a dropped position: a non-control byte whose
escape is a lone surrogate code unit. -/
private theorem armAt_drop_unpairedSurrogate {bs : List UInt8} {ps : List Nat}
    {pos0 k q : Nat} {b : UInt8} (hq : ps[k]? = some q)
    (hb : bs[q - pos0]? = some b)
    (h : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .unpairedSurrogate) :
    IsControlB b = false ∧
      ∃ (cp adv : Nat), escapeAtCp bs (q - pos0) = some (cp, adv) ∧
        IsSurrogateCp cp = true := by
  obtain ⟨hk, hq'⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.drop_eq_getElem_cons hk, hq'] at h
  have hctl : IsControlB b = false := by
    cases hc : IsControlB b with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hc])
  have hesc : ∃ cp adv, escapeAtCp bs (q - pos0) = some (cp, adv) := by
    by_cases he : escapeAtCp bs (q - pos0) = none
    · exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, he])
    · obtain ⟨pr, hpr⟩ := Option.ne_none_iff_exists'.mp he
      exact ⟨pr.1, pr.2, hpr⟩
  obtain ⟨cp, adv, hesc⟩ := hesc
  have hsur : IsSurrogateCp cp = true := by
    cases hs : IsSurrogateCp cp with
    | true => rfl
    | false =>
      exfalso
      have hne : (if IsNoncharacter cp then some FlatValidateBodyArmClass.noncharacter
          else if adv = 12 then some FlatValidateBodyArmClass.acceptPair
          else some FlatValidateBodyArmClass.acceptOne) ≠
          some FlatValidateBodyArmClass.unpairedSurrogate := by
        cases hn : IsNoncharacter cp with
        | true => simp
        | false =>
          by_cases h12 : adv = 12 <;> simp [hn, h12]
      exact hne (by simpa [flatValidateBodyArmAt, hb, hctl, hesc, hs] using h)
  exact ⟨hctl, cp, adv, hesc, hsur⟩

/-- The `.noncharacter` arm at a dropped position: a non-control byte whose
escape is neither a surrogate nor a simple escape and spells a noncharacter,
with its advance one of the `\u` forms. -/
private theorem armAt_drop_noncharacter {bs : List UInt8} {ps : List Nat}
    {pos0 k q : Nat} {b : UInt8} (hq : ps[k]? = some q)
    (hb : bs[q - pos0]? = some b)
    (h : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .noncharacter) :
    IsControlB b = false ∧
      ∃ (cp adv : Nat), escapeAtCp bs (q - pos0) = some (cp, adv) ∧
        IsSurrogateCp cp = false ∧ IsNoncharacter cp = true ∧ (adv = 6 ∨ adv = 12) := by
  obtain ⟨hk, hq'⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.drop_eq_getElem_cons hk, hq'] at h
  have hctl : IsControlB b = false := by
    cases hc : IsControlB b with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hc])
  have hesc : ∃ cp adv, escapeAtCp bs (q - pos0) = some (cp, adv) := by
    by_cases he : escapeAtCp bs (q - pos0) = none
    · exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, he])
    · obtain ⟨pr, hpr⟩ := Option.ne_none_iff_exists'.mp he
      exact ⟨pr.1, pr.2, hpr⟩
  obtain ⟨cp, adv, hesc⟩ := hesc
  have hsur : IsSurrogateCp cp = false := by
    cases hs : IsSurrogateCp cp with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hctl, hesc, hs])
  have hnc : IsNoncharacter cp = true := by
    cases hn : IsNoncharacter cp with
    | true => rfl
    | false =>
      exfalso
      have hne : (if adv = 12 then some FlatValidateBodyArmClass.acceptPair
          else some FlatValidateBodyArmClass.acceptOne) ≠
          some FlatValidateBodyArmClass.noncharacter := by
        by_cases h12 : adv = 12 <;> simp [h12]
      exact hne (by simpa [flatValidateBodyArmAt, hb, hctl, hesc, hsur, hn] using h)
  have hadv : adv = 6 ∨ adv = 12 := by
    obtain ⟨c1, hc1, hshape⟩ := escapeAtCp_some_facts hesc
    rcases hshape with ⟨e, hse, hcp, hadv2⟩ | ⟨hc1u, hrest⟩
    · exfalso
      have hval : IsNoncharacter e.toNat = true := hcp ▸ hnc
      simp [simpleEscape_not_noncharacter hse] at hval
    · rcases hrest with ⟨hi, hhi, htail, hcp, hadv6⟩ |
        ⟨hi, lo, hhi, h1, h2, h3, h4, hlo, hlo1, hlo2, hcp, hadv12⟩
      · exact Or.inl hadv6
      · exact Or.inr hadv12
  exact ⟨hctl, cp, adv, hesc, hsur, hnc, hadv⟩

/-- The `.acceptOne` arm at a dropped position: a non-control byte whose escape
is neither a surrogate nor a noncharacter and advances by less than a pair. -/
private theorem armAt_drop_acceptOne {bs : List UInt8} {ps : List Nat} {pos0 k q : Nat}
    {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (h : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptOne) :
    IsControlB b = false ∧
      ∃ (cp adv : Nat), escapeAtCp bs (q - pos0) = some (cp, adv) ∧
        IsSurrogateCp cp = false ∧ IsNoncharacter cp = false ∧ adv ≠ 12 := by
  obtain ⟨hk, hq'⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.drop_eq_getElem_cons hk, hq'] at h
  have hctl : IsControlB b = false := by
    cases hc : IsControlB b with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hc])
  obtain ⟨_, cp, adv, _, _, hesc, hsur, hnc, h12⟩ := armAt_acceptOne_facts h
  exact ⟨hctl, cp, adv, hesc, hsur, hnc, h12⟩

/-- The `.acceptPair` arm at a dropped position: a non-control byte whose escape
is a joined surrogate pair. -/
private theorem armAt_drop_acceptPair {bs : List UInt8} {ps : List Nat} {pos0 k q : Nat}
    {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (h : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptPair) :
    IsControlB b = false ∧
      ∃ (cp adv : Nat), escapeAtCp bs (q - pos0) = some (cp, adv) ∧ adv = 12 := by
  obtain ⟨hk, hq'⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.drop_eq_getElem_cons hk, hq'] at h
  have hctl : IsControlB b = false := by
    cases hc : IsControlB b with
    | false => rfl
    | true => exact absurd h (by simp [flatValidateBodyArmAt, hb, hc])
  obtain ⟨_, cp, adv, _, _, hesc, _, _, h12⟩ := armAt_acceptPair_facts h
  exact ⟨hctl, cp, adv, hesc, h12⟩

/-! ### The control field

This is one of `FlatValidateBodyArms`' six fields, stated from exactly the
interface's hypotheses; the other five are proved in the closing section.  Its
classifier decomposition is the private `armAt_drop_control`, and its body
execution is `flatValidateBody_exec_control`. -/

/-- The control field: the classifier's control byte is the body's control
refusal, reason `9`, at the head cursor. -/
theorem flatValidateBody_arm_control
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .control) :
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhyps' := hhyps
  obtain ⟨-, -, -, hlist, -, hk, -⟩ := hhyps'
  obtain ⟨q, hq⟩ : ∃ q, ps[k]? = some q := by
    cases h : ps[k]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at h
        omega
    | some q => exact ⟨q, rfl⟩
  obtain ⟨b, hb, -⟩ := hlist q (List.mem_of_getElem? hq)
  exact flatValidateBody_exec_control hhead hhyps hq hb
    (armAt_drop_control hq hb hcls)

/-! ### Footprint of the control field -/

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_arm_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_arm_control

/-! ### The remaining arm fields, the bundle and the emitted theorem

The module header above described `FlatValidateBodyArms` as an interface whose
fields awaited proofs and recorded only the control field as proved here.  The
five remaining fields are proved below from the classifier decompositions and
the body's per-arm executions, so the bundle, the repaired obligation and
`flatValidateBody_refines` are now unconditional.  The header's partial claim,
the classifier section's "still unconsumed" note and the control field's
introductory prose are corrected in place; this section is the record of the
proved state.

The five fields have exactly the conjuncts of `FlatValidateBodyArms`: the head,
the arm hypotheses and the classifier's class, and no prefix, slot, cursor or
budget premise.  The accepting fields derive the prefix at the origin
(`FlatValidateBodyPrefix.refl`) and take their slot from the execution theorem;
the pair arm's slot is the joined low unit the execution stores.  The refusing
fields conclude the exit at the head's own cursor with the body's zero verdict.
-/

/-- A two-character escape's code unit is ASCII, so no simple escape is a
surrogate.  (The body module's copy is private to that module.) -/
private theorem simpleEscape_not_surrogate {c e : UInt8}
    (h : simpleEscape c = some e) : IsSurrogateCp e.toNat = false := by
  unfold simpleEscape at h
  repeat' split at h
  all_goals first
    | (injection h with he; subst he; decide)
    | exact absurd h (by simp)

/-- A high surrogate whose `surrogateTail` is absent fails one of the four
second-half tests: the two bytes at `+6`/`+7`, the low unit's four digits, or
the low unit's range. -/
private theorem surrogateTail_none_bad {bs : List UInt8} {off hi : Nat}
    (hhi1 : 0xD800 ≤ hi) (hhi2 : hi ≤ 0xDBFF) (hlen : off + 12 ≤ bs.length)
    (h : surrogateTail bs off hi = none) :
    bs[off + 6]? ≠ some 0x5C ∨ bs[off + 7]? ≠ some 0x75 ∨
      hex4 bs (off + 8) = none ∨
      ∃ lo, hex4 bs (off + 8) = some lo ∧ (lo < 0xDC00 ∨ 0xDFFF < lo) := by
  unfold surrogateTail at h
  by_cases h6 : bs[off + 6]? = some 0x5C
  · by_cases h7 : bs[off + 7]? = some 0x75
    · rw [if_pos ⟨hhi1, hhi2, hlen, h6, h7⟩] at h
      by_cases hx : hex4 bs (off + 8) = none
      · exact Or.inr (Or.inr (Or.inl hx))
      · obtain ⟨lo, hlo⟩ := Option.ne_none_iff_exists'.mp hx
        by_cases hlo2 : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
        · simp [hlo, hlo2] at h
        · exact Or.inr (Or.inr (Or.inr ⟨lo, hlo, by omega⟩))
    · exact Or.inr (Or.inl h7)
  · exact Or.inl h6

/-- The accepting one-entry arm: a simple escape or a lone `\u` reaches the next
`cleanup131` head at `k + 1` within the arm budget, with the slot unchanged. -/
theorem flatValidateBody_arm_acceptOne
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptOne) :
    ∃ (f : Nat) (sl' : Nat) (s' : State),
      f + 1 ≤ 256 ∧
      (∀ n, runFuel flatValidateCalls (f + n) flatValidateBodyBody s =
        runFuel flatValidateCalls n flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl'
        (k + 1) s' := by
  have hhyps' := hhyps
  obtain ⟨-, -, -, hlist, -, hk, -⟩ := hhyps'
  obtain ⟨q, hq⟩ : ∃ q, ps[k]? = some q := by
    cases h : ps[k]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at h
        omega
    | some q => exact ⟨q, rfl⟩
  obtain ⟨b, hb, -⟩ := hlist q (List.mem_of_getElem? hq)
  obtain ⟨hctl, cp, adv, hesc, hsur, hnc, h12⟩ := armAt_drop_acceptOne hq hb hcls
  obtain ⟨c1, hbyte, hshape⟩ := escapeAtCp_some_facts hesc
  rcases hshape with ⟨e, hse, hcp, hadv⟩ | ⟨hc1u, hrest⟩
  · obtain ⟨n, s', hn, hrun, hhead'⟩ :=
      flatValidateBody_arm_simple hhead hhyps (FlatValidateBodyPrefix.refl bs ps pos0 k)
        hq hb hctl hbyte hse
    have hn' : n ≤ 64 := hn
    exact ⟨n, sl, s', by omega, hrun, hhead'⟩
  · rcases hrest with ⟨hi, hhex, htail, hcp, hadv⟩ | ⟨hi, lo, hhex, h1, h2, hb6,
      hb7, hlohex, hlo1, hlo2, hcp, hadv⟩
    · obtain ⟨f, s', hf, hrun, hhead'⟩ :=
        flatValidateBody_exec_unicode hhead hhyps hq hb hctl
          (by rwa [hc1u] at hbyte) hhex (by rwa [hcp] at hsur)
          (by rwa [hcp] at hnc) htail
      exact ⟨f, sl, s', hf, hrun, hhead'⟩
    · exact absurd hadv h12

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_arm_acceptOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_arm_acceptOne

/-- The joined-pair arm: a surrogate pair reaches `cleanup131` at `k + 2` with
the joined low unit as the slot. -/
theorem flatValidateBody_arm_acceptPair
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .acceptPair) :
    ∃ (f : Nat) (sl' : Nat) (s' : State),
      f + 1 ≤ 256 ∧
      (∀ n, runFuel flatValidateCalls (f + n) flatValidateBodyBody s =
        runFuel flatValidateCalls n flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl'
        (k + 2) s' := by
  have hhyps' := hhyps
  obtain ⟨-, -, -, hlist, -, hk, -⟩ := hhyps'
  obtain ⟨q, hq⟩ : ∃ q, ps[k]? = some q := by
    cases h : ps[k]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at h
        omega
    | some q => exact ⟨q, rfl⟩
  obtain ⟨_, hqeq⟩ := List.getElem?_eq_some_iff.mp hq
  have hdrop : ps.drop k = ps[k] :: ps.drop (k + 1) := List.drop_eq_getElem_cons hk
  obtain ⟨b', cp, adv, hb', hctl, hesc, hsur, hnc, h12⟩ :=
    armAt_acceptPair_facts (by rwa [hdrop] at hcls)
  rw [hqeq] at hb' hesc
  obtain ⟨c1, hbyte, hshape⟩ := escapeAtCp_some_facts hesc
  rcases hshape with ⟨e, hse, hcp, hadv⟩ | ⟨hc1u, hrest⟩
  · exact absurd h12 (by omega : adv ≠ 12)
  · rcases hrest with ⟨hi, hhex, htail, hcp, hadv⟩ | ⟨hi, lo, hhex, h1, h2, hb6,
      hb7, hlohex, hlo1, hlo2, hcp, hadv⟩
    · exact absurd h12 (by omega : adv ≠ 12)
    · obtain ⟨f, s', hf, hrun, hhead'⟩ :=
        flatValidateBody_exec_pair_accept hhead hhyps hq hb' hctl
          (by rwa [hc1u] at hbyte) hhex ⟨h1, h2⟩ hb6 hb7 hlohex ⟨hlo1, hlo2⟩
          (by rw [← hcp]; exact hnc)
      exact ⟨f, lo, s', hf, hrun, hhead'⟩

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_arm_acceptPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_arm_acceptPair

/-- The malformed-escape arm: every refusal shape reaches the exit at `k` with
the body's zero verdict. -/
theorem flatValidateBody_arm_badEscape
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .badEscape) :
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhyps' := hhyps
  obtain ⟨-, -, -, hlist, -, hk, -⟩ := hhyps'
  obtain ⟨q, hq⟩ : ∃ q, ps[k]? = some q := by
    cases h : ps[k]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at h
        omega
    | some q => exact ⟨q, rfl⟩
  obtain ⟨b, hb, -⟩ := hlist q (List.mem_of_getElem? hq)
  obtain ⟨hctl, hesc⟩ := armAt_drop_badEscape hq hb hcls
  rcases escapeAtCp_none_facts hesc with htr | ⟨c1, hbyte, hsimple, hnotu⟩ |
    ⟨hbyte, hhex⟩
  · exact flatValidateBody_exec_badEscape_truncated hhead hhyps hq hb hctl htr
  · exact flatValidateBody_exec_badEscape_unknown hhead hhyps hq hb hctl hbyte
      hnotu hsimple
  · by_cases hge6 : q - pos0 + 6 ≤ bs.length
    · exact flatValidateBody_exec_badEscape_hex hhead hhyps hq hb hctl hbyte hge6 hhex
    · exact flatValidateBody_exec_badEscape_short_u hhead hhyps hq hb hctl hbyte
        (by omega)

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_arm_badEscape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_arm_badEscape

/-- The lone-surrogate arm: a simple escape is never a surrogate, a joined pair
is never in the surrogate range, and a lone unit splits by its high/low half and
by whether its pair tail is truncated. -/
theorem flatValidateBody_arm_unpairedSurrogate
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .unpairedSurrogate) :
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhyps' := hhyps
  obtain ⟨-, -, -, hlist, -, hk, -⟩ := hhyps'
  obtain ⟨q, hq⟩ : ∃ q, ps[k]? = some q := by
    cases h : ps[k]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at h
        omega
    | some q => exact ⟨q, rfl⟩
  obtain ⟨b, hb, -⟩ := hlist q (List.mem_of_getElem? hq)
  obtain ⟨hctl, cp, adv, hesc, hsur⟩ := armAt_drop_unpairedSurrogate hq hb hcls
  obtain ⟨c1, hbyte, hshape⟩ := escapeAtCp_some_facts hesc
  rcases hshape with ⟨e, hse, hcp, hadv⟩ | ⟨hc1u, hrest⟩
  · rw [hcp] at hsur
    simp [simpleEscape_not_surrogate hse] at hsur
  · rcases hrest with ⟨hi, hhex, htail, hcp, hadv⟩ | ⟨hi, lo, hhex, h1, h2, hb6,
      hb7, hlohex, hlo1, hlo2, hcp, hadv⟩
    · have hsur' : IsSurrogateCp hi = true := by rwa [hcp] at hsur
      obtain ⟨hlo, hhi⟩ := (isSurrogateCp_iff hi).mp hsur'
      by_cases hle : hi ≤ 0xDBFF
      · by_cases hlen : q - pos0 + 12 ≤ bs.length
        · exact flatValidateBody_exec_pair_refusal hhead hhyps hq hb hctl
            (by rwa [hc1u] at hbyte) hhex ⟨hlo, hle⟩ hlen
            (surrogateTail_none_bad hlo hle hlen htail)
        · exact flatValidateBody_exec_surrogate_high hhead hhyps hq hb hctl
            (by rwa [hc1u] at hbyte) hhex ⟨hlo, hle⟩ (by omega)
      · exact flatValidateBody_exec_surrogate_low hhead hhyps hq hb hctl
          (by rwa [hc1u] at hbyte) hhex ⟨by omega, hhi⟩
    · rw [hcp] at hsur
      obtain ⟨-, hhi⟩ := (isSurrogateCp_iff _).mp hsur
      have hbig : 0x10000 ≤ 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) := by
        omega
      omega

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_arm_unpairedSurrogate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_arm_unpairedSurrogate

/-- The noncharacter arm: simple escapes are excluded, and the lone `\u` and
joined-pair spellings dispatch to their own executions. -/
theorem flatValidateBody_arm_noncharacter
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hcls : flatValidateBodyArmAt bs pos0 (ps.drop k) = some .noncharacter) :
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhyps' := hhyps
  obtain ⟨-, -, -, hlist, -, hk, -⟩ := hhyps'
  obtain ⟨q, hq⟩ : ∃ q, ps[k]? = some q := by
    cases h : ps[k]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at h
        omega
    | some q => exact ⟨q, rfl⟩
  obtain ⟨b, hb, -⟩ := hlist q (List.mem_of_getElem? hq)
  obtain ⟨hctl, cp, adv, hesc, hsur, hnc, hadv⟩ :=
    armAt_drop_noncharacter hq hb hcls
  obtain ⟨c1, hbyte, hshape⟩ := escapeAtCp_some_facts hesc
  rcases hshape with ⟨e, hse, hcp, hadv2⟩ | ⟨hc1u, hrest⟩
  · rw [hcp] at hnc
    simp [simpleEscape_not_noncharacter hse] at hnc
  · rcases hrest with ⟨hi, hhex, htail, hcp, hadv6⟩ | ⟨hi, lo, hhex, h1, h2, hb6,
      hb7, hlohex, hlo1, hlo2, hcp, hadv12⟩
    · exact flatValidateBody_exec_noncharacter hhead hhyps hq hb hctl
        (by rwa [hc1u] at hbyte) hhex (by rwa [hcp] at hsur)
        (by rwa [hcp] at hnc) htail
    · exact flatValidateBody_exec_pair_noncharacter hhead hhyps hq hb hctl
        (by rwa [hc1u] at hbyte) hhex ⟨h1, h2⟩ hb6 hb7 hlohex ⟨hlo1, hlo2⟩
        (by rw [← hcp]; exact hnc)

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_arm_noncharacter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_arm_noncharacter

/-! ### The bundle and its discharge

With all six fields proved, the bundle is inhabited and the induction that
consumes any bundle discharges the repaired obligation. -/

/-- The six arm fields, packaged in the bundle's field order.  The tuple's
elements are eta-expanded because each field theorem takes implicit parameters;
the bare tuple leaves them unsolved. -/
theorem flatValidateBody_arms : FlatValidateBodyArms :=
  ⟨fun mem0 bs ps p xp xj reason off pos0 next sl k s =>
     flatValidateBody_arm_acceptOne,
   fun mem0 bs ps p xp xj reason off pos0 next sl k s =>
     flatValidateBody_arm_acceptPair,
   fun mem0 bs ps p xp xj reason off pos0 next sl k s =>
     flatValidateBody_arm_control,
   fun mem0 bs ps p xp xj reason off pos0 next sl k s =>
     flatValidateBody_arm_badEscape,
   fun mem0 bs ps p xp xj reason off pos0 next sl k s =>
     flatValidateBody_arm_unpairedSurrogate,
   fun mem0 bs ps p xp xj reason off pos0 next sl k s =>
     flatValidateBody_arm_noncharacter⟩

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_arms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_arms

/-- The repaired loop obligation, from the proved bundle. -/
theorem flatValidateBody_armsObligation : FlatValidateBodyArmsObligation :=
  flatValidateBody_armsObligation_of_steps flatValidateBody_arms

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_armsObligation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_armsObligation

/-! ### The refinement at an arbitrary function

`flatValidateBody_refines` states the run at the pinned body.  The emitted
function is a different `Function`, so the emitted-level statement restates the
run at a parameter `emit`, with the verbatim hypotheses and conclusion of
`flatValidateBody_refines`, and transports the pinned theorem along the artifact
relation `FlatValidateBodyArtifact`: the emitted body's parameters, entry block
and step agree with the pinned body's.  `initState` reads only `params` and
`entry?`, so the first two components of that relation give the staging
equality and the third gives the run's fuel congruence; the relation says
nothing about the verdict, budget, memory or exit, and it is inhabited by
`emit := flatValidateBodyBody`. -/

/-- **The validate-only body's refinement, unconditionally.**  The bundle and the
discharged obligation turn the conditional induction into the pinned body's
theorem; the callee is `flatHex4_refines`, used inside
`flatValidateBody_refines_of_arms` and not restated here. -/
theorem flatValidateBody_refines_proof : flatValidateBody_refines :=
  flatValidateBody_refines_of_arms flatValidateBody_armsObligation

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_refines_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_refines_proof

/-- The artifact relation: the emitted `@flat_validate_body` has the pinned
body's parameters, entry block and step.  The capture, the compiler and the
recorded `opt -passes=lower-switch` run establish it outside Lean (see the
lowering record below); the kernel carries it as this premise.  It is inhabited
by `emit := flatValidateBodyBody`.  `initState` reads only `params` and `entry?`,
so the first two fields give the staging equality and the third gives the run's
fuel congruence; the relation says nothing about the verdict, budget, memory or
exit. -/
def FlatValidateBodyArtifact (emit : Function) : Prop :=
  emit.params = flatValidateBodyBody.params ∧
  emit.entry? = flatValidateBodyBody.entry? ∧
  ∀ s : State, step flatValidateCalls emit s = step flatValidateCalls flatValidateBodyBody s

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.FlatValidateBodyArtifact' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatValidateBodyArtifact

/-- The artifact relation's first two components give the staged state's
equality. -/
private theorem stagedState_eq_of_artifact {emit : Function}
    (hp : emit.params = flatValidateBodyBody.params)
    (he : emit.entry? = flatValidateBodyBody.entry?) (args : List Value)
    (mem : Mem) (next : Nat) :
    stagedState emit args mem next = stagedState flatValidateBodyBody args mem next := by
  unfold stagedState initState
  rw [hp, he]

/-- The artifact relation's step congruence gives the run's equality at every
fuel. -/
private theorem runFuel_of_step_eq {emit : Function}
    (h : ∀ s : State,
      step flatValidateCalls emit s = step flatValidateCalls flatValidateBodyBody s) :
    ∀ (n : Nat) (s : State),
      runFuel flatValidateCalls n emit s =
        runFuel flatValidateCalls n flatValidateBodyBody s
  | 0, _ => rfl
  | n + 1, s => by
      rw [runFuel, runFuel, h s]
      cases step flatValidateCalls flatValidateBodyBody s with
      | ub => rfl
      | ret v s' => rfl
      | jump s' => exact runFuel_of_step_eq h n s'

/-- **The instantiated validator theorem at the emitted body.**  Same staging,
budget, value and exit as `flatValidateBody_refines`, with `emit` in place of
the pinned body; the only premise beyond `flatValidateBody_refines`'s own
hypotheses is `FlatValidateBodyArtifact emit` — the emitted body's parameters,
entry block and step agree with the pinned body's.
The relation is established outside Lean by the recorded capture and lowering,
and says nothing about the verdict, budget, memory or exit. -/
theorem flatValidateBody_refines_emitted {emit : Function}
    (hart : FlatValidateBodyArtifact emit)
    (mem : Mem) (next : Nat) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 k0 : Nat)
    (hbs : readBytes mem p bs.length = some bs)
    (hxp : readBytes mem xp (4 * ps.length) = some (positionsBytes 4 ps))
    (hxj : readBytes mem xj 8 = some (wordBytes 8 k0))
    (hpos : ∀ q ∈ ps, pos0 ≤ q)
    (hlist : ∀ q ∈ ps, ∃ b, bs[q - pos0]? = some b ∧
      (b = 0x5C ∨ IsControlB b = true))
    (hwidth : ∀ q ∈ ps, q < 2 ^ 32)
    (hk0 : k0 < 2 ^ 64) (hpos0 : pos0 < 2 ^ 64)
    (hpos0len : pos0 + bs.length < 2 ^ 64)
    (hps : ps.length < 2 ^ 63) (hnext : next + 4 < 2 ^ 64)
    (hxjp : RegionsApart xj 8 p bs.length)
    (hxjxp : RegionsApart xj 8 xp (4 * ps.length))
    (hxjr : RegionsApart xj 8 reason 4) (hxjo : RegionsApart xj 8 off 8)
    (hxjn : RegionsApart xj 8 next 4)
    (hrep : RegionsApart reason 4 p bs.length)
    (hrexp : RegionsApart reason 4 xp (4 * ps.length))
    (hreo : RegionsApart reason 4 off 8) (hren : RegionsApart reason 4 next 4)
    (hofp : RegionsApart off 8 p bs.length)
    (hofxp : RegionsApart off 8 xp (4 * ps.length))
    (hofn : RegionsApart off 8 next 4)
    (hnp : RegionsApart next 4 p bs.length)
    (hnxp : RegionsApart next 4 xp (4 * ps.length)) :
    ∃ (v : Value) (M' : Mem),
      runFuel flatValidateCalls (flatValidateBodyBudget ps.length) emit
        (stagedState emit
          [.ptr p, .int 64 (BitVec.ofNat 64 bs.length), .ptr xp, .ptr xj,
           .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
           .ptr reason, .ptr off] (flatValidateBodyStagedMem mem next) next) =
        some (.ret (some v) M') ∧
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k0 v M' := by
  obtain ⟨hp, he, hstep⟩ := hart
  obtain ⟨v, M', hrun, hexit⟩ :=
    flatValidateBody_refines_proof mem next bs ps p xp xj reason off pos0 k0
      hbs hxp hxj hpos hlist hwidth hk0 hpos0 hpos0len hps hnext
      hxjp hxjxp hxjr hxjo hxjn
      hrep hrexp hreo hren
      hofp hofxp hofn
      hnp hnxp
  refine ⟨v, M', ?_, hexit⟩
  rw [stagedState_eq_of_artifact hp he, runFuel_of_step_eq hstep]
  exact hrun

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_refines_emitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_refines_emitted

/-! ### Switch lowering and the fixture tie

The kernel checks the two switch tables against the pinned lowered chains:
`switchLowering_i8` and `switchLowering_i32` (in `JsonTapeValidateBodyIR`) prove
that the emitted arm tables `emittedSimpleDispatch` and
`emittedSurrogateDispatch` select the same successors as
`pinnedLoweredSuccessor` and `pinnedLoweredSuccessor32` at every switched value;
`flatValidateBody_switchLowering` packages the two equalities.

It does not check the artifact relation's capture side.  The fixture
`probes/install/ir/json-tape-validate.ll` is the lowered emission; the build-time
`#guard` in `JsonTapeValidateIR` checks that the parsed fixture's two functions
equal `[flatValidateBodyBody, flatHex4Body]`.  The normalisation is
`json-tape-validate.strip.tsv` (83 data rows) together with the empty rewrite
table `json-tape-validate.rewrites.tsv`, whose headers assert that the two
defines are the captured lowered emission less the strip rows, byte for byte.
The pass check is the external
`python3 probes/install/ir/check-switch-lowering.py` run recorded by the TSV
headers: 32 switches, 0 mismatched.  The emitted module is not committed.  The
build-time evaluator checks the fixture equality guard, and the kernel checks
the theorems over the pinned blocks; neither checks the capture, the
normalisation or `opt -passes=lower-switch` that produced them.
-/

/-- The two switch tables at the emitted arms, as one record: the i8 table and
the i32 table select the pinned lowered chains' successors at every value. -/
theorem flatValidateBody_switchLowering :
    (∀ v : UInt8, pinnedLoweredSuccessor v = some (emittedSimpleDispatch v)) ∧
    (∀ v : BitVec 32,
      pinnedLoweredSuccessor32 v = some (emittedSurrogateDispatch v)) :=
  ⟨switchLowering_i8, switchLowering_i32⟩

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateLoopRun.flatValidateBody_switchLowering' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatValidateBody_switchLowering

end LeanLLVM.Refinement.JsonTapeValidateLoopRun
