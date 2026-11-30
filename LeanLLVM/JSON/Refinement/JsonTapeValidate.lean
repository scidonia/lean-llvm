/-
The validate-only producer's body check, as a specification.

`kernel/json/tape_flat_walk.c` at `FLAT_VALIDATE_ONLY` decides a string body
without materialising it: `flat_validate_body` walks the stage-1 escape-position
list inside the body and refuses a control byte, a malformed escape, a lone
surrogate, or a noncharacter.  The tape carries a source span, not a decoded body,
so the expander's *bytes* are unobservable; what has to match is its *verdict*.

This module states that check in the escape specification's vocabulary and proves
the part that is a statement about the escape rules alone:

* `validatePositions` is `flat_validate_body`'s rule at body-relative offsets: the
  list's positions in order, a control byte refused at itself, an escape parsed by
  `escapeAtCp`, a surrogate or a noncharacter refused at the escape's backslash,
  and a joined surrogate pair consuming the list's second entry.

* `policyPositions` is the policy half of the same walk, separated because the
  certified expander (`escapeDecode`, `JsonEscapeSpec`) does not refuse either
  policy class — it encodes a lone surrogate and a noncharacter like any other
  code point, and the pipeline refuses them afterwards by scanning the decoded
  body.

`validatePositions_ok_iff` is the module's theorem: the validator accepts exactly
when the certified expander's walk reaches `.decoded` **and** every code point the
walk's escapes produce passes the policy.  That is the escape-unit half of the
producer's claim, and it is proved here for every position list, sorted or not,
because both functions have the same control flow and the validator's only extra
refusals are the policy's.

What this module does **not** claim is the body-level sentence — that the
validator's verdict equals "the expander succeeded and the decoded body passed the
policy scan" — because the decoded body also contains the body's *raw* bytes, and
their two guarantees (the UTF-8 gate's validity and the sink's source noncharacter
scan) live in other units.  `BodyObligation` below is that sentence, stated with
the hypothesis those two units supply; it is a proposition, not a theorem, and the
doc `docs/json-validate-only-obligation.md` names its remaining lemmas and the C
refinement it needs.  Nothing here changes the producer.
-/
import LeanLLVM.JSON.Refinement.JsonEscapeSpec
import LeanLLVM.JSON.Scan

set_option autoImplicit false
set_option maxRecDepth 8000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The validator's result

The C body returns 1/0 and writes `*reason` from `TAPE_REJECT_*`; at this level the
result is the reason itself, with the body-relative offset the C function reports
(`q - pos0` at the call site).  `control` and `badEscape` are the expander's own
refusals; `unpairedSurrogate` and `noncharacter` are the two the pipeline raises
by scanning the decoded body.  -/

/-- Why a body was refused.  The offsets are body-relative, as `escapeDecodeGo`'s
are; the C call site adds the body's document offset. -/
inductive ValidateError where
  /-- A control byte inside a string, refused at itself. -/
  | control (offset : Nat)
  /-- A malformed escape, refused at its backslash. -/
  | badEscape (offset : Nat)
  /-- A lone surrogate code unit, refused at its backslash. -/
  | unpairedSurrogate (offset : Nat)
  /-- A noncharacter, refused at its backslash. -/
  | noncharacter (offset : Nat)
deriving DecidableEq, Repr

/-- The validator's answer: acceptance, or a refusal with its reason. -/
inductive ValidateResult where
  | ok
  | refuse (error : ValidateError)
deriving DecidableEq, Repr

/-- A code unit in the surrogate range.  A joined pair's code point is at least
`0x10000`, so this is exactly a lone surrogate's test. -/
def IsSurrogateCp (cp : Nat) : Bool :=
  decide (0xD800 ≤ cp) && decide (cp ≤ 0xDFFF)

/-- The test in the range form the reference uses. -/
theorem isSurrogateCp_iff (cp : Nat) :
    IsSurrogateCp cp = true ↔ 0xD800 ≤ cp ∧ cp ≤ 0xDFFF := by
  unfold IsSurrogateCp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-! ### The code unit an escape stands for

`escapeAt` (`JsonEscapeSpec`) returns the *bytes* an escape writes and the body
bytes it consumes.  The validator needs the code point instead, because the policy
is stated over code points; `escapeAtCp` is the same rule with the encoding left
off, and `escapeAtCp_spec` says the two agree. -/

/-- The code point an escape at `q` stands for, and the body bytes it consumes.
The arms are `escapeAt`'s: a two-character escape's byte, a `\u` escape's code
unit, and a joined surrogate pair. -/
def escapeAtCp (bs : List UInt8) (q : Nat) : Option (Nat × Nat) :=
  match bs[q + 1]? with
  | none => none
  | some c1 =>
      match simpleEscape c1 with
      | some b => some (b.toNat, 2)
      | none =>
          if c1 = 0x75 then
            match hex4 bs (q + 2) with
            | none => none
            | some cp =>
                match surrogateTail bs q cp with
                | some (cp', adv) => some (cp', adv)
                | none => some (cp, 6)
          else none

/-- A two-character escape's byte is ASCII, so its encoding is itself. -/
theorem utf8Encode_simpleEscape (c : UInt8) :
    ∀ {b : UInt8}, simpleEscape c = some b → utf8Encode b.toNat = [b] := by
  intro b h
  unfold simpleEscape at h
  repeat' split at h
  all_goals first
    | (injection h with hb; rw [← hb]; decide)
    | exact absurd h (by simp)

/-- **`escapeAtCp` is `escapeAt` without the encoding.**  `escapeAt` writes the
UTF-8 form of the code point this returns; every case of the rule is shared, so the
two cannot disagree about the advance. -/
theorem escapeAtCp_spec (bs : List UInt8) (q : Nat) :
    escapeAt bs q =
      (escapeAtCp bs q).map (fun p : Nat × Nat => (utf8Encode p.1, p.2)) := by
  unfold escapeAt escapeAtCp
  cases h1 : bs[q + 1]? with
  | none => simp [h1]
  | some c1 =>
    simp only [h1]
    cases h2 : simpleEscape c1 with
    | some b =>
      have hb : utf8Encode b.toNat = [b] := utf8Encode_simpleEscape c1 h2
      simp [h2, hb]
    | none =>
      simp only [h2]
      by_cases h3 : c1 = 0x75
      · simp only [if_pos h3]
        cases h4 : hex4 bs (q + 2) with
        | none => simp [h4]
        | some cp =>
          simp only [h4]
          cases h5 : surrogateTail bs q cp with
          | none => simp [h5]
          | some p =>
            obtain ⟨cp', adv⟩ := p
            simp [h5]
      · simp only [if_neg h3]
        rfl

/-! ### The two walks

`validatePositions` is `flat_validate_body`: the list's entries in order, each
tested once, a pair consuming the second entry.  The `bs.length ≤ q` and missing
lookup arms are `escapeDecodeGo`'s own stop rules, so the two recursions decide the
same positions in the same order.  The body's opening backslash is not tested here
for the same reason `escapeAt` does not test it: a position that is not a control
byte is a backslash (the list's rule), and that is the list contract's obligation,
not this rule's.

`policyPositions` is the same walk with the grammar refusals treated as vacuous —
when the expander refuses, the policy never decides the verdict — and the policy
check folded into the accept path. -/

/-- The validate-only body check over body-relative positions. -/
def validatePositions (bs : List UInt8) : List Nat → ValidateResult
  | [] => .ok
  | q :: qs =>
      if bs.length ≤ q then .ok
      else
        match bs[q]? with
        | none => .ok
        | some b =>
            if IsControlB b then .refuse (.control q)
            else
              match escapeAtCp bs q with
              | none => .refuse (.badEscape q)
              | some (cp, adv) =>
                  if IsSurrogateCp cp then .refuse (.unpairedSurrogate q)
                  else if IsNoncharacter cp then .refuse (.noncharacter q)
                  else validatePositions bs (if adv = 12 then qs.drop 1 else qs)
termination_by ps => ps.length
decreasing_by
  by_cases h : adv = 12 <;> simp [h, List.length_drop] <;> omega

/-- The policy half of the same walk: true iff every escape the walk accepts
produces a code point that is neither a surrogate nor a noncharacter.  A position
the grammar refuses makes the whole walk refuse, so the policy is vacuously `true`
there. -/
def policyPositions (bs : List UInt8) : List Nat → Bool
  | [] => true
  | q :: qs =>
      if bs.length ≤ q then true
      else
        match bs[q]? with
        | none => true
        | some b =>
            if IsControlB b then true
            else
              match escapeAtCp bs q with
              | none => true
              | some (cp, adv) =>
                  (!IsSurrogateCp cp && !IsNoncharacter cp) &&
                    policyPositions bs (if adv = 12 then qs.drop 1 else qs)
termination_by ps => ps.length
decreasing_by
  by_cases h : adv = 12 <;> simp [h, List.length_drop] <;> omega

/-! ### The walk's step laws

The certified walk's one-step equations at the shapes the validator shares with
it.  `escapeDecodeGo_step_some` is the general escape arm: the advanced cursor, the
index increment, and — for a surrogate pair — the dropped list entry are the
definition's, written once so the validator's recursion can be matched against
them. -/

/-- A control byte inside a string is a refusal at its own offset. -/
theorem escapeDecodeGo_step_control {bs : List UInt8} {i q k : Nat} {qs : List Nat}
    {out : List UInt8} {b : UInt8}
    (hb : bs[q]? = some b) (hlt : q < bs.length) (hctl : IsControlB b = true) :
    escapeDecodeGo bs i k (q :: qs) out = .refused q (k + 1) := by
  simp [escapeDecodeGo, show ¬ bs.length ≤ q from by omega, hb, hctl]

/-- A byte that is not an escape is a refusal at its own offset. -/
theorem escapeDecodeGo_step_refuse {bs : List UInt8} {i q k : Nat} {qs : List Nat}
    {out : List UInt8} {b : UInt8}
    (hb : bs[q]? = some b) (hlt : q < bs.length) (hctl : IsControlB b = false)
    (hesc : escapeAt bs q = none) :
    escapeDecodeGo bs i k (q :: qs) out = .refused q (k + 1) := by
  simp [escapeDecodeGo, show ¬ bs.length ≤ q from by omega, hb, hctl, hesc]

/-- **The general escape arm.**  For any escape the rule returns, the walk copies
up to the position, appends the escape's bytes, advances by the escape's own body
length, and — when that length is twelve, a surrogate pair — consumes the list's
next entry.  The list tail is the definition's `match qs with` written as
`qs.drop 1`, which is the same list and is the form the validator's recursion
uses. -/
theorem escapeDecodeGo_step_some {bs : List UInt8} {i q k : Nat} {qs : List Nat}
    {out : List UInt8} {b : UInt8} {bytes : List UInt8} {adv : Nat}
    (hb : bs[q]? = some b) (hlt : q < bs.length) (hctl : IsControlB b = false)
    (hesc : escapeAt bs q = some (bytes, adv)) :
    escapeDecodeGo bs i k (q :: qs) out =
      escapeDecodeGo bs (q + adv) (if adv = 12 then k + 2 else k + 1)
        (if adv = 12 then qs.drop 1 else qs)
        ((out ++ (bs.drop i).take (q - i)) ++ bytes) := by
  have hq' : ¬ bs.length ≤ q := by omega
  have hctl' : ¬ (IsControlB b = true) := by rw [hctl]; exact Bool.false_ne_true
  simp only [escapeDecodeGo, if_neg hq', hb, if_neg hctl', hesc]
  by_cases h12 : adv = 12
  · simp only [if_pos h12]
    cases qs with
    | nil => simp [escapeDecodeGo]
    | cons q' qs' => rfl
  · simp only [if_neg h12]

/-! ### The escape-unit obligation

The theorem is stated at arbitrary cursors so the recursion's continuation — which
carries the accumulated output and the advanced byte and position cursors — is an
instance of the same statement.  Its proof is the strong induction on the position
list's length: the pair arm's continuation drops an entry, so structural induction
on the list cannot name the continuation's list, while the length can. -/

private theorem validatePositions_ok_iff_aux (bs : List UInt8) :
    ∀ (ps : List Nat) (i k : Nat) (out : List UInt8),
      validatePositions bs ps = .ok ↔
        (∃ out' ks, escapeDecodeGo bs i k ps out = .decoded out' ks) ∧
          policyPositions bs ps = true := by
  have main : ∀ n, ∀ (ps : List Nat), ps.length = n →
      ∀ (i k : Nat) (out : List UInt8),
        validatePositions bs ps = .ok ↔
          (∃ out' ks, escapeDecodeGo bs i k ps out = .decoded out' ks) ∧
            policyPositions bs ps = true := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro ps hlen i k out
      cases ps with
      | nil =>
        have hv : validatePositions bs [] = .ok := by simp [validatePositions]
        have hp : policyPositions bs [] = true := by simp [policyPositions]
        have hd : escapeDecodeGo bs i k [] out = .decoded (out ++ bs.drop i) k := rfl
        rw [hv, hp, hd]
        exact iff_of_true rfl ⟨⟨_, _, rfl⟩, rfl⟩
      | cons q qs =>
        have hqlen : qs.length < n := by
          simp only [List.length_cons] at hlen
          omega
        by_cases hq : bs.length ≤ q
        · have hv : validatePositions bs (q :: qs) = .ok := by
            simp [validatePositions, hq]
          have hp : policyPositions bs (q :: qs) = true := by
            simp [policyPositions, hq]
          have hd : escapeDecodeGo bs i k (q :: qs) out =
              .decoded (out ++ bs.drop i) k := by
            simp [escapeDecodeGo, hq]
          rw [hv, hp, hd]
          exact iff_of_true rfl ⟨⟨_, _, rfl⟩, rfl⟩
        · cases hb : bs[q]? with
          | none =>
            have hv : validatePositions bs (q :: qs) = .ok := by
              simp [validatePositions, hq, hb]
            have hp : policyPositions bs (q :: qs) = true := by
              simp [policyPositions, hq, hb]
            have hd : escapeDecodeGo bs i k (q :: qs) out =
                .decoded (out ++ bs.drop i) k := by
              simp [escapeDecodeGo, hq, hb]
            rw [hv, hp, hd]
            exact iff_of_true rfl ⟨⟨_, _, rfl⟩, rfl⟩
          | some b =>
            by_cases hctl : IsControlB b = true
            · have hv : validatePositions bs (q :: qs) = .refuse (.control q) := by
                simp [validatePositions, hq, hb, hctl]
              have hp : policyPositions bs (q :: qs) = true := by
                simp [policyPositions, hq, hb, hctl]
              have hd : escapeDecodeGo bs i k (q :: qs) out = .refused q (k + 1) :=
                escapeDecodeGo_step_control hb (by omega) hctl
              rw [hv, hp, hd]
              exact iff_of_false (by intro h; cases h)
                (by rintro ⟨⟨o, ks, hk⟩, _⟩; cases hk)
            · have hctl' : IsControlB b = false := by
                cases h : IsControlB b <;> simp_all
              cases hecp : escapeAtCp bs q with
              | none =>
                have hdec : escapeAt bs q = none := by
                  rw [escapeAtCp_spec, hecp]
                  rfl
                have hv : validatePositions bs (q :: qs) = .refuse (.badEscape q) := by
                  simp [validatePositions, hq, hb, hctl', hecp]
                have hp : policyPositions bs (q :: qs) = true := by
                  simp [policyPositions, hq, hb, hctl', hecp]
                have hd : escapeDecodeGo bs i k (q :: qs) out = .refused q (k + 1) :=
                  escapeDecodeGo_step_refuse hb (by omega) hctl' hdec
                rw [hv, hp, hd]
                exact iff_of_false (by intro h; cases h)
                  (by rintro ⟨⟨o, ks, hk⟩, _⟩; cases hk)
              | some p =>
                obtain ⟨cp, adv⟩ := p
                have hdec : escapeAt bs q = some (utf8Encode cp, adv) := by
                  rw [escapeAtCp_spec, hecp]
                  rfl
                have hstep : escapeDecodeGo bs i k (q :: qs) out =
                    escapeDecodeGo bs (q + adv)
                      (if adv = 12 then k + 2 else k + 1)
                      (if adv = 12 then qs.drop 1 else qs)
                      ((out ++ (bs.drop i).take (q - i)) ++ utf8Encode cp) :=
                  escapeDecodeGo_step_some hb (by omega) hctl' hdec
                by_cases hsur : IsSurrogateCp cp = true
                · have hv : validatePositions bs (q :: qs) =
                      .refuse (.unpairedSurrogate q) := by
                    simp [validatePositions, hq, hb, hctl', hecp, hsur]
                  have hp : policyPositions bs (q :: qs) = false := by
                    simp [policyPositions, hq, hb, hctl', hecp, hsur]
                  rw [hv, hp, hstep]
                  exact iff_of_false (by intro h; cases h)
                    (by rintro ⟨_, hf⟩; cases hf)
                · have hsur' : IsSurrogateCp cp = false := by
                    cases h : IsSurrogateCp cp <;> simp_all
                  by_cases hnc : IsNoncharacter cp = true
                  · have hv : validatePositions bs (q :: qs) =
                        .refuse (.noncharacter q) := by
                      simp [validatePositions, hq, hb, hctl', hecp, hsur', hnc]
                    have hp : policyPositions bs (q :: qs) = false := by
                      simp [policyPositions, hq, hb, hctl', hecp, hsur', hnc]
                    rw [hv, hp, hstep]
                    exact iff_of_false (by intro h; cases h)
                      (by rintro ⟨_, hf⟩; cases hf)
                  · have hnc' : IsNoncharacter cp = false := by
                      cases h : IsNoncharacter cp <;> simp_all
                    have hv : validatePositions bs (q :: qs) =
                        validatePositions bs (if adv = 12 then qs.drop 1 else qs) := by
                      simp [validatePositions, hq, hb, hctl', hecp, hsur', hnc']
                    have hp : policyPositions bs (q :: qs) =
                        policyPositions bs (if adv = 12 then qs.drop 1 else qs) := by
                      simp [policyPositions, hq, hb, hctl', hecp, hsur', hnc']
                    by_cases h12 : adv = 12
                    · cases h12
                      cases qs with
                      | nil =>
                        have hv' : validatePositions bs (q :: []) =
                            validatePositions bs [] := by
                          simpa using hv
                        have hp' : policyPositions bs (q :: []) =
                            policyPositions bs [] := by
                          simpa using hp
                        have hstep' : escapeDecodeGo bs i k (q :: []) out =
                            escapeDecodeGo bs (q + 12) (k + 2) []
                              ((out ++ (bs.drop i).take (q - i)) ++
                                utf8Encode cp) := by
                          simpa using hstep
                        rw [hv', hp', hstep']
                        have hn : 0 < n := by
                          simp only [List.length_cons, List.length_nil] at hlen
                          omega
                        exact ih 0 hn [] rfl (q + 12) (k + 2) _
                      | cons q' qs' =>
                        have hv' : validatePositions bs (q :: q' :: qs') =
                            validatePositions bs qs' := by
                          simpa using hv
                        have hp' : policyPositions bs (q :: q' :: qs') =
                            policyPositions bs qs' := by
                          simpa using hp
                        have hstep' : escapeDecodeGo bs i k (q :: q' :: qs') out =
                            escapeDecodeGo bs (q + 12) (k + 2) qs'
                              ((out ++ (bs.drop i).take (q - i)) ++
                                utf8Encode cp) := by
                          simpa using hstep
                        have hqs' : qs'.length < n := by
                          simp only [List.length_cons] at hlen
                          omega
                        rw [hv', hp', hstep']
                        exact ih qs'.length hqs' qs' rfl (q + 12) (k + 2) _
                    · have hv' : validatePositions bs (q :: qs) =
                          validatePositions bs qs := by
                        simpa [if_neg h12] using hv
                      have hp' : policyPositions bs (q :: qs) =
                          policyPositions bs qs := by
                        simpa [if_neg h12] using hp
                      have hstep' : escapeDecodeGo bs i k (q :: qs) out =
                          escapeDecodeGo bs (q + adv) (k + 1) qs
                            ((out ++ (bs.drop i).take (q - i)) ++ utf8Encode cp) := by
                        simpa [if_neg h12] using hstep
                      rw [hv', hp', hstep']
                      exact ih qs.length hqlen qs rfl (q + adv) (k + 1) _
  intro ps i k out
  exact main ps.length ps rfl i k out

/-- **The escape-unit obligation, proved.**  The validate-only body check accepts a
position list exactly when the certified expander's walk reaches `.decoded` and
every escape's code point passes the body policy.  The decoder's own refusals
(control byte, malformed escape) are the validator's; a lone surrogate and a
noncharacter are accepted by the decoder and refused here, which is the policy the
pipeline applies to the decoded body.

Nothing in the statement requires the list to be the body's escape positions or to
be sorted: both sides are walks over the list they are given, and the equivalence
is their control flow's.  The list contract is a caller's premiss, and it is where
the two instructions the rule leaves out (a position that is not a backslash) are
excluded. -/
theorem validatePositions_ok_iff (bs : List UInt8) (i k : Nat) (out : List UInt8)
    (ps : List Nat) :
    validatePositions bs ps = .ok ↔
      (∃ out' ks, escapeDecodeGo bs i k ps out = .decoded out' ks) ∧
        policyPositions bs ps = true :=
  validatePositions_ok_iff_aux bs ps i k out

/-- The escape positions of a string body: the document rule entered inside a
string with an even backslash run — the state a body's first byte is scanned in,
which is the carry `ClassState` reaches after the opening quote. -/
def bodyPositions (bs : List UInt8) : List Nat :=
  escapePositionsFrom bs ⟨true, false⟩

/-- The same at the expander's entry: the body's own escape positions, byte cursor
zero and an empty output prefix. -/
theorem validateBody_ok_iff (bs : List UInt8) :
    validatePositions bs (bodyPositions bs) = .ok ↔
      (∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k) ∧
        policyPositions bs (bodyPositions bs) = true := by
  simpa [escapeDecode] using
    validatePositions_ok_iff bs 0 0 [] (bodyPositions bs)

/-! ### What is left at the body level

The remaining sentence is about the *decoded body*, which also carries the body's
raw bytes.  `DecodedBodyClean` states the pipeline's policy verdict at those bytes
through `escapeCodePoints`, the reading direction of `utf8Encode`
(`escapeCodePoints_encode` is its round trip).  `RawBodyClean` is the hypothesis
the other two stages supply: the document's UTF-8 gate makes the raw bytes a valid
UTF-8 text, and the sink's source-body scan refuses a raw noncharacter.  Masking
every backslash makes the reference scan read exactly the raw bytes, so the
predicate is "the reference scan accepts the body's raw characters".

`BodyObligation` is that sentence as a proposition.  It is **not** proved here: its
two remaining lemmas are `escapeDecodeGo_output_decompose` (the decoder's output is
the raw segments and the escapes' encodings, in order) and
`escapeCodePoints_append_raw_encode` (the reading of such a concatenation is the raw
code points followed by the escapes'), and the doc names both with the definitions
they need.  The escape-unit half above is what makes those two the only gap. -/

/-- Replace every backslash with `A`, so the reference string scan cannot take an
escape branch: the body's remaining bytes are its raw characters. -/
def maskEscapes (bs : List UInt8) : List UInt8 :=
  bs.map (fun b => if b = 0x5C then 0x41 else b)

/-- The raw-body hypothesis: the body's non-escape bytes are a valid UTF-8 text
whose code points are scalars and none is a noncharacter.  The UTF-8 gate and the
sink's source scan are what establish it; this is the statement they establish. -/
def RawBodyClean (bs : List UInt8) : Prop :=
  ∃ cs rest, scanCharsFrom 0 (ByteString.literal (maskEscapes bs)) = .ok (cs, rest)

/-- The pipeline's policy verdict at a decoded body: its code points are all
scalars and none is a noncharacter.  `escapeCodePoints` is `JsonEscapeSpec`'s
reading of a body as code points, so this is the reference policy and not a
transcription of `tw_body_scan`. -/
def DecodedBodyClean (out : List UInt8) : Prop :=
  ∃ cps, escapeCodePoints out = some cps ∧
    ∀ c ∈ cps, IsSurrogateCp c = false ∧ IsNoncharacter c = false

/-- **The body obligation, stated.**  Given the raw-body guarantees, the
validate-only check accepts exactly when the certified expander's decode succeeds
and the decoded body passes the policy.  This proposition is the remaining
specification-level lemma; the escape-unit half is `validatePositions_ok_iff`
above. -/
def BodyObligation (bs : List UInt8) : Prop :=
  RawBodyClean bs →
    (validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out)

/-! ### Fixtures

The bodies that separate the validator's arms, pinned against both walks.  They are
the specification-side half of the C refinement's fixture: `flat_validate_body` at
each of these bodies must produce the verdict and body-relative offset below. -/

-- A two-character escape: the body carry is in-string, even run, so the
-- backslash is position zero and the `n` is not.
#guard bodyPositions [0x5C, 0x6E] = [0]
#guard validatePositions [0x5C, 0x6E] (bodyPositions [0x5C, 0x6E]) = .ok
#guard policyPositions [0x5C, 0x6E] (bodyPositions [0x5C, 0x6E]) = true
#guard escapeDecode [0x5C, 0x6E] (bodyPositions [0x5C, 0x6E]) = .decoded [0x0A] 1

-- A raw control byte is refused at itself.
#guard validatePositions [0x01] (bodyPositions [0x01]) =
  .refuse (.control 0)
#guard escapeDecode [0x01] (bodyPositions [0x01]) = .refused 0 1

-- The second backslash of a run is not a position, and `\\` is one escape.
#guard validatePositions [0x5C, 0x5C] (bodyPositions [0x5C, 0x5C]) = .ok
#guard escapeDecode [0x5C, 0x5C] (bodyPositions [0x5C, 0x5C]) = .decoded [0x5C] 1

-- An unknown simple escape is refused at its backslash.
#guard validatePositions [0x5C, 0x78] (bodyPositions [0x5C, 0x78]) =
  .refuse (.badEscape 0)
#guard escapeDecode [0x5C, 0x78] (bodyPositions [0x5C, 0x78]) = .refused 0 1

-- A `\u` escape whose fourth digit is not hexadecimal is the expander's refusal.
#guard validatePositions [0x5C, 0x75, 0x30, 0x30, 0x34, 0x5A]
    (bodyPositions [0x5C, 0x75, 0x30, 0x30, 0x34, 0x5A]) =
  .refuse (.badEscape 0)

-- A lone high surrogate: the validator refuses it, the expander encodes it.
#guard validatePositions [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30]
    (bodyPositions [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30]) =
  .refuse (.unpairedSurrogate 0)
#guard escapeDecode [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30]
    (bodyPositions [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30]) =
  .decoded [0xED, 0xA0, 0x80] 1

-- A lone low surrogate: refused by the validator, encoded by the expander.
#guard validatePositions [0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
    (bodyPositions [0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]) =
  .refuse (.unpairedSurrogate 0)

-- A surrogate pair: two positions, at the two backslashes.
#guard bodyPositions
    [0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75, 0x44, 0x45, 0x30, 0x30] =
  [0, 6]
#guard validatePositions
    [0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75, 0x44, 0x45, 0x30, 0x30]
    (bodyPositions
      [0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75, 0x44, 0x45, 0x30, 0x30]) =
  .ok
#guard escapeDecode
    [0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75, 0x44, 0x45, 0x30, 0x30]
    (bodyPositions
      [0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75, 0x44, 0x45, 0x30, 0x30]) =
  .decoded [0xF0, 0x9F, 0x98, 0x80] 2

-- A noncharacter written as a BMP escape.
#guard validatePositions [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30]
    (bodyPositions [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30]) =
  .refuse (.noncharacter 0)
#guard escapeDecode [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30]
    (bodyPositions [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30]) =
  .decoded [0xEF, 0xB7, 0x90] 1

-- A noncharacter above the BMP, reached through a pair.
#guard validatePositions
    [0x5C, 0x75, 0x44, 0x38, 0x33, 0x46, 0x5C, 0x75, 0x44, 0x46, 0x46, 0x45]
    (bodyPositions
      [0x5C, 0x75, 0x44, 0x38, 0x33, 0x46, 0x5C, 0x75, 0x44, 0x46, 0x46, 0x45]) =
  .refuse (.noncharacter 0)

-- An escaped control code point is legal JSON: accepted, a zero byte decoded.
#guard validatePositions [0x5C, 0x75, 0x30, 0x30, 0x30, 0x30]
    (bodyPositions [0x5C, 0x75, 0x30, 0x30, 0x30, 0x30]) = .ok
#guard escapeDecode [0x5C, 0x75, 0x30, 0x30, 0x30, 0x30]
    (bodyPositions [0x5C, 0x75, 0x30, 0x30, 0x30, 0x30]) = .decoded [0x00] 1

-- A backslash followed by a control byte: both walks refuse, at the backslash.
#guard validatePositions [0x5C, 0x01] (bodyPositions [0x5C, 0x01]) =
  .refuse (.badEscape 0)
#guard escapeDecode [0x5C, 0x01] (bodyPositions [0x5C, 0x01]) = .refused 0 1

-- A high surrogate followed by a malformed second escape: the validator reports
-- the unpaired surrogate, the reference reports the bad escape.  The verdict is the
-- same; `decodeNativeOut` replays the reference for the reason, so the difference
-- is not observable.
#guard validatePositions
    [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A]
    (bodyPositions
      [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A]) =
  .refuse (.unpairedSurrogate 0)

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.validatePositions_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms validatePositions_ok_iff

/-- info: 'LeanLLVM.Refinement.validateBody_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms validateBody_ok_iff

/-- info: 'LeanLLVM.Refinement.escapeAtCp_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms escapeAtCp_spec

/-- info: 'LeanLLVM.Refinement.escapeDecodeGo_step_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms escapeDecodeGo_step_some

end LeanLLVM.Refinement
