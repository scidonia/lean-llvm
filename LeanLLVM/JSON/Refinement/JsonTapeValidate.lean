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

The body-level sentence — that the validator's verdict equals "the expander
succeeded and the decoded body passed the policy scan" — is also proved here: the
decoder's output decomposes into raw segments and escape encodings (R1), a
successful reading composes (`escapeCodePoints_append`, whose raw-plus-encodings
form is R2), and those compose with the escape-unit theorem.  The sentence needs a
premise about the body's *raw* bytes; the predicate that states it at exactly the
segments the decode copies is `RawSegmentsClean`.  `RawBodyClean` — "the reference
scan accepts the body with every backslash masked" — is not that premise: the scan
stops at a quote and never reads the escape payloads, so
`rawBodyClean_not_sufficient` exhibits a body it accepts whose decoded bytes do not
read as code points.  What remains for adoption is the C refinement
`flatValidateBody_refines`, which `docs/json-validate-only-obligation.md` describes.
Nothing here changes the producer.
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

Both lemmas are proved below: `escapeDecodeGo_output_decompose` (R1) and
`escapeCodePoints_append_raw_encode` (R2, from the more general
`escapeCodePoints_append`), and `escapePieces_reading` and
`decodedBodyClean_iff_policy` compose them with `validatePositions_ok_iff`.  The
composition's premise is `RawSegmentsClean`, defined below; `RawBodyClean` is not
sufficient for the reason `rawBodyClean_not_sufficient` records, so the body
sentence is `bodyObligation_of_rawSegments` rather than the `BodyObligation`
proposition. -/

/-- Replace every backslash with `A`, so the reference string scan cannot take an
escape branch: the body's remaining bytes are its raw characters. -/
def maskEscapes (bs : List UInt8) : List UInt8 :=
  bs.map (fun b => if b = 0x5C then 0x41 else b)

/-- The raw-body hypothesis as the masked scan states it.  This is **not** a
sufficient premise for the body sentence: the scan stops at a raw quote and never
reads an escape's payload, so it can accept a body whose decoded bytes do not read
as code points (`rawBodyClean_not_sufficient`).  `RawSegmentsClean` is the premise
the sentence needs. -/
def RawBodyClean (bs : List UInt8) : Prop :=
  ∃ cs rest, scanCharsFrom 0 (ByteString.literal (maskEscapes bs)) = .ok (cs, rest)

/-- The pipeline's policy verdict at a decoded body: its code points are all
scalars and none is a noncharacter.  `escapeCodePoints` is `JsonEscapeSpec`'s
reading of a body as code points, so this is the reference policy and not a
transcription of `tw_body_scan`. -/
def DecodedBodyClean (out : List UInt8) : Prop :=
  ∃ cps, escapeCodePoints out = some cps ∧
    ∀ c ∈ cps, IsSurrogateCp c = false ∧ IsNoncharacter c = false

/-- **The body obligation in the masked-scan form.**  Its hypothesis is the one the
module first stated; `rawBodyClean_not_sufficient` shows it does not imply the
sentence, and `bodyObligation_of_rawSegments` proves the sentence at
`RawSegmentsClean`.  The definition is kept because the escape-unit theorem and the
fixtures refer to the same sentence. -/
def BodyObligation (bs : List UInt8) : Prop :=
  RawBodyClean bs →
    (validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out)

/-! ### Reading a concatenation

`escapeCodePoints` reads a byte string one code point at a time, with fuel the
bytes' own length.  Two readings compose when both succeed: a successful reading
consumes its bytes completely, so the boundary between the two is a character
boundary, and the second reading begins where the first stopped.  This is the
lemma the decoded body's decomposition needs: the decoder writes raw segments and
escape encodings one after another, and whether the concatenation is policy-clean
is the conjunction of the parts' cleanliness.

A successful reading is what makes the boundary a character boundary — not a
separate hypothesis.  `escapeCodePoints raw = some rawCps` says every byte of
`raw` was consumed by a complete code point; appending then cannot change what
`decodeHead` makes of the prefix.
-/

/-- A code point the body policy accepts: neither a surrogate nor a noncharacter. -/
def CleanCp (c : Nat) : Prop := IsSurrogateCp c = false ∧ IsNoncharacter c = false

/-- Every code point of a list is policy-clean. -/
def AllClean (l : List Nat) : Prop := ∀ c ∈ l, CleanCp c

theorem allClean_nil : AllClean [] := by
  intro c hc
  simp at hc

theorem allClean_append {a b : List Nat} :
    AllClean (a ++ b) ↔ AllClean a ∧ AllClean b := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨ha, hb⟩ c hc
    rcases List.mem_append.mp hc with h | h
    · exact ha c h
    · exact hb c h

theorem allClean_cons {c : Nat} {l : List Nat} :
    AllClean (c :: l) ↔ CleanCp c ∧ AllClean l := by
  constructor
  · intro h
    exact ⟨h c (by simp), fun d hd => h d (by simp [hd])⟩
  · rintro ⟨hc, hl⟩ d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hl d hd

/-- A successful head read is not disturbed by what follows it.  `decodeHead`
consults only the bytes of the code point it reads, and those bytes are inside the
list; appending to the list leaves both the code point and the rest's suffix
unchanged. -/
theorem decodeHead_append_some {bs X : List UInt8} {c : Nat} {rest : List UInt8}
    (h : decodeHead bs = some (c, rest)) :
    decodeHead (bs ++ X) = some (c, rest ++ X) := by
  rcases bs with _ | ⟨b0, t⟩
  · simp [decodeHead] at h
  · rw [List.cons_append]
    rcases t with _ | ⟨b1, t1⟩
    · by_cases h0 : b0 < 0x80
      · simp_all [decodeHead, if_pos h0]
      · by_cases h1 : b0 < 0xC2
        · simp_all [decodeHead, if_neg h0, if_pos h1]
        · by_cases h2 : b0 < 0xE0
          · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2]
          · by_cases h3 : b0 < 0xF0
            · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3]
            · by_cases h4 : b0 < 0xF5
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
    · rcases t1 with _ | ⟨b2, t2⟩
      · by_cases h0 : b0 < 0x80
        · simp_all [decodeHead, if_pos h0]
        · by_cases h1 : b0 < 0xC2
          · simp_all [decodeHead, if_neg h0, if_pos h1]
          · by_cases h2 : b0 < 0xE0
            · by_cases ht : IsUtf8Tail b1 = true
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_pos ht]
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_neg ht]
            · by_cases h3 : b0 < 0xF0
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3]
              · by_cases h4 : b0 < 0xF5
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
      · rcases t2 with _ | ⟨b3, t3⟩
        · by_cases h0 : b0 < 0x80
          · simp_all [decodeHead, if_pos h0]
          · by_cases h1 : b0 < 0xC2
            · simp_all [decodeHead, if_neg h0, if_pos h1]
            · by_cases h2 : b0 < 0xE0
              · by_cases ht : IsUtf8Tail b1 = true
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_pos ht]
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_neg ht]
              · by_cases h3 : b0 < 0xF0
                · by_cases ht : (IsUtf8Tail b1 = true ∧ IsUtf8Tail b2 = true)
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_pos ht]
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg ht]
                · by_cases h4 : b0 < 0xF5
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
        · by_cases h0 : b0 < 0x80
          · simp_all [decodeHead, if_pos h0]
          · by_cases h1 : b0 < 0xC2
            · simp_all [decodeHead, if_neg h0, if_pos h1]
            · by_cases h2 : b0 < 0xE0
              · by_cases ht : IsUtf8Tail b1 = true
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_pos ht]
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_neg ht]
              · by_cases h3 : b0 < 0xF0
                · by_cases ht : (IsUtf8Tail b1 = true ∧ IsUtf8Tail b2 = true)
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_pos ht]
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg ht]
                · by_cases h4 : b0 < 0xF5
                  · by_cases ht : ((IsUtf8Tail b1 = true ∧ IsUtf8Tail b2 = true) ∧
                        IsUtf8Tail b3 = true)
                    · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos ht]
                    · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg ht]
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3]

/-- A successful head read consumes at least one byte. -/
theorem decodeHead_length_lt {bs : List UInt8} {c : Nat} {rest : List UInt8}
    (h : decodeHead bs = some (c, rest)) : rest.length < bs.length := by
  rcases bs with _ | ⟨b0, t⟩
  · simp [decodeHead] at h
  · rcases t with _ | ⟨b1, t1⟩
    · by_cases h0 : b0 < 0x80
      · simp_all [decodeHead, if_pos h0] <;> omega
      · by_cases h1 : b0 < 0xC2
        · simp_all [decodeHead, if_neg h0, if_pos h1] <;> omega
        · by_cases h2 : b0 < 0xE0
          · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2] <;> omega
          · by_cases h3 : b0 < 0xF0
            · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3] <;> omega
            · by_cases h4 : b0 < 0xF5
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3] <;> omega
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3] <;> omega
    · rcases t1 with _ | ⟨b2, t2⟩
      · by_cases h0 : b0 < 0x80
        · simp_all [decodeHead, if_pos h0] <;> omega
        · by_cases h1 : b0 < 0xC2
          · simp_all [decodeHead, if_neg h0, if_pos h1] <;> omega
          · by_cases h2 : b0 < 0xE0
            · by_cases ht : IsUtf8Tail b1 = true
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_pos ht] <;> omega
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_neg ht] <;> omega
            · by_cases h3 : b0 < 0xF0
              · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3] <;> omega
              · by_cases h4 : b0 < 0xF5
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3] <;> omega
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3] <;> omega
      · rcases t2 with _ | ⟨b3, t3⟩
        · by_cases h0 : b0 < 0x80
          · simp_all [decodeHead, if_pos h0] <;> omega
          · by_cases h1 : b0 < 0xC2
            · simp_all [decodeHead, if_neg h0, if_pos h1] <;> omega
            · by_cases h2 : b0 < 0xE0
              · by_cases ht : IsUtf8Tail b1 = true
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_pos ht] <;> omega
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_neg ht] <;> omega
              · by_cases h3 : b0 < 0xF0
                · by_cases ht : (IsUtf8Tail b1 = true ∧ IsUtf8Tail b2 = true)
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_pos ht] <;> omega
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg ht] <;> omega
                · by_cases h4 : b0 < 0xF5
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3] <;> omega
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3] <;> omega
        · by_cases h0 : b0 < 0x80
          · simp_all [decodeHead, if_pos h0] <;> omega
          · by_cases h1 : b0 < 0xC2
            · simp_all [decodeHead, if_neg h0, if_pos h1] <;> omega
            · by_cases h2 : b0 < 0xE0
              · by_cases ht : IsUtf8Tail b1 = true
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_pos ht] <;> omega
                · simp_all [decodeHead, if_neg h0, if_neg h1, if_pos h2, if_neg ht] <;> omega
              · by_cases h3 : b0 < 0xF0
                · by_cases ht : (IsUtf8Tail b1 = true ∧ IsUtf8Tail b2 = true)
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_pos ht] <;> omega
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg ht] <;> omega
                · by_cases h4 : b0 < 0xF5
                  · by_cases ht : ((IsUtf8Tail b1 = true ∧ IsUtf8Tail b2 = true) ∧
                        IsUtf8Tail b3 = true)
                    · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos ht] <;> omega
                    · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg ht] <;> omega
                  · simp_all [decodeHead, if_neg h0, if_neg h1, if_neg h2, if_neg h3] <;> omega

/-- **One more step of fuel changes nothing when there is already enough.**  A
reading with fuel at least one per byte plus the terminating step does not depend
on the fuel's exact value, because no step ever needs a byte it has not consumed. -/
theorem escapeCodePointsGo_succ_some {n : Nat} {bs : List UInt8} {acc r : List Nat}
    (h : escapeCodePointsGo n bs acc = some r) :
    escapeCodePointsGo (n + 1) bs acc = some r := by
  induction n generalizing bs acc r with
  | zero => simp [escapeCodePointsGo] at h
  | succ n ih =>
    cases bs with
    | nil => simpa [escapeCodePointsGo] using h
    | cons b bs =>
      rw [escapeCodePointsGo_cons] at h ⊢
      cases hd : decodeHead (b :: bs) with
      | none => rw [hd] at h; exact absurd h (by simp)
      | some p =>
        obtain ⟨c, rest⟩ := p
        rw [hd] at h
        dsimp only at h ⊢
        exact ih h

/-- The same, at a fuel already above the bytes: `go (k + 1) = go k` for
`bs.length + 1 ≤ k`. -/
theorem escapeCodePointsGo_succ_eq_of_ge :
    ∀ (bs : List UInt8) (acc : List Nat) (k : Nat),
      bs.length + 1 ≤ k →
      escapeCodePointsGo (k + 1) bs acc = escapeCodePointsGo k bs acc
  | [], acc, k, hk => by
      cases k with
      | zero => simp at hk
      | succ k => simp [escapeCodePointsGo]
  | b :: bs, acc, k, hk => by
      match k with
      | 0 => simp at hk
      | k' + 1 =>
        rw [escapeCodePointsGo_cons, escapeCodePointsGo_cons]
        cases hd : decodeHead (b :: bs) with
        | none => rfl
        | some p =>
          obtain ⟨c, rest⟩ := p
          have hrest : rest.length < bs.length + 1 := by
            have := decodeHead_length_lt hd
            simpa using this
          dsimp only
          exact escapeCodePointsGo_succ_eq_of_ge rest (c :: acc) k' (by simp at hk; omega)

/-- Extra fuel above the bytes' own requirement never changes the reading. -/
theorem escapeCodePointsGo_mono_ge {bs : List UInt8} {acc : List Nat} {k : Nat}
    (hk : bs.length + 1 ≤ k) (m : Nat) :
    escapeCodePointsGo (k + m) bs acc = escapeCodePointsGo k bs acc := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 from by omega,
      escapeCodePointsGo_succ_eq_of_ge bs acc (k + m) (by omega), ih]

/-- **A reading from a seed is the reading from nothing, with the seed's reverse
in front.**  The accumulator is a reversed prefix of the result, so seeding it
reverses the two roles. -/
theorem escapeCodePointsGo_seed :
    ∀ (n : Nat) (bs : List UInt8) (acc : List Nat),
      escapeCodePointsGo n bs acc =
        (escapeCodePointsGo n bs []).map (fun r => acc.reverse ++ r)
  | 0, bs, acc => rfl
  | n + 1, [], acc => by simp [escapeCodePointsGo]
  | n + 1, b :: bs, acc => by
      rw [escapeCodePointsGo_cons, escapeCodePointsGo_cons]
      cases hd : decodeHead (b :: bs) with
      | none => rfl
      | some p =>
        obtain ⟨c, rest⟩ := p
        dsimp only
        rw [escapeCodePointsGo_seed n rest (c :: acc),
          escapeCodePointsGo_seed n rest (c :: [])]
        cases hrec : escapeCodePointsGo n rest [] with
        | none => rfl
        | some r => simp [List.reverse_cons, List.append_assoc]

/-- **The fuel-carrying append law.**  A reading of `a` from accumulator `acc`
leaves the reading of `b` to be done from `r.reverse` — the accumulator after `a`
— and the concatenation's reading is that continuation, at fuel enough for `b`. -/
theorem escapeCodePointsGo_append_aux :
    ∀ (n : Nat) (bs : List UInt8) (acc : List Nat) (r : List Nat),
      escapeCodePointsGo n bs acc = some r →
      ∀ X : List UInt8,
        escapeCodePointsGo (n + X.length + 1) (bs ++ X) acc =
          escapeCodePointsGo (X.length + 1) X r.reverse := by
  intro n
  induction n with
  | zero =>
      intro bs acc r h X
      simp [escapeCodePointsGo] at h
  | succ n ih =>
      intro bs acc r h X
      cases bs with
      | nil =>
          simp only [escapeCodePointsGo, Option.some.injEq] at h
          subst h
          rw [List.reverse_reverse, List.nil_append]
          rw [show n + 1 + X.length + 1 = (X.length + 1) + (n + 1) from by omega]
          exact escapeCodePointsGo_mono_ge (bs := X) (acc := acc)
            (k := X.length + 1) (by omega) (n + 1)
      | cons b bs' =>
          rw [escapeCodePointsGo_cons] at h
          cases hd : decodeHead (b :: bs') with
          | none => rw [hd] at h; simp at h
          | some p =>
            obtain ⟨c, rest⟩ := p
            rw [hd] at h
            dsimp only at h
            have hd' : decodeHead (b :: (bs' ++ X)) = some (c, rest ++ X) := by
              rw [← List.cons_append]
              exact decodeHead_append_some (X := X) hd
            rw [show n + 1 + X.length + 1 = (n + X.length + 1) + 1 from by omega]
            rw [List.cons_append, escapeCodePointsGo_cons, hd']
            exact ih rest (c :: acc) r h X

/-- **A successful reading composes.**  Both parts consuming their bytes completely
is the boundary condition: the second part's reading starts at the first's end, and
the code points are the two lists concatenated. -/
theorem escapeCodePoints_append {a b : List UInt8} {ca cb : List Nat}
    (ha : escapeCodePoints a = some ca) (hb : escapeCodePoints b = some cb) :
    escapeCodePoints (a ++ b) = some (ca ++ cb) := by
  unfold escapeCodePoints at *
  have hseed : escapeCodePointsGo (b.length + 1) b ca.reverse = some (ca ++ cb) := by
    rw [escapeCodePointsGo_seed, hb]
    simp [List.reverse_reverse]
  have happ := escapeCodePointsGo_append_aux (a.length + 1) a [] ca ha b
  have harith : a.length + 1 + b.length + 1 = (a ++ b).length + 1 + 1 := by
    simp only [List.length_append]; omega
  rw [← escapeCodePointsGo_mono_ge (bs := a ++ b) (acc := [])
    (k := (a ++ b).length + 1) (by omega) 1]
  rw [← harith, happ, hseed]

/-- **R2, the raw-plus-encodings reading.**  A raw segment that reads as `rawCps`
followed by the encodings of a code point list reads as the two lists
concatenated.  No separate boundary hypothesis is needed: `escapeCodePoints raw =
some rawCps` is the boundary condition. -/
theorem escapeCodePoints_append_raw_encode (raw : List UInt8) (rawCps cps : List Nat)
    (hraw : escapeCodePoints raw = some rawCps)
    (hcps : ∀ c ∈ cps, c ≤ 0x10FFFF) :
    escapeCodePoints (raw ++ (cps.map utf8Encode).flatten) = some (rawCps ++ cps) :=
  escapeCodePoints_append hraw (escapeCodePoints_encode cps hcps)

/-! ### The walk's output, piece by piece

The decoder's output is built by appending raw copies and escape encodings as the
walk goes.  R1 is the statement that this output is exactly the interleaving, in
body order, of the raw segments between the walk's positions and the encodings of
the escapes it takes.  `escapePieces` writes the same recursion out as a list of
pieces, `rawSegments` keeps the raw copies and `visitedCps` the escapes' code
points, so the policy can be checked against the walk's own list instead of against
its three-way verdict. -/

/-- The decoder's output as a list of pieces: raw copies and escape encodings, in
body order.  The pieces flatten to the bytes the walk writes; a refusal writes
nothing further, so it has no pieces. -/
def escapePieces (bs : List UInt8) (i : Nat) : List Nat → List (List UInt8)
  | [] => [bs.drop i]
  | q :: qs =>
      if bs.length ≤ q then [bs.drop i]
      else
        match bs[q]? with
        | none => [bs.drop i]
        | some b =>
            if IsControlB b then []
            else
              match escapeAt bs q with
              | none => []
              | some (bytes, adv) =>
                  (bs.drop i).take (q - i) :: bytes ::
                    escapePieces bs (q + adv) (if adv = 12 then qs.drop 1 else qs)
termination_by ps => ps.length
decreasing_by
  by_cases h : adv = 12 <;> simp [h, List.length_drop] <;> omega

/-- The raw copies alone, in body order: the bytes between consecutive escape
extents and the body's tail. -/
def rawSegments (bs : List UInt8) (i : Nat) : List Nat → List (List UInt8)
  | [] => [bs.drop i]
  | q :: qs =>
      if bs.length ≤ q then [bs.drop i]
      else
        match bs[q]? with
        | none => [bs.drop i]
        | some b =>
            if IsControlB b then []
            else
              match escapeAt bs q with
              | none => []
              | some (_, adv) =>
                  (bs.drop i).take (q - i) ::
                    rawSegments bs (q + adv) (if adv = 12 then qs.drop 1 else qs)
termination_by ps => ps.length
decreasing_by
  by_cases h : adv = 12 <;> simp [h, List.length_drop] <;> omega

/-- The code points of the escapes the walk takes, in body order.  When the walk
refuses, the list stops: the policy never decides the verdict there, which is why
`policyPositions` is vacuously true at a refusal. -/
def visitedCps (bs : List UInt8) : List Nat → List Nat
  | [] => []
  | q :: qs =>
      if bs.length ≤ q then []
      else
        match bs[q]? with
        | none => []
        | some b =>
            if IsControlB b then []
            else
              match escapeAtCp bs q with
              | none => []
              | some (cp, adv) =>
                  cp :: visitedCps bs (if adv = 12 then qs.drop 1 else qs)
termination_by ps => ps.length
decreasing_by
  by_cases h : adv = 12 <;> simp [h, List.length_drop] <;> omega

/-- **R1, the output's decomposition.**  A successful walk writes exactly the
interleaving, in body order, of the raw bytes between its positions and the
encodings of the escapes it takes.  This is the byte half of the body sentence; the
code-point half is `policyPositions_iff_visited`. -/
theorem escapeDecodeGo_output_decompose (bs : List UInt8) (ps : List Nat) (i k : Nat)
    (out out' : List UInt8) (ks : Nat)
    (h : escapeDecodeGo bs i k ps out = .decoded out' ks) :
    out' = out ++ (escapePieces bs i ps).flatten := by
  have main : ∀ n, ∀ (ps : List Nat), ps.length = n →
      ∀ (i k : Nat) (out out' : List UInt8) (ks : Nat),
        escapeDecodeGo bs i k ps out = .decoded out' ks →
        out' = out ++ (escapePieces bs i ps).flatten := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro ps hlen i k out out' ks h
      cases ps with
      | nil =>
        simp only [escapeDecodeGo, EscapeOutcome.decoded.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [escapePieces]
      | cons q qs =>
        have hqlen : qs.length < n := by
          simp only [List.length_cons] at hlen
          omega
        by_cases hq : bs.length ≤ q
        · simp [escapeDecodeGo, hq, EscapeOutcome.decoded.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [escapePieces, hq]
        · cases hb : bs[q]? with
          | none =>
            simp [escapeDecodeGo, hq, hb, EscapeOutcome.decoded.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [escapePieces, hq, hb]
          | some b =>
            by_cases hctl : IsControlB b = true
            · simp [escapeDecodeGo, hq, hb, hctl] at h
            · have hctl' : IsControlB b = false := by
                cases h : IsControlB b <;> simp_all
              cases hesc : escapeAt bs q with
              | none =>
                simp [escapeDecodeGo, hq, hb, hctl', hesc] at h
              | some p =>
                obtain ⟨bytes, adv⟩ := p
                have hstep := escapeDecodeGo_step_some (bs := bs) (i := i) (k := k)
                  (q := q) (qs := qs) (out := out) hb (by omega) hctl' hesc
                have hpieces : escapePieces bs i (q :: qs) =
                    (bs.drop i).take (q - i) :: bytes ::
                      escapePieces bs (q + adv) (if adv = 12 then qs.drop 1 else qs) := by
                  simp [escapePieces, hq, hb, hctl', hesc]
                have h' : escapeDecodeGo bs (q + adv) (if adv = 12 then k + 2 else k + 1)
                    (if adv = 12 then qs.drop 1 else qs)
                    ((out ++ (bs.drop i).take (q - i)) ++ bytes)
                    = .decoded out' ks := by
                  rw [← hstep]
                  exact h
                by_cases h12 : adv = 12
                · have hlen' : (qs.drop 1).length < n := by
                    simp only [List.length_drop]
                    omega
                  have h'2 : escapeDecodeGo bs (q + adv) (k + 2) (qs.drop 1)
                      ((out ++ (bs.drop i).take (q - i)) ++ bytes)
                      = .decoded out' ks := by
                    simpa [h12] using h'
                  have hih := ih (qs.drop 1).length hlen' (qs.drop 1) rfl (q + adv)
                    (k + 2) _ out' ks h'2
                  rw [hpieces]
                  rw [show (if adv = 12 then qs.drop 1 else qs) = qs.drop 1 from by
                    simp [h12]]
                  rw [hih]
                  simp [List.append_assoc]
                · have h'2 : escapeDecodeGo bs (q + adv) (k + 1) qs
                      ((out ++ (bs.drop i).take (q - i)) ++ bytes)
                      = .decoded out' ks := by
                    simpa [h12] using h'
                  have hih := ih qs.length hqlen qs rfl (q + adv) (k + 1) _ out' ks h'2
                  rw [hpieces]
                  rw [show (if adv = 12 then qs.drop 1 else qs) = qs from by simp [h12]]
                  rw [hih]
                  simp [List.append_assoc]
  exact main ps.length ps rfl i k out out' ks h

/-- The policy's decision is the walk's visited code points all being clean. -/
theorem policyPositions_iff_visited (bs : List UInt8) (ps : List Nat) :
    policyPositions bs ps = true ↔ AllClean (visitedCps bs ps) := by
  have main : ∀ n, ∀ (ps : List Nat), ps.length = n →
      (policyPositions bs ps = true ↔ AllClean (visitedCps bs ps)) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro ps hlen
      cases ps with
      | nil => simp [policyPositions, visitedCps, allClean_nil]
      | cons q qs =>
        have hqlen : qs.length < n := by
          simp only [List.length_cons] at hlen
          omega
        by_cases hq : bs.length ≤ q
        · simp [policyPositions, visitedCps, hq, allClean_nil]
        · cases hb : bs[q]? with
          | none =>
            simp [policyPositions, visitedCps, hq, hb, allClean_nil]
          | some b =>
            by_cases hctl : IsControlB b = true
            · simp [policyPositions, visitedCps, hq, hb, hctl, allClean_nil]
            · have hctl' : IsControlB b = false := by
                cases h : IsControlB b <;> simp_all
              cases hecp : escapeAtCp bs q with
              | none =>
                simp [policyPositions, visitedCps, hq, hb, hctl', hecp, allClean_nil]
              | some p =>
                obtain ⟨cp, adv⟩ := p
                have hstep : policyPositions bs (q :: qs) =
                    ((!IsSurrogateCp cp && !IsNoncharacter cp) &&
                      policyPositions bs (if adv = 12 then qs.drop 1 else qs)) := by
                  simp [policyPositions, hq, hb, hctl', hecp]
                have hvstep : visitedCps bs (q :: qs) =
                    cp :: visitedCps bs (if adv = 12 then qs.drop 1 else qs) := by
                  simp [visitedCps, hq, hb, hctl', hecp]
                rw [hstep, hvstep, allClean_cons, Bool.and_eq_true]
                have hcp : (!IsSurrogateCp cp && !IsNoncharacter cp) = true ↔
                    CleanCp cp := by
                  simp [CleanCp, Bool.and_eq_true]
                rw [hcp]
                by_cases h12 : adv = 12
                · have hlen' : (qs.drop 1).length < n := by
                    simp only [List.length_drop]
                    omega
                  rw [show (if adv = 12 then qs.drop 1 else qs) = qs.drop 1 from by
                    simp [h12]]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (ih _ hlen' (qs.drop 1) rfl).mp h2⟩,
                    fun ⟨h1, h2⟩ => ⟨h1, (ih _ hlen' (qs.drop 1) rfl).mpr h2⟩⟩
                · rw [show (if adv = 12 then qs.drop 1 else qs) = qs from by simp [h12]]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (ih _ hqlen qs rfl).mp h2⟩,
                    fun ⟨h1, h2⟩ => ⟨h1, (ih _ hqlen qs rfl).mpr h2⟩⟩
  exact main ps.length ps rfl

/-! ### The raw segments' hypothesis

The stage-supplied fact is about the body's *raw* bytes: the UTF-8 gate makes them
a valid text, and the sink's source scan refuses a raw noncharacter.  The predicate
below states exactly that, at the segments the decode copies.  Section §4 of
`docs/json-validate-only-obligation.md` names this as what `RawBodyClean` was meant
to say; `RawBodyClean` itself is not enough, because the reference scan stops at a
quote and never reads the escape payloads (see the counterexample at the end of
this section). -/

/-- Every raw segment the decode copies is a valid text whose code points are
policy-clean. -/
def RawSegmentsClean (bs : List UInt8) (i : Nat) (ps : List Nat) : Prop :=
  ∀ s ∈ rawSegments bs i ps, ∃ cps, escapeCodePoints s = some cps ∧ AllClean cps

/-- The same at the body's own entry. -/
def BodyRawClean (bs : List UInt8) : Prop :=
  RawSegmentsClean bs 0 (bodyPositions bs)

/-- The reading of a code point list is its encoding, and an escape's code point is
within the Unicode range. -/
theorem hexDigit_le {d : UInt8} {v : Nat} (h : hexDigit d = some v) : v ≤ 15 := by
  unfold hexDigit at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    have h1 : d.toNat ≤ 0x39 := by simpa using (UInt8.le_iff_toNat_le.mp hc.2)
    have h2 : 0x30 ≤ d.toNat := by simpa using (UInt8.le_iff_toNat_le.mp hc.1)
    omega
  · split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      have h1 : d.toNat ≤ 0x46 := by simpa using (UInt8.le_iff_toNat_le.mp hc.2)
      have h2 : 0x41 ≤ d.toNat := by simpa using (UInt8.le_iff_toNat_le.mp hc.1)
      omega
    · split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        have h1 : d.toNat ≤ 0x66 := by simpa using (UInt8.le_iff_toNat_le.mp hc.2)
        have h2 : 0x61 ≤ d.toNat := by simpa using (UInt8.le_iff_toNat_le.mp hc.1)
        omega
      · simp at h

/-- A four-digit code unit is at most `0xFFFF`. -/
theorem hex4_le (bs : List UInt8) (k : Nat) {c : Nat} (h : hex4 bs k = some c) :
    c ≤ 0xFFFF := by
  cases h0 : bs[k]? with
  | none => simp [hex4, h0] at h
  | some d0 =>
    cases h1 : bs[k + 1]? with
    | none => simp [hex4, h0, h1] at h
    | some d1 =>
      cases h2 : bs[k + 2]? with
      | none => simp [hex4, h0, h1, h2] at h
      | some d2 =>
        cases h3 : bs[k + 3]? with
        | none => simp [hex4, h0, h1, h2, h3] at h
        | some d3 =>
          simp only [hex4, h0, h1, h2, h3] at h
          cases hd0 : hexDigit d0 with
          | none => simp [hd0] at h
          | some v0 =>
            cases hd1 : hexDigit d1 with
            | none => simp [hd0, hd1] at h
            | some v1 =>
              cases hd2 : hexDigit d2 with
              | none => simp [hd0, hd1, hd2] at h
              | some v2 =>
                cases hd3 : hexDigit d3 with
                | none => simp [hd0, hd1, hd2, hd3] at h
                | some v3 =>
                  simp only [hd0, hd1, hd2, hd3, Option.some.injEq] at h
                  have b0 := hexDigit_le hd0
                  have b1 := hexDigit_le hd1
                  have b2 := hexDigit_le hd2
                  have b3 := hexDigit_le hd3
                  omega

/-- A joined surrogate pair's code point is within the Unicode range. -/
theorem surrogateTail_le (bs : List UInt8) (k cp cp' adv : Nat)
    (h : surrogateTail bs k cp = some (cp', adv)) : cp' ≤ 0x10FFFF := by
  unfold surrogateTail at h
  split at h
  · rename_i hout
    split at h
    · split at h
      · rename_i hin
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hc1, hc2, _, _, _⟩ := hout
        obtain ⟨hl1, hl2⟩ := hin
        omega
      · simp at h
    · simp at h
  · simp at h

/-- Every code point an escape stands for is within the Unicode range, so its
encoding reads back as itself. -/
theorem escapeAtCp_le (bs : List UInt8) (q cp adv : Nat)
    (h : escapeAtCp bs q = some (cp, adv)) : cp ≤ 0x10FFFF := by
  cases h1 : bs[q + 1]? with
  | none => simp [escapeAtCp, h1] at h
  | some c1 =>
    cases h2 : simpleEscape c1 with
    | some b =>
      simp only [escapeAtCp, h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      have := b.toNat_lt
      omega
    | none =>
      by_cases hu : c1 = 0x75
      · simp only [escapeAtCp, h1, h2, if_pos hu] at h
        cases hx : hex4 bs (q + 2) with
        | none => simp [hx] at h
        | some cp0 =>
          cases hs : surrogateTail bs q cp0 with
          | none =>
            simp only [hx, hs, Option.some.injEq, Prod.mk.injEq] at h
            have := hex4_le bs (q + 2) hx
            omega
          | some p =>
            obtain ⟨cp', adv'⟩ := p
            simp only [hx, hs, Option.some.injEq, Prod.mk.injEq] at h
            have := surrogateTail_le bs q cp0 cp' adv' hs
            omega
      · simp only [escapeAtCp, h1, h2, if_neg hu] at h
        simp at h

/-- **The pieces read as the raw code points interleaved with the visited
escapes.**  Under the raw segments' hypothesis, the flattening of the walk's pieces
is a valid text, and it is policy-clean exactly when the visited code points are. -/
theorem escapePieces_reading (bs : List UInt8) :
    ∀ (ps : List Nat) (i : Nat), RawSegmentsClean bs i ps →
      ∃ all, escapeCodePoints (escapePieces bs i ps).flatten = some all ∧
        (AllClean all ↔ AllClean (visitedCps bs ps)) := by
  have main : ∀ n, ∀ (ps : List Nat), ps.length = n → ∀ (i : Nat),
      RawSegmentsClean bs i ps →
        ∃ all, escapeCodePoints (escapePieces bs i ps).flatten = some all ∧
          (AllClean all ↔ AllClean (visitedCps bs ps)) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro ps hlen i hraw
      cases ps with
      | nil =>
        obtain ⟨cps, hc, hcl⟩ := hraw (bs.drop i) (by simp [rawSegments])
        refine ⟨cps, ?_, ?_⟩
        · simpa [escapePieces] using hc
        · simpa [escapePieces, visitedCps] using (show AllClean cps ↔ AllClean [] from
            ⟨fun _ => allClean_nil, fun _ => hcl⟩)
      | cons q qs =>
        have hqlen : qs.length < n := by
          simp only [List.length_cons] at hlen
          omega
        by_cases hq : bs.length ≤ q
        · obtain ⟨cps, hc, hcl⟩ := hraw (bs.drop i) (by simp [rawSegments, hq])
          refine ⟨cps, ?_, ?_⟩
          · simpa [escapePieces, hq] using hc
          · simpa [escapePieces, visitedCps, hq] using (show AllClean cps ↔ AllClean [] from
              ⟨fun _ => allClean_nil, fun _ => hcl⟩)
        · cases hb : bs[q]? with
          | none =>
            obtain ⟨cps, hc, hcl⟩ := hraw (bs.drop i) (by simp [rawSegments, hq, hb])
            refine ⟨cps, ?_, ?_⟩
            · simpa [escapePieces, hq, hb] using hc
            · simpa [escapePieces, visitedCps, hq, hb] using
                (show AllClean cps ↔ AllClean [] from ⟨fun _ => allClean_nil, fun _ => hcl⟩)
          | some b =>
            by_cases hctl : IsControlB b = true
            · refine ⟨[], ?_, ?_⟩
              · simp [escapePieces, hq, hb, hctl, escapeCodePoints, escapeCodePointsGo]
              · simp [escapePieces, visitedCps, hq, hb, hctl, allClean_nil]
            · have hctl' : IsControlB b = false := by
                cases h : IsControlB b <;> simp_all
              cases hesc : escapeAt bs q with
              | none =>
                have hecpnone : escapeAtCp bs q = none := by
                  cases hx : escapeAtCp bs q with
                  | none => rfl
                  | some p =>
                    rw [escapeAtCp_spec, hx] at hesc
                    exact absurd hesc (by simp)
                refine ⟨[], ?_, ?_⟩
                · simp [escapePieces, hq, hb, hctl', hesc, escapeCodePoints,
                    escapeCodePointsGo]
                · simp [escapePieces, visitedCps, hq, hb, hctl', hesc, hecpnone,
                    allClean_nil]
              | some p =>
                obtain ⟨bytes, adv⟩ := p
                cases hecp : escapeAtCp bs q with
                | none =>
                  have : escapeAt bs q = none := by
                    rw [escapeAtCp_spec, hecp]
                    rfl
                  rw [this] at hesc
                  exact absurd hesc (by simp)
                | some p2 =>
                  obtain ⟨cp, adv'⟩ := p2
                  have hdec : escapeAt bs q = some (utf8Encode cp, adv') := by
                    rw [escapeAtCp_spec, hecp]
                    rfl
                  have hbytes : bytes = utf8Encode cp := by
                    rw [hesc] at hdec
                    exact (Prod.mk.inj (Option.some.inj hdec)).1
                  have hadv : adv = adv' := by
                    rw [hesc] at hdec
                    exact (Prod.mk.inj (Option.some.inj hdec)).2
                  subst adv
                  have htail : (if adv' = 12 then qs.drop 1 else qs).length < n := by
                    by_cases h12 : adv' = 12
                    · simp only [if_pos h12, List.length_drop]; omega
                    · simp only [if_neg h12]; omega
                  have hrawTail : RawSegmentsClean bs (q + adv')
                      (if adv' = 12 then qs.drop 1 else qs) := by
                    intro s hs
                    apply hraw s
                    simp only [rawSegments, hq, hb, hctl', hesc]
                    exact List.mem_cons_of_mem _ hs
                  obtain ⟨allT, hreadT, hcleanT⟩ := ih _ htail
                    (if adv' = 12 then qs.drop 1 else qs) rfl (q + adv') hrawTail
                  obtain ⟨cpsT, hT, hTc⟩ := hraw ((bs.drop i).take (q - i)) (by
                    simp only [rawSegments, hq, hb, hctl', hesc]
                    exact List.mem_cons_self)
                  have hEnc : escapeCodePoints (utf8Encode cp) = some [cp] := by
                    have := escapeCodePoints_encode [cp] (by
                      intro c hc
                      have hc' : c = cp := by simpa using hc
                      subst c
                      exact escapeAtCp_le bs q cp adv' hecp)
                    simpa using this
                  have h1 : escapeCodePoints (((bs.drop i).take (q - i)) ++ utf8Encode cp)
                      = some (cpsT ++ [cp]) := escapeCodePoints_append hT hEnc
                  have hflat : (escapePieces bs i (q :: qs)).flatten =
                      (((bs.drop i).take (q - i)) ++ utf8Encode cp) ++
                        (escapePieces bs (q + adv')
                          (if adv' = 12 then qs.drop 1 else qs)).flatten := by
                    rw [show escapePieces bs i (q :: qs) =
                        (bs.drop i).take (q - i) :: bytes ::
                          escapePieces bs (q + adv')
                            (if adv' = 12 then qs.drop 1 else qs) from by
                      simp [escapePieces, hq, hb, hctl', hesc]]
                    rw [hbytes]
                    simp [List.append_assoc]
                  have hvstep : visitedCps bs (q :: qs) =
                      cp :: visitedCps bs (if adv' = 12 then qs.drop 1 else qs) := by
                    simp [visitedCps, hq, hb, hctl', hecp]
                  refine ⟨(cpsT ++ [cp]) ++ allT, ?_, ?_⟩
                  · rw [hflat, escapeCodePoints_append h1 hreadT]
                  · rw [hvstep, allClean_cons]
                    have hL : AllClean ((cpsT ++ [cp]) ++ allT) ↔
                        CleanCp cp ∧ AllClean
                          (visitedCps bs (if adv' = 12 then qs.drop 1 else qs)) := by
                      simp only [allClean_append, allClean_cons, allClean_nil, hTc, hcleanT]
                      constructor
                      · rintro ⟨⟨_, hcp, _⟩, htail⟩
                        exact ⟨hcp, htail⟩
                      · rintro ⟨hcp, htail⟩
                        exact ⟨⟨trivial, hcp, trivial⟩, htail⟩
                    exact hL
  exact fun ps i hraw => main ps.length ps rfl i hraw

/-- **The decoded body's cleanliness is the policy's verdict**, under the raw
segments' hypothesis.  The decoded body decomposes as raw segments and escape
encodings (`escapeDecodeGo_output_decompose`); the reading of that concatenation is
the raw code points interleaved with the visited ones
(`escapePieces_reading`); and the policy is the visited ones being clean
(`policyPositions_iff_visited`). -/
theorem decodedBodyClean_iff_policy (bs : List UInt8) (hraw : BodyRawClean bs)
    {out : List UInt8} {k : Nat}
    (hd : escapeDecode bs (bodyPositions bs) = .decoded out k) :
    DecodedBodyClean out ↔ policyPositions bs (bodyPositions bs) = true := by
  have hpieces := escapeDecodeGo_output_decompose bs (bodyPositions bs) 0 0 [] out k hd
  obtain ⟨all, hcode, hclean⟩ := escapePieces_reading bs (bodyPositions bs) 0 hraw
  have hcode' : escapeCodePoints out = some all := by
    rw [hpieces, List.nil_append]
    exact hcode
  have hcleanOut : DecodedBodyClean out ↔ AllClean all := by
    unfold DecodedBodyClean AllClean CleanCp
    constructor
    · rintro ⟨cps, hc, hcl⟩
      rw [hcode'] at hc
      injection hc with hc
      subst hc
      exact hcl
    · rintro h
      exact ⟨all, hcode', h⟩
  exact hcleanOut.trans (hclean.trans (policyPositions_iff_visited bs (bodyPositions bs)).symm)

/-- **The body obligation, discharged at the segment hypothesis.**  Given that the
body's raw segments are valid texts whose code points the policy accepts — what the
UTF-8 gate and the sink's source scan supply — the validate-only check accepts
exactly when the certified expander decodes the body and the decoded body is
policy-clean.  This is `BodyObligation` with `RawSegmentsClean` in place of
`RawBodyClean`; see `rawBodyClean_not_sufficient` for why the latter cannot serve. -/
theorem bodyObligation_of_rawSegments (bs : List UInt8) (hraw : BodyRawClean bs) :
    validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out := by
  rw [validateBody_ok_iff]
  constructor
  · rintro ⟨⟨out, k, hd⟩, hp⟩
    exact ⟨out, k, hd, (decodedBodyClean_iff_policy bs hraw hd).mpr hp⟩
  · rintro ⟨out, k, hd, hc⟩
    exact ⟨⟨out, k, hd⟩, (decodedBodyClean_iff_policy bs hraw hd).mp hc⟩

/-- **`RawBodyClean` is not enough.**  The reference scan stops at the first quote
and never reads past it, so a "body" containing a raw quote can satisfy
`RawBodyClean` while its bytes after the quote are not a text at all.  On
`[0x22, 0xFF]` the validator accepts, the decoder succeeds, but the decoded bytes do
not read as code points; the stage-supplied hypothesis has to be about the raw
segments the decode copies, which is `RawSegmentsClean`. -/
theorem rawBodyClean_not_sufficient : ∃ bs, RawBodyClean bs ∧
    ¬ (validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out) := by
  refine ⟨[0x22, 0xFF], ?_, ?_⟩
  · refine ⟨[], ByteString.literal [0xFF], ?_⟩
    have hscan : scanCharsFrom 0 (ByteString.literal [0x22, 0xFF]) =
        .ok ([], ByteString.literal [0xFF]) := by
      unfold scanCharsFrom
      rw [ByteString.data_toList_literal]
      rfl
    simpa [maskEscapes] using hscan
  · intro h
    have hpos : bodyPositions [0x22, 0xFF] = [] := by decide
    have hv : validatePositions [0x22, 0xFF] (bodyPositions [0x22, 0xFF]) = .ok := by
      rw [hpos]
      simp [validatePositions]
    obtain ⟨out, k, hd, hc⟩ := h.mp hv
    rw [hpos] at hd
    have hdec : escapeDecode [0x22, 0xFF] [] = .decoded [0x22, 0xFF] 0 := by
      simp [escapeDecode, escapeDecodeGo]
    rw [hdec] at hd
    injection hd with hout hk
    subst hout
    have hnone : escapeCodePoints [0x22, 0xFF] = none := by decide
    unfold DecodedBodyClean at hc
    obtain ⟨cps, hcp, _⟩ := hc
    rw [hnone] at hcp
    exact absurd hcp (by simp)

/-- **The body obligation, stated with the segment hypothesis and proved.**  This is
the sentence `BodyObligation` was for; `BodyObligation` in this module still names
the `RawBodyClean` form, which `rawBodyClean_not_sufficient` shows is not the
hypothesis the stages supply. -/
theorem bodyObligation_theorem (bs : List UInt8) (hraw : BodyRawClean bs) :
    validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out :=
  bodyObligation_of_rawSegments bs hraw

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

/-- info: 'LeanLLVM.Refinement.escapeCodePoints_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms escapeCodePoints_append

/-- info: 'LeanLLVM.Refinement.escapeCodePoints_append_raw_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms escapeCodePoints_append_raw_encode

/-- info: 'LeanLLVM.Refinement.escapeDecodeGo_output_decompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms escapeDecodeGo_output_decompose

/-- info: 'LeanLLVM.Refinement.policyPositions_iff_visited' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms policyPositions_iff_visited

/-- info: 'LeanLLVM.Refinement.escapePieces_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms escapePieces_reading

/-- info: 'LeanLLVM.Refinement.decodedBodyClean_iff_policy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodedBodyClean_iff_policy

/-- info: 'LeanLLVM.Refinement.bodyObligation_of_rawSegments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bodyObligation_of_rawSegments

/-- info: 'LeanLLVM.Refinement.bodyObligation_theorem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bodyObligation_theorem

/-- info: 'LeanLLVM.Refinement.rawBodyClean_not_sufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rawBodyClean_not_sufficient

/-- info: 'LeanLLVM.Refinement.escapeAtCp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms escapeAtCp_le

/-- info: 'LeanLLVM.Refinement.hex4_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hex4_le

/-- info: 'LeanLLVM.Refinement.surrogateTail_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms surrogateTail_le

/-! ### What the pipeline's gates supply at the body

`bodyObligation_of_rawSegments` rests on `BodyRawClean`: every raw segment the
decode copies is a valid text with policy-clean code points.  This section asks
what the *other stages* guarantee at the body and what that premise needs from
them.

The UTF-8 gate is `Utf8Chars` — RFC 3629's `UTF8-octets`, the relation
`JsonUtf8Spec` refines and `StringAt`/`StrChar` carry per character.  The sink's
source scan is the noncharacter refusal `tw_body_scan` performs on the source
span.  The bridge between the gate and the body sentence's vocabulary is
`escapeCodePoints_of_utf8Chars`: a UTF-8-valid byte list reads through
`escapeCodePoints`, and every code point it yields is a scalar.  Together with
the source scan's noncharacter refusal that makes the body's *whole* raw text
`RawSegmentsClean` (`rawSegmentsClean_nil_of_gates`), which is the form the
segment induction of the body sentence starts from.

The three producer facts, and exactly where each is used:

* **UTF-8 validity** is used: `escapeCodePoints_of_utf8Chars` turns the gate's
  `Utf8Chars` into a code-point reading, and every code point it yields is a
  scalar (`utf8_scalar`).  The gate's facts reach the body through
  `utf8Chars_of_stringAt_span` (`JsonTapeSegment.lean`), which transports the
  document's validity across the two ASCII quotes of the tape's string span.
* **No raw quote or backslash** is used only by the segment step, and it is used
  as the stronger "the position list is the body's lanes": a body that reads
  cleanly can still fail `RawSegmentsClean` at a list whose head is not a lane,
  because the first raw copy then ends inside a character
  (`segmentsNeedPositions`).  The whole-body step does not use it.
* **The control-character refusal is not used.**  A control byte is a scalar and
  not a noncharacter, so it is policy-clean as a code point; and a control byte is
  a lane, at which `rawSegments` returns no segment at all, so the premise is
  vacuous there.  The refusal belongs to the validator's arm, not to this
  premise.

The counterexample shows why one fact is not redundant: `[0xEF, 0xB7, 0x90]` is
U+FDD0, a valid RFC 3629 text with no raw quote, backslash or control byte, whose
reading is not policy-clean, so the UTF-8 gate (and the quote/backslash/control
facts) alone do not reach the premise (`utf8Chars_not_rawBodyClean`).  The sink's
source scan is what refuses it.

The source scan's model is `JsonTapeBodyScan`'s `kBodyScan`: `kBodyScan_nonchar_iff`
relates its verdict to `HasNonchar` on the reading's code points up to the first
surrogate (`cps.takeWhile NotSurrogate`), at the
named lane semantics the emission's spellings are read as.
`rawSegmentsClean_nil_of_gates` takes that verdict as the hypothesis it would
produce; the identification of the emission's intrinsics with those lane words
remains the named reading, not a proved equation.

*The step to the segments is proved.*  `rawSegmentsClean_nil_of_gates` settles the
premise at the whole body (`ps = []`), and `segmentPremise` in
`JsonTapeSegment.lean` carries it to the body's own positions: a position is a lane
byte — a control byte or a backslash — both ASCII, and a `decodeHead` step of two
or more bytes consumes only continuation bytes, so no ASCII byte sits inside a
character and every raw copy ends on a character boundary.  `segmentsNeedPositions`
shows the position list carries that fact and not the body's text.  What the stage
facts still owe is named in `JsonTapeSegment.lean`: the C refinement of the
validate-only body (`flatValidateBody_refines`); the document-level gate's transfer
to a string body's span is `utf8Chars_of_stringAt_span`, and the source scan's
model and verdicts are `kBodyScan`'s. -/

/-- **A UTF-8 character is one `decodeHead` step.**  RFC 3629's `Utf8Char` reads
back through the body decoder as the same code point, leaving the same bytes.
The decoder is permissive (it also accepts an overlong or an encoded surrogate),
so this direction is the one the gate needs. -/
theorem decodeHead_of_utf8Char {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) : decodeHead b.data.toList = some (c, rest.data.toList) := by
  induction h with
  | @one b0 rest hb =>
      rw [ByteString.data_toList_cons]
      unfold decodeHead
      simp [hb]
  | @two b0 b1 rest h0 h0' h1 h1' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ b0 < 0x80 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn02 : ¬ b0 < 0xC2 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have he : b0 < 0xE0 := by
        have hle := h0'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hle
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
        omega
      have ht : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, he, ht]
  | @three₀ b1 b2 rest h1 h1' h2 h2' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
        ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ (0xE0 : UInt8) < 0x80 := by decide
      have hn02 : ¬ (0xE0 : UInt8) < 0xC2 := by decide
      have hn0e : ¬ (0xE0 : UInt8) < 0xE0 := by decide
      have he : (0xE0 : UInt8) < 0xF0 := by decide
      have ht1 : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht2 : IsUtf8Tail b2 = true := by
        rw [isUtf8Tail_iff]
        have a := h2
        have c := h2'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, hn0e, he, ht1, ht2]
  | @three₁ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
        ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ b0 < 0x80 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn02 : ¬ b0 < 0xC2 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn0e : ¬ b0 < 0xE0 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have he : b0 < 0xF0 := by
        have hle := h0'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hle
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
        omega
      have ht1 : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht2 : IsUtf8Tail b2 = true := by
        rw [isUtf8Tail_iff]
        have a := h2
        have c := h2'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, hn0e, he, ht1, ht2]
  | @three₂ b1 b2 rest h1 h1' h2 h2' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
        ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ (0xED : UInt8) < 0x80 := by decide
      have hn02 : ¬ (0xED : UInt8) < 0xC2 := by decide
      have hn0e : ¬ (0xED : UInt8) < 0xE0 := by decide
      have he : (0xED : UInt8) < 0xF0 := by decide
      have ht1 : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht2 : IsUtf8Tail b2 = true := by
        rw [isUtf8Tail_iff]
        have a := h2
        have c := h2'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, hn0e, he, ht1, ht2]
  | @three₃ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
        ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ b0 < 0x80 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn02 : ¬ b0 < 0xC2 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn0e : ¬ b0 < 0xE0 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have he : b0 < 0xF0 := by
        have hle := h0'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hle
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
        omega
      have ht1 : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht2 : IsUtf8Tail b2 = true := by
        rw [isUtf8Tail_iff]
        have a := h2
        have c := h2'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, hn0e, he, ht1, ht2]
  | @four₀ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
        ByteString.data_toList_cons, ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ (0xF0 : UInt8) < 0x80 := by decide
      have hn02 : ¬ (0xF0 : UInt8) < 0xC2 := by decide
      have hn0e : ¬ (0xF0 : UInt8) < 0xE0 := by decide
      have hn0f : ¬ (0xF0 : UInt8) < 0xF0 := by decide
      have he : (0xF0 : UInt8) < 0xF5 := by decide
      have ht1 : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht2 : IsUtf8Tail b2 = true := by
        rw [isUtf8Tail_iff]
        have a := h2
        have c := h2'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht3 : IsUtf8Tail b3 = true := by
        rw [isUtf8Tail_iff]
        have a := h3
        have c := h3'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, hn0e, hn0f, he, ht1, ht2, ht3]
  | @four₁ b0 b1 b2 b3 rest h0 h0' h1 h1' h2 h2' h3 h3' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
        ByteString.data_toList_cons, ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ b0 < 0x80 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn02 : ¬ b0 < 0xC2 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn0e : ¬ b0 < 0xE0 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have hn0f : ¬ b0 < 0xF0 := by
        intro hlt
        have h0n := h0
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
          at hlt h0n
        omega
      have he : b0 < 0xF5 := by
        have hle := h0'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hle
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
        omega
      have ht1 : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht2 : IsUtf8Tail b2 = true := by
        rw [isUtf8Tail_iff]
        have a := h2
        have c := h2'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht3 : IsUtf8Tail b3 = true := by
        rw [isUtf8Tail_iff]
        have a := h3
        have c := h3'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, hn0e, hn0f, he, ht1, ht2, ht3]
  | @four₂ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
      rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
        ByteString.data_toList_cons, ByteString.data_toList_cons]
      unfold decodeHead
      have hn0 : ¬ (0xF4 : UInt8) < 0x80 := by decide
      have hn02 : ¬ (0xF4 : UInt8) < 0xC2 := by decide
      have hn0e : ¬ (0xF4 : UInt8) < 0xE0 := by decide
      have hn0f : ¬ (0xF4 : UInt8) < 0xF0 := by decide
      have he : (0xF4 : UInt8) < 0xF5 := by decide
      have ht1 : IsUtf8Tail b1 = true := by
        rw [isUtf8Tail_iff]
        have a := h1
        have c := h1'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht2 : IsUtf8Tail b2 = true := by
        rw [isUtf8Tail_iff]
        have a := h2
        have c := h2'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      have ht3 : IsUtf8Tail b3 = true := by
        rw [isUtf8Tail_iff]
        have a := h3
        have c := h3'
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at a c
        exact ⟨by omega, by omega⟩
      simp [hn0, hn02, hn0e, hn0f, he, ht1, ht2, ht3]

/-- **A successful head read unrolls the reading.**  The decoder's first step
consumes one character; the reading of the rest, prefixed with it. -/
theorem escapeCodePoints_eq_map_of_decodeHead {bs : List UInt8} {c : Nat}
    {rest : List UInt8} (h : decodeHead bs = some (c, rest)) :
    escapeCodePoints bs = (escapeCodePoints rest).map (fun cps => c :: cps) := by
  cases bs with
  | nil => simp [decodeHead] at h
  | cons b bs' =>
      have hlen : rest.length ≤ bs'.length := by
        have hlt := decodeHead_length_lt h
        simp only [List.length_cons] at hlt
        omega
      unfold escapeCodePoints
      rw [show (b :: bs').length + 1 = (bs'.length + 1) + 1 from by simp]
      rw [escapeCodePointsGo_cons, h]
      dsimp only
      rw [escapeCodePointsGo_seed]
      rw [show bs'.length + 1 = (rest.length + 1) + (bs'.length - rest.length) from by omega]
      rw [escapeCodePointsGo_mono_ge (bs := rest) (acc := []) (k := rest.length + 1)
        (by omega) (bs'.length - rest.length)]
      cases hrec : escapeCodePoints rest with
      | none => simp
      | some cps => simp [List.reverse_singleton]

/-- The reading of a UTF-8 document, with the scalars the gate guarantees. -/
theorem escapeCodePoints_of_utf8Chars_aux :
    ∀ (n : Nat) (b : Bytes), b.data.toList.length ≤ n → Utf8Chars b →
      ∃ cps, escapeCodePoints b.data.toList = some cps ∧ ∀ c ∈ cps, IsScalar c := by
  intro n
  induction n with
  | zero =>
      intro b hlen h
      have hnil : b.data.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb : b = ByteString.empty := ByteString.eq_empty_of_data_toList hnil
      subst hb
      refine ⟨[], ?_, ?_⟩
      · simp [ByteString.data_toList_empty, escapeCodePoints, escapeCodePointsGo]
      · intro c hc; simp at hc
  | succ n ih =>
      intro b hlen h
      rcases utf8Spans_cases h with hb | ⟨b', c, hchar, hsp⟩
      · have hb0 : b = ByteString.empty := hb.symm
        subst hb0
        refine ⟨[], ?_, ?_⟩
        · simp [ByteString.data_toList_empty, escapeCodePoints, escapeCodePointsGo]
        · intro c hc; simp at hc
      · have hread := decodeHead_of_utf8Char hchar
        have hlt : b'.data.toList.length < b.data.toList.length := by
          have := decodeHead_length_lt hread
          simpa using this
        obtain ⟨cps', hread', hscalar'⟩ := ih b' (by omega) hsp
        refine ⟨c :: cps', ?_, ?_⟩
        · rw [escapeCodePoints_eq_map_of_decodeHead hread, hread']
          rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact utf8_scalar hchar
          · exact hscalar' x hx

/-- **The UTF-8 gate reads as a code-point list.**  Every code point of a valid
RFC 3629 text is a scalar, so the gate's document does not carry a raw surrogate
and the reading is `AllClean` up to the noncharacters the source scan refuses. -/
theorem escapeCodePoints_of_utf8Chars {b : Bytes} (h : Utf8Chars b) :
    ∃ cps, escapeCodePoints b.data.toList = some cps ∧ ∀ c ∈ cps, IsScalar c :=
  escapeCodePoints_of_utf8Chars_aux b.data.toList.length b (Nat.le_refl _) h

/-- The whole body reads as policy-clean code points, given the UTF-8 gate at the
body and the source scan's noncharacter refusal.  This is `RawSegmentsClean bs 0
[]` — the premise the body sentence's induction starts from. -/
theorem rawSegmentsClean_nil_of_gates (bs : List UInt8)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hnonchar : ∀ cps, escapeCodePoints bs = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false) :
    RawSegmentsClean bs 0 [] := by
  obtain ⟨cps, hread, hscalar⟩ := escapeCodePoints_of_utf8Chars hutf8
  rw [ByteString.data_toList_literal] at hread
  have hseg : rawSegments bs 0 [] = [bs] := by simp [rawSegments]
  unfold RawSegmentsClean
  rw [hseg]
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  refine ⟨cps, hread, ?_⟩
  intro c hc
  refine ⟨?_, hnonchar cps hread c hc⟩
  have hs := hscalar c hc
  by_cases h1 : 0xD800 ≤ c
  · have h2 : ¬ c ≤ 0xDFFF := by
      intro h2
      exact hs.2 ⟨h1, h2⟩
    simp [IsSurrogateCp, h1, h2]
  · simp [IsSurrogateCp, h1]

/-- **The UTF-8 gate alone is not the premise.**  `[0xEF, 0xB7, 0x90]` is U+FDD0,
a valid RFC 3629 text with no raw quote, backslash or control byte, so the gate
and the quote/backslash/control facts accept it; its reading is a noncharacter, so
`BodyRawClean` fails.  The sink's source scan is what rules this body out. -/
theorem utf8Chars_not_rawBodyClean :
    Utf8Chars (0xEF +: 0xB7 +: 0x90 +: (ByteString.empty : Bytes)) ∧
      ¬ BodyRawClean [0xEF, 0xB7, 0x90] := by
  constructor
  · exact Utf8Spans.char
      (Utf8Char.three₃ (b0 := 0xEF) (b1 := 0xB7) (b2 := 0x90) (rest := ByteString.empty)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (Utf8Spans.nil ByteString.empty)
  · unfold BodyRawClean RawSegmentsClean
    have hpos : bodyPositions [0xEF, 0xB7, 0x90] = [] := by decide
    rw [hpos]
    simp only [rawSegments, List.drop_zero]
    intro h
    obtain ⟨cps, hread, hclean⟩ := h [0xEF, 0xB7, 0x90] (by simp)
    have hread' : escapeCodePoints [0xEF, 0xB7, 0x90] = some [0xFDD0] := by decide
    rw [hread'] at hread
    injection hread with hcps
    have hnc := hclean 0xFDD0 (by rw [← hcps]; simp)
    have htrue : IsNoncharacter 0xFDD0 = true := by decide
    unfold CleanCp at hnc
    rw [htrue] at hnc
    exact Bool.false_ne_true hnc.2.symm

/-- **The segment half of the body sentence.**  From the body's whole raw text
reading policy-cleanly, every raw segment the decode copies at the body's own
escape positions reads policy-cleanly.  Proved for every byte list in
`JsonTapeSegment.lean` (`segmentPremise`): a position is a lane byte — a control
byte or a backslash — both ASCII, and a multi-byte `decodeHead` step consumes only
continuation bytes, so an ASCII byte is always a character boundary and each raw
copy reads.  `segmentsNeedPositions` shows the position list, not the body's text,
is the fact that carries it. -/
def SegmentPremise (bs : List UInt8) : Prop :=
  RawSegmentsClean bs 0 [] → BodyRawClean bs

/-- **The premise needs the body's escape positions, not only its reading.**  The
four bytes read cleanly as `é\n`, so `RawSegmentsClean` holds at the empty list;
at the non-lane list `[1]` the first raw copy is `[0xC3]`, a lone lead that is not
a code point, so the segment form fails.  A producer fact that the list is the
body's escape lanes is therefore used, not just the body's text. -/
theorem segmentsNeedPositions :
    RawSegmentsClean [0xC3, 0xA9, 0x5C, 0x6E] 0 [] ∧
      ¬ RawSegmentsClean [0xC3, 0xA9, 0x5C, 0x6E] 0 [1] := by
  constructor
  · unfold RawSegmentsClean
    simp only [rawSegments, List.drop_zero]
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    refine ⟨[0xE9, 0x5C, 0x6E], by decide, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> (unfold CleanCp; exact ⟨by decide, by decide⟩)
  · unfold RawSegmentsClean
    intro h
    have hlen : ¬ (List.length [0xC3, 0xA9, 0x5C, 0x6E] ≤ 1) := by decide
    have hb1 : ([0xC3, 0xA9, 0x5C, 0x6E] : List UInt8)[1]? = some 0xA9 := by decide
    have hctl : IsControlB 0xA9 = false := by decide
    have hesc : escapeAt [0xC3, 0xA9, 0x5C, 0x6E] 1 = some ([0x5C], 2) := by decide
    have hmem : [0xC3] ∈ rawSegments [0xC3, 0xA9, 0x5C, 0x6E] 0 [1] := by
      simp [rawSegments, hlen, hb1, hctl, hesc]
    obtain ⟨cps, hread, _⟩ := h [0xC3] hmem
    have hnone : escapeCodePoints [0xC3] = none := by decide
    rw [hnone] at hread
    exact absurd hread (by simp)

/-- info: 'LeanLLVM.Refinement.decodeHead_of_utf8Char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeHead_of_utf8Char

/-- info: 'LeanLLVM.Refinement.escapeCodePoints_eq_map_of_decodeHead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms escapeCodePoints_eq_map_of_decodeHead

/-- info: 'LeanLLVM.Refinement.escapeCodePoints_of_utf8Chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms escapeCodePoints_of_utf8Chars

/-- info: 'LeanLLVM.Refinement.rawSegmentsClean_nil_of_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rawSegmentsClean_nil_of_gates

/-- info: 'LeanLLVM.Refinement.utf8Chars_not_rawBodyClean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms utf8Chars_not_rawBodyClean

/-- info: 'LeanLLVM.Refinement.segmentsNeedPositions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms segmentsNeedPositions

end LeanLLVM.Refinement
