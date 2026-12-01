/-
The delivery entry's words, the builder's stream, and the capture that pins
them.

`JsonDeliveryBuild.lean` states the builder's contract in semantic records and
names two connections to the C as owed.  This module writes both down.

## The producer

`packTokensA` is `tape_flat_walk.c`'s delivery write: a separator-free token
record `tag + start * 16 + stop * 2^34`, a carried number's two words (the low
sixty payload bits under the tag, the high four under the source start, which is
the refusal offset for an infinity), and an escaped string's arena span.
`arenaOfTokens` is the arena, each escaped body's decoded bytes in token order,
and `decodeDelivery` reads the words back.  `decodeDelivery_pack` is the
refinement: on a token list whose spans fit the records' 30-bit fields, the
words decode to exactly `encTokens doc toks` — the carried `Int` and
`Binary64`, the arena slice `expandBody` wrote, the token spans, and the
`hasBackslash` source/arena choice.

## The builder

`deliver_value_fast` builds the object `buildVal` (`JsonDeliveryBuild.lean`)
states, over the record stream the producer writes; `buildVal_of_decode`
substitutes the producer's stream for the semantic one.  `pd_memo_key` is
`PdMemo`: the 64-slot, linear-probe table with its hit, insert and full-chain
arms, the one-character CPython-cache bypass in front of it, and the membership
a hit has in the coarse `KeyMemo` model.

## What is proved, what is pinned, and what stays open

Proved: the word packing and decoding round-trip to `encTokens`
(`decodeDelivery_pack`), so the producer model emits exactly the reference
tokens' records; the two's-complement int64 and IEEE binary64 payload
round-trips; the three table arms; the insert-then-hold sharing; the
one-character bypass; the full-chain loss of sharing; and a hit's membership in
the coarse memo.

Pinned, not proved: that the shipped C writes `packTokensA`'s words and
`arenaOfTokens`'s bytes, and that `deliver_value_fast` builds `buildVal`'s
object.  `capture-delivery.sh` compiles the shipped entry and builder with
`PDJSON_DUMP_DELIVER` and prints the words, the arena and a canonical rendering
of the built object; `capture-delivery.txt` is that output,
`delivery-fixture.json` its document, and the `#guard`s below compare the model
to it.  The comparison is a snapshot, not a live one: the words, the arena, the
rendered object and the key-identity booleans are copied from the capture, so a
change to the shipped C or to the compiled evaluator does not fail a guard until
`capture-delivery.sh` is re-run and the copies refreshed; a change to this
module's model fails them at once.  The C is the capture's producer; no
semantics of the C is formalised here.

Open, with its boundary named:

* the fixture is an instance, not a quantification: the general equality of the
  shipped word emission to `packTokensA` is the C code's, not this file's;
* the C builder is pinned at the captured stream only: `deliver_value_fast`'s
  object-graph construction, its `PyUnicode`/`PyLong`/`PyDict` calls, its
  `TAPE_MAX_DEPTH` refusal and its span-validation refusals are not modelled;
  `buildVal`'s `fuel` is the depth the caller supplies, and the fixture stays
  inside every bound;
* the one-character bypass's identity is CPython's cached object (`charKey`),
  an observation of CPython rather than a fact about this tree;
* `expandBody`'s equality with the shipped decoder is the certified expander's
  statement, and reading an arena body as code points is the consumer's string
  read (`EscapedBodyRead` in `JsonDeliveryBuild.lean`); the fixture pins one
  instance of each;
* the table's no-duplicate property — which would read a hit through the coarse
  model's first-match `lookup` — is not proved; the coarse model is reached by
  membership (`probe_hit_mem`), and the table's sharing clauses are proved
  directly;
* the reference read is the compiled evaluator's on the fixture, not a kernel
  reduction of `parseBytes`; the `#guard`s are the observation.
-/
import LeanLLVM.JSON.Refinement.JsonDeliveryBuild

set_option autoImplicit false
set_option maxRecDepth 8000

namespace LeanLLVM.Refinement

open LeanLLVM.JSON

def recTagOf (w : Nat) : Nat := w % 2 ^ 4
def recStartOf (w : Nat) : Nat := w / 2 ^ 4 % 2 ^ 30
def recStopOf (w : Nat) : Nat := w / 2 ^ 34 % 2 ^ 30
def recNat (tag start stop : Nat) : Nat := tag + start * 2 ^ 4 + stop * 2 ^ 34

theorem recNat_tag {tag start stop : Nat} (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30)
    (he : stop < 2 ^ 30) : recTagOf (recNat tag start stop) = tag := by
  unfold recTagOf recNat
  have h : tag + start * 2 ^ 4 + stop * 2 ^ 34 =
      tag + 2 ^ 4 * (start + stop * 2 ^ 30) := by omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem recNat_start {tag start stop : Nat} (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30)
    (he : stop < 2 ^ 30) : recStartOf (recNat tag start stop) = start := by
  unfold recStartOf recNat
  have h : tag + start * 2 ^ 4 + stop * 2 ^ 34 =
      tag + 2 ^ 4 * (start + stop * 2 ^ 30) := by omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 4),
    Nat.div_eq_of_lt ht, Nat.zero_add]
  have h2 : start + stop * 2 ^ 30 = start + 2 ^ 30 * stop := by omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

theorem recNat_stop {tag start stop : Nat} (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30)
    (he : stop < 2 ^ 30) : recStopOf (recNat tag start stop) = stop := by
  unfold recStopOf recNat
  have h : tag + start * 2 ^ 4 + stop * 2 ^ 34 =
      (tag + start * 2 ^ 4) + 2 ^ 34 * stop := by omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 34),
    Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mod_eq_of_lt he]

def numWord0 (tag payload : Nat) : Nat := tag + 2 ^ 4 * (payload % 2 ^ 60)
def numWord1 (payload src : Nat) : Nat := payload / 2 ^ 60 + 2 ^ 4 * src
def numPayload (w0 w1 : Nat) : Nat :=
  (w0 / 2 ^ 4) % 2 ^ 60 + (w1 % 2 ^ 4) * 2 ^ 60

theorem numWord0_div {tag payload : Nat} (ht : tag < 2 ^ 4) :
    numWord0 tag payload / 2 ^ 4 = payload % 2 ^ 60 := by
  unfold numWord0
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 4),
    Nat.div_eq_of_lt ht, Nat.zero_add]

theorem numWord0_mod {tag payload : Nat} (ht : tag < 2 ^ 4) :
    numWord0 tag payload % 2 ^ 4 = tag := by
  unfold numWord0
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem numWord1_mod {payload src : Nat} :
    numWord1 payload src % 2 ^ 4 = payload / 2 ^ 60 % 2 ^ 4 := by
  unfold numWord1
  rw [Nat.add_mul_mod_self_left]

theorem numWord1_div {payload src : Nat} (h : payload / 2 ^ 60 < 2 ^ 4) :
    numWord1 payload src / 2 ^ 4 = src := by
  unfold numWord1
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 4),
    Nat.div_eq_of_lt h, Nat.zero_add]

theorem numPayload_numWords {tag payload src : Nat} (ht : tag < 2 ^ 4)
    (hp : payload < 2 ^ 64) (hs : src < 2 ^ 60) :
    numPayload (numWord0 tag payload) (numWord1 payload src) = payload := by
  unfold numPayload
  rw [numWord0_div ht, numWord1_mod]
  have hhigh : payload / 2 ^ 60 < 2 ^ 4 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 60)]
    have : 2 ^ 4 * 2 ^ 60 = 2 ^ 64 := by decide
    omega
  rw [Nat.mod_eq_of_lt hhigh]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt payload (by decide : 0 < 2 ^ 60))]
  exact Nat.mod_add_div' payload (2 ^ 60)

theorem numWord1_src {payload src : Nat} (hp : payload < 2 ^ 64) (hs : src < 2 ^ 60) :
    numWord1 payload src / 2 ^ 4 = src := by
  apply numWord1_div
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 60)]
  have : 2 ^ 4 * 2 ^ 60 = 2 ^ 64 := by decide
  omega

/-! ### The payloads: two's-complement int64 and the binary64 bit pattern -/

/-- The two's-complement 64-bit word of an integer. -/
def twoComp (z : Int) : Nat := if 0 ≤ z then z.toNat else (z + 2 ^ 64).toNat

/-- The integer a two's-complement 64-bit word denotes. -/
def ofTwoComp (n : Nat) : Int := if n < 2 ^ 63 then (n : Int) else (n : Int) - 2 ^ 64

theorem twoComp_lt {z : Int} (h : isInt64 z = true) : twoComp z < 2 ^ 64 := by
  unfold isInt64 at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hlo, hhi⟩ := h
  unfold twoComp
  by_cases h0 : 0 ≤ z
  · rw [if_pos h0]
    have hz : (z.toNat : Int) = z := Int.toNat_of_nonneg h0
    omega
  · rw [if_neg h0]
    have hz : ((z + 2 ^ 64).toNat : Int) = z + 2 ^ 64 :=
      Int.toNat_of_nonneg (by omega)
    omega

theorem ofTwoComp_twoComp {z : Int} (h : isInt64 z = true) : ofTwoComp (twoComp z) = z := by
  unfold isInt64 at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hlo, hhi⟩ := h
  unfold ofTwoComp twoComp
  by_cases h0 : 0 ≤ z
  · rw [if_pos h0, if_pos]
    · exact Int.toNat_of_nonneg h0
    · have hz : (z.toNat : Int) = z := Int.toNat_of_nonneg h0
      omega
  · rw [if_neg h0, if_neg]
    · have hz : ((z + 2 ^ 64).toNat : Int) = z + 2 ^ 64 :=
        Int.toNat_of_nonneg (by omega)
      omega
    · have hz : ((z + 2 ^ 64).toNat : Int) = z + 2 ^ 64 :=
        Int.toNat_of_nonneg (by omega)
      omega

/-! ### Binary64 -/

namespace Binary64

def magOfBits (t : Nat) : Binary64 :=
  let e := t / 2 ^ 52
  let m := t % 2 ^ 52
  if e = 2047 then .inf false else .fin false e (if e = 0 then m else m + 2 ^ 52)

def ofBits (b : Nat) : Binary64 :=
  if 2 ^ 63 ≤ b then
    match magOfBits (b - 2 ^ 63) with
    | .inf _ => .inf true
    | .fin _ e m => .fin true e m
  else magOfBits b

theorem toBits_inf_false : Binary64.toBits (.inf false) = 0x7FF0000000000000 := by decide

theorem toBits_inf_true :
    Binary64.toBits (.inf true) = 2 ^ 63 + 0x7FF0000000000000 := by decide

theorem toBits_fin_false (E m : Nat) :
    Binary64.toBits (.fin false E m) = E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52) := by
  unfold Binary64.toBits
  simp

theorem toBits_fin_true (E m : Nat) :
    Binary64.toBits (.fin true E m) =
      2 ^ 63 + (E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52)) := by
  unfold Binary64.toBits
  simp
  omega

theorem magOfBits_fin {E m : Nat} (hE : E < 2047) (hm : m < 2 ^ 53)
    (hzero : E = 0 → m < 2 ^ 52) (hpos : 1 ≤ E → 2 ^ 52 ≤ m) :
    magOfBits (E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52)) =
      .fin false E m := by
  unfold magOfBits
  dsimp only
  by_cases h0 : E = 0
  · subst h0
    have hm' : m < 2 ^ 52 := hzero rfl
    have ht : 0 * 2 ^ 52 + (if (0 : Nat) = 0 then m else m - 2 ^ 52) = m := by simp
    rw [ht, Nat.div_eq_of_lt hm', Nat.mod_eq_of_lt hm']
    simp
  · have he1 : 1 ≤ E := by omega
    have hm52 : 2 ^ 52 ≤ m := hpos he1
    have hsub : m - 2 ^ 52 < 2 ^ 52 := by omega
    rw [if_neg h0]
    have hsplit : E * 2 ^ 52 + (m - 2 ^ 52) = (m - 2 ^ 52) + 2 ^ 52 * E := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 52),
      Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hsub, Nat.mod_eq_of_lt hsub,
      Nat.zero_add]
    have hme : m - 2 ^ 52 + 2 ^ 52 = m := by omega
    rw [if_neg (by omega : ¬ E = 2047), if_neg h0, hme]

theorem ofBits_lt {b : Nat} (hb : b < 2 ^ 63) : ofBits b = magOfBits b := by
  unfold ofBits
  rw [if_neg (by omega)]

theorem ofBits_ge {b : Nat} (hb : 2 ^ 63 ≤ b) :
    ofBits b = (match magOfBits (b - 2 ^ 63) with
      | .inf _ => .inf true
      | .fin _ e m => .fin true e m) := by
  unfold ofBits
  rw [if_pos hb]

theorem ofBits_fin_false {E m : Nat} (hE : E < 2047) (hm : m < 2 ^ 53)
    (hzero : E = 0 → m < 2 ^ 52) (hpos : 1 ≤ E → 2 ^ 52 ≤ m)
    (ht : E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52) < 2 ^ 63) :
    ofBits (E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52)) = .fin false E m :=
  (ofBits_lt ht).trans (magOfBits_fin hE hm hzero hpos)

theorem ofBits_fin_true {E m : Nat} (hE : E < 2047) (hm : m < 2 ^ 53)
    (hzero : E = 0 → m < 2 ^ 52) (hpos : 1 ≤ E → 2 ^ 52 ≤ m)
    (ht : E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52) < 2 ^ 63) :
    ofBits (2 ^ 63 + (E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52))) =
      .fin true E m := by
  rw [ofBits_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    show magOfBits (E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52)) =
      Binary64.fin false E m from magOfBits_fin hE hm hzero hpos]

theorem toBits_lt_of_isCode {d : Binary64} (h : d.IsCode) : d.toBits < 2 ^ 64 := by
  have h2047 : (2047 : Nat) * 2 ^ 52 < 2 ^ 63 := by decide
  have hinf : 0x7FF0000000000000 = 2047 * 2 ^ 52 := by decide
  cases d with
  | inf neg =>
      cases neg
      · rw [toBits_inf_false, hinf]; omega
      · rw [toBits_inf_true, hinf]; omega
  | fin neg E m =>
      unfold Binary64.IsCode at h
      rcases h with ⟨hE, hm⟩ | ⟨hE1, hE2, hm1, hm2⟩
      · subst hE
        cases neg
        · rw [toBits_fin_false]
          have ht : 0 * 2 ^ 52 + (if (0 : Nat) = 0 then m else m - 2 ^ 52) = m := by simp
          rw [ht]
          omega
        · rw [toBits_fin_true]
          have ht : 0 * 2 ^ 52 + (if (0 : Nat) = 0 then m else m - 2 ^ 52) = m := by simp
          rw [ht]
          omega
      · have hE0 : ¬ E = 0 := by omega
        cases neg
        · rw [toBits_fin_false, if_neg hE0]; omega
        · rw [toBits_fin_true, if_neg hE0]; omega

theorem ofBits_toBits {d : Binary64} (h : d.IsCode) : ofBits d.toBits = d := by
  cases d with
  | inf neg =>
      cases neg
      · rw [toBits_inf_false]
        decide
      · rw [toBits_inf_true]
        decide
  | fin neg E m =>
      unfold Binary64.IsCode at h
      rcases h with ⟨hE, hm⟩ | ⟨hE1, hE2, hm1, hm2⟩
      · subst hE
        have hm52 : m < 2 ^ 52 := hm
        have ht : 0 * 2 ^ 52 + (if (0 : Nat) = 0 then m else m - 2 ^ 52) < 2 ^ 63 := by
          have h : 0 * 2 ^ 52 + (if (0 : Nat) = 0 then m else m - 2 ^ 52) = m := by simp
          rw [h]
          omega
        cases neg
        · rw [toBits_fin_false]
          exact ofBits_fin_false (by decide) (by omega) (fun _ => hm52) (fun h1 => by omega) ht
        · rw [toBits_fin_true]
          exact ofBits_fin_true (by decide) (by omega) (fun _ => hm52) (fun h1 => by omega) ht
      · have hElt : E < 2047 := by omega
        have hE0 : ¬ E = 0 := by omega
        have h2047 : (2047 : Nat) * 2 ^ 52 < 2 ^ 63 := by decide
        have ht : E * 2 ^ 52 + (if E = 0 then m else m - 2 ^ 52) < 2 ^ 63 := by
          rw [if_neg hE0]; omega
        cases neg
        · rw [toBits_fin_false]
          exact ofBits_fin_false hElt (by omega) (fun h0 => by omega) (fun _ => hm1) ht
        · rw [toBits_fin_true]
          exact ofBits_fin_true hElt (by omega) (fun h0 => by omega) (fun _ => hm1) ht

end Binary64
/-! ### Packing the token stream -/

/-- The delivery writer over a token list: the words it emits and the arena
cursor after them.  `aoff` is the arena offset the last escaped body ended at. -/
def packTokensA (doc : Bytes) (aoff : Nat) : List Token → List Nat × Nat
  | [] => ([], aoff)
  | tok :: rest =>
      match tok with
      | .punct .openBracket s =>
          let p := packTokensA doc aoff rest
          (recNat 0 s.start s.stop :: p.1, p.2)
      | .punct .closeBracket s =>
          let p := packTokensA doc aoff rest
          (recNat 1 s.start s.stop :: p.1, p.2)
      | .punct .openBrace s =>
          let p := packTokensA doc aoff rest
          (recNat 2 s.start s.stop :: p.1, p.2)
      | .punct .closeBrace s =>
          let p := packTokensA doc aoff rest
          (recNat 3 s.start s.stop :: p.1, p.2)
      | .punct .comma _ => packTokensA doc aoff rest
      | .punct .colon _ => packTokensA doc aoff rest
      | .null s =>
          let p := packTokensA doc aoff rest
          (recNat 6 s.start s.stop :: p.1, p.2)
      | .bool true s =>
          let p := packTokensA doc aoff rest
          (recNat 7 s.start s.stop :: p.1, p.2)
      | .bool false s =>
          let p := packTokensA doc aoff rest
          (recNat 8 s.start s.stop :: p.1, p.2)
      | .number s =>
          let lex := spanOf doc s.start s.stop
          if isFloatLexeme lex then
            let payload := (floatOfLexeme lex).toBits
            let p := packTokensA doc aoff rest
            (numWord0 13 payload :: numWord1 payload s.start :: p.1, p.2)
          else
            let z := intOfLexeme lex
            if isInt64 z then
              let payload := twoComp z
              let p := packTokensA doc aoff rest
              (numWord0 9 payload :: numWord1 payload s.start :: p.1, p.2)
            else
              let p := packTokensA doc aoff rest
              (recNat 11 s.start s.stop :: p.1, p.2)
      | .string s =>
          let body := bodyOf doc s
          if hasBackslash body then
            let bytes := expandBody body
            let p := packTokensA doc (aoff + bytes.length) rest
            (recNat 12 aoff (aoff + bytes.length) :: p.1, p.2)
          else
            let p := packTokensA doc aoff rest
            (recNat 10 s.start s.stop :: p.1, p.2)

/-- The arena the delivery walk writes: each escaped body's decoded bytes, in
token order. -/
def arenaOfTokens (doc : Bytes) : List Token → List UInt8
  | [] => []
  | tok :: rest =>
      match tok with
      | .string s =>
          (if hasBackslash (bodyOf doc s) then expandBody (bodyOf doc s) else []) ++
            arenaOfTokens doc rest
      | _ => arenaOfTokens doc rest

/-- Decode delivery words into the semantic records.  A carried number consumes
its second word; an arena string reads its bytes out of the arena. -/
def decodeDelivery (arena : List UInt8) : List Nat → Option (List Rec)
  | [] => some []
  | w :: ws =>
      match recTagOf w with
      | 0 => (decodeDelivery arena ws).map (fun rs => .obracket :: rs)
      | 1 => (decodeDelivery arena ws).map (fun rs => .cbracket :: rs)
      | 2 => (decodeDelivery arena ws).map (fun rs => .obrace :: rs)
      | 3 => (decodeDelivery arena ws).map (fun rs => .cbrace :: rs)
      | 6 => (decodeDelivery arena ws).map (fun rs => .nullR :: rs)
      | 7 => (decodeDelivery arena ws).map (fun rs => .trueR :: rs)
      | 8 => (decodeDelivery arena ws).map (fun rs => .falseR :: rs)
      | 9 =>
          match ws with
          | [] => none
          | w1 :: ws' =>
              (decodeDelivery arena ws').map
                (fun rs => .intR (ofTwoComp (numPayload w w1)) (w1 / 2 ^ 4) :: rs)
      | 11 =>
          (decodeDelivery arena ws).map
            (fun rs => .bigintR (recStartOf w) (recStopOf w) :: rs)
      | 10 =>
          (decodeDelivery arena ws).map
            (fun rs => .sourceStr (recStartOf w) (recStopOf w) :: rs)
      | 12 =>
          (decodeDelivery arena ws).map
            (fun rs => .arenaStr ((arena.drop (recStartOf w)).take
              (recStopOf w - recStartOf w)) :: rs)
      | 13 =>
          match ws with
          | [] => none
          | w1 :: ws' =>
              (decodeDelivery arena ws').map
                (fun rs => .floatR (Binary64.ofBits (numPayload w w1)) (w1 / 2 ^ 4) :: rs)
      | _ => none

/-! ### The key table `pd_memo_key` runs

The C's table is 64 slots, linear probing from `hash & 63`, a hit when the
stored hash and the bytes agree, and a fresh unrecorded object when the probe
chain is full.  Before any of that, a body of at most one byte is handed to
CPython's cached one-character object, so the table never sees it.  `PdMemo` is
that table, `PdMemo.key` is `pd_memo_key`, and `KeyMemo`
(`JsonDeliveryBuild.lean`) is the sharing contract it implements. -/

/-- A key table entry: the body's 32-bit hash, its bytes and the object identity. -/
structure PdEntry where
  hash : Nat
  name : List UInt8
  id : KeyId
deriving DecidableEq, Repr

/-- The builder's per-build 64-slot table.  `next` is the model's identity
counter; the C hands out pointers, and only the equality of two identities is
observable. -/
structure PdMemo where
  slots : List (Option PdEntry)
  next : KeyId
deriving Repr

/-- FNV-1a, the `pd_key_hash` the C uses. -/
def fnv1a (h : Nat) : List UInt8 → Nat
  | [] => h
  | b :: bs => fnv1a ((h ^^^ b.toNat) * 16777619 % 2 ^ 32) bs

/-- The probe start of a name. -/
def pdHash (k : List UInt8) : Nat := fnv1a 2166136261 k

/-- The three probe outcomes: a hit, the first empty slot, or a full chain. -/
inductive Probe where
  | hit (i : Nat) (e : PdEntry)
  | empty (i : Nat)
  | full
deriving DecidableEq, Repr

/-- Walk up to `fuel` slots from `i`, as `pd_memo_key`'s loop does.  A slot holds
an entry (`some (some e)`), is empty (`some none`), or is outside the table
(`none`, which the C's zeroed array makes empty too). -/
def probeGo (slots : List (Option PdEntry)) (h : Nat) (name : List UInt8)
    (i : Nat) : Nat → Probe
  | 0 => .full
  | fuel + 1 =>
      match slots[i % 64]? with
      | none => .empty (i % 64)
      | some none => .empty (i % 64)
      | some (some e) =>
          if e.hash = h ∧ e.name = name then .hit (i % 64) e
          else probeGo slots h name (i + 1) fuel

/-- The memo's probe of a name, with the C's 64-slot bound. -/
def PdMemo.probe (m : PdMemo) (k : List UInt8) : Probe :=
  probeGo m.slots (pdHash k) k (pdHash k % 64) 64

/-- Insert a name's object into the table, or reuse the object already there. -/
def PdMemo.keyTable (m : PdMemo) (k : List UInt8) : KeyId × PdMemo :=
  match probeGo m.slots (pdHash k) k (pdHash k % 64) 64 with
  | .hit _ e => (e.id, m)
  | .empty i =>
      (m.next, { slots := m.slots.set i (some ⟨pdHash k, k, m.next⟩), next := m.next + 1 })
  | .full => (m.next, { m with next := m.next + 1 })

/-- The one-character bypass's identity: CPython's cached object for the byte's
Latin-1 code point.  The C's `n <= 1` arm builds the object outside the table,
and CPython returns the same cached object for the same byte. -/
def charKey (k : List UInt8) : KeyId :=
  match k with
  | [b] => 2 ^ 40 + b.toNat
  | _ => 2 ^ 41

/-- `pd_memo_key`: the one-character bypass, else the table. -/
def PdMemo.key (m : PdMemo) (k : List UInt8) : KeyId × PdMemo :=
  if k.length ≤ 1 then (charKey k, m) else m.keyTable k

/-- **The hit path is the memo's.**  A name the table holds returns its stored
object and leaves the table unchanged. -/
theorem keyTable_hit {m : PdMemo} {k : List UInt8} {i : Nat} {e : PdEntry}
    (hp : m.probe k = .hit i e) :
    (m.keyTable k).1 = e.id ∧ (m.keyTable k).2 = m := by
  unfold PdMemo.keyTable PdMemo.probe at *
  rw [hp]
  exact ⟨rfl, rfl⟩

/-- **A held name keeps its object.**  With the table unchanged, the same probe
reads the same hit, which is the identity sharing `pd_memo_key` produces. -/
theorem keyTable_hit_stable {m : PdMemo} {k : List UInt8} {i : Nat} {e : PdEntry}
    (hp : m.probe k = .hit i e) : (m.keyTable k).2.probe k = .hit i e := by
  rw [(keyTable_hit hp).2]
  exact hp

/-- **The insert path is the memo's.**  The first empty slot receives the name
and the next identity, and the table's counter advances. -/
theorem keyTable_empty {m : PdMemo} {k : List UInt8} {i : Nat}
    (hp : m.probe k = .empty i) :
    (m.keyTable k).1 = m.next ∧
      (m.keyTable k).2.slots = m.slots.set i (some ⟨pdHash k, k, m.next⟩) ∧
      (m.keyTable k).2.next = m.next + 1 := by
  unfold PdMemo.keyTable PdMemo.probe at *
  rw [hp]
  exact ⟨rfl, rfl, rfl⟩

/-- **The full-chain path is the memo's.**  The name is built without being
recorded, and the counter advances so a later equal name is a fresh object. -/
theorem keyTable_full {m : PdMemo} {k : List UInt8} (hp : m.probe k = .full) :
    (m.keyTable k).1 = m.next ∧ (m.keyTable k).2 = { m with next := m.next + 1 } ∧
      (m.keyTable k).2.slots = m.slots ∧ (m.keyTable k).2.next = m.next + 1 := by
  unfold PdMemo.keyTable PdMemo.probe at *
  rw [hp]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! #### What a probe result tells us about the slots -/

/-- A hit's entry sits at the slot the probe names. -/
theorem probeGo_hit_slot {slots : List (Option PdEntry)} {h : Nat}
    {name : List UInt8} :
    ∀ {j fuel x : Nat} {f : PdEntry},
      probeGo slots h name j (fuel + 1) = .hit x f → slots[x]? = some (some f) := by
  intro j fuel
  induction fuel generalizing j with
  | zero =>
      intro x f hp
      simp only [probeGo] at hp
      cases hs : slots[j % 64]? with
      | none => rw [hs] at hp; cases hp
      | some o =>
          cases o with
          | none => rw [hs] at hp; cases hp
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
                exact hs
              · cases hp
  | succ fuel ih =>
      intro x f hp
      simp only [probeGo] at hp
      cases hs : slots[j % 64]? with
      | none => rw [hs] at hp; cases hp
      | some o =>
          cases o with
          | none => rw [hs] at hp; cases hp
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
                exact hs
              · exact ih hp

/-- An empty result names a slot that is empty, whether the table's array holds
`NULL` or lies past the list's end. -/
theorem probeGo_empty_slot {slots : List (Option PdEntry)} {h : Nat}
    {name : List UInt8} :
    ∀ {j fuel x : Nat}, probeGo slots h name j (fuel + 1) = .empty x →
      (slots[x]?).join = none := by
  intro j fuel
  induction fuel generalizing j with
  | zero =>
      intro x hp
      simp only [probeGo] at hp
      cases hs : slots[j % 64]? with
      | none => rw [hs] at hp; cases hp; rw [hs]; rfl
      | some o =>
          cases o with
          | none => rw [hs] at hp; cases hp; rw [hs]; rfl
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
              · cases hp
  | succ fuel ih =>
      intro x hp
      simp only [probeGo] at hp
      cases hs : slots[j % 64]? with
      | none => rw [hs] at hp; cases hp; rw [hs]; rfl
      | some o =>
          cases o with
          | none => rw [hs] at hp; cases hp; rw [hs]; rfl
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
              · exact ih hp

/-- An empty result names a slot inside the 64-slot table. -/
theorem probeGo_empty_lt {slots : List (Option PdEntry)} {h : Nat}
    {name : List UInt8} :
    ∀ {j fuel x : Nat}, probeGo slots h name j (fuel + 1) = .empty x → x < 64 := by
  intro j fuel
  induction fuel generalizing j with
  | zero =>
      intro x hp
      simp only [probeGo] at hp
      cases hs : slots[j % 64]? with
      | none => rw [hs] at hp; cases hp; exact Nat.mod_lt _ (by decide)
      | some o =>
          cases o with
          | none => rw [hs] at hp; cases hp; exact Nat.mod_lt _ (by decide)
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
              · cases hp
  | succ fuel ih =>
      intro x hp
      simp only [probeGo] at hp
      cases hs : slots[j % 64]? with
      | none => rw [hs] at hp; cases hp; exact Nat.mod_lt _ (by decide)
      | some o =>
          cases o with
          | none => rw [hs] at hp; cases hp; exact Nat.mod_lt _ (by decide)
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
              · exact ih hp

/-- **Inserting at the empty slot makes the same name a hit.**  The walk from
the probe start visits the same occupied slots and finds the inserted entry
where it found the hole. -/
theorem probeGo_insert {slots : List (Option PdEntry)} {h : Nat}
    {name : List UInt8} {id : KeyId} {i : Nat} (hi : i < slots.length) :
    ∀ {j fuel : Nat},
      probeGo slots h name j (fuel + 1) = .empty i →
      probeGo (slots.set i (some ⟨h, name, id⟩)) h name j (fuel + 1) =
        .hit i ⟨h, name, id⟩ := by
  intro j fuel
  induction fuel generalizing j with
  | zero =>
      intro hp
      simp only [probeGo] at hp ⊢
      cases hs : slots[j % 64]? with
      | none =>
          rw [hs] at hp
          cases hp
          rw [List.getElem?_set_self (by simpa using hi)]
          dsimp only
          rw [if_pos ⟨rfl, rfl⟩]
      | some o =>
          cases o with
          | none =>
              rw [hs] at hp
              cases hp
              rw [List.getElem?_set_self (by simpa using hi)]
              dsimp only
              rw [if_pos ⟨rfl, rfl⟩]
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
              · cases hp
  | succ fuel ih =>
      intro hp
      simp only [probeGo] at hp
      cases hs : slots[j % 64]? with
      | none =>
          rw [hs] at hp
          cases hp
          simp only [probeGo]
          rw [List.getElem?_set_self (by simpa using hi)]
          dsimp only
          rw [if_pos ⟨rfl, rfl⟩]
      | some o =>
          cases o with
          | none =>
              rw [hs] at hp
              cases hp
              simp only [probeGo]
              rw [List.getElem?_set_self (by simpa using hi)]
              dsimp only
              rw [if_pos ⟨rfl, rfl⟩]
          | some g =>
              rw [hs] at hp
              dsimp only at hp
              split at hp
              · cases hp
              · rename_i hmiss
                have hempty := probeGo_empty_slot (slots := slots) (h := h) (name := name)
                  (j := j + 1) (fuel := fuel) hp
                have hne : i ≠ j % 64 := by
                  intro heq
                  rw [heq, hs] at hempty
                  cases hempty
                simp only [probeGo]
                rw [List.getElem?_set_ne hne, hs]
                dsimp only
                rw [if_neg hmiss]
                exact ih hp

/-- **An inserted name is held.**  With a 64-slot table, a name that missed is
found by the next probe of the same bytes: the identity the insert handed out is
the identity the next member of that name receives. -/
theorem keyTable_insert_stable {m : PdMemo} {k : List UInt8} {i : Nat}
    (hlen : m.slots.length = 64) (hp : m.probe k = .empty i) :
    (m.keyTable k).2.probe k = .hit i ⟨pdHash k, k, m.next⟩ := by
  have hp' : probeGo m.slots (pdHash k) k (pdHash k % 64) 64 = .empty i := hp
  have hlt : i < m.slots.length := by
    have h64 := probeGo_empty_lt (slots := m.slots) (h := pdHash k) (name := k)
      (j := pdHash k % 64) (fuel := 63) hp'
    rw [hlen]
    exact h64
  have hgoal : (m.keyTable k).2.probe k =
      probeGo (m.slots.set i (some ⟨pdHash k, k, m.next⟩)) (pdHash k) k
        (pdHash k % 64) 64 := by
    simp only [PdMemo.keyTable, PdMemo.probe, hp']
  rw [hgoal]
  exact probeGo_insert (slots := m.slots) (h := pdHash k) (name := k)
    (id := m.next) hlt (j := pdHash k % 64) (fuel := 63) hp'

/-! #### The bypass, the table's two kinds of identity, and the coarse memo -/

/-- The one-character bypass leaves the table alone and hands out the cached
identity. -/
theorem key_char_bypass {m : PdMemo} {k : List UInt8} (h : k.length ≤ 1) :
    (m.key k).1 = charKey k ∧ (m.key k).2 = m := by
  unfold PdMemo.key
  rw [if_pos h]
  exact ⟨rfl, rfl⟩

/-- Two members of the same one-byte name share the key object even when the
table is full: the identity is CPython's cache, not the table's. -/
theorem key_char_shared {m : PdMemo} {k : List UInt8} (h : k.length ≤ 1) :
    (m.key k).1 = ((m.key k).2.key k).1 := by
  rw [(key_char_bypass h).1, (key_char_bypass h).2, (key_char_bypass h).1]

/-- A name of two bytes or more takes the table's path. -/
theorem key_eq_table {m : PdMemo} {k : List UInt8} (hn : 2 ≤ k.length) :
    m.key k = m.keyTable k := by
  unfold PdMemo.key
  rw [if_neg (by omega)]

/-- A hit returns the stored identity. -/
theorem key_table_hit {m : PdMemo} {k : List UInt8} {i : Nat} {e : PdEntry}
    (hn : 2 ≤ k.length) (hp : m.probe k = .hit i e) :
    (m.key k).1 = e.id ∧ (m.key k).2 = m := by
  rw [key_eq_table hn]
  exact keyTable_hit hp

/-- **The sharing clause.**  After a miss the name is held, so the next member
of the same name receives the identity the miss handed out. -/
theorem key_insert_shares_tab {m : PdMemo} {k : List UInt8} {i : Nat}
    (hlen : m.slots.length = 64) (hp : m.probe k = .empty i) :
    ((m.keyTable k).2.keyTable k).1 = (m.keyTable k).1 := by
  rw [(keyTable_hit (keyTable_insert_stable hlen hp)).1, (keyTable_empty hp).1]

/-- The same clause at `pd_memo_key`, with the bypass out of the way. -/
theorem key_insert_shares {m : PdMemo} {k : List UInt8} {i : Nat}
    (hn : 2 ≤ k.length) (hlen : m.slots.length = 64) (hp : m.probe k = .empty i) :
    ((m.key k).2.key k).1 = (m.key k).1 := by
  simp only [key_eq_table hn]
  exact key_insert_shares_tab hlen hp

/-- **The full-chain fallback.**  A name first seen after the table is full is
built without being recorded, and a later equal name is built again. -/
theorem key_full_fresh {m : PdMemo} {k : List UInt8} (hn : 2 ≤ k.length)
    (hp : m.probe k = .full) : (m.key k).1 ≠ ((m.key k).2.key k).1 := by
  have hfull := keyTable_full hp
  have hfull' : (m.keyTable k).2.probe k = .full := by
    rw [hfull.2.1]
    exact hp
  have h1 : (m.keyTable k).1 = m.next := hfull.1
  have h2 : ((m.keyTable k).2.keyTable k).1 = m.next + 1 :=
    ((keyTable_full hfull').1).trans hfull.2.2.2
  simp only [key_eq_table hn]
  rw [h1, h2]
  exact Nat.ne_of_lt (Nat.lt_succ_self m.next)

/-- The table seen as the byte-keyed memo: its recorded entries. -/
def PdMemo.toKeyMemo (m : PdMemo) : KeyMemo where
  entries := m.slots.filterMap (fun o => o.map (fun e => (e.name, e.id)))
  next := m.next

/-- A hit's entry is one of the coarse memo's recorded names. -/
theorem probe_hit_mem {m : PdMemo} {k : List UInt8} {i : Nat} {e : PdEntry}
    (hp : m.probe k = .hit i e) : (e.name, e.id) ∈ m.toKeyMemo.entries := by
  have hslot := probeGo_hit_slot (slots := m.slots) (h := pdHash k) (name := k)
    (j := pdHash k % 64) (fuel := 63) hp
  unfold PdMemo.toKeyMemo
  rw [List.mem_filterMap]
  exact ⟨some e, List.mem_of_getElem? hslot, rfl⟩

/-! ### The words decode to the producer's records -/

/-- A token's source span. -/
def tokSpan : Token → Span
  | .punct _ s => s
  | .null s => s
  | .bool _ s => s
  | .number s => s
  | .string s => s

/-! The writer's one-token steps, as first projections: each is the definitional
unfolding of `packTokensA` at a constructor. -/

theorem packTokensA_nil (doc : Bytes) (aoff : Nat) :
    packTokensA doc aoff [] = ([], aoff) := rfl

theorem packTokensA_openBracket (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) :
    (packTokensA doc aoff (.punct .openBracket s :: rest)).1 =
      recNat 0 s.start s.stop :: (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_closeBracket (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) :
    (packTokensA doc aoff (.punct .closeBracket s :: rest)).1 =
      recNat 1 s.start s.stop :: (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_openBrace (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) :
    (packTokensA doc aoff (.punct .openBrace s :: rest)).1 =
      recNat 2 s.start s.stop :: (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_closeBrace (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) :
    (packTokensA doc aoff (.punct .closeBrace s :: rest)).1 =
      recNat 3 s.start s.stop :: (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_comma (doc : Bytes) (aoff : Nat) (s : Span) (rest : List Token) :
    (packTokensA doc aoff (.punct .comma s :: rest)).1 =
      (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_colon (doc : Bytes) (aoff : Nat) (s : Span) (rest : List Token) :
    (packTokensA doc aoff (.punct .colon s :: rest)).1 =
      (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_null (doc : Bytes) (aoff : Nat) (s : Span) (rest : List Token) :
    (packTokensA doc aoff (.null s :: rest)).1 =
      recNat 6 s.start s.stop :: (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_true (doc : Bytes) (aoff : Nat) (s : Span) (rest : List Token) :
    (packTokensA doc aoff (.bool true s :: rest)).1 =
      recNat 7 s.start s.stop :: (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_false (doc : Bytes) (aoff : Nat) (s : Span) (rest : List Token) :
    (packTokensA doc aoff (.bool false s :: rest)).1 =
      recNat 8 s.start s.stop :: (packTokensA doc aoff rest).1 := rfl

theorem packTokensA_number_float (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) (hf : isFloatLexeme (spanOf doc s.start s.stop) = true) :
    (packTokensA doc aoff (.number s :: rest)).1 =
      numWord0 13 (floatOfLexeme (spanOf doc s.start s.stop)).toBits ::
        numWord1 (floatOfLexeme (spanOf doc s.start s.stop)).toBits s.start ::
          (packTokensA doc aoff rest).1 := by
  simp [packTokensA, hf]

theorem packTokensA_number_int (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) (hf : isFloatLexeme (spanOf doc s.start s.stop) = false)
    (hi : isInt64 (intOfLexeme (spanOf doc s.start s.stop)) = true) :
    (packTokensA doc aoff (.number s :: rest)).1 =
      numWord0 9 (twoComp (intOfLexeme (spanOf doc s.start s.stop))) ::
        numWord1 (twoComp (intOfLexeme (spanOf doc s.start s.stop))) s.start ::
          (packTokensA doc aoff rest).1 := by
  simp [packTokensA, hf, hi]

theorem packTokensA_number_bigint (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) (hf : isFloatLexeme (spanOf doc s.start s.stop) = false)
    (hi : isInt64 (intOfLexeme (spanOf doc s.start s.stop)) = false) :
    (packTokensA doc aoff (.number s :: rest)).1 =
      recNat 11 s.start s.stop :: (packTokensA doc aoff rest).1 := by
  simp [packTokensA, hf, hi]

theorem packTokensA_string_source (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) (hb : hasBackslash (bodyOf doc s) = false) :
    (packTokensA doc aoff (.string s :: rest)).1 =
      recNat 10 s.start s.stop :: (packTokensA doc aoff rest).1 := by
  simp [packTokensA, hb]

theorem packTokensA_string_arena (doc : Bytes) (aoff : Nat) (s : Span)
    (rest : List Token) (hb : hasBackslash (bodyOf doc s) = true) :
    (packTokensA doc aoff (.string s :: rest)).1 =
      recNat 12 aoff (aoff + (expandBody (bodyOf doc s)).length) ::
        (packTokensA doc (aoff + (expandBody (bodyOf doc s)).length) rest).1 := by
  simp [packTokensA, hb]

/-! The reader's one-word steps. -/

theorem decodeDelivery_tag0 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 0) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map (fun rs => Rec.obracket :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag1 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 1) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map (fun rs => Rec.cbracket :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag2 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 2) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map (fun rs => Rec.obrace :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag3 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 3) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map (fun rs => Rec.cbrace :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag6 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 6) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map (fun rs => Rec.nullR :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag7 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 7) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map (fun rs => Rec.trueR :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag8 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 8) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map (fun rs => Rec.falseR :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag9 (ar : List UInt8) (w : Nat) (w1 : Nat) (ws : List Nat)
    (h : recTagOf w = 9) :
    decodeDelivery ar (w :: w1 :: ws) =
      (decodeDelivery ar ws).map
        (fun rs => Rec.intR (ofTwoComp (numPayload w w1)) (w1 / 2 ^ 4) :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag13 (ar : List UInt8) (w : Nat) (w1 : Nat) (ws : List Nat)
    (h : recTagOf w = 13) :
    decodeDelivery ar (w :: w1 :: ws) =
      (decodeDelivery ar ws).map
        (fun rs => Rec.floatR (Binary64.ofBits (numPayload w w1)) (w1 / 2 ^ 4) :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag10 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 10) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map
        (fun rs => Rec.sourceStr (recStartOf w) (recStopOf w) :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag11 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 11) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map
        (fun rs => Rec.bigintR (recStartOf w) (recStopOf w) :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

theorem decodeDelivery_tag12 (ar : List UInt8) (w : Nat) (ws : List Nat)
    (h : recTagOf w = 12) :
    decodeDelivery ar (w :: ws) =
      (decodeDelivery ar ws).map
        (fun rs => Rec.arenaStr ((ar.drop (recStartOf w)).take
          (recStopOf w - recStartOf w)) :: rs) := by
  conv_lhs => unfold decodeDelivery
  rw [h]
  rfl

/-! ### The decode theorem -/

/-- The float a lexeme denotes is a code of the format, so its bits are a
64-bit word and `ofBits` reads them back. -/
theorem floatOfLexeme_isCode (lex : Bytes) : (floatOfLexeme lex).IsCode := by
  unfold floatOfLexeme
  split
  · exact strtodSpec_isCode _
  · simp [Binary64.IsCode]

/-- **The producer's words read back to its records.**  For a token list whose
spans fit the two-word record's 30-bit fields and whose arena fits the same
bound, `decodeDelivery` over `packTokensA`'s words and `arenaOfTokens`'s bytes is
`encTokens`: the carried payloads, the arena slices, the token spans, and the
source/arena choice that `hasBackslash` makes.  `aoff` is the arena cursor the
walk has already written; `ar` is a byte list whose suffix from `aoff` is the
arena. -/
theorem decodeDelivery_pack_go (doc : Bytes) (toks : List Token) :
    ∀ (ar : List UInt8) (aoff : Nat),
      (∀ tok ∈ toks, (tokSpan tok).start < 2 ^ 30 ∧ (tokSpan tok).stop < 2 ^ 30) →
      ar.drop aoff = arenaOfTokens doc toks →
      aoff + (arenaOfTokens doc toks).length < 2 ^ 30 →
      decodeDelivery ar (packTokensA doc aoff toks).1 = some (encTokens doc toks) := by
  induction toks with
  | nil =>
      intro ar aoff _ _ _
      simp only [packTokensA_nil, decodeDelivery, encTokens]
  | cons tok rest ih =>
      intro ar aoff hspan har hbnd
      have hspan' : ∀ t ∈ rest, (tokSpan t).start < 2 ^ 30 ∧ (tokSpan t).stop < 2 ^ 30 :=
        fun t ht => hspan t (List.mem_cons_of_mem tok ht)
      have hhead : (tokSpan tok).start < 2 ^ 30 ∧ (tokSpan tok).stop < 2 ^ 30 :=
        hspan tok List.mem_cons_self
      cases tok with
      | null s =>
          obtain ⟨h1, h2⟩ := hhead
          have har' : ar.drop aoff = arenaOfTokens doc rest := by
            simpa [arenaOfTokens] using har
          have hb' : aoff + (arenaOfTokens doc rest).length < 2 ^ 30 := by
            have h := hbnd; simpa [arenaOfTokens] using h
          rw [packTokensA_null,
            decodeDelivery_tag6 ar _ _
              (recNat_tag (tag := 6) (start := s.start) (stop := s.stop)
                (by decide) h1 h2),
            ih ar aoff hspan' har' hb']
          rfl
      | bool b s =>
          obtain ⟨h1, h2⟩ := hhead
          have har' : ar.drop aoff = arenaOfTokens doc rest := by
            simpa [arenaOfTokens] using har
          have hb' : aoff + (arenaOfTokens doc rest).length < 2 ^ 30 := by
            have h := hbnd; simpa [arenaOfTokens] using h
          cases b
          · rw [packTokensA_false,
              decodeDelivery_tag8 ar _ _
                (recNat_tag (tag := 8) (start := s.start) (stop := s.stop)
                  (by decide) h1 h2),
              ih ar aoff hspan' har' hb']
            rfl
          · rw [packTokensA_true,
              decodeDelivery_tag7 ar _ _
                (recNat_tag (tag := 7) (start := s.start) (stop := s.stop)
                  (by decide) h1 h2),
              ih ar aoff hspan' har' hb']
            rfl
      | number s =>
          obtain ⟨h1, h2⟩ := hhead
          have har' : ar.drop aoff = arenaOfTokens doc rest := by
            simpa [arenaOfTokens] using har
          have hb' : aoff + (arenaOfTokens doc rest).length < 2 ^ 30 := by
            have h := hbnd; simpa [arenaOfTokens] using h
          cases hf : isFloatLexeme (spanOf doc s.start s.stop) with
          | true =>
              have hbits : (floatOfLexeme (spanOf doc s.start s.stop)).toBits < 2 ^ 64 :=
                Binary64.toBits_lt_of_isCode (floatOfLexeme_isCode _)
              have h1' : s.start < 2 ^ 30 := h1
              have hsrc : s.start < 2 ^ 60 := by omega
              have hent : encTokens doc (.number s :: rest) =
                  Rec.floatR (floatOfLexeme (spanOf doc s.start s.stop)) s.start ::
                    encTokens doc rest := by
                simp [encTokens, numberRec, hf]
              rw [packTokensA_number_float doc aoff s rest hf,
                decodeDelivery_tag13 ar _ _ _
                  (numWord0_mod (tag := 13) (payload := (floatOfLexeme (spanOf doc s.start s.stop)).toBits) (by decide)),
                ih ar aoff hspan' har' hb']
              simp only [Option.map_some]
              rw [numPayload_numWords (by decide) hbits hsrc, numWord1_src hbits hsrc,
                Binary64.ofBits_toBits (floatOfLexeme_isCode _), hent]
          | false =>
              cases hi : isInt64 (intOfLexeme (spanOf doc s.start s.stop)) with
              | true =>
                  have hz64 : twoComp (intOfLexeme (spanOf doc s.start s.stop)) < 2 ^ 64 :=
                    twoComp_lt hi
                  have h1' : s.start < 2 ^ 30 := h1
                  have hsrc : s.start < 2 ^ 60 := by omega
                  have hent : encTokens doc (.number s :: rest) =
                      Rec.intR (intOfLexeme (spanOf doc s.start s.stop)) s.start ::
                        encTokens doc rest := by
                    simp [encTokens, numberRec, hf, hi]
                  rw [packTokensA_number_int doc aoff s rest hf hi,
                    decodeDelivery_tag9 ar _ _ _
                      (numWord0_mod (tag := 9) (payload := twoComp (intOfLexeme (spanOf doc s.start s.stop))) (by decide)),
                    ih ar aoff hspan' har' hb']
                  simp only [Option.map_some]
                  rw [numPayload_numWords (by decide) hz64 hsrc, numWord1_src hz64 hsrc,
                    ofTwoComp_twoComp hi, hent]
              | false =>
                  have hent : encTokens doc (.number s :: rest) =
                      Rec.bigintR s.start s.stop :: encTokens doc rest := by
                    simp [encTokens, numberRec, hf, hi]
                  rw [packTokensA_number_bigint doc aoff s rest hf hi,
                    decodeDelivery_tag11 ar _ _
                      (recNat_tag (tag := 11) (start := s.start) (stop := s.stop)
                        (by decide) h1 h2),
                    ih ar aoff hspan' har' hb', hent]
                  simp only [Option.map_some]
                  rw [recNat_start (tag := 11) (start := s.start) (stop := s.stop) (by decide) h1 h2,
                    recNat_stop (tag := 11) (start := s.start) (stop := s.stop) (by decide) h1 h2]
      | string s =>
          obtain ⟨h1, h2⟩ := hhead
          cases hb : hasBackslash (bodyOf doc s) with
          | false =>
              have hent : encTokens doc (.string s :: rest) =
                  Rec.sourceStr s.start s.stop :: encTokens doc rest := by
                simp [encTokens, stringRec, hb]
              have har' : ar.drop aoff = arenaOfTokens doc rest := by
                simpa [arenaOfTokens, hb] using har
              have hb' : aoff + (arenaOfTokens doc rest).length < 2 ^ 30 := by
                have h := hbnd
                simpa [arenaOfTokens, hb] using h
              rw [packTokensA_string_source doc aoff s rest hb,
                decodeDelivery_tag10 ar _ _
                  (recNat_tag (tag := 10) (start := s.start) (stop := s.stop)
                    (by decide) h1 h2),
                ih ar aoff hspan' har' hb', hent]
              simp only [Option.map_some]
              rw [recNat_start (tag := 10) (start := s.start) (stop := s.stop) (by decide) h1 h2,
                recNat_stop (tag := 10) (start := s.start) (stop := s.stop) (by decide) h1 h2]
          | true =>
              have harena : arenaOfTokens doc (.string s :: rest) =
                  expandBody (bodyOf doc s) ++ arenaOfTokens doc rest := by
                simp [arenaOfTokens, hb]
              have hent : encTokens doc (.string s :: rest) =
                  Rec.arenaStr (expandBody (bodyOf doc s)) :: encTokens doc rest := by
                simp [encTokens, stringRec, hb]
              have hb' : aoff + (expandBody (bodyOf doc s)).length +
                    (arenaOfTokens doc rest).length < 2 ^ 30 := by
                have h := hbnd
                rw [harena, List.length_append] at h
                omega
              have har' : ar.drop (aoff + (expandBody (bodyOf doc s)).length) =
                    arenaOfTokens doc rest := by
                rw [← List.drop_drop, har, harena, List.drop_left]
              have hslice : (ar.drop aoff).take
                    (aoff + (expandBody (bodyOf doc s)).length - aoff) =
                  expandBody (bodyOf doc s) := by
                have hsub : aoff + (expandBody (bodyOf doc s)).length - aoff =
                    (expandBody (bodyOf doc s)).length := by omega
                rw [hsub, har, harena, List.take_left]
              have hrec' := ih ar (aoff + (expandBody (bodyOf doc s)).length)
                hspan' har' hb'
              rw [packTokensA_string_arena doc aoff s rest hb,
                decodeDelivery_tag12 ar _ _
                  (recNat_tag (tag := 12) (start := aoff)
                    (stop := aoff + (expandBody (bodyOf doc s)).length)
                    (by decide) (by omega) (by omega)),
                hrec']
              simp only [Option.map_some]
              rw [recNat_start (tag := 12) (start := aoff)
                  (stop := aoff + (expandBody (bodyOf doc s)).length)
                  (by decide) (by omega) (by omega),
                recNat_stop (tag := 12) (start := aoff)
                  (stop := aoff + (expandBody (bodyOf doc s)).length)
                  (by decide) (by omega) (by omega),
                hslice, hent]
      | punct k s =>
          obtain ⟨h1, h2⟩ := hhead
          have har' : ar.drop aoff = arenaOfTokens doc rest := by
            simpa [arenaOfTokens] using har
          have hb' : aoff + (arenaOfTokens doc rest).length < 2 ^ 30 := by
            have h := hbnd; simpa [arenaOfTokens] using h
          cases k
          · rw [packTokensA_openBracket,
              decodeDelivery_tag0 ar _ _
                (recNat_tag (tag := 0) (start := s.start) (stop := s.stop)
                  (by decide) h1 h2),
              ih ar aoff hspan' har' hb']
            rfl
          · rw [packTokensA_closeBracket,
              decodeDelivery_tag1 ar _ _
                (recNat_tag (tag := 1) (start := s.start) (stop := s.stop)
                  (by decide) h1 h2),
              ih ar aoff hspan' har' hb']
            rfl
          · rw [packTokensA_openBrace,
              decodeDelivery_tag2 ar _ _
                (recNat_tag (tag := 2) (start := s.start) (stop := s.stop)
                  (by decide) h1 h2),
              ih ar aoff hspan' har' hb']
            rfl
          · rw [packTokensA_closeBrace,
              decodeDelivery_tag3 ar _ _
                (recNat_tag (tag := 3) (start := s.start) (stop := s.stop)
                  (by decide) h1 h2),
              ih ar aoff hspan' har' hb']
            rfl
          · rw [packTokensA_comma, ih ar aoff hspan' har' hb']
            rfl
          · rw [packTokensA_colon, ih ar aoff hspan' har' hb']
            rfl

/-- **The delivery entry emits exactly `encTokens`.**  Starting from an empty
arena, the words `packTokensA` writes and the bytes `arenaOfTokens` gathers read
back as the records `encTokens` states. -/
theorem decodeDelivery_pack (doc : Bytes) (toks : List Token)
    (hspan : ∀ tok ∈ toks, (tokSpan tok).start < 2 ^ 30 ∧ (tokSpan tok).stop < 2 ^ 30)
    (hlen : (arenaOfTokens doc toks).length < 2 ^ 30) :
    decodeDelivery (arenaOfTokens doc toks) (packTokensA doc 0 toks).1 =
      some (encTokens doc toks) := by
  have hb : 0 + (arenaOfTokens doc toks).length < 2 ^ 30 := by omega
  have har : (arenaOfTokens doc toks).drop 0 = arenaOfTokens doc toks := by simp
  exact decodeDelivery_pack_go doc toks (arenaOfTokens doc toks) 0 hspan har hb

/-- The builder reads the producer's words as it reads `encTokens`: this is the
stream substitution `deliver_value_fast`'s fixture below pins. -/
theorem buildVal_of_decode (doc : Bytes) (ar : List UInt8) (ws : List Nat)
    (toks : List Token) (fuel : Nat)
    (h : decodeDelivery ar ws = some (encTokens doc toks)) :
    (match decodeDelivery ar ws with
      | some rs => buildVal doc fuel rs
      | none => none) = buildVal doc fuel (encTokens doc toks) := by
  rw [h]

/-! ### The capture

`probes/bench/python-delivery/capture-delivery.sh` builds the shipped delivery
entry and `deliver_value_fast` with `PDJSON_DUMP_DELIVER`, a macro no normal
object sets.  It runs `leanllvm_json_tape_deliver` through the binding's own
`tape_records`, then the shipped builder, and prints the record words, the arena
bytes and a canonical rendering of the built object.  The output is
`capture-delivery.txt`; the document is `delivery-fixture.json`.  Every constant
below is copied from that output, not from this model. -/

/-- The fixture document's bytes. -/
def deliveryBytes : List UInt8 :=
[
   0x7b, 0x0a, 0x20, 0x20, 0x22, 0x61, 0x22, 0x3a, 0x20, 0x31, 0x2c, 0x0a,
   0x20, 0x20, 0x22, 0x73, 0x22, 0x3a, 0x20, 0x22, 0x6c, 0x69, 0x6e, 0x65,
   0x5c, 0x6e, 0x62, 0x72, 0x65, 0x61, 0x6b, 0x22, 0x2c, 0x0a, 0x20, 0x20,
   0x22, 0x75, 0x22, 0x3a, 0x20, 0x22, 0x63, 0x61, 0x66, 0x5c, 0x75, 0x30,
   0x30, 0x65, 0x39, 0x22, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x65, 0x5c, 0x75,
   0x30, 0x33, 0x30, 0x31, 0x6b, 0x22, 0x3a, 0x20, 0x22, 0x76, 0x5c, 0x5c,
   0x75, 0x30, 0x30, 0x34, 0x31, 0x22, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x70,
   0x6c, 0x61, 0x69, 0x6e, 0x22, 0x3a, 0x20, 0x22, 0x68, 0xc3, 0xa9, 0x6c,
   0x6c, 0x6f, 0x22, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x6e, 0x65, 0x67, 0x22,
   0x3a, 0x20, 0x2d, 0x31, 0x32, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x6d, 0x61,
   0x78, 0x22, 0x3a, 0x20, 0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30,
   0x33, 0x36, 0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x37, 0x2c,
   0x0a, 0x20, 0x20, 0x22, 0x6d, 0x69, 0x6e, 0x22, 0x3a, 0x20, 0x2d, 0x39,
   0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33, 0x36, 0x38, 0x35, 0x34,
   0x37, 0x37, 0x35, 0x38, 0x30, 0x38, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x62,
   0x69, 0x67, 0x22, 0x3a, 0x20, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37,
   0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39,
   0x30, 0x31, 0x32, 0x33, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x6e, 0x62, 0x69,
   0x67, 0x22, 0x3a, 0x20, 0x2d, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37,
   0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39,
   0x30, 0x31, 0x32, 0x33, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x66, 0x22, 0x3a,
   0x20, 0x32, 0x2e, 0x35, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x6e, 0x7a, 0x22,
   0x3a, 0x20, 0x2d, 0x30, 0x2e, 0x30, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x64,
   0x22, 0x3a, 0x20, 0x31, 0x32, 0x33, 0x2e, 0x34, 0x35, 0x36, 0x2c, 0x0a,
   0x20, 0x20, 0x22, 0x61, 0x72, 0x72, 0x22, 0x3a, 0x20, 0x5b, 0x74, 0x72,
   0x75, 0x65, 0x2c, 0x20, 0x66, 0x61, 0x6c, 0x73, 0x65, 0x2c, 0x20, 0x6e,
   0x75, 0x6c, 0x6c, 0x2c, 0x20, 0x7b, 0x22, 0x6b, 0x6b, 0x22, 0x3a, 0x20,
   0x22, 0x71, 0x22, 0x7d, 0x5d, 0x2c, 0x0a, 0x20, 0x20, 0x22, 0x61, 0x22,
   0x3a, 0x20, 0x39, 0x0a, 0x7d, 0x0a]

/-- The fixture document. -/
def deliveryDoc : Bytes := ByteString.literal deliveryBytes

/-- The producer's words, from `capture-delivery.txt`. -/
def deliveryWords : List Nat :=
[
   0x0000000400000002, 0x0000001c0000004a, 0x0000000000000019,
   0x0000000000000090, 0x00000044000000ea, 0x000000280000000c,
   0x0000009c0000024a, 0x0000003c000000ac, 0x0000004c000000fc,
   0x000000680000013c, 0x000001640000052a, 0x0000018c000005ba,
   0x000001b00000067a, 0xffffffffffffff49, 0x00000000000006ef,
   0x000001e80000075a, 0xfffffffffffffff9, 0x00000000000007c7,
   0x000002600000093a, 0x0000000000000009, 0x00000000000009a8,
   0x000002dc00000b2a, 0x0000034000000b9b, 0x0000036800000d4a,
   0x000003d000000dcb, 0x000003ec00000f8a, 0x004000000000000d,
   0x0000000000000fd4, 0x000004200000104a, 0x000000000000000d,
   0x00000000000010a8, 0x000004540000112a, 0x05edd2f1a9fbe77d,
   0x0000000000001174, 0x0000049c0000122a, 0x000004a800001290,
   0x000004b8000012a7, 0x000004d400001308, 0x000004ec00001376,
   0x000004f8000013d2, 0x00000508000013ea, 0x0000051c0000144a,
   0x0000052000001473, 0x0000052400001481, 0x00000540000014da,
   0x0000000000000099, 0x0000000000001520, 0x0000055400001543]

/-- The arena's bytes, from `capture-delivery.txt`. -/
def deliveryArena : List UInt8 :=
[
   0x6c, 0x69, 0x6e, 0x65, 0x0a, 0x62, 0x72, 0x65, 0x61, 0x6b, 0x63, 0x61,
   0x66, 0xc3, 0xa9, 0x65, 0xcc, 0x81, 0x6b, 0x76, 0x5c, 0x75, 0x30, 0x30,
   0x34, 0x31]

/-- The object `deliver_value_fast` built, in the capture's canonical rendering
(`n` none, `t`/`f` booleans, `i<digits>` ints, `d<16 hex>` floats, `s<cps>`
strings, `k<cps>` keys). -/
def deliveryCapturedValue : PyObj :=
PyObj.pdict [([97], PyObj.pnum (PyNum.pint (9))),
     ([115], PyObj.pstr [108, 105, 110, 101, 10, 98, 114, 101, 97, 107]),
     ([117], PyObj.pstr [99, 97, 102, 233]),
     ([101, 769, 107], PyObj.pstr [118, 92, 117, 48, 48, 52, 49]),
     ([112, 108, 97, 105, 110], PyObj.pstr [104, 233, 108, 108, 111]),
     ([110, 101, 103], PyObj.pnum (PyNum.pint (-12))),
     ([109, 97, 120], PyObj.pnum (PyNum.pint (9223372036854775807))),
     ([109, 105, 110], PyObj.pnum (PyNum.pint (-9223372036854775808))),
     ([98, 105, 103], PyObj.pnum (PyNum.pint (12345678901234567890123))),
     ([110, 98, 105, 103], PyObj.pnum (PyNum.pint (-12345678901234567890123))),
     ([102], PyObj.pnum (PyNum.pfloat (Binary64.ofBits 0x4004000000000000))),
     ([110, 122], PyObj.pnum (PyNum.pfloat (Binary64.ofBits 0x8000000000000000))),
     ([100], PyObj.pnum (PyNum.pfloat (Binary64.ofBits 0x405edd2f1a9fbe77))),
     ([97, 114, 114], PyObj.plist [PyObj.pbool true, PyObj.pbool false, PyObj.pnone, PyObj.pdict [([107, 107], PyObj.pstr [113])]])]

/-! #### The producer's words are `packTokensA`'s -/

#guard (match parseBytes Limits.default deliveryDoc with
  | .ok t => decide ((packTokensA deliveryDoc 0 t.tokens).1 = deliveryWords)
  | .error _ => false)

#guard (match parseBytes Limits.default deliveryDoc with
  | .ok t => decide (arenaOfTokens deliveryDoc t.tokens = deliveryArena)
  | .error _ => false)

/-! #### The captured stream decodes to the reference's records -/

#guard (match parseBytes Limits.default deliveryDoc with
  | .ok t => decide (decodeDelivery deliveryArena deliveryWords =
      some (encTokens deliveryDoc t.tokens))
  | .error _ => false)

/-! #### The shipped builder's object is `buildVal`'s -/

#guard (match decodeDelivery deliveryArena deliveryWords with
  | some recs =>
      match buildVal deliveryDoc (recs.length + 1) recs with
      | some (v, []) => PyObj.beq v deliveryCapturedValue
      | _ => false
  | none => false)

/-! #### The reference's value is the object the C rendered -/

#guard PyObj.optBeq (fixtureReference deliveryDoc) (some deliveryCapturedValue)

/-! #### The number rule's bits on the fixture's decimals -/

#guard decide ((floatOfLexeme (spanOf deliveryDoc 253 256)).toBits = 0x4004000000000000)
#guard decide ((floatOfLexeme (spanOf deliveryDoc 266 270)).toBits = 0x8000000000000000)
#guard decide ((floatOfLexeme (spanOf deliveryDoc 279 286)).toBits = 0x405edd2f1a9fbe77)

/-! ### The memo model against the capture's key-identity lines -/

/-- An empty 64-slot table. -/
def emptyTable : PdMemo := { slots := List.replicate 64 none, next := 0 }

/-- A build's key sequence: the identities handed out, in document order. -/
def keyRun (m : PdMemo) : List (List UInt8) → List KeyId × PdMemo
  | [] => ([], m)
  | k :: ks =>
      let r := m.key k
      let t := keyRun r.2 ks
      (r.1 :: t.1, t.2)

/-- Whether members `i` and `j` of a build's key sequence were handed the same
key identity. -/
def keyRunShared (ks : List (List UInt8)) (i j : Nat) : Bool :=
  let ids := (keyRun emptyTable ks).1
  decide (ids[i]? = ids[j]?)

/-- Whether members `i` and `j` of a build's key sequence were handed distinct
identities. -/
def keyRunDistinct (ks : List (List UInt8)) (i j : Nat) : Bool :=
  let ids := (keyRun emptyTable ks).1
  decide (ids[i]? ≠ ids[j]?)

/-- `capture-delivery.txt`'s `memo table_hit_shared`, over
`{"x":{"kk":1},"y":{"kk":2}}`. -/
def captureTableHitShared : Bool := true

/-- `capture-delivery.txt`'s `memo one_char_shared`, over
`{"x":{"k":1},"y":{"k":2}}`. -/
def captureOneCharShared : Bool := true

/-- `capture-delivery.txt`'s `memo arena_hit_shared`, over
`{"x":{"a\u0062":1},"y":{"a\u0062":2}}`. -/
def captureArenaHitShared : Bool := true

/-- `capture-delivery.txt`'s `memo full_fallback_unshared`, over the 65-name
probe document's `r0`/`r1` probes of `n64`. -/
def captureFullFallbackUnshared : Bool := true

/-- `capture-delivery.txt`'s `memo held_after_full_shared`, over the same
document's `r2`/`r3` probes of `n00`. -/
def captureHeldAfterFullShared : Bool := true

/-- The 65-name probe document's member names, in the order the builder meets
them after `n00` through `n64`: `n64` and `n00` twice each.  The enclosing
probes' own keys (`r0`…`r3`, met between these) are elided: each is a distinct
two-character name met while the table is full, so each misses, takes the
full-chain arm, and inserts nothing.  That arm hands each a fresh unrecorded
identity, so it cannot make either `n64` miss coincide with the other nor
either `n00` member lose its held entry: the identities compared below are the
same with the `r` keys in the sequence or out. -/
def allProbeNames : List (List UInt8) :=
[
   [0x6e, 0x30, 0x30], [0x6e, 0x30, 0x31], [0x6e, 0x30, 0x32], [0x6e, 0x30, 0x33], [0x6e, 0x30, 0x34], [0x6e, 0x30, 0x35],
   [0x6e, 0x30, 0x36], [0x6e, 0x30, 0x37], [0x6e, 0x30, 0x38], [0x6e, 0x30, 0x39], [0x6e, 0x31, 0x30], [0x6e, 0x31, 0x31],
   [0x6e, 0x31, 0x32], [0x6e, 0x31, 0x33], [0x6e, 0x31, 0x34], [0x6e, 0x31, 0x35], [0x6e, 0x31, 0x36], [0x6e, 0x31, 0x37],
   [0x6e, 0x31, 0x38], [0x6e, 0x31, 0x39], [0x6e, 0x32, 0x30], [0x6e, 0x32, 0x31], [0x6e, 0x32, 0x32], [0x6e, 0x32, 0x33],
   [0x6e, 0x32, 0x34], [0x6e, 0x32, 0x35], [0x6e, 0x32, 0x36], [0x6e, 0x32, 0x37], [0x6e, 0x32, 0x38], [0x6e, 0x32, 0x39],
   [0x6e, 0x33, 0x30], [0x6e, 0x33, 0x31], [0x6e, 0x33, 0x32], [0x6e, 0x33, 0x33], [0x6e, 0x33, 0x34], [0x6e, 0x33, 0x35],
   [0x6e, 0x33, 0x36], [0x6e, 0x33, 0x37], [0x6e, 0x33, 0x38], [0x6e, 0x33, 0x39], [0x6e, 0x34, 0x30], [0x6e, 0x34, 0x31],
   [0x6e, 0x34, 0x32], [0x6e, 0x34, 0x33], [0x6e, 0x34, 0x34], [0x6e, 0x34, 0x35], [0x6e, 0x34, 0x36], [0x6e, 0x34, 0x37],
   [0x6e, 0x34, 0x38], [0x6e, 0x34, 0x39], [0x6e, 0x35, 0x30], [0x6e, 0x35, 0x31], [0x6e, 0x35, 0x32], [0x6e, 0x35, 0x33],
   [0x6e, 0x35, 0x34], [0x6e, 0x35, 0x35], [0x6e, 0x35, 0x36], [0x6e, 0x35, 0x37], [0x6e, 0x35, 0x38], [0x6e, 0x35, 0x39],
   [0x6e, 0x36, 0x30], [0x6e, 0x36, 0x31], [0x6e, 0x36, 0x32], [0x6e, 0x36, 0x33], [0x6e, 0x36, 0x34], [0x6e, 0x36, 0x34],
   [0x6e, 0x36, 0x34], [0x6e, 0x30, 0x30], [0x6e, 0x30, 0x30]]

/- The model against `memo table_hit_shared`: a two-byte name met twice gets
one identity. -/
#guard decide (keyRunShared [[0x78], [0x6b, 0x6b], [0x79], [0x6b, 0x6b]] 1 3 =
  captureTableHitShared)

/- The one-character bypass hands out CPython's cached object to both. -/
#guard decide (keyRunShared [[0x78], [0x6b], [0x79], [0x6b]] 1 3 =
  captureOneCharShared)

/- Two bodies the decoder expands to the same bytes get one identity.  The
model's key is its bytes, so the C's arena-versus-document source is not a
dimension of this predicate; the capture, which does distinguish the sources,
is the observation that the shipped key lookup agrees on the bytes. -/
#guard decide (keyRunShared [[0x78], [0x61, 0x62], [0x79], [0x61, 0x62]] 1 3 =
  captureArenaHitShared)

/- With the table full, a name first met there is built afresh at each later
occurrence. -/
#guard decide (keyRunDistinct allProbeNames 65 66 = captureFullFallbackUnshared)

/- A name the table already holds is still shared after it fills. -/
#guard decide (keyRunShared allProbeNames 67 68 = captureHeldAfterFullShared)

/-! ### Axiom pins

Each pin is the footprint the module has today, copied from `#print axioms`; a
proof that grows one fails its guard.  The module's own ceiling is
`[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'LeanLLVM.Refinement.numPayload_numWords' depends on axioms: [propext] -/
#guard_msgs in
#print axioms numPayload_numWords

/-- info: 'LeanLLVM.Refinement.ofTwoComp_twoComp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ofTwoComp_twoComp

/-- info: 'LeanLLVM.Refinement.Binary64.toBits_lt_of_isCode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Binary64.toBits_lt_of_isCode

/-- info: 'LeanLLVM.Refinement.Binary64.ofBits_toBits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Binary64.ofBits_toBits

/-- info: 'LeanLLVM.Refinement.key_char_shared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms key_char_shared

/-- info: 'LeanLLVM.Refinement.keyTable_hit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms keyTable_hit

/-- info: 'LeanLLVM.Refinement.keyTable_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms keyTable_empty

/-- info: 'LeanLLVM.Refinement.keyTable_full' depends on axioms: [propext] -/
#guard_msgs in
#print axioms keyTable_full

/-- info: 'LeanLLVM.Refinement.keyTable_insert_stable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms keyTable_insert_stable

/-- info: 'LeanLLVM.Refinement.key_char_bypass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms key_char_bypass

/-- info: 'LeanLLVM.Refinement.key_table_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_table_hit

/-- info: 'LeanLLVM.Refinement.key_insert_shares' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_insert_shares

/-- info: 'LeanLLVM.Refinement.key_full_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_full_fresh

/-- info: 'LeanLLVM.Refinement.probe_hit_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms probe_hit_mem

/-- info: 'LeanLLVM.Refinement.probeGo_insert' depends on axioms: [propext] -/
#guard_msgs in
#print axioms probeGo_insert

/-- info: 'LeanLLVM.Refinement.floatOfLexeme_isCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms floatOfLexeme_isCode

/-- info: 'LeanLLVM.Refinement.decodeDelivery_pack_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decodeDelivery_pack_go

/-- info: 'LeanLLVM.Refinement.decodeDelivery_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decodeDelivery_pack

/-- info: 'LeanLLVM.Refinement.buildVal_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms buildVal_of_decode

end LeanLLVM.Refinement
