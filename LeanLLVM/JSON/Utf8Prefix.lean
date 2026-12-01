/-
The byte-prefix shape of a UTF-8 character, stated once per byte length.

`Utf8Char b c rest` has nine constructors, but each is "a fixed prefix of one to
four bytes, then a tail", and each prefix byte's bound is the constructor's own.
These four lemmas state that shape: the character's own bytes are a prefix of the
text, the character is re-derivable with any tail, a multi-byte prefix starts with
a lead of at least `0xC2`, and its later bytes are continuations.  A grammar whose
constructors have this shape re-proves its own prefix lemma by supplying, per
constructor, the bytes and the character re-derivation (`JsonTapeSegment`'s
`utf8Char_prefix` does exactly that) instead of walking `getElem?` by hand.
-/
import LeanLLVM.JSON.Utf8

namespace LeanLLVM.JSON

open ByteString

set_option autoImplicit false

/-! ### The byte-prefix shape, by length

A character's bytes are a fixed prefix of one to four bytes followed by a tail:
the prefix is a byte string of the text, the character is re-derivable with any
tail, its first byte is a lead and its later bytes are continuations.  Stated once
per length, the shape lets each grammar constructor supply its own bytes and its
own character re-derivation instead of walking `getElem?` by hand. -/

/-- The one-byte prefix of a character. -/
theorem charPrefix_one {b r : Bytes} {c : Nat} (b0 : UInt8)
    (hb : b = b0 +: r) (hchar : ∀ d, Utf8Char (b0 +: d) c d) :
    ∃ p, b = p ++ r ∧
      (∀ d, Utf8Char (p ++ d) c d) ∧
      (p.length = 1 ∨ (∃ y, p[0]? = some y ∧ 0xC2 ≤ y)) ∧
      (∀ (j : Nat) (y : UInt8), 1 ≤ j → j < p.length → p[j]? = some y → 0x80 ≤ y) := by
  refine ⟨b0 +: ByteString.empty, ?_, ?_, Or.inl ?_, ?_⟩
  · rw [hb, ByteString.cons_append, ByteString.empty_append]
  · intro d
    rw [ByteString.cons_append, ByteString.empty_append]
    exact hchar d
  · rw [ByteString.length_cons, ByteString.length_empty]
  · intro j y hj hjlt _
    rw [ByteString.length_cons, ByteString.length_empty] at hjlt
    omega

/-- The two-byte prefix of a character. -/
theorem charPrefix_two {b r : Bytes} {c : Nat} (b0 b1 : UInt8)
    (hlead : 0xC2 ≤ b0) (hcont : 0x80 ≤ b1)
    (hb : b = b0 +: b1 +: r) (hchar : ∀ d, Utf8Char (b0 +: b1 +: d) c d) :
    ∃ p, b = p ++ r ∧
      (∀ d, Utf8Char (p ++ d) c d) ∧
      (p.length = 1 ∨ (∃ y, p[0]? = some y ∧ 0xC2 ≤ y)) ∧
      (∀ (j : Nat) (y : UInt8), 1 ≤ j → j < p.length → p[j]? = some y → 0x80 ≤ y) := by
  refine ⟨b0 +: b1 +: ByteString.empty, ?_, ?_, Or.inr ⟨b0, ?_, hlead⟩, ?_⟩
  · rw [hb, ByteString.cons_append, ByteString.cons_append, ByteString.empty_append]
  · intro d
    rw [ByteString.cons_append, ByteString.cons_append, ByteString.empty_append]
    exact hchar d
  · rw [ByteString.getElem?_cons_zero]
  · intro j y hj hjlt hget
    rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_empty] at hjlt
    have hj1 : j = 1 := by omega
    subst hj1
    have hget' : (b0 +: b1 +: ByteString.empty)[0 + 1]? = some y := hget
    rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
    exact (Option.some.inj hget') ▸ hcont

/-- The three-byte prefix of a character. -/
theorem charPrefix_three {b r : Bytes} {c : Nat} (b0 b1 b2 : UInt8)
    (hlead : 0xC2 ≤ b0) (h1 : 0x80 ≤ b1) (h2 : 0x80 ≤ b2)
    (hb : b = b0 +: b1 +: b2 +: r)
    (hchar : ∀ d, Utf8Char (b0 +: b1 +: b2 +: d) c d) :
    ∃ p, b = p ++ r ∧
      (∀ d, Utf8Char (p ++ d) c d) ∧
      (p.length = 1 ∨ (∃ y, p[0]? = some y ∧ 0xC2 ≤ y)) ∧
      (∀ (j : Nat) (y : UInt8), 1 ≤ j → j < p.length → p[j]? = some y → 0x80 ≤ y) := by
  refine ⟨b0 +: b1 +: b2 +: ByteString.empty, ?_, ?_, Or.inr ⟨b0, ?_, hlead⟩, ?_⟩
  · rw [hb, ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
      ByteString.empty_append]
  · intro d
    rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
      ByteString.empty_append]
    exact hchar d
  · rw [ByteString.getElem?_cons_zero]
  · intro j y hj hjlt hget
    rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
      ByteString.length_empty] at hjlt
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · have hget' : (b0 +: b1 +: b2 +: ByteString.empty)[0 + 1]? = some y := hget
      rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
      exact (Option.some.inj hget') ▸ h1
    · have hget' : (b0 +: b1 +: b2 +: ByteString.empty)[1 + 1]? = some y := hget
      rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
        ByteString.getElem?_cons_zero] at hget'
      exact (Option.some.inj hget') ▸ h2

/-- The four-byte prefix of a character. -/
theorem charPrefix_four {b r : Bytes} {c : Nat} (b0 b1 b2 b3 : UInt8)
    (hlead : 0xC2 ≤ b0) (h1 : 0x80 ≤ b1) (h2 : 0x80 ≤ b2) (h3 : 0x80 ≤ b3)
    (hb : b = b0 +: b1 +: b2 +: b3 +: r)
    (hchar : ∀ d, Utf8Char (b0 +: b1 +: b2 +: b3 +: d) c d) :
    ∃ p, b = p ++ r ∧
      (∀ d, Utf8Char (p ++ d) c d) ∧
      (p.length = 1 ∨ (∃ y, p[0]? = some y ∧ 0xC2 ≤ y)) ∧
      (∀ (j : Nat) (y : UInt8), 1 ≤ j → j < p.length → p[j]? = some y → 0x80 ≤ y) := by
  refine ⟨b0 +: b1 +: b2 +: b3 +: ByteString.empty, ?_, ?_, Or.inr ⟨b0, ?_, hlead⟩, ?_⟩
  · rw [hb, ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
      ByteString.cons_append, ByteString.empty_append]
  · intro d
    rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
      ByteString.cons_append, ByteString.empty_append]
    exact hchar d
  · rw [ByteString.getElem?_cons_zero]
  · intro j y hj hjlt hget
    rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
      ByteString.length_cons, ByteString.length_empty] at hjlt
    have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj123 with rfl | rfl | rfl
    · have hget' : (b0 +: b1 +: b2 +: b3 +: ByteString.empty)[0 + 1]? = some y := hget
      rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
      exact (Option.some.inj hget') ▸ h1
    · have hget' : (b0 +: b1 +: b2 +: b3 +: ByteString.empty)[1 + 1]? = some y := hget
      rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
        ByteString.getElem?_cons_zero] at hget'
      exact (Option.some.inj hget') ▸ h2
    · rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
        ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget
      rw [← Option.some.inj hget]
      exact h3

/-- info: 'LeanLLVM.JSON.charPrefix_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms charPrefix_one

/-- info: 'LeanLLVM.JSON.charPrefix_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms charPrefix_two

/-- info: 'LeanLLVM.JSON.charPrefix_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms charPrefix_three

/-- info: 'LeanLLVM.JSON.charPrefix_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms charPrefix_four

end LeanLLVM.JSON
