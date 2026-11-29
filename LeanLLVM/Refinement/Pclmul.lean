/-
Carry-less multiplication as the truncated polynomial product and the all-ones
instance as prefix parity.

The module is generic: it names no grammar, token, tape or mask, and depends on
nothing below the core `BitVec` library.  The identity that puts a classifier's
in-string mask in this arithmetic is an instance, stated in
`LeanLLVM/JSON/Refinement/JsonPclmulMask.lean` over this module's `clmul`.

## What this module proves

`clmul a b` is the polynomial product of `a` and `b` over GF(2), truncated to `w`
bits, written as the fold of shifted XORs that `pclmulqdq` performs — for `w = 64`
the low half, which is the imm `0`, element `0` instance the kernel emits.  With no
axiom beyond Lean's own `propext` and `Quot.sound`, the module proves:

* `clmul_allOnes_eq_fold` — the all-ones multiplier selects every shift, so the
  fold's per-lane test disappears.
* `clmul_allOnes_self` — **the product is the prefix parity**: the all-ones
  product `p` of `a` solves `p ⊕ (p << 1) = a`, because the interior terms of the
  shift-XOR telescope away.
* `clmul_allOnes_unique` — that solution is unique: any `p` with
  `p ⊕ (p << 1) = q` *is* the all-ones product of `q`.  Prefix parity is pinned
  by its difference and its lane zero, not merely exhibited.
  block inherits is bit 63 of the joined mask.

Nothing here is a new axiom: `clmul` is a fold of shifts and XORs, and every fact
below is proved from the BitVec XOR group and `List` induction.

## What this module does not prove

The identity above takes `specQuote64` — the kernel's unescaped-quote mask — as the
specification defines it; how the kernel *computes* it is
`LeanLLVM/JSON/Refinement/QuoteDerive.lean`'s subject, not this module's.  There
`kernelQuote64` proves the kernel's `%qmc2 = %qrawc2 & ~%escc2` over a
sixty-four-lane block — the raw quote mask filtered by a `pext`/`pdep` escape
mask — is the `specQuote64` this module's identity is stated over, and `BitLanes`
models the three intrinsics that expression is built from.

This module states the arithmetic the kernel's masks satisfy, over the
specification's own definitions; a relation to the *compiled* kernel is not stated
here.  For the extracted stage-1 mask unit it is stated above this module:
`s1Calls` (`LeanLLVM/JSON/Refinement/JsonS1MasksIR.lean`) binds `@llvm.x86.pclmulqdq` to
`clmul`, and `s1_masks_refines` (`LeanLLVM/JSON/Refinement/JsonS1MasksSteps.lean`) reads the
resulting word back at the emitted body's own register.  For any other body the
relation stays open, and `QuoteDerive` records the same split for its derivation,
beside the transcription gap it carries on its own.
-/
namespace LeanLLVM.Refinement.Pclmul

open LeanLLVM

/-! ### The all-ones lane

`BitVec.getLsbD_allOnes` — the core library's statement that an all-ones word's
lane `i < w` is set — carries `Classical.choice` in its proof term.  The lane
fact is elementary, so it is proved here instead: the arithmetic lemmas it needs
(`Nat.testBit_succ`, `Nat.testBit_zero`, `Nat.mul_add_div`,
`Nat.add_mul_mod_self_left`) are all choice-free, and every theorem below then
stays at the module's own footprint. -/

/-- Halving an all-ones word drops one lane. -/
private theorem two_pow_sub_one_div_two (n : Nat) : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
  have hval : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
    rw [Nat.two_pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [hval, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2)]
  omega

/-- A positive-length all-ones word is odd. -/
private theorem two_pow_sub_one_odd (n : Nat) : (2 ^ (n + 1) - 1) % 2 = 1 := by
  have hval : 2 ^ (n + 1) - 1 = 1 + 2 * (2 ^ n - 1) := by
    rw [Nat.two_pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1 < 2)]

/-- Lane `i` of the numeral `2 ^ w - 1` is set while `i < w`. -/
private theorem testBit_two_pow_sub_one_of_lt :
    ∀ {w i : Nat}, i < w → (2 ^ w - 1).testBit i = true
  | 0, _, h => by omega
  | _ + 1, 0, _ => by rw [Nat.testBit_zero, two_pow_sub_one_odd, decide_eq_true rfl]
  | w + 1, i + 1, h => by
    rw [Nat.testBit_succ, two_pow_sub_one_div_two]
    exact testBit_two_pow_sub_one_of_lt (by omega)

/-- Lane `i` of an all-ones word is set while `i < w`, at the module's own
footprint: `BitVec.getLsbD_allOnes` states the same fact and carries
`Classical.choice`, so the proof goes through `BitVec.getLsbD_ofNatLT` and the
numeral above instead. -/
private theorem allOnes_getLsbD_of_lt {w i : Nat} (h : i < w) :
    (BitVec.allOnes w).getLsbD i = true := by
  have key : (BitVec.allOnes w).getLsbD i = (2 ^ w - 1).testBit i :=
    BitVec.getLsbD_ofNatLT (n := w) (2 ^ w - 1)
      (by have := Nat.two_pow_pos w; omega) i
  rw [key, testBit_two_pow_sub_one_of_lt h]

/-! ### XOR and Bool normal forms

`BitVec` has `xor_assoc` and `xor_comm` but not `xor_left_comm`; these are the
facts the folds need.  Note that `^^^` binds looser than `=`, so the right-hand
sides below are parenthesised. -/

theorem xor_left_comm {w : Nat} (a b c : BitVec w) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem xor_self_right {w : Nat} (a b : BitVec w) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- In the Bool XOR group, solving for the left summand: cancelling an addend is
XOR-ing it back. -/
theorem xor_eq_iff {x y z : Bool} : ((x ^^ y) = z) ↔ (x = (z ^^ y)) := by
  cases x <;> cases y <;> cases z <;> simp

/-! ### Carry-less multiplication

`clmul a b` is the polynomial product of `a` and `b` over `GF(2)`, truncated to
`w` bits: lane `k` of the result is the parity of the pairs `(i, j)` with
`i + j = k` and both lanes set.  Written as a fold, `b`'s set lanes select
shifted copies of `a` and XOR them together — the arithmetic `pclmulqdq` performs.
-/

def clmul {w : Nat} (a b : BitVec w) : BitVec w :=
  (List.range w).foldl
    (fun acc j => if b.getLsbD j then acc ^^^ (a <<< j) else acc) (0#w)

/-- The all-ones multiplier selects every shift, so the fold drops its test. -/
private theorem foldl_allOnes_true {w : Nat} (a : BitVec w) (l : List Nat) (c : BitVec w)
    (h : ∀ j ∈ l, j < w) :
    l.foldl (fun acc j => if (BitVec.allOnes w).getLsbD j then acc ^^^ (a <<< j) else acc) c
      = l.foldl (fun acc j => acc ^^^ (a <<< j)) c := by
  induction l generalizing c with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [show (BitVec.allOnes w).getLsbD j = true from
      allOnes_getLsbD_of_lt (h j (List.mem_cons_self ..))]
    simp only [ite_true]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- `pclmul(a, all-ones)` is the XOR of every left shift of `a`: the geometric
series `1 + x + … + x^(w-1)` selects all of them. -/
theorem clmul_allOnes_eq_fold {w : Nat} (a : BitVec w) :
    clmul a (BitVec.allOnes w) =
      (List.range w).foldl (fun acc j => acc ^^^ (a <<< j)) 0#w :=
  foldl_allOnes_true a (List.range w) 0#w (fun _ hj => List.mem_range.mp hj)

/-! ### The fold's two algebraic lemmas -/

/-- Shifting a fold is folding the shifted summands. -/
private theorem fold_shift_gen {w : Nat} (l : List Nat) (a c : BitVec w) (n : Nat) :
    (l.foldl (fun acc j => acc ^^^ (a <<< j)) c) <<< n
      = l.foldl (fun acc j => acc ^^^ (a <<< (j + n))) (c <<< n) := by
  induction l generalizing c with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]

/-- Two folds with the same summands merge into one fold whose summands are the
XOR of the two. -/
private theorem fold_xor_merge {w : Nat} (l : List Nat) (f g : Nat → BitVec w)
    (c d : BitVec w) :
    l.foldl (fun acc j => acc ^^^ f j) c ^^^ l.foldl (fun acc j => acc ^^^ g j) d
      = l.foldl (fun acc j => acc ^^^ f j ^^^ g j) (c ^^^ d) := by
  induction l generalizing c d with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih (c ^^^ f j) (d ^^^ g j)]
    congr 1
    simp [BitVec.xor_comm, xor_left_comm]

/-- **The telescoping identity.**  Consecutive shifts XOR to zero in the interior,
leaving only the ends. -/
private theorem telescope {w : Nat} (a : BitVec w) (m : Nat) :
    (List.range m).foldl (fun acc j => acc ^^^ (a <<< j) ^^^ (a <<< (j + 1))) 0#w
      = (a <<< 0) ^^^ (a <<< m) := by
  induction m with
  | zero => rw [List.range_zero, List.foldl_nil, BitVec.xor_self]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    show ((a <<< 0) ^^^ (a <<< m)) ^^^ (a <<< m) ^^^ (a <<< (m + 1)) =
      (a <<< 0) ^^^ (a <<< (m + 1))
    rw [xor_self_right]

/-- **The prefix-parity identity.**  The all-ones carry-less product `p` of `a`
solves `p ⊕ (p << 1) = a`: XOR-ing it with its own shift cancels every interior
term, so the difference operator `1 + x` inverts to the prefix sum.  No axiom is
involved — the polynomial product is a fold of shifts and the cancellation is the
XOR group. -/
theorem clmul_allOnes_self {w : Nat} (a : BitVec w) :
    clmul a (BitVec.allOnes w) ^^^ (clmul a (BitVec.allOnes w) <<< 1) = a := by
  rw [clmul_allOnes_eq_fold]
  rw [fold_shift_gen (l := List.range w) (a := a) (c := 0#w) (n := 1)]
  rw [BitVec.zero_shiftLeft]
  rw [fold_xor_merge]
  rw [BitVec.xor_self]
  rw [telescope]
  rw [BitVec.shiftLeft_zero, BitVec.shiftLeft_eq_zero (Nat.le_refl w), BitVec.xor_zero]

/-! ### The seed word

The kernel's carry is the all-ones or zero word derived from the previous block's
top in-string bit. -/

/-- The carry word: all ones inside a string, zero outside. -/
def seedVec (w : Nat) (seed : Bool) : BitVec w :=
  match seed with
  | true => BitVec.allOnes w
  | false => 0#w

theorem seedVec_getLsbD {w : Nat} {seed : Bool} {k : Nat} (hk : k < w) :
    (seedVec w seed).getLsbD k = seed := by
  cases seed
  · rw [seedVec, BitVec.getLsbD_zero]
  · rw [seedVec, allOnes_getLsbD_of_lt hk]

/-! ### From the algebraic identity to the lane recurrence -/

/-- Lane zero of the all-ones product is lane zero of `a`: the shift into it is
empty. -/
theorem clmul_allOnes_getLsbD_zero {w : Nat} (a : BitVec w) :
    (clmul a (BitVec.allOnes w)).getLsbD 0 = a.getLsbD 0 := by
  have h := congrArg (fun x : BitVec w => x.getLsbD 0) (clmul_allOnes_self a)
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft] at h
  rw [show decide (0 < 1) = true from decide_eq_true Nat.zero_lt_one, Bool.not_true,
    Bool.and_false, Bool.false_and, Bool.xor_false] at h
  exact h

/-- The lane step `p_k = a_k ⊕ p_{k-1}`: the prefix-XOR recurrence, read off the
telescoping identity at one lane. -/
theorem clmul_allOnes_getLsbD_succ {w : Nat} {a : BitVec w} {k : Nat} (hk : k + 1 < w) :
    (clmul a (BitVec.allOnes w)).getLsbD (k + 1)
      = (a.getLsbD (k + 1) ^^ (clmul a (BitVec.allOnes w)).getLsbD k) := by
  have h := congrArg (fun x : BitVec w => x.getLsbD (k + 1)) (clmul_allOnes_self a)
  have h1 : decide (k + 1 < 1) = false :=
    decide_eq_false (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le k)))
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h1, Bool.not_false,
    Bool.and_true, show decide (k + 1 < w) = true from decide_eq_true hk, Bool.true_and,
    show k + 1 - 1 = k from Nat.succ_sub_one k] at h
  exact xor_eq_iff.mp h

/-- **Two lane sequences with the same difference and seed are the same.**  If `m`
and `c ⊕ seed` both start at `a₀ ⊕ seed` and both take the step `x ↦ aₖ ⊕ x`,
they agree at every lane: prefix parity is pinned by its difference and its seed. -/
theorem eq_clmul_of_recur {w : Nat} (a c m : BitVec w) (seed : Bool)
    (hc0 : c.getLsbD 0 = a.getLsbD 0)
    (hc : ∀ k, k + 1 < w → c.getLsbD (k + 1) = (a.getLsbD (k + 1) ^^ c.getLsbD k))
    (hm0 : m.getLsbD 0 = (a.getLsbD 0 ^^ seed))
    (hm : ∀ k, k + 1 < w → m.getLsbD (k + 1) = (a.getLsbD (k + 1) ^^ m.getLsbD k)) :
    m = c ^^^ seedVec w seed := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hbit : m.getLsbD k = (c.getLsbD k ^^ seed) := by
    induction k with
    | zero => rw [hm0, hc0]
    | succ k ih =>
      rw [hm k hk, ih (by omega), hc k hk, ← Bool.xor_assoc]
  rw [hbit, BitVec.getLsbD_xor, seedVec_getLsbD hk]

/-! ### The prefix-parity characterisation

`p ⊕ (p << 1) = q` is the lane recurrence `p_k = q_k ⊕ p_{k-1}`, so the all-ones
product is the *unique* word with that difference and lane zero `q_0` — the prefix
XOR of `q`.  This is the property the kernel relies on; it is a theorem here, not
an assumption. -/

theorem clmul_allOnes_unique {w : Nat} {p q : BitVec w} (h : p ^^^ (p <<< 1) = q) :
    p = clmul q (BitVec.allOnes w) := by
  have hmain := eq_clmul_of_recur (a := q) (c := clmul q (BitVec.allOnes w)) (m := p)
    (seed := false) (clmul_allOnes_getLsbD_zero q)
    (fun k hk => clmul_allOnes_getLsbD_succ hk) ?_ ?_
  · simpa [seedVec] using hmain
  · have h0 := congrArg (fun x : BitVec w => x.getLsbD 0) h
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft] at h0
    rw [show decide (0 < 1) = true from decide_eq_true Nat.zero_lt_one, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.xor_false] at h0
    rw [h0, Bool.xor_false]
  · intro k hk
    have hk' := congrArg (fun x : BitVec w => x.getLsbD (k + 1)) h
    have h1 : decide (k + 1 < 1) = false :=
      decide_eq_false (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le k)))
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h1, Bool.not_false,
      Bool.and_true, show decide (k + 1 < w) = true from decide_eq_true hk,
      Bool.true_and, show k + 1 - 1 = k from Nat.succ_sub_one k] at hk'
    exact xor_eq_iff.mp hk'
