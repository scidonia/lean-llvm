/-
The staging slice's `any_hi` prefilter: blocks `180`-`199`, the six-edge
selection block `202` reads.

Block `168`'s quote accumulator decides the edge.  A non-zero accumulator means
a quote lane was seen in some block, so the walk's `any_hi` word is zero without
looking at the bytes; a zero accumulator means the document carries no quote
byte and the second conjunct of the model's `anyHi` is all that is left.  That
second conjunct is `bs.any (fun c => c = 0xB7 ∨ c = 0xBF)`, and blocks `180`-`199`
compute exactly it: block `180` masks the length down to a multiple of thirty-two,
block `182` walks the document in thirty-two-byte chunks, block `188` tests each
chunk with `(byte &&& 0xF7) == 0xB7` over thirty-two lanes and packs the lane
comparisons into one word with `bitcastMask`, block `186` handles the `32 | n`
end, and blocks `195`/`199` scan the remaining bytes one at a time.

**The row.**  `staging_prefilter` runs those blocks from a `pc = "180"` state and
returns a counted `Path` to `pc = "202"`.  The result is the model's byte
predicate, and the entering edge records it: a hit lands at `"202"` from `"188"`
or `"195"`, a miss from `"186"` or `"199"`.  The scan writes no memory and
defines none of the fourteen walk cells, so the `WalkCells` supply the dispatch
row stores from is handed through unchanged.

**The bound.**  Two control steps per thirty-two-byte chunk (the loop test at
`182` and the body at `188`) and two per tail byte (`195` and `199`), so the
exact tally is `2 * (n / 32) + 2 * (n % 32) + 3`; `prefilterBudget n =
2 * (n / 32) + 65` covers the worst tail.

**Axiom expectations.**  The rows `staging_prefilter`, `prefilterVec_go` and
`prefilterTail_go` are pinned at the end of the module; the observed set is
reported there.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Dispatch
import LeanLLVM.JSON.Refinement.BlockEvalVector

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.BlockEvalVector

/-! ### The budget -/

/-- The prefilter's `Path` bound: two control steps per thirty-two-byte chunk and
two per tail byte.  The exact tally from block `180` is
`2 * (n / 32) + 2 * (n % 32) + 3`, and `65 = 2 * 31 + 3` is the worst tail. -/
def prefilterBudget (n : Nat) : Nat := 2 * (n / 32) + 65

/-! ### The six blocks

The fixture's blocks `180`-`199`, instruction for instruction.  Each is pinned
against the parsed body so the row's chains are the fixture's own text. -/

/-- Block `180`: the document length masked down to a multiple of thirty-two. -/
def p180 : Block :=
  { name := "180",
    instrs := [.binop "%181" .and 64 (.reg "%1") (lit 64 1073741792)],
    term := .br "182" }

/-- Block `182`: the chunk loop's test, `%183 + 32 > n`. -/
def p182 : Block :=
  { name := "182",
    instrs :=
      [.phi "%183" (.int 64) [("180", lit 64 0), ("188", .reg "%184")],
       .binop "%184" .add 64 (.reg "%183") (lit 64 32),
       .icmp "%185" .ugt 64 (.reg "%184") (.reg "%1")],
    term := .condbr (.reg "%185") "186" "188" }

/-- Block `186`: the `32 | n` end, `%181 = n`. -/
def p186 : Block :=
  { name := "186",
    instrs := [.icmp "%187" .eq 64 (.reg "%181") (.reg "%1")],
    term := .condbr (.reg "%187") "202" "195" }

/-- Block `188`: one thirty-two-byte chunk's lane test. -/
def p188 : Block :=
  { name := "188",
    instrs :=
      [.gep "%189" (.int 8) (.reg "%0") (.reg "%183"),
       .load "%190" (.vec 32 (.int 8)) (.reg "%189"),
       .binopVec "%191" .and 32 8 (.reg "%190")
         (.imm (.splat 32 8 (BitVec.ofInt 8 (-9)))),
       .icmpVec "%192" .eq 32 8 (.reg "%191")
         (.imm (.splat 32 8 (BitVec.ofInt 8 (-73)))),
       .bitcastMask "%193" 32 (.reg "%192"),
       .icmp "%194" .eq 32 (.reg "%193") (lit 32 0)],
    term := .condbr (.reg "%194") "182" "202" }

/-- Block `195`: one tail byte and the two-value switch. -/
def p195 : Block :=
  { name := "195",
    instrs :=
      [.phi "%196" (.int 64) [("199", .reg "%200"), ("186", .reg "%181")],
       .gep "%197" (.int 8) (.reg "%0") (.reg "%196"),
       .load "%198" (.int 8) (.reg "%197")],
    term := .switch (.int 8) (.reg "%198") "199"
      [(.int 8 (BitVec.ofInt 8 (-73)), "202"),
       (.int 8 (BitVec.ofInt 8 (-65)), "202")] }

/-- Block `199`: the tail's advance and end test. -/
def p199 : Block :=
  { name := "199",
    instrs :=
      [.binop "%200" .add 64 (.reg "%196") (lit 64 1),
       .icmp "%201" .eq 64 (.reg "%200") (.reg "%1")],
    term := .condbr (.reg "%201") "202" "195" }

/-- The fixture's block `180` is the literal above. -/
theorem findBlock_180 : tapeStagingFunction.findBlock "180" = some p180 := by
  decide

/-- The fixture's block `182` is the literal above. -/
theorem findBlock_182 : tapeStagingFunction.findBlock "182" = some p182 := by
  decide

/-- The fixture's block `186` is the literal above. -/
theorem findBlock_186 : tapeStagingFunction.findBlock "186" = some p186 := by
  decide

/-- The fixture's block `188` is the literal above. -/
theorem findBlock_188 : tapeStagingFunction.findBlock "188" = some p188 := by
  decide

/-- The fixture's block `195` is the literal above. -/
theorem findBlock_195 : tapeStagingFunction.findBlock "195" = some p195 := by
  decide

/-- The fixture's block `199` is the literal above. -/
theorem findBlock_199 : tapeStagingFunction.findBlock "199" = some p199 := by
  decide

/-! ### The registers the scan owns and the cells it must not disturb

The six blocks define exactly these registers, and the fourteen cells the walk
call reads are none of them, so the scan can be run under a `WalkCells` supply
without touching it. -/

/-- Every register the prefilter's six blocks define. -/
def prefilterDests : List String :=
  ["%181", "%183", "%184", "%185", "%187", "%189", "%190", "%191", "%192",
   "%193", "%194", "%196", "%197", "%198", "%200", "%201"]

/-- The fourteen cells the walk call reads, as `WalkCells` names them. -/
def walkCellNames : List String :=
  ["%0", "%1", "%9", "%10", "%11", "%12", "%17", "%47", "%60", "%64", "%67",
   "%70", "%111", "%170"]

/-- The scan's registers and the walk's cells are disjoint names. -/
theorem prefilterDests_disjoint_walkCellNames :
    (prefilterDests.all fun d => walkCellNames.all fun r => r != d) = true := by
  decide

/-- A prefilter register is never a walk cell name. -/
theorem walkCellName_ne_prefilterDest {d r : String} (hd : d ∈ prefilterDests)
    (hr : r ∈ walkCellNames) : r ≠ d := by
  have hall := List.all_eq_true.1 prefilterDests_disjoint_walkCellNames d hd
  have h := List.all_eq_true.1 hall r hr
  exact (bne_iff_ne).1 h

/-- **The scan's result.**  The prefilter's four exit edges, as block `202`'s
`%203` phi keys them: the two hit edges select one and the two miss edges zero. -/
def prefilterHit (st : State) : Prop :=
  st.pre = some "188" ∨ st.pre = some "195"

/-- **The scan's miss.**  The two miss edges into block `202`. -/
def prefilterMiss (st : State) : Prop :=
  st.pre = some "186" ∨ st.pre = some "199"

/-! ### The model's byte test

The scan's lane test is `(byte &&& 0xF7) == 0xB7`, which holds exactly at the two
bytes `0xB7` and `0xBF`.  `badByte` is the model's spelling of that predicate. -/

/-- The model's noncharacter test at one byte. -/
def badByte (c : UInt8) : Bool := decide (c = 0xB7 ∨ c = 0xBF)

theorem badByte_eq_true (c : UInt8) : badByte c = true ↔ c = 0xB7 ∨ c = 0xBF :=
  decide_eq_true_iff

theorem badByte_eq_false (c : UInt8) : badByte c = false ↔ c ≠ 0xB7 ∧ c ≠ 0xBF := by
  by_cases h1 : c = 0xB7 <;> by_cases h2 : c = 0xBF <;> simp [badByte, h1, h2]

/-- No `0xB7`/`0xBF` byte among the document's first `m` bytes. -/
def noHi (bs : List UInt8) (m : Nat) : Prop :=
  ∀ k, k < m → bs[k]? ≠ some 0xB7 ∧ bs[k]? ≠ some 0xBF

theorem noHi_zero (bs : List UInt8) : noHi bs 0 := by
  intro k hk; omega

/-- The document's first `m` bytes are clean exactly when the scan's predicate is
false on the whole document. -/
theorem any_bad_eq_false_iff_noHi (bs : List UInt8) :
    bs.any badByte = false ↔ noHi bs bs.length := by
  induction bs with
  | nil => simp [noHi]
  | cons x xs ih =>
      have hcons : noHi (x :: xs) (xs.length + 1) ↔
          (x ≠ 0xB7 ∧ x ≠ 0xBF) ∧ noHi xs xs.length := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · have h0 := h 0 (by omega)
            simpa using h0
          · intro k hk
            have hk' : k + 1 < (x :: xs).length := by simp; omega
            have h1 := h (k + 1) hk'
            simpa using h1
        · rintro ⟨hx, hxs⟩ k hk
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simpa using hx
          · have hk1 : k - 1 < xs.length := by
              have hk' : k < xs.length + 1 := hk
              omega
            have h1 := hxs (k - 1) hk1
            have hk2 : (x :: xs)[k]? = xs[k - 1]? := by
              conv_lhs => rw [show k = (k - 1) + 1 from by omega]
              rw [List.getElem?_cons_succ]
            rw [hk2]; exact h1
      have hlen : (x :: xs).length = xs.length + 1 := rfl
      rw [hlen, hcons, List.any_cons, Bool.or_eq_false_iff, ih, badByte_eq_false]

/-- Extending a clean prefix by one clean byte. -/
theorem noHi_succ {bs : List UInt8} {m : Nat} (hno : noHi bs m)
    (h : bs[m]? ≠ some 0xB7 ∧ bs[m]? ≠ some 0xBF) : noHi bs (m + 1) := by
  intro k hk
  rcases Nat.lt_or_ge k m with hlt | hge
  · exact hno k hlt
  · have hk' : k = m := by omega
    subst hk'
    exact h

/-! ### The lane pipeline

One thirty-two-byte chunk's test, as the four vector instructions run it: the
bytes as lanes, the `0xF7` mask, the `0xB7` comparison, and the mask word
`bitcastMask` packs. -/

/-- The chunk of the document starting at `o`. -/
def chunkBytes (bs : List UInt8) (o : Nat) : List UInt8 := (bs.drop o).take 32

/-- A loaded `<32 x i8>`'s lanes: `loadValue` maps the bytes one to one. -/
def byteLanesOf (cb : List UInt8) : List (BitVec 8) :=
  cb.map fun b => BitVec.ofNat 8 b.toNat

/-- The `0xF7` lane mask. -/
def andF7 (l : List (BitVec 8)) : List (BitVec 8) :=
  l.map fun x => x &&& BitVec.ofInt 8 (-9)

/-- The `0xB7` lane comparison. -/
def eqB7 (l : List (BitVec 8)) : List (BitVec 1) :=
  l.map fun x => evalICmp .eq x (BitVec.ofInt 8 (-73))

/-- The packed lane comparisons, as `bitcastMask` reads them. -/
def chunkWord (cb : List UInt8) : BitVec 32 :=
  BitVec.ofNat 32 (lanesToNat (eqB7 (andF7 (byteLanesOf cb))))

/-! ### The lane test's meaning

`ofBool` at one, the two comparisons' values, and the byte classes. -/

/-- A width-one word's `ofBool` reading is the proposition it decides. -/
theorem ofBool_one_iff (p : Prop) [Decidable p] :
    (BitVec.ofBool (decide p) : BitVec 1) = 1 ↔ p := by
  by_cases hp : p <;> simp [hp]

/-- A width-one word's `ofBool` reading is false exactly at `false`. -/
theorem ofBool_zero_iff (b : Bool) : (BitVec.ofBool b : BitVec 1) = 0 ↔ b = false := by
  cases b <;> simp

theorem icmp_eq_one_iff {w : Nat} (x y : BitVec w) : evalICmp .eq x y = 1 ↔ x = y := by
  rw [show evalICmp .eq x y = BitVec.ofBool (decide (x = y)) from rfl]
  exact ofBool_one_iff _

theorem icmp_eq_zero_iff {w : Nat} (x y : BitVec w) : evalICmp .eq x y = 0 ↔ x ≠ y := by
  rw [show evalICmp .eq x y = BitVec.ofBool (decide (x = y)) from rfl,
    ofBool_zero_iff, decide_eq_false_iff_not]

/-- Masking a byte with `0xF7` and comparing against `0xB7` is the two-byte class. -/
theorem and_mask_eq_b7_iff (x : BitVec 8) :
    x &&& BitVec.ofInt 8 (-9) = BitVec.ofInt 8 (-73) ↔
      x = BitVec.ofInt 8 (-73) ∨ x = BitVec.ofInt 8 (-65) := by
  revert x
  decide

/-- A byte as a lane, at `0xB7`. -/
theorem ofNat8_eq_b7_iff (b : UInt8) :
    BitVec.ofNat 8 b.toNat = BitVec.ofInt 8 (-73) ↔ b = 0xB7 := by
  have h1 : (BitVec.ofInt 8 (-73) : BitVec 8).toNat = 183 := by decide
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, h1,
    Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)]
  constructor
  · intro h
    exact UInt8.toNat_inj.1 h
  · intro h
    subst h
    decide

/-- A byte as a lane, at `0xBF`. -/
theorem ofNat8_eq_bf_iff (b : UInt8) :
    BitVec.ofNat 8 b.toNat = BitVec.ofInt 8 (-65) ↔ b = 0xBF := by
  have h1 : (BitVec.ofInt 8 (-65) : BitVec 8).toNat = 191 := by decide
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, h1,
    Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)]
  constructor
  · intro h
    exact UInt8.toNat_inj.1 h
  · intro h
    subst h
    decide

/-- One byte's lane test, as the block runs it. -/
theorem lane_test_iff (b : UInt8) :
    evalICmp .eq (BitVec.ofNat 8 b.toNat &&& BitVec.ofInt 8 (-9))
        (BitVec.ofInt 8 (-73)) = 1 ↔
      (b = 0xB7 ∨ b = 0xBF) := by
  rw [icmp_eq_one_iff, and_mask_eq_b7_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl ((ofNat8_eq_b7_iff b).1 h)
    · exact Or.inr ((ofNat8_eq_bf_iff b).1 h)
  · rintro (h | h)
    · exact Or.inl ((ofNat8_eq_b7_iff b).2 h)
    · exact Or.inr ((ofNat8_eq_bf_iff b).2 h)

/-! ### The lane lists' lookups -/

theorem byteLanesOf_length (cb : List UInt8) : (byteLanesOf cb).length = cb.length := by
  simp [byteLanesOf]

theorem andF7_length (l : List (BitVec 8)) : (andF7 l).length = l.length := by
  simp [andF7]

theorem eqB7_length (l : List (BitVec 8)) : (eqB7 l).length = l.length := by
  simp [eqB7]

theorem laneChain_length (cb : List UInt8) :
    (eqB7 (andF7 (byteLanesOf cb))).length = cb.length := by
  rw [eqB7_length, andF7_length, byteLanesOf_length]

theorem laneChain_getElem?_some (cb : List UInt8) (k : Nat) {b : UInt8}
    (h : cb[k]? = some b) :
    (eqB7 (andF7 (byteLanesOf cb)))[k]? =
      some (evalICmp .eq (BitVec.ofNat 8 b.toNat &&& BitVec.ofInt 8 (-9))
        (BitVec.ofInt 8 (-73))) := by
  rw [eqB7, andF7, byteLanesOf, List.getElem?_map, List.getElem?_map,
    List.getElem?_map, h]
  rfl

theorem laneChain_getElem?_none (cb : List UInt8) (k : Nat) (h : cb[k]? = none) :
    (eqB7 (andF7 (byteLanesOf cb)))[k]? = none := by
  rw [eqB7, andF7, byteLanesOf, List.getElem?_map, List.getElem?_map,
    List.getElem?_map, h]
  rfl

/-! ### The chunk word

`lanesToNat` is zero exactly when no lane is set, and the lanes are set exactly at
the class bytes. -/

/-- `lanesToNat` is zero exactly when no lane is `1`. -/
theorem lanesToNat_eq_zero_iff (l : List (BitVec 1)) :
    lanesToNat l = 0 ↔ ∀ k : Nat, l[k]? ≠ some 1 := by
  induction l with
  | nil => simp [lanesToNat]
  | cons b bs ih =>
      have hb : (if b = 1 then (1 : Nat) else 0) = 0 ↔ b ≠ 1 := by
        by_cases h : b = 1 <;> simp [h]
      show ((if b = 1 then 1 else 0) + 2 * lanesToNat bs) = 0 ↔ _
      rw [Nat.add_eq_zero_iff, hb]
      constructor
      · rintro ⟨hb1, h2⟩
        rw [Nat.mul_eq_zero] at h2
        rcases h2 with h2 | h2
        · omega
        · rw [ih] at h2
          intro k
          cases k with
          | zero => simpa using hb1
          | succ k => simpa using h2 k
      · intro h
        refine ⟨?_, ?_⟩
        · have := h 0; simpa using this
        · rw [Nat.mul_eq_zero]
          right
          rw [ih]
          intro k; have := h (k + 1); simpa using this

/-- A width-one word's `ofBool` reading is set exactly at `true`. -/
theorem ofBool_bool_one_iff (b : Bool) : (BitVec.ofBool b : BitVec 1) = 1 ↔ b = true := by
  cases b <;> simp

/-- A thirty-two-bit word of a `lanesToNat` below `2 ^ 32` is zero exactly when the
lanes are. -/
theorem ofNat32_eq_zero_iff {X : Nat} (hX : X < 2 ^ 32) :
    (BitVec.ofNat 32 X = 0) ↔ X = 0 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat,
    show (0 : BitVec 32).toNat = 0 from rfl, Nat.mod_eq_of_lt hX]

/-- **The chunk word is zero exactly when the chunk is clean.** -/
theorem chunkWord_zero_iff (cb : List UInt8) (hlen : cb.length = 32) :
    chunkWord cb = 0 ↔ cb.any badByte = false := by
  have hlen' : (eqB7 (andF7 (byteLanesOf cb))).length = 32 := by
    rw [laneChain_length, hlen]
  have hlt : lanesToNat (eqB7 (andF7 (byteLanesOf cb))) < 2 ^ 32 := by
    have := JsonS1MasksIR.lanesToNat_lt (eqB7 (andF7 (byteLanesOf cb)))
    simpa [hlen'] using this
  rw [chunkWord, ofNat32_eq_zero_iff hlt, lanesToNat_eq_zero_iff]
  constructor
  · intro h
    rw [List.any_eq_false]
    intro x hx hbad
    rw [badByte_eq_true] at hbad
    obtain ⟨k, hklen, hk⟩ := List.mem_iff_getElem.1 hx
    have hkq : cb[k]? = some x := by
      rw [List.getElem?_eq_getElem hklen, hk]
    have h1 := laneChain_getElem?_some cb k hkq
    apply h k
    rw [h1, Option.some.injEq]
    exact (lane_test_iff x).2 hbad
  · intro h k hk
    cases hkq : cb[k]? with
    | none =>
        rw [laneChain_getElem?_none cb k hkq] at hk
        simp at hk
    | some b =>
        rw [laneChain_getElem?_some cb k hkq] at hk
        have heq : evalICmp .eq (BitVec.ofNat 8 b.toNat &&& BitVec.ofInt 8 (-9))
            (BitVec.ofInt 8 (-73)) = 1 := by
          simpa using hk
        have hbad : badByte b = true := by
          rw [badByte_eq_true]
          exact (lane_test_iff b).1 heq
        obtain ⟨hklen, hkb⟩ := List.getElem?_eq_some_iff.1 hkq
        have hmem : b ∈ cb := by
          rw [← hkb]
          exact List.getElem_mem hklen
        exact (List.any_eq_false.1 h b hmem) hbad

/-! ### The loop tests' bits

The mask `180` applies, and the two comparisons' values as one-bit words. -/

/-- `n &&& (2 ^ 30 - 32)` is `n` rounded down to a multiple of thirty-two. -/
theorem nat_and_mask30 (n : Nat) (hn : n < 2 ^ 30) :
    n &&& (2 ^ 30 - 32) = 32 * (n / 32) := by
  have hdiv : (n &&& (2 ^ 30 - 32)) / 32 = n / 32 := by
    rw [show (32 : Nat) = 2 ^ 5 from by decide, Nat.and_div_two_pow,
      show (2 ^ 30 - 2 ^ 5) / 2 ^ 5 = 2 ^ 25 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (show 0 < 2 ^ 5 from by decide),
      show (2 : Nat) ^ 25 * 2 ^ 5 = 2 ^ 30 from by decide]
    exact hn
  have hmod : (n &&& (2 ^ 30 - 32)) % 32 = 0 := by
    rw [show (32 : Nat) = 2 ^ 5 from by decide, Nat.and_mod_two_pow,
      show (2 ^ 30 - 2 ^ 5) % 2 ^ 5 = 0 from by decide]
    simp
  have h := Nat.div_add_mod (n &&& (2 ^ 30 - 32)) 32
  rw [hdiv, hmod] at h
  omega

/-- An unsigned comparison of two `64`-bit naturals, at a strict decrease. -/
theorem evalICmp_ugt_one {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : b < a) : evalICmp .ugt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 1 := by
  rw [show evalICmp .ugt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      BitVec.ofBool (BitVec.ult (BitVec.ofNat 64 b) (BitVec.ofNat 64 a)) from rfl,
    ofBool_bool_one_iff, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
  exact h

/-- The same, when the order does not hold. -/
theorem evalICmp_ugt_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a ≤ b) : evalICmp .ugt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 0 := by
  rw [show evalICmp .ugt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      BitVec.ofBool (BitVec.ult (BitVec.ofNat 64 b) (BitVec.ofNat 64 a)) from rfl,
    ofBool_zero_iff, BitVec.ult_eq_decide, decide_eq_false_iff_not,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt ha]
  omega

/-- Two `64`-bit naturals' equality test, at equal values. -/
theorem evalICmp_eq_one_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a = b) : evalICmp .eq (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 1 := by
  rw [icmp_eq_one_iff, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact h

/-- The same, at unequal values. -/
theorem evalICmp_eq_zero_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a ≠ b) : evalICmp .eq (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 0 := by
  rw [icmp_eq_zero_iff]
  intro hx
  apply h
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hx
  exact hx

/-! ### Chain steps for the scan's instruction shapes

The six blocks' instructions as `denoteCode` steps at the values the scan's
states carry.  The blocks make no calls, so `calls` is generic throughout. -/

theorem denoteCode_and64_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (c : BitVec 64) {x : BitVec 64} (ha : lookupName env a = some (.int 64 x))
    (is : List Instr) :
    denoteCode calls (.binop d .and 64 (.reg a) (.imm (.int 64 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 64 (x &&& c)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (by
    have h := BlockSemantics.evalInstr_binop (calls := calls) (s := stateAt env s) (d := d) (op := BinOp.and)
      (w := 64) (a := .reg a) (b := .imm (.int 64 c)) (x := x) (y := c)
      (r := (x &&& c).toNat)
      (ha := BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := BlockEval.evalOperand_lit_of (stateAt env s) 64 c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat, BitVec.toNat_and])
    rw [h, show (BitVec.ofNat 64 (x &&& c).toNat) = (x &&& c) from by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]])]
  rfl

theorem denoteCode_add64_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (c : BitVec 64) {x : BitVec 64} (ha : lookupName env a = some (.int 64 x))
    (is : List Instr) :
    denoteCode calls (.binop d .add 64 (.reg a) (.imm (.int 64 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 64 (x + c)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (by
    have h := BlockSemantics.evalInstr_binop (calls := calls) (s := stateAt env s) (d := d) (op := BinOp.add)
      (w := 64) (a := .reg a) (b := .imm (.int 64 c)) (x := x) (y := c)
      (r := (x + c).toNat)
      (ha := BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := BlockEval.evalOperand_lit_of (stateAt env s) 64 c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat, BitVec.toNat_add])
    rw [h, show (BitVec.ofNat 64 (x + c).toNat) = (x + c) from by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]])]
  rfl

theorem denoteCode_icmp_ugt64_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {x y : BitVec 64} (ha : lookupName env a = some (.int 64 x))
    (hb : lookupName env b = some (.int 64 y)) (is : List Instr) :
    denoteCode calls (.icmp d .ugt 64 (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (by
    have h := BlockSemantics.evalInstr_icmp (calls := calls) (s := stateAt env s) (d := d) (pred := .ugt)
      (w := 64) (a := .reg a) (b := .reg b) (x := x) (y := y)
      (ha := BlockEval.evalOperand_reg_of env s a (.int 64 x) ha)
      (hb := BlockEval.evalOperand_reg_of env s b (.int 64 y) hb)
    rw [h])]
  rfl

theorem denoteCode_icmp_eq32_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (c : BitVec 32) {x : BitVec 32} (ha : lookupName env a = some (.int 32 x))
    (is : List Instr) :
    denoteCode calls (.icmp d .eq 32 (.reg a) (.imm (.int 32 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (by
    have h := BlockSemantics.evalInstr_icmp (calls := calls) (s := stateAt env s) (d := d) (pred := .eq)
      (w := 32) (a := .reg a) (b := .imm (.int 32 c)) (x := x) (y := c)
      (ha := BlockEval.evalOperand_reg_of env s a (.int 32 x) ha)
      (hb := BlockEval.evalOperand_lit_of (stateAt env s) 32 c)
    rw [h])]
  rfl

/-- A loaded `<32 x i8>` at the thirty-two bytes it reads: `loadValue`'s byte-vector
arm maps the bytes one to one. -/
theorem step_load_vec8_32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {cb : List UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 32 = some cb) :
    evalInstr calls (stateAt env s) (.load d (.vec 32 (.int 8)) (.reg p)) =
      some (stateAt ((d, .vec 32 8 (byteLanesOf cb)) :: env) s) := by
  have hv : loadValue s.mem (.vec 32 (.int 8)) a = some (.vec 32 8 (byteLanesOf cb)) := by
    simp only [loadValue, hr, byteLanesOf]
  rw [BlockSemantics.evalInstr_load
    (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp) hv]
  simp [BlockEval.stateAt, State.bind]

theorem denoteCode_load_vec8_32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {cb : List UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 32 = some cb) (is : List Instr) :
    denoteCode calls (.load d (.vec 32 (.int 8)) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .vec 32 8 (byteLanesOf cb)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (step_load_vec8_32 calls env s d p hp hr)]

/-- A loaded byte. -/
theorem loadValue_i8_one {m : Mem} {a : Nat} {bt : UInt8}
    (hr : readBytes m a 1 = some [bt]) :
    loadValue m (.int 8) a = some (.int 8 (BitVec.ofNat 8 bt.toNat)) := by
  simp only [loadValue, show (8 + 7) / 8 = 1 from rfl,
    show (8 = 0) = False from by decide, ite_false, hr, bytesToNat, Nat.add_zero,
    Nat.mul_zero]

theorem step_load_i8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {bt : UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 1 = some [bt]) :
    evalInstr calls (stateAt env s) (.load d (.int 8) (.reg p)) =
      some (stateAt ((d, .int 8 (BitVec.ofNat 8 bt.toNat)) :: env) s) := by
  have hv := loadValue_i8_one (m := s.mem) (a := a) (bt := bt) hr
  rw [BlockSemantics.evalInstr_load
    (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp) hv]
  simp [BlockEval.stateAt, State.bind]

theorem denoteCode_load_i8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {bt : UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hr : readBytes s.mem a 1 = some [bt]) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 bt.toNat)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _ (step_load_i8 calls env s d p hp hr)]

/-- A block's step, read back as its body run and its terminator. -/
theorem prefilter_step_of (calls : Calls) (s : State) (name : String) (b : Block) (s' : State)
    (hpc : s.pc = name) (hfind : tapeStagingFunction.findBlock name = some b)
    (hbody : denoteCode calls b.instrs s = some s') :
    LeanLLVM.step calls tapeStagingFunction s = execTerm s' b.term := by
  simp only [LeanLLVM.step, hpc, hfind, hbody]

/-- A lane-wise comparison against a splat, in the shape the block feeds it. -/
theorem icmpLanes_eq_replicate (l : List (BitVec 8)) (c : BitVec 8) :
    icmpLanes .eq l (List.replicate l.length c) = l.map fun x => evalICmp .eq x c := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      show evalICmp .eq x c :: icmpLanes .eq xs (List.replicate xs.length c) =
        evalICmp .eq x c :: xs.map fun x => evalICmp .eq x c
      rw [ih]

/-- A lane-wise `and` against a splat. -/
theorem binopLanes_and_replicate (l : List (BitVec 8)) (c : BitVec 8) :
    binopLanes .and l (List.replicate l.length c) = some (l.map fun x => x &&& c) := by
  have h := JsonS1MasksIR.zipReplicate_mapM l c
    (fun x y => evalBinop .and x y) (fun x => x &&& c) (fun x => rfl)
  simpa [binopLanes] using h

/-- Two `64`-bit naturals' sum as a word. -/
theorem ofNat_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt h]

local macro "pf_lk" : tactic => `(tactic|
  (repeat rw [lookupName_cons_ne _ _ (by decide)]
   first | rw [lookupName_cons_self] | assumption | rfl))

/-! ### The six blocks' steps -/

/-- Block `180`'s step: `%181` is the masked length. -/
theorem step180 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) (pre : Option String)
    {nw : BitVec 64} (h1 : lookupName env "%1" = some (.int 64 nw)) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "180", pre⟩ =
      .jump ⟨("%181", .int 64 (nw &&& BitVec.ofInt 64 1073741792)) :: env,
        mem, nxt, "182", some "180"⟩ := by
  let s : State := ⟨env, mem, nxt, "180", pre⟩
  have hbody : denoteCode calls p180.instrs s =
      some ⟨("%181", .int 64 (nw &&& BitVec.ofInt 64 1073741792)) :: env,
        mem, nxt, "180", pre⟩ := by
    show denoteCode calls [.binop "%181" .and 64 (.reg "%1") (.imm (.int 64 (BitVec.ofInt 64 1073741792)))]
      (stateAt env s) = _
    rw [denoteCode_and64_imm calls env s "%181" "%1" (BitVec.ofInt 64 1073741792) h1 []]
    rw [denoteCode_nil]
    dsimp only [BlockEval.stateAt]
  rw [prefilter_step_of calls s "180" p180 _ rfl findBlock_180 hbody]
  rw [show p180.term = .br "182" from rfl, JsonEntrySteps.execTerm_br]

/-- The phi list of block `182`. -/
def p182PhiList : List (String × Operand) :=
  [("180", lit 64 0), ("188", .reg "%184")]

/-- The phi list of block `195`. -/
def p195PhiList : List (String × Operand) :=
  [("199", .reg "%200"), ("186", .reg "%181")]

/-- Block `182`'s step: the chunk test. -/
theorem step182 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) (pred : String)
    {nw x : BitVec 64} {op : Operand}
    (hinc : phiIncoming pred p182PhiList = some op)
    (hop : evalOperand (stateAt env ⟨env, mem, nxt, "182", some pred⟩) op =
      some (.int 64 x))
    (h1 : lookupName env "%1" = some (.int 64 nw)) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "182", some pred⟩ =
      if evalICmp .ugt (x + BitVec.ofInt 64 32) nw = 1
      then .jump ⟨("%185", .int 1 1) :: ("%184", .int 64 (x + BitVec.ofInt 64 32)) ::
              ("%183", .int 64 x) :: env, mem, nxt, "186", some "182"⟩
      else .jump ⟨("%185", .int 1 0) :: ("%184", .int 64 (x + BitVec.ofInt 64 32)) ::
              ("%183", .int 64 x) :: env, mem, nxt, "188", some "182"⟩ := by
  let s : State := ⟨env, mem, nxt, "182", some pred⟩
  let y : BitVec 64 := x + BitVec.ofInt 64 32
  let bit : BitVec 1 := evalICmp .ugt y nw
  have hbody : denoteCode calls p182.instrs s =
      some ⟨("%185", .int 1 bit) :: ("%184", .int 64 y) :: ("%183", .int 64 x) :: env,
        mem, nxt, "182", some pred⟩ := by
    show denoteCode calls [.phi "%183" (.int 64) p182PhiList,
        .binop "%184" .add 64 (.reg "%183") (.imm (.int 64 (BitVec.ofInt 64 32))),
        .icmp "%185" .ugt 64 (.reg "%184") (.reg "%1")] (stateAt env s) = _
    rw [denoteCode_phi calls env s "%183" (.int 64) p182PhiList (hpre := rfl) hinc hop _
      (by decide)]
    rw [denoteCode_add64_imm calls (("%183", .int 64 x) :: env) s "%184" "%183"
      (BitVec.ofInt 64 32) (by pf_lk) _]
    rw [denoteCode_icmp_ugt64_reg calls
      (("%184", .int 64 y) :: ("%183", .int 64 x) :: env) s "%185" "%184" "%1"
      (by pf_lk) (by pf_lk) _]
    rw [denoteCode_nil]
    dsimp only [BlockEval.stateAt]
  rw [prefilter_step_of calls s "182" p182 _ rfl findBlock_182 hbody]
  rw [show p182.term = .condbr (.reg "%185") "186" "188" from rfl]
  by_cases hb : bit = 1
  · rw [if_pos hb]
    rw [JsonEntrySteps.execTerm_condbr_true (c := .reg "%185") (t := "186") (f := "188")
      (by pf_lk) hb, hb]
  · rw [if_neg hb]
    have hb0 : bit = 0 := by
      rcases bitVec1_eq_zero_or_one bit with h | h
      · exact h
      · exact absurd h hb
    rw [JsonEntrySteps.execTerm_condbr_false (c := .reg "%185") (t := "186") (f := "188")
      (by pf_lk) hb0, hb0]

/-- Block `186`'s step: the `32 | n` end, at any state the block is entered in. -/
theorem step186 (calls : Calls) (st : State) (hpc : st.pc = "186")
    (hpre : st.pre = some "182") {m n : Nat}
    (h181 : lookupName st.env "%181" = some (.int 64 (BitVec.ofNat 64 m)))
    (h1 : lookupName st.env "%1" = some (.int 64 (BitVec.ofNat 64 n))) :
    LeanLLVM.step calls tapeStagingFunction st =
      if evalICmp .eq (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) = 1
      then .jump ⟨("%187", .int 1 1) :: st.env, st.mem, st.next, "202", some "186"⟩
      else .jump ⟨("%187", .int 1 0) :: st.env, st.mem, st.next, "195", some "186"⟩ := by
  let bit : BitVec 1 := evalICmp .eq (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)
  have hbody : denoteCode calls p186.instrs st =
      some ⟨("%187", .int 1 bit) :: st.env, st.mem, st.next, "186", some "182"⟩ := by
    show denoteCode calls [.icmp "%187" .eq 64 (.reg "%181") (.reg "%1")]
      (stateAt st.env st) = _
    rw [denoteCode_icmp_eq_reg calls st.env st "%187" "%181" "%1" h181 h1 []]
    rw [denoteCode_nil]
    dsimp only [BlockEval.stateAt]
    rw [hpc, hpre]
  have hstep : LeanLLVM.step calls tapeStagingFunction st = execTerm
      ⟨("%187", .int 1 bit) :: st.env, st.mem, st.next, "186", some "182"⟩
      p186.term := by
    simp only [LeanLLVM.step, hpc, findBlock_186, hbody]
  rw [hstep]
  rw [show p186.term = .condbr (.reg "%187") "202" "195" from rfl]
  by_cases hb : bit = 1
  · rw [if_pos hb]
    rw [JsonEntrySteps.execTerm_condbr_true (c := .reg "%187") (t := "202") (f := "195")
      (by pf_lk) hb, hb]
  · rw [if_neg hb]
    have hb0 : bit = 0 := by
      rcases bitVec1_eq_zero_or_one bit with h | h
      · exact h
      · exact absurd h hb
    rw [JsonEntrySteps.execTerm_condbr_false (c := .reg "%187") (t := "202") (f := "195")
      (by pf_lk) hb0, hb0]

/-- Block `188`'s step: one chunk's lane test. -/
theorem step188 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat)
    {l : Limits} {bs : List UInt8} {fr : StageFrame l bs} {o : Nat} {cb : List UInt8}
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h183 : lookupName env "%183" = some (.int 64 (BitVec.ofNat 64 o)))
    (ho : o < 2 ^ 63)
    (hread : readBytes mem (fr.data + o) 32 = some cb)
    (hcb : cb.length = 32) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "188", some "182"⟩ =
      if evalICmp .eq (chunkWord cb) (BitVec.ofInt 32 0) = 1
      then .jump ⟨("%194", .int 1 1) :: ("%193", .int 32 (chunkWord cb)) ::
              ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf cb)))) ::
              ("%191", .vec 32 8 (andF7 (byteLanesOf cb))) ::
              ("%190", .vec 32 8 (byteLanesOf cb)) ::
              ("%189", .ptr (fr.data + o)) :: env, mem, nxt, "182", some "188"⟩
      else .jump ⟨("%194", .int 1 0) :: ("%193", .int 32 (chunkWord cb)) ::
              ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf cb)))) ::
              ("%191", .vec 32 8 (andF7 (byteLanesOf cb))) ::
              ("%190", .vec 32 8 (byteLanesOf cb)) ::
              ("%189", .ptr (fr.data + o)) :: env, mem, nxt, "202", some "188"⟩ := by
  let s : State := ⟨env, mem, nxt, "188", some "182"⟩
  let rest : List (String × Value) :=
    [("%194", .int 1 0), ("%193", .int 32 (chunkWord cb)),
     ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf cb)))),
     ("%191", .vec 32 8 (andF7 (byteLanesOf cb))),
     ("%190", .vec 32 8 (byteLanesOf cb)), ("%189", .ptr (fr.data + o))]
  let bit : BitVec 1 := evalICmp .eq (chunkWord cb) (BitVec.ofInt 32 0)
  have hcb' : (byteLanesOf cb).length = 32 := by rw [byteLanesOf_length, hcb]
  have hsg : ((BitVec.ofNat 64 o).signExtend 64).toNat = o := by
    rw [BitVec.signExtend_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]
  have hbody : denoteCode calls p188.instrs s =
      some ⟨("%194", .int 1 bit) :: ("%193", .int 32 (chunkWord cb)) ::
        ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf cb)))) ::
        ("%191", .vec 32 8 (andF7 (byteLanesOf cb))) ::
        ("%190", .vec 32 8 (byteLanesOf cb)) ::
        ("%189", .ptr (fr.data + o)) :: env, mem, nxt, "188", some "182"⟩ := by
    show denoteCode calls [.gep "%189" (.int 8) (.reg "%0") (.reg "%183"),
        .load "%190" (.vec 32 (.int 8)) (.reg "%189"),
        .binopVec "%191" .and 32 8 (.reg "%190")
          (.imm (.splat 32 8 (BitVec.ofInt 8 (-9)))),
        .icmpVec "%192" .eq 32 8 (.reg "%191")
          (.imm (.splat 32 8 (BitVec.ofInt 8 (-73)))),
        .bitcastMask "%193" 32 (.reg "%192"),
        .icmp "%194" .eq 32 (.reg "%193") (.imm (.int 32 (BitVec.ofInt 32 0)))] (stateAt env s) = _
    rw [denoteCode_gep8_reg calls env s "%189" "%0" "%183" h0 h183 (by rw [hsg]; exact ho)]
    rw [hsg]
    rw [denoteCode_load_vec8_32 calls
      (("%189", .ptr (fr.data + o)) :: env) s "%190" "%189" (by pf_lk) hread]
    rw [denoteCode_binopVec calls
      (("%190", .vec 32 8 (byteLanesOf cb)) :: ("%189", .ptr (fr.data + o)) :: env) s
      "%191" .and 32 8 (.reg "%190") (.imm (.splat 32 8 (BitVec.ofInt 8 (-9))))
      (BlockEval.evalOperand_reg_of _ _ "%190" (.vec 32 8 (byteLanesOf cb)) (by pf_lk))
      (by simp [evalOperand, Const.toValue])
      (vecLanes_self (l := byteLanesOf cb) (by rw [byteLanesOf_length, hcb]))
      (vecLanes_self (l := List.replicate 32 (BitVec.ofInt 8 (-9))) (by simp))
      (show binopLanes BinOp.and (byteLanesOf cb)
          (List.replicate 32 (BitVec.ofInt 8 (-9))) = some (andF7 (byteLanesOf cb)) from by
        have h := binopLanes_and_replicate (byteLanesOf cb) (BitVec.ofInt 8 (-9))
        rw [show (byteLanesOf cb).length = 32 from by rw [byteLanesOf_length, hcb]] at h
        exact h)]
    rw [denoteCode_icmpVec calls
      (("%191", .vec 32 8 (andF7 (byteLanesOf cb))) ::
        ("%190", .vec 32 8 (byteLanesOf cb)) :: ("%189", .ptr (fr.data + o)) :: env) s
      "%192" .eq 32 8 (.reg "%191") (.imm (.splat 32 8 (BitVec.ofInt 8 (-73))))
      (BlockEval.evalOperand_reg_of _ _ "%191" (.vec 32 8 (andF7 (byteLanesOf cb))) (by pf_lk))
      (by simp [evalOperand, Const.toValue])
      (vecLanes_self (l := andF7 (byteLanesOf cb))
        (by rw [andF7_length, byteLanesOf_length, hcb]))
      (vecLanes_self (l := List.replicate 32 (BitVec.ofInt 8 (-73))) (by simp))]
    rw [show icmpLanes .eq (andF7 (byteLanesOf cb))
        (List.replicate 32 (BitVec.ofInt 8 (-73))) = eqB7 (andF7 (byteLanesOf cb)) from by
      rw [show (32 : Nat) = (andF7 (byteLanesOf cb)).length from by
          rw [andF7_length, byteLanesOf_length, hcb]]
      exact icmpLanes_eq_replicate _ _]
    rw [denoteCode_bitcastMask calls
      (("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf cb)))) ::
        ("%191", .vec 32 8 (andF7 (byteLanesOf cb))) ::
        ("%190", .vec 32 8 (byteLanesOf cb)) :: ("%189", .ptr (fr.data + o)) :: env) s
      "%193" 32 (.reg "%192")
      (BlockEval.evalOperand_reg_of _ _ "%192" (.vec 32 1 (eqB7 (andF7 (byteLanesOf cb)))) (by pf_lk))
      (by rw [eqB7_length, andF7_length, byteLanesOf_length, hcb])]
    rw [show BitVec.ofNat 32 (lanesToNat (eqB7 (andF7 (byteLanesOf cb)))) = chunkWord cb
      from rfl]
    rw [denoteCode_icmp_eq32_imm calls
      (("%193", .int 32 (chunkWord cb)) ::
        ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf cb)))) ::
        ("%191", .vec 32 8 (andF7 (byteLanesOf cb))) ::
        ("%190", .vec 32 8 (byteLanesOf cb)) :: ("%189", .ptr (fr.data + o)) :: env) s
      "%194" "%193" (BitVec.ofInt 32 0) (by pf_lk) []]
    rw [denoteCode_nil]
    dsimp only [BlockEval.stateAt]
  rw [prefilter_step_of calls s "188" p188 _ rfl findBlock_188 hbody]
  rw [show p188.term = .condbr (.reg "%194") "182" "202" from rfl]
  by_cases hb : bit = 1
  · rw [if_pos hb]
    rw [JsonEntrySteps.execTerm_condbr_true (c := .reg "%194") (t := "182") (f := "202")
      (by pf_lk) hb, hb]
  · rw [if_neg hb]
    have hb0 : bit = 0 := by
      rcases bitVec1_eq_zero_or_one bit with h | h
      · exact h
      · exact absurd h hb
    rw [JsonEntrySteps.execTerm_condbr_false (c := .reg "%194") (t := "182") (f := "202")
      (by pf_lk) hb0, hb0]

/-- The switch's selection at the prefilter's two case labels. -/
theorem find_prefilter_switch (bb : BitVec 8) :
    ((([(Const.int 8 (BitVec.ofInt 8 (-73)), "202"),
        (Const.int 8 (BitVec.ofInt 8 (-65)), "202")].find?
        (fun c => c.1.toValue = some (Value.int 8 bb))).map (·.2)).getD "199") =
      if bb = BitVec.ofInt 8 (-73) ∨ bb = BitVec.ofInt 8 (-65) then "202" else "199" := by
  by_cases h1 : bb = BitVec.ofInt 8 (-73)
  · rw [if_pos (Or.inl h1)]
    simp only [List.find?_cons, Const.toValue, Option.some.injEq, Value.int.injEq,
      heq_iff_eq, true_and, h1, if_true, Option.map_some]
    rfl
  · by_cases h2 : bb = BitVec.ofInt 8 (-65)
    · rw [if_pos (Or.inr h2)]
      simp only [List.find?_cons, Const.toValue, Option.some.injEq, Value.int.injEq,
        heq_iff_eq, true_and, h1, if_false, h2, if_true, Option.map_some]
      rfl
    · rw [if_neg (by tauto)]
      have hd1 : decide (BitVec.ofInt 8 (-73) = bb) = false := by
        rw [decide_eq_false_iff_not]
        intro h
        exact h1 h.symm
      have hd2 : decide (BitVec.ofInt 8 (-65) = bb) = false := by
        rw [decide_eq_false_iff_not]
        intro h
        exact h2 h.symm
      simp only [List.find?_cons, Const.toValue, Option.some.injEq, Value.int.injEq,
        heq_iff_eq, true_and, hd1, hd2, List.find?_nil, Option.map_none, Option.getD_none]

/-- Block `195`'s step: one tail byte and the two-value switch. -/
theorem step195 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) (pred : String)
    {data : Nat} {j : Nat} {bt : UInt8} {op : Operand}
    (hinc : phiIncoming pred p195PhiList = some op)
    (hop : evalOperand (stateAt env ⟨env, mem, nxt, "195", some pred⟩) op =
      some (.int 64 (BitVec.ofNat 64 j)))
    (h0 : lookupName env "%0" = some (.ptr data))
    (hj : j < 2 ^ 63)
    (hread : readBytes mem (data + j) 1 = some [bt]) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "195", some pred⟩ =
      .jump ⟨("%198", .int 8 (BitVec.ofNat 8 bt.toNat)) ::
              ("%197", .ptr (data + j)) ::
              ("%196", .int 64 (BitVec.ofNat 64 j)) :: env, mem, nxt,
              (if BitVec.ofNat 8 bt.toNat = BitVec.ofInt 8 (-73) ∨
                BitVec.ofNat 8 bt.toNat = BitVec.ofInt 8 (-65) then "202" else "199"),
              some "195"⟩ := by
  let s : State := ⟨env, mem, nxt, "195", some pred⟩
  have hsg : ((BitVec.ofNat 64 j).signExtend 64).toNat = j := by
    rw [BitVec.signExtend_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  have hbody : denoteCode calls p195.instrs s =
      some ⟨("%198", .int 8 (BitVec.ofNat 8 bt.toNat)) ::
        ("%197", .ptr (data + j)) ::
        ("%196", .int 64 (BitVec.ofNat 64 j)) :: env, mem, nxt, "195", some pred⟩ := by
    show denoteCode calls [.phi "%196" (.int 64) p195PhiList,
        .gep "%197" (.int 8) (.reg "%0") (.reg "%196"),
        .load "%198" (.int 8) (.reg "%197")] (stateAt env s) = _
    rw [denoteCode_phi calls env s "%196" (.int 64) p195PhiList (hpre := rfl) hinc hop _
      (by decide)]
    rw [denoteCode_gep8_reg calls (("%196", .int 64 (BitVec.ofNat 64 j)) :: env) s
      "%197" "%0" "%196" h0 (by pf_lk) (by rw [hsg]; exact hj)]
    rw [hsg]
    rw [denoteCode_load_i8 calls
      (("%197", .ptr (data + j)) :: ("%196", .int 64 (BitVec.ofNat 64 j)) :: env) s
      "%198" "%197" (by pf_lk) hread []]
    rw [denoteCode_nil]
    dsimp only [BlockEval.stateAt]
  rw [prefilter_step_of calls s "195" p195 _ rfl findBlock_195 hbody]
  rw [show p195.term = .switch (.int 8) (.reg "%198") "199"
    [(.int 8 (BitVec.ofInt 8 (-73)), "202"),
     (.int 8 (BitVec.ofInt 8 (-65)), "202")] from rfl]
  rw [show execTerm _ (.switch (.int 8) (.reg "%198") "199"
    [(.int 8 (BitVec.ofInt 8 (-73)), "202"),
     (.int 8 (BitVec.ofInt 8 (-65)), "202")]) =
      .jump ⟨("%198", .int 8 (BitVec.ofNat 8 bt.toNat)) ::
        ("%197", .ptr (data + j)) ::
        ("%196", .int 64 (BitVec.ofNat 64 j)) :: env,
        mem, nxt,
        (if BitVec.ofNat 8 bt.toNat = BitVec.ofInt 8 (-73) ∨
          BitVec.ofNat 8 bt.toNat = BitVec.ofInt 8 (-65) then "202" else "199"),
        some "195"⟩ from by
    simp only [execTerm]
    rw [show (evalOperand (⟨("%198", .int 8 (BitVec.ofNat 8 bt.toNat)) ::
        ("%197", .ptr (data + j)) ::
        ("%196", .int 64 (BitVec.ofNat 64 j)) :: env, mem, nxt, "195", some pred⟩ : State)
          (.reg "%198")) = some (.int 8 (BitVec.ofNat 8 bt.toNat)) from by pf_lk]
    simp only [if_true, find_prefilter_switch]]

/-- Block `199`'s step: the tail's advance and end test. -/
theorem step199 (calls : Calls) (env : Env) (mem : Mem) (nxt : Nat) {j n : Nat}
    (h196 : lookupName env "%196" = some (.int 64 (BitVec.ofNat 64 j)))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 n)))
    (hj : j + 1 < 2 ^ 64) :
    LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "199", some "195"⟩ =
      if evalICmp .eq (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 n) = 1
      then .jump ⟨("%201", .int 1 1) :: ("%200", .int 64 (BitVec.ofNat 64 (j + 1))) ::
              env, mem, nxt, "202", some "199"⟩
      else .jump ⟨("%201", .int 1 0) :: ("%200", .int 64 (BitVec.ofNat 64 (j + 1))) ::
              env, mem, nxt, "195", some "199"⟩ := by
  let s : State := ⟨env, mem, nxt, "199", some "195"⟩
  let y : BitVec 64 := BitVec.ofNat 64 j + BitVec.ofInt 64 1
  let bit : BitVec 1 := evalICmp .eq y (BitVec.ofNat 64 n)
  have hy : y = BitVec.ofNat 64 (j + 1) := by
    show BitVec.ofNat 64 j + BitVec.ofInt 64 1 = BitVec.ofNat 64 (j + 1)
    rw [show (BitVec.ofInt 64 1 : BitVec 64) = BitVec.ofNat 64 1 from by decide]
    exact ofNat_add_ofNat (by omega)
  have hbody : denoteCode calls p199.instrs s =
      some ⟨("%201", .int 1 bit) :: ("%200", .int 64 y) :: env, mem, nxt, "199", some "195"⟩ := by
    show denoteCode calls [.binop "%200" .add 64 (.reg "%196") (.imm (.int 64 (BitVec.ofInt 64 1))),
        .icmp "%201" .eq 64 (.reg "%200") (.reg "%1")] (stateAt env s) = _
    rw [denoteCode_add64_imm calls env s "%200" "%196" (BitVec.ofInt 64 1) h196 _]
    rw [denoteCode_icmp_eq_reg calls (("%200", .int 64 y) :: env) s "%201" "%200" "%1"
      (by pf_lk) (by pf_lk) []]
    rw [denoteCode_nil]
    dsimp only [BlockEval.stateAt]
  rw [prefilter_step_of calls s "199" p199 _ rfl findBlock_199 hbody]
  rw [show p199.term = .condbr (.reg "%201") "202" "195" from rfl]
  rw [← hy]
  by_cases hb : bit = 1
  · rw [if_pos hb]
    rw [JsonEntrySteps.execTerm_condbr_true (c := .reg "%201") (t := "202") (f := "195")
      (by pf_lk) hb, hb]
  · rw [if_neg hb]
    have hb0 : bit = 0 := by
      rcases bitVec1_eq_zero_or_one bit with h | h
      · exact h
      · exact absurd h hb
    rw [JsonEntrySteps.execTerm_condbr_false (c := .reg "%201") (t := "202") (f := "195")
      (by pf_lk) hb0, hb0]

/-! ### Reads at the scan's offsets -/

theorem readBytes_chunk {l : Limits} {bs : List UInt8} {fr : StageFrame l bs} {mem : Mem}
    {o : Nat} (hdata : readBytes mem fr.data bs.length = some bs) (ho : o + 32 ≤ bs.length) :
    readBytes mem (fr.data + o) 32 = some (chunkBytes bs o) := by
  obtain ⟨-, hdrop⟩ := readBytes_split mem fr.data o (bs.length - o) (by
    rw [show o + (bs.length - o) = bs.length from by omega]
    exact hdata)
  obtain ⟨h32, -⟩ := readBytes_split mem (fr.data + o) 32 (bs.length - o - 32) (by
    rw [show 32 + (bs.length - o - 32) = bs.length - o from by omega]
    exact hdrop)
  exact h32

theorem chunkBytes_length {bs : List UInt8} {o : Nat} (ho : o + 32 ≤ bs.length) :
    (chunkBytes bs o).length = 32 := by
  rw [chunkBytes, List.length_take, List.length_drop]
  omega

theorem mem_chunkBytes {x : UInt8} {bs : List UInt8} {o : Nat}
    (hx : x ∈ chunkBytes bs o) : x ∈ bs :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- A clean chunk extends a clean prefix by thirty-two bytes. -/
theorem noHi_add32 {bs : List UInt8} {m : Nat} (hno : noHi bs m)
    (hclean : (chunkBytes bs m).any badByte = false) (hm : m + 32 ≤ bs.length) :
    noHi bs (m + 32) := by
  intro k hk
  by_cases hkm : k < m
  · exact hno k hkm
  · have hk32 : k - m < 32 := by omega
    have hchunk : (chunkBytes bs m)[k - m]? = bs[k]? := by
      rw [chunkBytes, List.getElem?_take, List.getElem?_drop, if_pos hk32]
      congr 1
      omega
    rw [← hchunk]
    have hnb : ∀ b, (chunkBytes bs m)[k - m]? = some b → b ≠ 0xB7 ∧ b ≠ 0xBF := by
      intro b hb
      have hmem : b ∈ chunkBytes bs m := by
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hb
        rw [← hget]
        exact List.getElem_mem hlt
      have hnot := List.any_eq_false.1 hclean b hmem
      rw [badByte_eq_true] at hnot
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
    cases hc : (chunkBytes bs m)[k - m]? with
    | none => simp
    | some b =>
        have hb := hnb b hc
        simpa [Option.some.injEq] using hb

/-- The byte at a landed index. -/
theorem getElem?_getD {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    bs[j]? = some (bs.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem getD_mem {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    bs.getD j 0 ∈ bs := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (getElem?_getD hj)
  rw [← hget]
  exact List.getElem_mem hlt

theorem readBytes_byte {l : Limits} {bs : List UInt8} {fr : StageFrame l bs} {mem : Mem}
    {j : Nat} (hdata : readBytes mem fr.data bs.length = some bs) (hj : j < bs.length) :
    readBytes mem (fr.data + j) 1 = some [bs.getD j 0] := by
  rw [JsonEntrySteps.readBytes_one, readByte_of_readBytes hdata hj]
  rfl

/-- The mask `180` applies. -/
theorem and_mask_ofNat {n : Nat} (hn : n < 2 ^ 30) :
    BitVec.ofNat 64 n &&& BitVec.ofInt 64 1073741792 = BitVec.ofNat 64 (32 * (n / 32)) := by
  rw [show (BitVec.ofInt 64 1073741792 : BitVec 64) = BitVec.ofNat 64 1073741792
    from by decide]
  rw [BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 1073741792 < 2 ^ 64),
    show (1073741792 : Nat) = 2 ^ 30 - 32 from by decide, nat_and_mask30 n hn,
    Nat.mod_eq_of_lt (by omega : 32 * (n / 32) < 2 ^ 64)]

/-- The chunk test at a clean chunk. -/
theorem chunk_test_zero (cb : List UInt8) (hcb : cb.length = 32)
    (h : cb.any badByte = false) :
    evalICmp .eq (chunkWord cb) (BitVec.ofInt 32 0) = 1 := by
  rw [(chunkWord_zero_iff cb hcb).2 h, icmp_eq_one_iff]
  decide

/-- The chunk test at a chunk with a match. -/
theorem chunk_test_one (cb : List UInt8) (hcb : cb.length = 32)
    (h : cb.any badByte = true) :
    evalICmp .eq (chunkWord cb) (BitVec.ofInt 32 0) = 0 := by
  rw [icmp_eq_zero_iff]
  intro hz
  have h0 : cb.any badByte = false :=
    (chunkWord_zero_iff cb hcb).1 (by rw [hz]; decide)
  rw [h0] at h
  cases h

/-! ### The scan's cell supply -/

theorem lookupName_append_cells (cells : List (String × Value)) (env : Env) (r : String)
    (h : cells.all (fun c => c.1 != r) = true) :
    lookupName (cells ++ env) r = lookupName env r := by
  induction cells with
  | nil => rfl
  | cons c cs ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hc, hcs⟩ := h
      have hc' : c.1 ≠ r := (bne_iff_ne).1 hc
      show lookupName ((c.1, c.2) :: (cs ++ env)) r = lookupName env r
      rw [lookupName_cons_ne c.2 (cs ++ env) hc']
      exact ih hcs

/-- A push named by the state's own environment equation, with its register names
written out so the test is closed. -/
theorem walkCells_of_append {l : Limits} {bs : List UInt8} {fr : StageFrame l bs}
    {s : State} (cs : List (String × Value)) (names : List String)
    (hnames : cs.map (·.1) = names)
    (hall : names.all (fun d => prefilterDests.contains d) = true)
    (hcells : WalkCells fr s) {st : State} (henv : st.env = cs ++ s.env) :
    WalkCells fr st := by
  obtain ⟨h10, h9, h0, h70, h1, h60, h111, h170, h64, h67, h47, h11, h17, h12⟩ := hcells
  have h : (cs.map (·.1)).all (fun d => prefilterDests.contains d) = true := by
    rw [hnames]; exact hall
  have hd : ∀ c ∈ cs, c.1 ∈ prefilterDests := by
    intro c hc
    have := List.all_eq_true.1 h c.1 (List.mem_map_of_mem (f := (·.1)) hc)
    exact List.contains_iff_mem.1 this
  have hr : ∀ r ∈ walkCellNames, cs.all (fun c => c.1 != r) = true := by
    intro r hr0
    exact List.all_eq_true.2 fun c hc => by
      rw [bne_iff_ne]
      exact Ne.symm (walkCellName_ne_prefilterDest (hd c hc) hr0)
  rcases st with ⟨env', mem', nxt', pc', pre'⟩
  simp only at henv
  subst henv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lookupName_append_cells cs s.env "%10" (hr "%10" (by decide))]; exact h10
  · rw [lookupName_append_cells cs s.env "%9" (hr "%9" (by decide))]; exact h9
  · rw [lookupName_append_cells cs s.env "%0" (hr "%0" (by decide))]; exact h0
  · rw [lookupName_append_cells cs s.env "%70" (hr "%70" (by decide))]; exact h70
  · rw [lookupName_append_cells cs s.env "%1" (hr "%1" (by decide))]; exact h1
  · rw [lookupName_append_cells cs s.env "%60" (hr "%60" (by decide))]; exact h60
  · rw [lookupName_append_cells cs s.env "%111" (hr "%111" (by decide))]; exact h111
  · rw [lookupName_append_cells cs s.env "%170" (hr "%170" (by decide))]; exact h170
  · rw [lookupName_append_cells cs s.env "%64" (hr "%64" (by decide))]; exact h64
  · rw [lookupName_append_cells cs s.env "%67" (hr "%67" (by decide))]; exact h67
  · rw [lookupName_append_cells cs s.env "%47" (hr "%47" (by decide))]; exact h47
  · rw [lookupName_append_cells cs s.env "%11" (hr "%11" (by decide))]; exact h11
  · rw [lookupName_append_cells cs s.env "%17" (hr "%17" (by decide))]; exact h17
  · rw [lookupName_append_cells cs s.env "%12" (hr "%12" (by decide))]; exact h12

/-! ### The two loops' invariants -/

/-- The chunk loop's head. -/
def VecInv {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (i : Nat)
    (s : State) : Prop :=
  s.pc = "182" ∧
  s.pre = some (if i = 0 then "180" else "188") ∧
  (i = 0 ∨ lookupName s.env "%184" = some (.int 64 (BitVec.ofNat 64 (32 * i)))) ∧
  lookupName s.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
  lookupName s.env "%181" = some (.int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) ∧
  lookupName s.env "%0" = some (.ptr fr.data) ∧
  i ≤ bs.length / 32 ∧ noHi bs (32 * i)

/-- A counted run from the scan's head: the endpoint, the path, and its length. -/
structure ScanStep (calls : Calls) {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (s : State) (bound : Nat) where
  /-- The endpoint. -/
  st : State
  /-- The path. -/
  p : Path calls tapeStagingFunction (fun _ => True) s st
  /-- The path's length. -/
  len : Nat
  /-- The length bounds the path. -/
  hlenp : p.length ≤ len
  /-- The bound bounds the length. -/
  hlenb : len ≤ bound

/-- The chunk loop's two exits. -/
def VecOut {l : Limits} (calls : Calls) (bs : List UInt8) (fr : StageFrame l bs)
    (i : Nat) (s : State) : Prop :=
  (∃ (sw : ScanStep calls fr s (2 * (bs.length / 32 - i) + 1)),
      sw.st.pc = "186" ∧ sw.st.pre = some "182" ∧ sw.st.mem = s.mem ∧
      noHi bs (32 * (bs.length / 32)) ∧
      lookupName sw.st.env "%181" =
        some (.int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) ∧
      lookupName sw.st.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName sw.st.env "%0" = some (.ptr fr.data) ∧
      WalkCells fr sw.st) ∨
  (∃ (sw : ScanStep calls fr s (2 * (bs.length / 32 - i) + 1)),
      sw.st.pc = "202" ∧ sw.st.pre = some "188" ∧ sw.st.mem = s.mem ∧
      bs.any badByte = true ∧ WalkCells fr sw.st)

/-- The byte tail's head. -/
def TailInv {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (j : Nat)
    (s : State) : Prop :=
  s.pc = "195" ∧
  s.pre = some (if j = 32 * (bs.length / 32) then "186" else "199") ∧
  lookupName s.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
  lookupName s.env "%181" = some (.int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) ∧
  (j = 32 * (bs.length / 32) ∨
    lookupName s.env "%200" = some (.int 64 (BitVec.ofNat 64 j))) ∧
  lookupName s.env "%0" = some (.ptr fr.data) ∧
  32 * (bs.length / 32) ≤ j ∧ j < bs.length ∧ noHi bs j

/-- The tail's exit. -/
def TailOut {l : Limits} (calls : Calls) (bs : List UInt8) (fr : StageFrame l bs)
    (j : Nat) (s : State) : Prop :=
  ∃ (sw : ScanStep calls fr s (2 * (bs.length - j))),
    sw.st.pc = "202" ∧ sw.st.mem = s.mem ∧
    ((sw.st.pre = some "195" ∧ bs.any badByte = true) ∨
     (sw.st.pre = some "199" ∧ bs.any badByte = false)) ∧
    WalkCells fr sw.st

/-- **The chunk loop.** `q - i` iterations of the `182`/`188` pair. -/
theorem prefilterVec_go (calls : Calls) (l : Limits) (bs : List UInt8)
    (fr : StageFrame l bs) (s : State) (i : Nat) (hn : bs.length < 2 ^ 63)
    (hinv : VecInv bs fr i s) (hdata : readBytes s.mem fr.data bs.length = some bs)
    (hcells : WalkCells fr s) : VecOut calls bs fr i s := by
  have hqle : 32 * (bs.length / 32) ≤ bs.length := by
    have hdm := Nat.div_add_mod bs.length 32
    have hmod := Nat.mod_lt bs.length (show 0 < 32 by decide)
    omega
  have hmodlt : bs.length < 32 * (bs.length / 32) + 32 := by
    have hdm := Nat.div_add_mod bs.length 32
    have hmod := Nat.mod_lt bs.length (show 0 < 32 by decide)
    omega
  have hmain : ∀ k, ∀ (i : Nat) (s : State), bs.length / 32 - i = k →
      VecInv bs fr i s → readBytes s.mem fr.data bs.length = some bs →
      WalkCells fr s → VecOut calls bs fr i s := by
    intro k
    induction k with
    | zero =>
        rintro i ⟨env, mem, nxt, pc, pre⟩ hk ⟨hpc, hpre, hdis, h1, h181, h0, hiq, hno⟩
          hdata hcells
        dsimp only [VecInv] at *
        subst hpc
        have hi : i = bs.length / 32 := by omega
        subst i
        have hN : BitVec.ofNat 64 (32 * (bs.length / 32)) + BitVec.ofInt 64 32 =
            BitVec.ofNat 64 (32 * (bs.length / 32) + 32) := by
          rw [show (BitVec.ofInt 64 32 : BitVec 64) = BitVec.ofNat 64 32 from by decide]
          exact ofNat_add_ofNat (by omega)
        have hbit : evalICmp .ugt (BitVec.ofNat 64 (32 * (bs.length / 32)) +
            BitVec.ofInt 64 32) (BitVec.ofNat 64 bs.length) = 1 := by
          rw [hN]
          exact evalICmp_ugt_one (by omega) (by omega) (by omega)
        rcases Nat.eq_zero_or_pos (bs.length / 32) with hq0 | hqpos
        · have hpre0 : pre = some "180" := by rw [hpre, if_pos hq0]
          rw [hpre0]
          have hstep := step182 calls env mem nxt "180"
            (op := .imm (.int 64 (BitVec.ofInt 64 0)))
            (x := BitVec.ofNat 64 (32 * (bs.length / 32)))
            (nw := BitVec.ofNat 64 bs.length)
            (by decide)
            (by
              have h := BlockEval.evalOperand_lit_of
                (stateAt env ⟨env, mem, nxt, "182", some "180"⟩) 64
                (BitVec.ofInt 64 0)
              simpa [hq0] using h)
            h1
          rw [hbit, if_pos rfl, hN] at hstep
          refine Or.inl ⟨⟨⟨("%185", .int 1 1) ::
              ("%184", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32) + 32))) ::
              ("%183", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) :: env,
              mem, nxt, "186", some "182"⟩,
            Path.step trivial hstep (Path.nil _),
            (Path.step trivial hstep (Path.nil _)).length, le_refl _, ?_⟩,
            rfl, rfl, rfl, hno, ?_, ?_, ?_, ?_⟩
          · simp only [Path.length]; omega
          · pf_lk
          · pf_lk
          · pf_lk
          · exact walkCells_of_append
              [("%185", .int 1 1),
               ("%184", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32) + 32))),
               ("%183", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32))))]
              ["%185", "%184", "%183"] rfl (by decide) hcells rfl
        · have hpre1 : pre = some "188" := by rw [hpre, if_neg (by omega)]
          rw [hpre1]
          rcases hdis with hzero | h184
          · omega
          · have hstep := step182 calls env mem nxt "188"
              (op := .reg "%184")
              (x := BitVec.ofNat 64 (32 * (bs.length / 32)))
              (nw := BitVec.ofNat 64 bs.length)
              (by decide)
              (BlockEval.evalOperand_reg_of env ⟨env, mem, nxt, "182", some "188"⟩
                "%184" (.int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) h184)
              h1
            rw [hbit, if_pos rfl, hN] at hstep
            refine Or.inl ⟨⟨⟨("%185", .int 1 1) ::
                ("%184", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32) + 32))) ::
                ("%183", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) :: env,
                mem, nxt, "186", some "182"⟩,
              Path.step trivial hstep (Path.nil _),
              (Path.step trivial hstep (Path.nil _)).length, le_refl _, ?_⟩,
              rfl, rfl, rfl, hno, ?_, ?_, ?_, ?_⟩
            · simp only [Path.length]; omega
            · pf_lk
            · pf_lk
            · pf_lk
            · exact walkCells_of_append
                [("%185", .int 1 1),
                 ("%184", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32) + 32))),
                 ("%183", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32))))]
                ["%185", "%184", "%183"] rfl (by decide) hcells rfl
    | succ k ih =>
        rintro i ⟨env, mem, nxt, pc, pre⟩ hk ⟨hpc, hpre, hdis, h1, h181, h0, hiq, hno⟩
          hdata hcells
        dsimp only [VecInv] at *
        subst hpc
        have hiq' : i < bs.length / 32 := by omega
        have hle : i + 1 ≤ bs.length / 32 := by omega
        have ho32 : 32 * i + 32 ≤ bs.length := by
          have hle' : 32 * (i + 1) ≤ 32 * (bs.length / 32) := Nat.mul_le_mul_left 32 hle
          omega
        have hN : BitVec.ofNat 64 (32 * i) + BitVec.ofInt 64 32 =
            BitVec.ofNat 64 (32 * i + 32) := by
          rw [show (BitVec.ofInt 64 32 : BitVec 64) = BitVec.ofNat 64 32 from by decide]
          exact ofNat_add_ofNat (by omega)
        have hbit : evalICmp .ugt (BitVec.ofNat 64 (32 * i) + BitVec.ofInt 64 32)
            (BitVec.ofNat 64 bs.length) = 0 := by
          rw [hN]
          exact evalICmp_ugt_zero (by omega) (by omega) (by omega)
        have hstep182 : LeanLLVM.step calls tapeStagingFunction
            ⟨env, mem, nxt, "182", pre⟩ =
            .jump ⟨("%185", .int 1 0) ::
              ("%184", .int 64 (BitVec.ofNat 64 (32 * i + 32))) ::
              ("%183", .int 64 (BitVec.ofNat 64 (32 * i))) :: env, mem, nxt, "188",
              some "182"⟩ := by
          rcases Nat.eq_zero_or_pos i with hzero | hpos
          · subst i
            have hpre0 : pre = some "180" := by rw [hpre, if_pos rfl]
            rw [hpre0]
            have h := step182 calls env mem nxt "180"
              (op := .imm (.int 64 (BitVec.ofInt 64 0)))
              (x := BitVec.ofNat 64 (32 * 0))
              (nw := BitVec.ofNat 64 bs.length) (by decide)
              (by
                have hh := BlockEval.evalOperand_lit_of
                  (stateAt env ⟨env, mem, nxt, "182", some "180"⟩) 64
                  (BitVec.ofInt 64 0)
                simpa using hh)
              h1
            rw [show evalICmp .ugt (BitVec.ofNat 64 (32 * 0) + BitVec.ofInt 64 32)
                (BitVec.ofNat 64 bs.length) = 0 from hbit,
              if_neg (by decide), hN] at h
            exact h
          · have hpre1 : pre = some "188" := by rw [hpre, if_neg (by omega)]
            rw [hpre1]
            rcases hdis with hz | h184
            · omega
            · have h := step182 calls env mem nxt "188"
                (op := .reg "%184")
                (x := BitVec.ofNat 64 (32 * i))
                (nw := BitVec.ofNat 64 bs.length) (by decide)
                (BlockEval.evalOperand_reg_of env ⟨env, mem, nxt, "182", some "188"⟩
                  "%184" (.int 64 (BitVec.ofNat 64 (32 * i))) h184)
                h1
              rw [hbit, if_neg (by decide), hN] at h
              exact h
        let s1 : State := ⟨("%185", .int 1 0) ::
          ("%184", .int 64 (BitVec.ofNat 64 (32 * i + 32))) ::
          ("%183", .int 64 (BitVec.ofNat 64 (32 * i))) :: env, mem, nxt, "188",
          some "182"⟩
        have hstep182' : LeanLLVM.step calls tapeStagingFunction
            ⟨env, mem, nxt, "182", pre⟩ = .jump s1 := hstep182
        have ho63 : 32 * i < 2 ^ 63 := by omega
        have hread : readBytes mem (fr.data + 32 * i) 32 = some (chunkBytes bs (32 * i)) :=
          readBytes_chunk hdata ho32
        have hcb : (chunkBytes bs (32 * i)).length = 32 := chunkBytes_length ho32
        have h0s1 : lookupName s1.env "%0" = some (.ptr fr.data) := by pf_lk
        have h183s1 : lookupName s1.env "%183" =
            some (.int 64 (BitVec.ofNat 64 (32 * i))) := by pf_lk
        have hstep188 := step188 calls s1.env mem nxt (o := 32 * i)
          (cb := chunkBytes bs (32 * i)) h0s1 h183s1 ho63 hread hcb
        by_cases hchunk : (chunkBytes bs (32 * i)).any badByte = true
        · have hbit188 := chunk_test_one (chunkBytes bs (32 * i)) hcb hchunk
          rw [hbit188, if_neg (by decide)] at hstep188
          let s2 : State := ⟨("%194", .int 1 0) ::
            ("%193", .int 32 (chunkWord (chunkBytes bs (32 * i)))) ::
            ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf (chunkBytes bs (32 * i)))))) ::
            ("%191", .vec 32 8 (andF7 (byteLanesOf (chunkBytes bs (32 * i))))) ::
            ("%190", .vec 32 8 (byteLanesOf (chunkBytes bs (32 * i)))) ::
            ("%189", .ptr (fr.data + 32 * i)) :: s1.env, mem, nxt, "202", some "188"⟩
          have hstep188' : LeanLLVM.step calls tapeStagingFunction s1 = .jump s2 := hstep188
          refine Or.inr ⟨⟨s2, Path.step trivial hstep182'
            (Path.step trivial hstep188' (Path.nil _)),
            (Path.step trivial hstep182'
              (Path.step trivial hstep188' (Path.nil _))).length, le_refl _, ?_⟩,
            rfl, rfl, rfl, ?_, ?_⟩
          · simp only [Path.length]; omega
          · rw [List.any_eq_true]
            obtain ⟨x, hx, hbx⟩ := List.any_eq_true.1 hchunk
            exact ⟨x, mem_chunkBytes hx, hbx⟩
          · exact walkCells_of_append (st := s2)
              [("%194", .int 1 0),
               ("%193", .int 32 (chunkWord (chunkBytes bs (32 * i)))),
               ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf (chunkBytes bs (32 * i)))))),
               ("%191", .vec 32 8 (andF7 (byteLanesOf (chunkBytes bs (32 * i))))),
               ("%190", .vec 32 8 (byteLanesOf (chunkBytes bs (32 * i)))),
               ("%189", .ptr (fr.data + 32 * i))]
              ["%194", "%193", "%192", "%191", "%190", "%189"] rfl (by decide)
              (walkCells_of_append (st := s1)
                [("%185", .int 1 0),
                 ("%184", .int 64 (BitVec.ofNat 64 (32 * i + 32))),
                 ("%183", .int 64 (BitVec.ofNat 64 (32 * i)))]
                ["%185", "%184", "%183"] rfl (by decide) hcells rfl) rfl
        · have hchunk' : (chunkBytes bs (32 * i)).any badByte = false := by
            cases hv : (chunkBytes bs (32 * i)).any badByte with
            | false => rfl
            | true => exact absurd hv hchunk
          have hbit188 := chunk_test_zero (chunkBytes bs (32 * i)) hcb hchunk'
          rw [hbit188, if_pos rfl] at hstep188
          let s2 : State := ⟨("%194", .int 1 1) ::
            ("%193", .int 32 (chunkWord (chunkBytes bs (32 * i)))) ::
            ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf (chunkBytes bs (32 * i)))))) ::
            ("%191", .vec 32 8 (andF7 (byteLanesOf (chunkBytes bs (32 * i))))) ::
            ("%190", .vec 32 8 (byteLanesOf (chunkBytes bs (32 * i)))) ::
            ("%189", .ptr (fr.data + 32 * i)) :: s1.env, mem, nxt, "182", some "188"⟩
          have hstep188' : LeanLLVM.step calls tapeStagingFunction s1 = .jump s2 := hstep188
          have hno' : noHi bs (32 * (i + 1)) := by
            rw [show 32 * (i + 1) = 32 * i + 32 from by omega]
            exact noHi_add32 hno hchunk' ho32
          have h184' : lookupName s2.env "%184" =
              some (.int 64 (BitVec.ofNat 64 (32 * (i + 1)))) := by
            rw [show 32 * (i + 1) = 32 * i + 32 from by omega]
            pf_lk
          have h1s2 : lookupName s2.env "%1" =
              some (.int 64 (BitVec.ofNat 64 bs.length)) := by pf_lk
          have h181s2 : lookupName s2.env "%181" =
              some (.int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) := by pf_lk
          have h0s2 : lookupName s2.env "%0" = some (.ptr fr.data) := by pf_lk
          have hcells2 : WalkCells fr s2 :=
            walkCells_of_append (st := s2)
              [("%194", .int 1 1),
               ("%193", .int 32 (chunkWord (chunkBytes bs (32 * i)))),
               ("%192", .vec 32 1 (eqB7 (andF7 (byteLanesOf (chunkBytes bs (32 * i)))))),
               ("%191", .vec 32 8 (andF7 (byteLanesOf (chunkBytes bs (32 * i))))),
               ("%190", .vec 32 8 (byteLanesOf (chunkBytes bs (32 * i)))),
               ("%189", .ptr (fr.data + 32 * i))]
              ["%194", "%193", "%192", "%191", "%190", "%189"] rfl (by decide)
              (walkCells_of_append (st := s1)
                [("%185", .int 1 0),
                 ("%184", .int 64 (BitVec.ofNat 64 (32 * i + 32))),
                 ("%183", .int 64 (BitVec.ofNat 64 (32 * i)))]
                ["%185", "%184", "%183"] rfl (by decide) hcells rfl) rfl
          have hinv' : VecInv bs fr (i + 1) s2 :=
            ⟨rfl, by rw [if_neg (by omega)], Or.inr h184', h1s2, h181s2, h0s2,
              by omega, hno'⟩
          obtain hres | hres := ih (i + 1) s2 (by omega) hinv' (by simpa using hdata) hcells2
          · obtain ⟨sw, hstpc, hstpre, hstmem, hnohi, h181t, h1t, h0t, hwt⟩ := hres
            refine Or.inl ⟨⟨sw.st, Path.append (Path.step trivial hstep182'
                (Path.step trivial hstep188' (Path.nil _))) sw.p, 2 + sw.len, ?_, ?_⟩,
              hstpc, hstpre, ?_, hnohi, h181t, h1t, h0t, hwt⟩
            · rw [Path.length_append]; simp only [Path.length]; have := sw.hlenp; omega
            · have := sw.hlenb; omega
            · rw [hstmem]
          · obtain ⟨sw, hstpc, hhit, hstmem, hany, hwt⟩ := hres
            refine Or.inr ⟨⟨sw.st, Path.append (Path.step trivial hstep182'
                (Path.step trivial hstep188' (Path.nil _))) sw.p, 2 + sw.len, ?_, ?_⟩,
              hstpc, hhit, ?_, hany, hwt⟩
            · rw [Path.length_append]; simp only [Path.length]; have := sw.hlenp; omega
            · have := sw.hlenb; omega
            · rw [hstmem]
  exact hmain (bs.length / 32 - i) i s rfl hinv hdata hcells

/-- **The byte tail.** `n - j` single-byte steps. -/
theorem prefilterTail_go (calls : Calls) (l : Limits) (bs : List UInt8)
    (fr : StageFrame l bs) (s : State) (j : Nat) (hn : bs.length < 2 ^ 63)
    (hinv : TailInv bs fr j s) (hdata : readBytes s.mem fr.data bs.length = some bs)
    (hcells : WalkCells fr s) : TailOut calls bs fr j s := by
  have hmain : ∀ k, ∀ (j : Nat) (s : State), bs.length - j = k →
      TailInv bs fr j s → readBytes s.mem fr.data bs.length = some bs →
      WalkCells fr s → TailOut calls bs fr j s := by
    intro k
    induction k with
    | zero =>
        rintro j ⟨env, mem, nxt, pc, pre⟩ hk ⟨hpc, hpre, h1, h181, hdis, h0, hmj, hjn, hno⟩
          hdata hcells
        dsimp only [TailInv] at *
        subst hpc
        omega
    | succ k ih =>
        rintro j ⟨env, mem, nxt, pc, pre⟩ hk ⟨hpc, hpre, h1, h181, hdis, h0, hmj, hjn, hno⟩
          hdata hcells
        dsimp only [TailInv] at *
        subst hpc
        have hread := readBytes_byte hdata hjn
        have hbj := getElem?_getD hjn
        have hstep195 : LeanLLVM.step calls tapeStagingFunction ⟨env, mem, nxt, "195", pre⟩ =
            .jump ⟨("%198", .int 8 (BitVec.ofNat 8 (bs.getD j 0).toNat)) ::
                    ("%197", .ptr (fr.data + j)) ::
                    ("%196", .int 64 (BitVec.ofNat 64 j)) :: env, mem, nxt,
                    (if BitVec.ofNat 8 (bs.getD j 0).toNat = BitVec.ofInt 8 (-73) ∨
                       BitVec.ofNat 8 (bs.getD j 0).toNat = BitVec.ofInt 8 (-65)
                     then "202" else "199"), some "195"⟩ := by
          by_cases hjm : j = 32 * (bs.length / 32)
          · have hpre0 : pre = some "186" := by rw [hpre, if_pos hjm]
            rw [hpre0]
            rw [← hjm] at h181
            exact step195 calls env mem nxt "186" (op := .reg "%181") (j := j)
              (bt := bs.getD j 0) (by decide)
              (BlockEval.evalOperand_reg_of env ⟨env, mem, nxt, "195", some "186"⟩ "%181"
                (.int 64 (BitVec.ofNat 64 j)) h181) h0 (by omega) hread
          · have hpre1 : pre = some "199" := by rw [hpre, if_neg hjm]
            rw [hpre1]
            rcases hdis with hz | h200
            · omega
            · exact step195 calls env mem nxt "199" (op := .reg "%200") (j := j)
                (bt := bs.getD j 0) (by decide)
                (BlockEval.evalOperand_reg_of env ⟨env, mem, nxt, "195", some "199"⟩ "%200"
                  (.int 64 (BitVec.ofNat 64 j)) h200) h0 (by omega) hread
        let t1 : State := ⟨("%198", .int 8 (BitVec.ofNat 8 (bs.getD j 0).toNat)) ::
          ("%197", .ptr (fr.data + j)) ::
          ("%196", .int 64 (BitVec.ofNat 64 j)) :: env, mem, nxt, "199", some "195"⟩
        by_cases hclass : bs.getD j 0 = 0xB7 ∨ bs.getD j 0 = 0xBF
        · have hclassb : (BitVec.ofNat 8 (bs.getD j 0).toNat = BitVec.ofInt 8 (-73) ∨
              BitVec.ofNat 8 (bs.getD j 0).toNat = BitVec.ofInt 8 (-65)) := by
            rcases hclass with h | h
            · exact Or.inl ((ofNat8_eq_b7_iff _).2 h)
            · exact Or.inr ((ofNat8_eq_bf_iff _).2 h)
          rw [if_pos hclassb] at hstep195
          refine ⟨⟨⟨("%198", .int 8 (BitVec.ofNat 8 (bs.getD j 0).toNat)) ::
              ("%197", .ptr (fr.data + j)) ::
              ("%196", .int 64 (BitVec.ofNat 64 j)) :: env, mem, nxt, "202", some "195"⟩,
            Path.step trivial hstep195 (Path.nil _),
            (Path.step trivial hstep195 (Path.nil _)).length, le_refl _, ?_⟩,
            rfl, rfl, Or.inl ⟨rfl, ?_⟩,
            walkCells_of_append
              [("%198", .int 8 (BitVec.ofNat 8 (bs.getD j 0).toNat)),
               ("%197", .ptr (fr.data + j)),
               ("%196", .int 64 (BitVec.ofNat 64 j))]
              ["%198", "%197", "%196"] rfl (by decide) hcells rfl⟩
          · simp only [Path.length]; omega
          · rw [List.any_eq_true]
            exact ⟨bs.getD j 0, getD_mem hjn, (badByte_eq_true _).2 hclass⟩
        · have hclassb : ¬(BitVec.ofNat 8 (bs.getD j 0).toNat = BitVec.ofInt 8 (-73) ∨
              BitVec.ofNat 8 (bs.getD j 0).toNat = BitVec.ofInt 8 (-65)) := by
            rintro (h | h)
            · exact hclass (Or.inl ((ofNat8_eq_b7_iff _).1 h))
            · exact hclass (Or.inr ((ofNat8_eq_bf_iff _).1 h))
          rw [if_neg hclassb] at hstep195
          have hstep195' : LeanLLVM.step calls tapeStagingFunction
              ⟨env, mem, nxt, "195", pre⟩ = .jump t1 := hstep195
          have h196t : lookupName t1.env "%196" = some (.int 64 (BitVec.ofNat 64 j)) := by
            pf_lk
          have h1t : lookupName t1.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
            pf_lk
          have hstep199 := step199 calls t1.env mem nxt (j := j) (n := bs.length)
            h196t h1t (by omega)
          by_cases hlast : j + 1 = bs.length
          · have hbit := evalICmp_eq_one_ofNat (a := j + 1) (b := bs.length)
              (by omega) (by omega) hlast
            rw [hbit, if_pos rfl] at hstep199
            let t2 : State := ⟨("%201", .int 1 1) ::
              ("%200", .int 64 (BitVec.ofNat 64 (j + 1))) :: t1.env, mem, nxt, "202",
              some "199"⟩
            have hstep199' : LeanLLVM.step calls tapeStagingFunction t1 = .jump t2 := hstep199
            have hbyte : bs[j]? ≠ some 0xB7 ∧ bs[j]? ≠ some 0xBF := by
              rw [hbj]
              exact ⟨fun h => hclass (Or.inl (Option.some.inj h)),
                fun h => hclass (Or.inr (Option.some.inj h))⟩
            have hno' : noHi bs bs.length := by
              have hh := noHi_succ hno hbyte
              rwa [hlast] at hh
            refine ⟨⟨t2, Path.append (Path.step trivial hstep195'
                (Path.nil _)) (Path.step trivial hstep199' (Path.nil _)),
              (Path.append (Path.step trivial hstep195' (Path.nil _))
                (Path.step trivial hstep199' (Path.nil _))).length, le_refl _, ?_⟩,
              rfl, rfl, Or.inr ⟨rfl, ?_⟩,
              walkCells_of_append (st := t2) [("%201", .int 1 1),
                ("%200", .int 64 (BitVec.ofNat 64 (j + 1)))]
                ["%201", "%200"] rfl (by decide)
                (walkCells_of_append (st := t1)
                  [("%198", .int 8 (BitVec.ofNat 8 (bs.getD j 0).toNat)),
                   ("%197", .ptr (fr.data + j)),
                   ("%196", .int 64 (BitVec.ofNat 64 j))]
                  ["%198", "%197", "%196"] rfl (by decide) hcells rfl) rfl⟩
            · rw [Path.length_append]; simp only [Path.length]; omega
            · have hany : bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF)) = false := by
                simpa [badByte] using (any_bad_eq_false_iff_noHi bs).2 hno'
              simpa [badByte] using hany
          · have hj1 : j + 1 < bs.length := by omega
            have hbit := evalICmp_eq_zero_ofNat (a := j + 1) (b := bs.length)
              (by omega) (by omega) (by omega)
            rw [hbit, if_neg (by decide)] at hstep199
            let t2 : State := ⟨("%201", .int 1 0) ::
              ("%200", .int 64 (BitVec.ofNat 64 (j + 1))) :: t1.env, mem, nxt, "195",
              some "199"⟩
            have hstep199' : LeanLLVM.step calls tapeStagingFunction t1 = .jump t2 := hstep199
            have hbyte : bs[j]? ≠ some 0xB7 ∧ bs[j]? ≠ some 0xBF := by
              rw [hbj]
              exact ⟨fun h => hclass (Or.inl (Option.some.inj h)),
                fun h => hclass (Or.inr (Option.some.inj h))⟩
            have hno' : noHi bs (j + 1) := noHi_succ hno hbyte
            have h200' : lookupName t2.env "%200" =
                some (.int 64 (BitVec.ofNat 64 (j + 1))) := by pf_lk
            have h1t2 : lookupName t2.env "%1" =
                some (.int 64 (BitVec.ofNat 64 bs.length)) := by pf_lk
            have h181t2 : lookupName t2.env "%181" =
                some (.int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) := by pf_lk
            have h0t2 : lookupName t2.env "%0" = some (.ptr fr.data) := by pf_lk
            have hcells2 : WalkCells fr t2 :=
              walkCells_of_append (st := t2) [("%201", .int 1 0),
                ("%200", .int 64 (BitVec.ofNat 64 (j + 1)))]
                ["%201", "%200"] rfl (by decide)
                (walkCells_of_append (st := t1)
                  [("%198", .int 8 (BitVec.ofNat 8 (bs.getD j 0).toNat)),
                   ("%197", .ptr (fr.data + j)),
                   ("%196", .int 64 (BitVec.ofNat 64 j))]
                  ["%198", "%197", "%196"] rfl (by decide) hcells rfl) rfl
            have hinv' : TailInv bs fr (j + 1) t2 :=
              ⟨rfl, by rw [if_neg (by omega)], h1t2, h181t2, Or.inr h200', h0t2,
                by omega, hj1, hno'⟩
            obtain ⟨sw, hstpc, hstmem, hcls, hwt⟩ :=
              ih (j + 1) t2 (by omega) hinv' (by simpa using hdata) hcells2
            refine ⟨⟨sw.st, Path.append (Path.step trivial hstep195'
                (Path.step trivial hstep199' (Path.nil _))) sw.p, 2 + sw.len, ?_, ?_⟩,
              hstpc, ?_, hcls, hwt⟩
            · rw [Path.length_append]; simp only [Path.length]; have := sw.hlenp; omega
            · have := sw.hlenb; omega
            · rw [hstmem]
  exact hmain (bs.length - j) j s rfl hinv hdata hcells

/-! ### The statement -/

/-- **The `any_hi` prefilter.**  From the block-168 edge's landing at `pc = "180"`,
blocks `180`-`199` scan the document and reach block `202` within
`prefilterBudget bs.length` control steps, with the model's byte predicate in `b`:
a hit lands from `"188"` (a chunk match) or `"195"` (a tail-byte match), a miss
from `"186"` (the length was a multiple of thirty-two) or `"199"` (the tail ran
out).  The scan writes no memory and leaves the walk's fourteen cells in place. -/
theorem staging_prefilter (l : Limits) (bs : List UInt8) {fr : StageFrame l bs}
    (calls : Calls) (s : State)
    (hpc : s.pc = "180")
    (hlimit : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (hdata : readBytes s.mem fr.data bs.length = some bs)
    (hcells : WalkCells fr s) :
    ∃ (b : Bool) (st : State)
      (p : Path calls tapeStagingFunction (fun _ => True) s st),
      b = bs.any (fun c => c = 0xB7 ∨ c = 0xBF) ∧
      p.length ≤ prefilterBudget bs.length ∧
      st.pc = "202" ∧ st.mem = s.mem ∧
      (b = true → prefilterHit st) ∧
      (b = false → prefilterMiss st) ∧
      WalkCells fr st := by
  rcases s with ⟨env, mem, nxt, pc, pre⟩
  dsimp only at hpc
  subst pc
  have hn30 : bs.length < 2 ^ 30 := by
    have h : ¬ (bs.length > 2 ^ 30 - 1) := fun hh => hlimit (Or.inr hh)
    omega
  have hn63 : bs.length < 2 ^ 63 := by omega
  have hmle : 32 * (bs.length / 32) ≤ bs.length := by
    have hdm := Nat.div_add_mod bs.length 32
    have hmod := Nat.mod_lt bs.length (show 0 < 32 by decide)
    omega
  have hm64 : 32 * (bs.length / 32) < 2 ^ 64 := by omega
  obtain ⟨h10, h9, h0, h70, h1, h60, h111, h170, h64, h67, h47, h11, h17, h12⟩ := hcells
  have hcells' : WalkCells fr ⟨env, mem, nxt, "180", pre⟩ :=
    ⟨h10, h9, h0, h70, h1, h60, h111, h170, h64, h67, h47, h11, h17, h12⟩
  have hstep180 := step180 calls env mem nxt pre (nw := BitVec.ofNat 64 bs.length) h1
  rw [and_mask_ofNat hn30] at hstep180
  let s1 : State := ⟨("%181", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32)))) :: env,
    mem, nxt, "182", some "180"⟩
  have hstep180' : LeanLLVM.step calls tapeStagingFunction
      ⟨env, mem, nxt, "180", pre⟩ = .jump s1 := hstep180
  have hcells1 : WalkCells fr s1 :=
    walkCells_of_append [("%181", .int 64 (BitVec.ofNat 64 (32 * (bs.length / 32))))]
      ["%181"] rfl (by decide) hcells' rfl
  have hinv0 : VecInv bs fr 0 s1 := by
    refine ⟨rfl, rfl, Or.inl rfl, ?_, ?_, ?_, by omega, noHi_zero bs⟩
    · pf_lk
    · pf_lk
    · pf_lk
  have hvec := prefilterVec_go calls l bs fr s1 0 hn63 hinv0 (by simpa using hdata) hcells1
  cases hvec with
  | inl hmiss =>
      obtain ⟨sw, hpc, hpre, hmem, hno, h181t, h1t, h0t, hwt⟩ := hmiss
      have hlp : sw.p.length ≤ sw.len := sw.hlenp
      have hlb : sw.len ≤ 2 * (bs.length / 32) + 1 := by simpa using sw.hlenb
      have hdata2 : readBytes sw.st.mem fr.data bs.length = some bs := by
        rw [hmem]; simpa using hdata
      have hstep186 := step186 calls sw.st hpc hpre (m := 32 * (bs.length / 32))
        (n := bs.length) h181t h1t
      by_cases hmn : 32 * (bs.length / 32) = bs.length
      · have hbit := evalICmp_eq_one_ofNat (a := 32 * (bs.length / 32)) (b := bs.length)
          hm64 (by omega) hmn
        rw [hbit, if_pos rfl] at hstep186
        let s2 : State := ⟨("%187", .int 1 1) :: sw.st.env, sw.st.mem, sw.st.next,
          "202", some "186"⟩
        have hstep186' : LeanLLVM.step calls tapeStagingFunction sw.st = .jump s2 := hstep186
        have hnoN : noHi bs bs.length := by rw [← hmn]; exact hno
        have hanyN : bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF)) = false := by
          simpa [badByte] using (any_bad_eq_false_iff_noHi bs).2 hnoN
        have hw2 : WalkCells fr s2 :=
          walkCells_of_append (st := s2) [("%187", .int 1 1)] ["%187"] rfl (by decide) hwt rfl
        refine ⟨false, s2, Path.append (Path.step trivial hstep180' (Path.nil _))
            (Path.append sw.p (Path.step trivial hstep186' (Path.nil _))),
          ?_, ?_, rfl, ?_, ?_, ?_, hw2⟩
        · show false = bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF))
          rw [hanyN]
        · rw [Path.length_append, Path.length_append]; simp only [Path.length]
          show 1 + (sw.p.length + 1) ≤ 2 * (bs.length / 32) + 65
          omega
        · exact hmem
        · intro h; cases h
        · intro _; exact Or.inl rfl
      · have hbit := evalICmp_eq_zero_ofNat (a := 32 * (bs.length / 32)) (b := bs.length)
          hm64 (by omega) (by omega)
        rw [hbit, if_neg (by decide)] at hstep186
        let s2 : State := ⟨("%187", .int 1 0) :: sw.st.env, sw.st.mem, sw.st.next,
          "195", some "186"⟩
        have hstep186' : LeanLLVM.step calls tapeStagingFunction sw.st = .jump s2 := hstep186
        have hinvT : TailInv bs fr (32 * (bs.length / 32)) s2 := by
          refine ⟨rfl, by rw [if_pos rfl], ?_, ?_, Or.inl rfl, ?_, le_refl _, by omega, hno⟩
          · pf_lk
          · pf_lk
          · pf_lk
        have hcells2 : WalkCells fr s2 :=
          walkCells_of_append (st := s2) [("%187", .int 1 0)] ["%187"] rfl (by decide) hwt rfl
        obtain ⟨sw2, hpc2, hmem2, hcls2, hw2⟩ :=
          prefilterTail_go calls l bs fr s2 (32 * (bs.length / 32)) hn63 hinvT
            hdata2 hcells2
        have hlp2 : sw2.p.length ≤ sw2.len := sw2.hlenp
        have hlb2 : sw2.len ≤ 2 * (bs.length - 32 * (bs.length / 32)) := sw2.hlenb
        have hr : bs.length - 32 * (bs.length / 32) ≤ 31 := by
          have hdm := Nat.div_add_mod bs.length 32
          have hmod := Nat.mod_lt bs.length (show 0 < 32 by decide)
          omega
        rcases hcls2 with ⟨hpre2, hany2⟩ | ⟨hpre2, hany2⟩
        · have hanyT : bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF)) = true := by
            simpa [badByte] using hany2
          refine ⟨true, sw2.st, Path.append (Path.step trivial hstep180' (Path.nil _))
              (Path.append sw.p (Path.append (Path.step trivial hstep186' (Path.nil _)) sw2.p)),
            ?_, ?_, hpc2, ?_, ?_, ?_, hw2⟩
          · show true = bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF))
            rw [hanyT]
          · rw [Path.length_append, Path.length_append, Path.length_append]
            simp only [Path.length]
            show 1 + (sw.p.length + (1 + sw2.p.length)) ≤ 2 * (bs.length / 32) + 65
            omega
          · rw [hmem2]; exact hmem
          · intro _; exact Or.inr hpre2
          · intro h; cases h
        · have hanyT : bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF)) = false := by
            simpa [badByte] using hany2
          refine ⟨false, sw2.st, Path.append (Path.step trivial hstep180' (Path.nil _))
              (Path.append sw.p (Path.append (Path.step trivial hstep186' (Path.nil _)) sw2.p)),
            ?_, ?_, hpc2, ?_, ?_, ?_, hw2⟩
          · show false = bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF))
            rw [hanyT]
          · rw [Path.length_append, Path.length_append, Path.length_append]
            simp only [Path.length]
            show 1 + (sw.p.length + (1 + sw2.p.length)) ≤ 2 * (bs.length / 32) + 65
            omega
          · rw [hmem2]; exact hmem
          · intro h; cases h
          · intro _; exact Or.inr hpre2
  | inr hhit =>
      obtain ⟨sw, hpc, hpre, hmem, hany, hwt⟩ := hhit
      have hlp : sw.p.length ≤ sw.len := sw.hlenp
      have hlb : sw.len ≤ 2 * (bs.length / 32) + 1 := by simpa using sw.hlenb
      have hanyT : bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF)) = true := by
        simpa [badByte] using hany
      refine ⟨true, sw.st, Path.append (Path.step trivial hstep180' (Path.nil _)) sw.p,
        ?_, ?_, hpc, ?_, ?_, ?_, hwt⟩
      · show true = bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF))
        rw [hanyT]
      · rw [Path.length_append]; simp only [Path.length]
        show 1 + sw.p.length ≤ 2 * (bs.length / 32) + 65
        omega
      · exact hmem
      · intro _; exact Or.inl hpre
      · intro h; cases h

/-! ### Axiom expectations

The observed sets are at or below `[propext, Classical.choice, Quot.sound]`. -/

#print axioms staging_prefilter
#print axioms prefilterVec_go
#print axioms prefilterTail_go

end LeanLLVM.Refinement.JsonTapeStaging
