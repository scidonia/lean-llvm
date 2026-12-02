/-
# The value phase

The walk's `.value` step, at an arbitrary caller frame, against the reference
parser's one-value decision.

Proved here:

* the walk's scalar span equals the staged scalar run's end
  (`scalarEnd_eq_scalarRunEnd`), and the whitespace between a scalar run's end
  and the next staged entry is skipped by `skipWsTo` (`skipWsTo_skipFrom_eq`);
* a number at the cursor takes one step to `.afterValue` with the number record,
  and the reference's `parseValueRev` is `.done` with the same number token in
  the accumulator, one more carried count, and the same next cursor;
* a `true`, `false` or `null` literal does the same with the reference's literal
  token and `i + length` cursor;
* a `{` or `[` enters `.objFirst`/`.arrFirst` at the reference's first-element
  cursor, and the open record decodes to the reference's punctuation token;
  a `"` enters `.stringValue`, and the reference's value branch is its string
  parse;
* an immediately-closed `{}` or `[]` completes in three steps to `.afterValue`
  with both punctuation records and the reference's `ParsedRev`;
* a malformed number, an unexpected byte, end of input and the depth guard halt
  with a nonzero-status refusal and the reference's corresponding value-parse
  failure; a malformed literal halts with the walk's refusal, and the reference
  fails as well when `HasPrefixB ... = false` — the walk can refuse a lexeme
  whose reference value parse accepts.  The number case is symmetric: when the
  scan succeeds but the walk's lexeme grammar rejects (`1a`), the walk refuses
  while the reference's value prefix succeeds with its number token and next
  cursor (`value_phase_number_grammar_refusal`), and only the document's
  enclosing tail or trailing-data check refuses it, from the local premise
  `number_divergence_boundary`.

The number leaf's agreement (`NumLeaf`) is a named premise here: the reference's
accepted lexeme is the walk's well-formed lexeme, and only under that condition
does the reference's accepted number end where the staged scalar run ends.  Its
refusal is not a leaf field: a refusing scan's scalar lexeme is rejected by the
walk's grammar directly, which is the premise of `value_phase_number_refusal`.  A
string's body and the recursion through nested values are not proved here.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStagingAlignment
import LeanLLVM.JSON.Refinement.JsonTapeArrayResume

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec


/-! ### Byte and predicate bridges -/

theorem literal_length (bs : List UInt8) :
    (ByteString.literal bs).length = bs.length := ByteString.size_literal bs

theorem alignByte_eq_atB {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    alignByte bs i = atB bs i := by
  unfold alignByte atB padded
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append,
    ite_eq_left hi]

theorem atB_eq_zero_of_ge {bs : List UInt8} {i : Nat} (hi : bs.length ≤ i) :
    atB bs i = 0 := by
  unfold atB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem atB_lt_of_ne_zero {bs : List UInt8} {i : Nat} (h : atB bs i ≠ 0) :
    i < bs.length := by
  refine Nat.lt_of_not_le ?_
  intro hi
  exact h (atB_eq_zero_of_ge hi)

theorem literal_getElem?_atB {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    (ByteString.literal bs)[i]? = some (atB bs i) := by
  rw [ByteString.getElem?_literal]
  have hk : bs[i]? = some bs[i] := List.getElem?_eq_getElem hi
  rw [hk]
  congr 1
  unfold atB
  rw [List.getD_eq_getElem?_getD, hk]
  rfl

theorem atB_eq_of_literal_getElem? {bs : List UInt8} {i : Nat} {b : UInt8}
    (h : (ByteString.literal bs)[i]? = some b) : atB bs i = b := by
  rw [ByteString.getElem?_literal] at h
  exact atB_eq_of_getElem? h

theorem isWsB_eq_IsSpaceB (b : UInt8) : isWsB b = IsSpaceB b := by
  unfold isWsB IsSpaceB
  rfl

theorem epAt_entry_le (bs : List UInt8) (k : Nat) :
    epAt (entryPositions bs) bs.length k ≤ bs.length := by
  unfold epAt
  rw [List.getD_eq_getElem?_getD]
  cases h : (entryPositions bs)[k]? with
  | none => simp
  | some x =>
      have hx : x ∈ entryPositions bs := List.mem_of_getElem? h
      have hx' : x < bs.length := ((mem_entryPositions_iff bs x).mp hx).1
      simp only [Option.getD_some]
      exact Nat.le_of_lt hx'

theorem epAt_succ_ge (bs : List UInt8) (k : Nat) :
    epAt (entryPositions bs) bs.length k ≤ epAt (entryPositions bs) bs.length (k + 1) := by
  by_cases hk : k + 1 < (entryPositions bs).length
  · have hk' : k < (entryPositions bs).length := by omega
    rw [epAt_of_lt_length bs hk', epAt_of_lt_length bs hk]
    exact Nat.le_of_lt
      ((List.pairwise_iff_getElem.mp (entryPositions_pairwise bs)) k (k + 1) hk' hk (by omega))
  · have hge : (entryPositions bs).length ≤ k + 1 := by omega
    rw [(epAt_eq_length_iff bs (k + 1)).mpr hge]
    exact epAt_entry_le bs k

theorem scalarAt_true_components {bs : List UInt8} {j : Nat}
    (h : scalarAt bs j = true) :
    IsSpaceB (alignByte bs j) = false ∧ IsDelimB (alignByte bs j) = false := by
  have hh := h
  simp [scalarAt] at hh
  exact ⟨hh.2, hh.1.1.2⟩

theorem scalarAt_true_isWsB {bs : List UInt8} {j : Nat} (hj : j < bs.length)
    (h : scalarAt bs j = true) : isWsB (atB bs j) = false := by
  have hsp := (scalarAt_true_components h).1
  rw [alignByte_eq_atB hj] at hsp
  rw [isWsB_eq_IsSpaceB]
  exact hsp

theorem scalarAt_true_isDelimB {bs : List UInt8} {j : Nat} (hj : j < bs.length)
    (h : scalarAt bs j = true) : IsDelimB (atB bs j) = false := by
  have hd := (scalarAt_true_components h).2
  rwa [alignByte_eq_atB hj] at hd

theorem IsDelimB_eq_false {b : UInt8} (h : IsDelimB b = false) :
    b ≠ 0x2C ∧ b ≠ 0x3A ∧ b ≠ 0x7B ∧ b ≠ 0x7D ∧ b ≠ 0x5B ∧ b ≠ 0x5D := by
  unfold IsDelimB at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro hb
    rw [hb] at h
    simp at h

theorem ByteAtB_literal_eq_false {bs : List UInt8} {i : Nat} {c : UInt8}
    (hi : i < bs.length) (h : atB bs i ≠ c) :
    ByteAtB (ByteString.literal bs) i c = false := by
  rw [byteAtB_eq_false_iff, literal_getElem?_atB hi]
  intro hsome
  exact h (Option.some.inj hsome)

/-- A staged entry whose byte is neither a quote nor a delimiter is a scalar
start: the entry decision's first two disjuncts are false, so its scalar disjunct
is the reason the entry holds. -/
theorem scalarAt_of_entryAt {bs : List UInt8} {i : Nat}
    (hentry : entryAt bs i = true)
    (hquote : IsQuoteB (alignByte bs i) = false)
    (hdelim : IsDelimB (alignByte bs i) = false) :
    scalarAt bs i = true := by
  have hq : isUnescapedQuote (alignCarry bs i) (alignByte bs i) = false := by
    simp [isUnescapedQuote, hquote]
  unfold entryAt at hentry
  rw [hq, hdelim] at hentry
  simp at hentry
  exact hentry.1

/-! ### The scalar run's search helpers -/

theorem range_pairwise_lt (n : Nat) :
    List.Pairwise (fun x y => x < y) (List.range n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
      rw [List.range_succ, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rw [List.mem_range] at ha
      omega
theorem headD_filter_range_spec {P : Nat → Bool} {n j : Nat}
    (h : ((List.range n).filter P).headD n = j) (hjn : j < n) :
    P j = true ∧ ∀ q, q < j → P q = false := by
  have hpw := List.Pairwise.filter P (range_pairwise_lt n)
  have hnonempty : (List.range n).filter P ≠ [] := by
    intro hnil
    rw [hnil] at h
    simp [List.headD] at h
    omega
  cases hlist : (List.range n).filter P with
  | nil => exact absurd hlist hnonempty
  | cons a rest =>
      have haj : a = j := by
        rw [hlist] at h
        simpa [List.headD] using h
      subst a
      rw [hlist] at hpw
      have hmemj : j ∈ List.filter P (List.range n) := by
        rw [hlist]
        exact List.mem_cons_self ..
      have hPj : P j = true := (List.mem_filter.mp hmemj).2
      refine ⟨hPj, fun q hq => ?_⟩
      by_cases hPq : P q = true
      · have hqmem : q ∈ List.filter P (List.range n) := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨by omega, hPq⟩
        rw [hlist] at hqmem
        rcases List.mem_cons.mp hqmem with hqj | hqrest
        · omega
        · have hlt := (List.pairwise_cons.mp hpw).1 q hqrest
          omega
      · cases hb : P q <;> simp_all

theorem headD_filter_range_length_spec {P : Nat → Bool} {n : Nat}
    (h : ((List.range n).filter P).headD n = n) :
    ∀ q, q < n → P q = false := by
  intro q hqn
  by_cases hP : P q = true
  · exfalso
    have hmem : q ∈ (List.range n).filter P := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hqn, hP⟩
    cases hlist : (List.range n).filter P with
    | nil => rw [hlist] at hmem; simp at hmem
    | cons a t =>
        rw [hlist] at h
        simp [List.headD] at h
        have ha : a ∈ (List.range n).filter P := by
          rw [hlist]
          exact List.mem_cons_self ..
        have hlt := (List.mem_filter.mp ha).1
        rw [List.mem_range] at hlt
        omega
  · cases hv : P q <;> simp_all

theorem headD_filter_range_le {P : Nat → Bool} {n : Nat} :
    ((List.range n).filter P).headD n ≤ n := by
  cases hf : (List.range n).filter P with
  | nil => simp [List.headD]
  | cons a t =>
      have ha : a ∈ (List.range n).filter P := by
        rw [hf]
        exact List.mem_cons_self ..
      have hlt := (List.mem_filter.mp ha).1
      rw [List.mem_range] at hlt
      simp [List.headD]
      omega

theorem headD_filter_range_spec_or {P : Nat → Bool} {n m : Nat}
    (hm : m = ((List.range n).filter P).headD n) :
    (m = n ∨ (m < n ∧ P m = true)) ∧ ∀ q, q < m → P q = false := by
  subst hm
  by_cases h : ((List.range n).filter P).headD n = n
  · exact ⟨Or.inl h, fun q hq =>
      headD_filter_range_length_spec (P := P) (n := n) h q (by omega)⟩
  · have hlt : ((List.range n).filter P).headD n < n := by
      have := headD_filter_range_le (P := P) (n := n)
      omega
    obtain ⟨hP, hnone⟩ := headD_filter_range_spec (P := P) (n := n) rfl hlt
    exact ⟨Or.inr ⟨hlt, hP⟩, hnone⟩

/-! ### The first entry from a position, as a generic search -/

def firstFrom (P : Nat → Bool) (n i : Nat) : Nat :=
  i + ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)

theorem firstFrom_ge (P : Nat → Bool) (n i : Nat) : i ≤ firstFrom P n i := by
  unfold firstFrom
  omega

theorem firstFrom_le (P : Nat → Bool) (n i : Nat) (hi : i ≤ n) :
    firstFrom P n i ≤ n := by
  unfold firstFrom
  have h := headD_filter_range_le (P := fun t => P (i + t)) (n := n - i)
  omega

theorem firstFrom_none_before (P : Nat → Bool) (n i : Nat) (_hi : i ≤ n)
    {j : Nat} (hij : i ≤ j) (hjl : j < firstFrom P n i) : P j = false := by
  unfold firstFrom at hjl
  have hspec := headD_filter_range_spec_or (P := fun t => P (i + t)) (n := n - i)
    (m := ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)) rfl
  have hidx : j - i <
      ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i) := by omega
  have h := hspec.2 (j - i) hidx
  rwa [show i + (j - i) = j from by omega] at h

theorem firstFrom_stop (P : Nat → Bool) (n i : Nat) (hi : i ≤ n) :
    firstFrom P n i = n ∨ P (firstFrom P n i) = true := by
  unfold firstFrom
  have hspec := headD_filter_range_spec_or (P := fun t => P (i + t)) (n := n - i)
    (m := ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)) rfl
  rcases hspec.1 with h | ⟨_, hP⟩
  · left
    rw [h]
    omega
  · right
    exact hP

theorem scalarRunEnd_ge (bs : List UInt8) (p : Nat) :
    p ≤ scalarRunEnd bs p := firstFrom_ge (fun j => !scalarAt bs j) bs.length p

theorem scalarRunEnd_le (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length) :
    scalarRunEnd bs p ≤ bs.length := firstFrom_le (fun j => !scalarAt bs j) bs.length p hp

theorem scalarRunEnd_scalar_before (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length)
    {j : Nat} (hpj : p ≤ j) (hj : j < scalarRunEnd bs p) : scalarAt bs j = true := by
  have h := firstFrom_none_before (fun j => !scalarAt bs j) bs.length p hp hpj hj
  simpa using h

theorem scalarRunEnd_stop (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length) :
    scalarRunEnd bs p = bs.length ∨ scalarAt bs (scalarRunEnd bs p) = false := by
  have heq : scalarRunEnd bs p = firstFrom (fun j => !scalarAt bs j) bs.length p := rfl
  rw [heq]
  simpa using firstFrom_stop (fun j => !scalarAt bs j) bs.length p hp

/-! ### The scalar run's end -/

theorem scanNonWs_eq_self {bs : List UInt8} {i ip f : Nat} (h : ip ≤ i) :
    scanNonWs bs i ip f = i := by
  cases f with
  | zero => rfl
  | succ f =>
      simp only [scanNonWs]
      rw [ite_eq_right (by simp [show ¬ i < ip from by omega])]

theorem scanNonWs_le (bs : List UInt8) (ip : Nat) :
    ∀ (f i : Nat), i ≤ ip → scanNonWs bs i ip f ≤ ip := by
  intro f
  induction f with
  | zero => intro i hi; exact hi
  | succ f ih =>
      intro i hi
      simp only [scanNonWs]
      by_cases hc : i < ip && !isWsB (atB bs i)
      · rw [ite_eq_left hc]
        have hi' : i + 1 ≤ ip := by
          have := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
          omega
        exact ih (i + 1) hi'
      · rw [ite_eq_right hc]
        exact hi

theorem scanNonWs_eq_of {bs : List UInt8} {p r ip f : Nat}
    (hpr : p ≤ r) (hrip : r ≤ ip) (hfuel : ip - p ≤ f)
    (hbefore : ∀ j, p ≤ j → j < r → isWsB (atB bs j) = false)
    (hstop : r = ip ∨ (r < ip ∧ isWsB (atB bs r) = true)) :
    scanNonWs bs p ip f = r := by
  induction f generalizing p with
  | zero =>
      have h : ip ≤ p := by omega
      have hpr' : p = r := by omega
      rw [scanNonWs_eq_self (by omega), hpr']
  | succ f ih =>
      simp only [scanNonWs]
      by_cases hcond : p < ip && !isWsB (atB bs p)
      · rw [ite_eq_left hcond]
        have hplt : p < ip := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        have hns : isWsB (atB bs p) = false := by
          have h2 := (Bool.and_eq_true_iff.mp hcond).2
          cases hv : isWsB (atB bs p) with
          | false => rfl
          | true => rw [hv] at h2; simp at h2
        have hpr' : p < r := by
          rcases Nat.lt_or_ge p r with hlt | hge
          · exact hlt
          · have heq : p = r := by omega
            subst heq
            rcases hstop with h | ⟨hlt, hsp⟩
            · omega
            · rw [hsp] at hns; simp at hns
        exact ih (p := p + 1) (by omega) (by omega)
          (fun j hj hjr => hbefore j (by omega) hjr)
      · rw [ite_eq_right hcond]
        rcases Nat.lt_or_ge p r with hlt | hge
        · have hns : isWsB (atB bs p) = false := hbefore p (Nat.le_refl p) hlt
          have hplt : p < ip := by omega
          exact absurd (by simp [hplt, hns] : (p < ip && !isWsB (atB bs p)) = true) hcond
        · have heq : p = r := by omega
          exact heq

theorem scalarEnd_le {bs : List UInt8} {p ip : Nat} (hp : p ≤ ip) :
    scalarEnd bs p ip ≤ ip := by
  unfold scalarEnd
  split
  · exact Nat.le_refl ip
  · exact scanNonWs_le bs ip (ip - p + 1) p hp

theorem scanNonWs_ge (bs : List UInt8) (ip : Nat) :
    ∀ (f i : Nat), i ≤ ip → i ≤ scanNonWs bs i ip f := by
  intro f
  induction f with
  | zero => intro i hi; exact Nat.le_refl i
  | succ f ih =>
      intro i hi
      simp only [scanNonWs]
      by_cases hc : i < ip && !isWsB (atB bs i)
      · rw [ite_eq_left hc]
        have hlt : i < ip := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
        exact Nat.le_trans (by omega) (ih (i + 1) (by omega))
      · rw [ite_eq_right hc]
        exact Nat.le_refl i

theorem scalarEnd_ge {bs : List UInt8} {p ip : Nat} (hp : p ≤ ip) :
    p ≤ scalarEnd bs p ip := by
  unfold scalarEnd
  split
  · exact hp
  · exact scanNonWs_ge bs ip (ip - p + 1) p hp

theorem neLitErr_eq_none_iff (lit p : List UInt8) (i : Nat) :
    neLitErr lit p i = none ↔ p = lit := by
  induction lit generalizing p i with
  | nil =>
      cases p with
      | nil => simp [neLitErr]
      | cons b qs => simp [neLitErr]
  | cons a as ih =>
      cases p with
      | nil => simp [neLitErr]
      | cons b qs =>
          simp only [neLitErr]
          by_cases hba : b = a
          · simp [hba, ih qs (i + 1)]
          · simp [hba]

theorem scalarEnd_eq_add_of_literal {bs : List UInt8} {i ip : Nat} {lit : List UInt8} {ln : Nat}
    (his : i ≤ ip) (hip : ip ≤ bs.length)
    (hgram : neLitErr lit ((bs.drop i).take (scalarEnd bs i ip - i)) 0 = none)
    (hlen : lit.length = ln) :
    scalarEnd bs i ip = i + ln := by
  have hbody : (bs.drop i).take (scalarEnd bs i ip - i) = lit :=
    (neLitErr_eq_none_iff lit _ 0).mp hgram
  have hge : i ≤ scalarEnd bs i ip := scalarEnd_ge his
  have hse_le : scalarEnd bs i ip ≤ ip := scalarEnd_le (bs := bs) his
  have htake_len := congrArg List.length hbody
  rw [List.length_take, List.length_drop] at htake_len
  rw [hlen] at htake_len
  have hle : scalarEnd bs i ip - i ≤ bs.length - i := by omega
  rw [Nat.min_eq_left hle] at htake_len
  omega

/-! ### The whitespace skip -/

theorem skipWsFrom_eq_of_space (bs : List UInt8) :
    ∀ (f i ip : Nat), ip - i ≤ f → i ≤ ip →
      (∀ k, i ≤ k → k < ip → isWsB (atB bs k) = true) →
      skipWsFrom bs i ip f = ip := by
  intro f
  induction f with
  | zero =>
      intro i ip hf hii hsp
      have h : ip ≤ i := by omega
      have hie : i = ip := by omega
      rw [skipWsFrom]
      exact hie
  | succ f ih =>
      intro i ip hf hii hsp
      rw [skipWsFrom]
      by_cases hcond : i < ip && isWsB (atB bs i)
      · rw [ite_eq_left hcond]
        have hlt : i < ip := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        exact ih (i + 1) ip (by omega) (by omega)
          (fun k hk hkip => hsp k (by omega) hkip)
      · rw [ite_eq_right hcond]
        have hie : i = ip := by
          rcases Nat.lt_or_ge i ip with hlt | hge
          · exfalso
            have htrue : isWsB (atB bs i) = true := hsp i (Nat.le_refl i) hlt
            exact hcond (by simp [hlt, htrue])
          · omega
        exact hie

theorem skipFrom_eq_self_of_nonspace {bs : List UInt8} {i : Nat} (hi : i < bs.length)
    (h : isWsB (atB bs i) = false) :
    skipFrom (ByteString.literal bs) i = i := by
  have hsp := skipFrom_space (ByteString.literal bs) i
  refine Nat.le_antisymm (Nat.le_of_not_lt ?_) hsp.1
  intro hlt
  have hw := hsp.2 i (atB bs i) (Nat.le_refl i) hlt (literal_getElem?_atB hi)
  rw [isWsB_eq_IsSpaceB] at h
  rw [h] at hw
  exact Bool.noConfusion hw

theorem skipWsTo_skipFrom_eq {bs : List UInt8} {i : Nat} (hi : i ≤ bs.length) :
    skipWsTo bs i (skipFrom (ByteString.literal bs) i) = skipFrom (ByteString.literal bs) i := by
  have hjn : skipFrom (ByteString.literal bs) i ≤ bs.length := by
    have := skipFrom_le_length (ByteString.literal bs) i (by simpa [literal_length] using hi)
    simpa [literal_length] using this
  have hspace : ∀ k, i ≤ k → k < skipFrom (ByteString.literal bs) i → isWsB (atB bs k) = true := by
    intro k hik hkj
    have hklen : k < bs.length := by omega
    have hsp := (skipFrom_space (ByteString.literal bs) i).2 k (atB bs k) hik hkj
      (literal_getElem?_atB hklen)
    rw [isWsB_eq_IsSpaceB]
    exact hsp
  change skipWsFrom bs i (skipFrom (ByteString.literal bs) i)
    (skipFrom (ByteString.literal bs) i - i + 1) = skipFrom (ByteString.literal bs) i
  exact skipWsFrom_eq_of_space bs _ i (skipFrom (ByteString.literal bs) i) (by omega)
    (skipFrom_ge _ _) hspace

/-! ### The walk's value and frame steps -/

theorem step_value_open_bracket (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i : Nat)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x5B) (hdepth : sp < depthLimit l) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .arrFirst ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), i,
        recWord 0 i (i + 1) :: out⟩ := by
  simp [step, hbyte, hp, Nat.not_le.mpr hdepth]

theorem step_value_open_brace (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i : Nat)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x7B) (hdepth : sp < depthLimit l) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .objFirst ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), i,
        recWord 2 i (i + 1) :: out⟩ := by
  simp [step, hbyte, hp, Nat.not_le.mpr hdepth]

theorem step_value_string (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i : Nat)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x22) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .stringValue ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ := by
  simp [step, hbyte, hp]

theorem step_arrFirst_close (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hclose : atB bs (epAt ep n k) = 0x5D) :
    step l bs ep xp hi n .arrFirst ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeArr ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
  simp [step, hclose]

theorem step_objFirst_close (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hclose : atB bs (epAt ep n k) = 0x7D) :
    step l bs ep xp hi n .objFirst ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
  simp [step, hclose]

theorem step_closeObj (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hsp : sp ≠ 0) :
    step l bs ep xp hi n .closeObj ⟨k, sp, frame, stk, p, out⟩ =
      .cont .afterValue ⟨k, sp - 1, stk.headD 0, stk.tail, p, out⟩ := by
  simp [step, hsp]

/-! ### The record decode -/

theorem recordToken_number {i stop : Nat} (hi : i < 2 ^ 30) (hs : stop < 2 ^ 30) :
    recordToken (recWord 9 i stop) = Token.number ⟨i, stop⟩ := by
  have h := recordToken_recWord (tag := 9) (start := i) (stop := stop) (by decide) hi hs
  simpa [tokenOfKind] using h

theorem recordToken_null {i stop : Nat} (hi : i < 2 ^ 30) (hs : stop < 2 ^ 30) :
    recordToken (recWord 6 i stop) = Token.null ⟨i, stop⟩ := by
  have h := recordToken_recWord (tag := 6) (start := i) (stop := stop) (by decide) hi hs
  simpa [tokenOfKind] using h

theorem recordToken_bool_true {i stop : Nat} (hi : i < 2 ^ 30) (hs : stop < 2 ^ 30) :
    recordToken (recWord 7 i stop) = Token.bool true ⟨i, stop⟩ := by
  have h := recordToken_recWord (tag := 7) (start := i) (stop := stop) (by decide) hi hs
  simpa [tokenOfKind] using h

theorem recordToken_bool_false {i stop : Nat} (hi : i < 2 ^ 30) (hs : stop < 2 ^ 30) :
    recordToken (recWord 8 i stop) = Token.bool false ⟨i, stop⟩ := by
  have h := recordToken_recWord (tag := 8) (start := i) (stop := stop) (by decide) hi hs
  simpa [tokenOfKind] using h

theorem recordToken_openBracket {i stop : Nat} (hi : i < 2 ^ 30) (hs : stop < 2 ^ 30) :
    recordToken (recWord 0 i stop) = Token.punct Punct.openBracket ⟨i, stop⟩ := by
  have h := recordToken_recWord (tag := 0) (start := i) (stop := stop) (by decide) hi hs
  simpa [tokenOfKind] using h

theorem recordToken_openBrace {i stop : Nat} (hi : i < 2 ^ 30) (hs : stop < 2 ^ 30) :
    recordToken (recWord 2 i stop) = Token.punct Punct.openBrace ⟨i, stop⟩ := by
  have h := recordToken_recWord (tag := 2) (start := i) (stop := stop) (by decide) hi hs
  simpa [tokenOfKind] using h

/-! ### The reference's one-value branches -/

theorem parseNumberRev_done {bsL : Bytes} {i : Nat} {acc : List Token} {accCount stop : Nat}
    (hscan : numScan bsL i = some stop) :
    ∃ pv : ParsedRev i,
      parseNumberRev bsL i acc accCount = .done pv ∧
      pv.tokens = Token.number ⟨i, stop⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = stop := by
  rw [parseNumberRev.eq_def]
  split
  · rename_i hstop
    have hst : ∀ x, numScan bsL i = some x → x = stop := by
      intro x hx
      rw [hx] at hscan
      exact Option.some.inj hscan
    obtain rfl := hst _ hstop
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rename_i hnone
    rw [hscan] at hnone
    simp at hnone

theorem parseValueRev_number {bsL : Bytes} {i : Nat} {depth : Nat}
    {acc : List Token} {accCount stop : Nat} {b : UInt8}
    (hget : bsL[i]? = some b)
    (hclass : (decide (b = 0x2D) || IsDigitB b) = true)
    (hscan : numScan bsL i = some stop) :
    ∃ pv : ParsedRev i,
      parseValueRev bsL i depth acc accCount = .done pv ∧
      pv.tokens = Token.number ⟨i, stop⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = stop := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq
    rw [hget] at heq
    simp only [Option.some.injEq] at heq
    cases heq
    rw [ite_eq_left hclass]
    exact parseNumberRev_done hscan

theorem parseLiteralRev_true_done {bsL : Bytes} {i : Nat} {acc : List Token}
    {accCount : Nat}
    (hpre : HasPrefixB bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = true) :
    ∃ pv : ParsedRev i,
      parseLiteralRev bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) .true (by decide)
        acc accCount = .done pv ∧
      pv.tokens = Token.bool true ⟨i, i + 4⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = i + 4 := by
  unfold parseLiteralRev
  rw [hpre]
  refine ⟨_, rfl, ?_, rfl, ?_⟩
  · simp [ByteString.size_literal]
  · simp [ByteString.size_literal]

theorem parseLiteralRev_false_done {bsL : Bytes} {i : Nat} {acc : List Token}
    {accCount : Nat}
    (hpre : HasPrefixB bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = true) :
    ∃ pv : ParsedRev i,
      parseLiteralRev bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) .false
        (by decide) acc accCount = .done pv ∧
      pv.tokens = Token.bool false ⟨i, i + 5⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = i + 5 := by
  unfold parseLiteralRev
  rw [hpre]
  refine ⟨_, rfl, ?_, rfl, ?_⟩
  · simp [ByteString.size_literal]
  · simp [ByteString.size_literal]

theorem parseLiteralRev_null_done {bsL : Bytes} {i : Nat} {acc : List Token}
    {accCount : Nat}
    (hpre : HasPrefixB bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = true) :
    ∃ pv : ParsedRev i,
      parseLiteralRev bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) .null (by decide)
        acc accCount = .done pv ∧
      pv.tokens = Token.null ⟨i, i + 4⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = i + 4 := by
  unfold parseLiteralRev
  rw [hpre]
  refine ⟨_, rfl, ?_, rfl, ?_⟩
  · simp [ByteString.size_literal]
  · simp [ByteString.size_literal]

theorem parseValueRev_true_done {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x74)
    (hpre : HasPrefixB bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = true) :
    ∃ pv : ParsedRev i,
      parseValueRev bsL i depth acc accCount = .done pv ∧
      pv.tokens = Token.bool true ⟨i, i + 4⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = i + 4 := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · exact parseLiteralRev_true_done hpre
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_false_done {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x66)
    (hpre : HasPrefixB bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = true) :
    ∃ pv : ParsedRev i,
      parseValueRev bsL i depth acc accCount = .done pv ∧
      pv.tokens = Token.bool false ⟨i, i + 5⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = i + 5 := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · exact parseLiteralRev_false_done hpre
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_null_done {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x6E)
    (hpre : HasPrefixB bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = true) :
    ∃ pv : ParsedRev i,
      parseValueRev bsL i depth acc accCount = .done pv ∧
      pv.tokens = Token.null ⟨i, i + 4⟩ :: acc ∧
      pv.count = accCount + 1 ∧ pv.next = i + 4 := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · exact parseLiteralRev_null_done hpre
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_openBrace_done {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x7B) (hdepth : depth ≠ 0)
    (hclose : ByteAtB bsL (skipFrom bsL (i + 1)) 0x7D = true) :
    ∃ pv : ParsedRev i,
      parseValueRev bsL i depth acc accCount = .done pv ∧
      pv.tokens =
        Token.punct Punct.closeBrace ⟨skipFrom bsL (i + 1), skipFrom bsL (i + 1) + 1⟩ ::
          Token.punct Punct.openBrace ⟨i, i + 1⟩ :: acc ∧
      pv.count = accCount + 2 ∧ pv.next = skipFrom bsL (i + 1) + 1 := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rw [ite_eq_right hdepth, ite_eq_left hclose]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_openBracket_done {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x5B) (hdepth : depth ≠ 0)
    (hclose : ByteAtB bsL (skipFrom bsL (i + 1)) 0x5D = true) :
    ∃ pv : ParsedRev i,
      parseValueRev bsL i depth acc accCount = .done pv ∧
      pv.tokens =
        Token.punct Punct.closeBracket ⟨skipFrom bsL (i + 1), skipFrom bsL (i + 1) + 1⟩ ::
          Token.punct Punct.openBracket ⟨i, i + 1⟩ :: acc ∧
      pv.count = accCount + 2 ∧ pv.next = skipFrom bsL (i + 1) + 1 := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rw [ite_eq_right hdepth, ite_eq_left hclose]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_string_eq {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x22) :
    parseValueRev bsL i depth acc accCount = parseStringRev bsL i acc accCount := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rfl
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_unexpected {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {c : UInt8} (hget : bsL[i]? = some c)
    (hbrace : c ≠ 0x7B) (hbracket : c ≠ 0x5B) (hquote : c ≠ 0x22)
    (hkw : keywordOf c = none) (hnum : (c = 0x2D || IsDigitB c) = false) :
    parseValueRev bsL i depth acc accCount = .fail (.invalid (.unexpectedByte i c)) := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    exact absurd heq hbracket
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    exact absurd heq hbrace
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    exact absurd heq hquote
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    rw [heq] at hkw; exact absurd hkw (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    rw [heq] at hkw; exact absurd hkw (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq
    rw [heq] at hkw; exact absurd hkw (by decide)
  · rename_i heq
    rw [hget] at heq
    simp only [Option.some.injEq] at heq
    cases heq
    simp [hnum]

theorem parseValueRev_unexpectedEnd {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = none) :
    parseValueRev bsL i depth acc accCount = .fail (.invalid (.unexpectedEnd i)) := by
  rw [parseValueRev.eq_def]
  split
  · rfl
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; cases heq

theorem parseValueRev_depth_bracket {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x5B) (hdepthRef : depth = 0) :
    parseValueRev bsL i depth acc accCount = .fail .depthExceeded := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rw [ite_eq_left hdepthRef]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_depth_brace {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x7B) (hdepthRef : depth = 0) :
    parseValueRev bsL i depth acc accCount = .fail .depthExceeded := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rw [ite_eq_left hdepthRef]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-! ### The walk's scalar steps, assembled -/

theorem step_value_number_ok (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i ip stop : Nat) (hp : epAt ep n k = i) (hip : epAt ep n (k + 1) = ip)
    (hclass : (atB bs i = 0x2D || IsDigitB (atB bs i)) = true)
    (hend : scalarEnd bs i ip = stop)
    (hgram : numGrammar ((bs.drop i).take (stop - i)) = none)
    (hskip : skipWsTo bs stop ip = ip) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .afterValue ⟨k + 1, sp, frame, stk, i, recWord 9 i stop :: out⟩ := by
  have hb7 : atB bs i ≠ 0x7B := by
    intro h; rw [h] at hclass; exact absurd hclass (by decide)
  have hb5 : atB bs i ≠ 0x5B := by
    intro h; rw [h] at hclass; exact absurd hclass (by decide)
  have hb22 : atB bs i ≠ 0x22 := by
    intro h; rw [h] at hclass; exact absurd hclass (by decide)
  simp [step, scalarStep, hp, hip, hclass, hend, hgram, hskip, hb7, hb5, hb22]

theorem step_value_literal_ok (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i ip : Nat) (lit : List UInt8) (ln cls tag : Nat)
    (hp : epAt ep n k = i) (hip : epAt ep n (k + 1) = ip)
    (hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false)
    (hkey : keywordOf (atB bs i) = some (lit, ln, cls))
    (htag : (if cls = 1 then 7 else if cls = 2 then 8 else 6) = tag)
    (hend : scalarEnd bs i ip = i + ln)
    (hgram : neLitErr lit ((bs.drop i).take ln) 0 = none)
    (hskip : skipWsTo bs (i + ln) ip = ip)
    (hb7 : atB bs i ≠ 0x7B) (hb5 : atB bs i ≠ 0x5B) (hb22 : atB bs i ≠ 0x22) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .afterValue ⟨k + 1, sp, frame, stk, i, recWord tag i (i + ln) :: out⟩ := by
  have hsub : i + ln - i = ln := by omega
  have hbody : (bs.drop i).take ln = lit := (neLitErr_eq_none_iff lit _ 0).mp hgram
  have hgram' : neLitErr ((bs.drop i).take ln) lit 0 = none := by
    rw [hbody]
    exact (neLitErr_eq_none_iff lit lit 0).mpr rfl
  simp [step, scalarStep, hp, hip, hnum, hkey, htag, hend, hgram', hsub, hskip, hb7, hb5, hb22]

theorem hasPrefixB_literal_iff (bs lit : List UInt8) (i : Nat) :
    HasPrefixB (ByteString.literal bs) i (ByteString.literal lit) = true ↔
      (bs.drop i).take lit.length = lit := by
  have hlit : ∀ x y : List UInt8, (ByteString.literal x = ByteString.literal y) ↔ x = y := by
    intro x y
    constructor
    · intro h
      have := congrArg (fun z : ByteString => z.data.toList) h
      simpa [ByteString.data_toList_literal] using this
    · intro h
      rw [h]
  have hdrop : (ByteString.literal bs).drop i = ByteString.literal (bs.drop i) := by
    apply ByteString.eq_of_data_toList_eq
    rw [ByteString.data_toList_drop, ByteString.data_toList_literal,
      ByteString.data_toList_literal]
  have htake : (ByteString.literal (bs.drop i)).take lit.length =
      ByteString.literal ((bs.drop i).take lit.length) := by
    apply ByteString.eq_of_data_toList_eq
    rw [ByteString.data_toList_take, ByteString.data_toList_literal,
      ByteString.data_toList_literal]
  constructor
  · intro hb
    rw [hasPrefixB_iff] at hb
    unfold HasPrefix at hb
    rw [hdrop] at hb
    rw [show (ByteString.literal lit).length = lit.length from ByteString.size_literal lit] at hb
    rw [htake] at hb
    exact (hlit _ _).mp hb
  · intro h
    rw [hasPrefixB_iff]
    unfold HasPrefix
    rw [hdrop]
    rw [show (ByteString.literal lit).length = lit.length from ByteString.size_literal lit]
    rw [htake]
    exact (hlit _ _).mpr h

theorem neLitErr_comm (a b : List UInt8) (i : Nat) :
    neLitErr a b i = neLitErr b a i := by
  induction a generalizing b i with
  | nil =>
      cases b with
      | nil => simp [neLitErr]
      | cons y ys => simp [neLitErr]
  | cons x xs ih =>
      cases b with
      | nil => simp [neLitErr]
      | cons y ys =>
          by_cases hxy : y = x
          · subst hxy
            simp [neLitErr, ih ys (i + 1)]
          · have hyx : ¬ x = y := by intro h; exact hxy h.symm
            simp [neLitErr, hxy, hyx]

theorem keywordOf_cases {b : UInt8} {lit : List UInt8} {ln cls : Nat}
    (h : keywordOf b = some (lit, ln, cls)) :
    (b = 0x74 ∧ lit = [0x74, 0x72, 0x75, 0x65] ∧ ln = 4 ∧ cls = 1) ∨
    (b = 0x66 ∧ lit = [0x66, 0x61, 0x6C, 0x73, 0x65] ∧ ln = 5 ∧ cls = 2) ∨
    (b = 0x6E ∧ lit = [0x6E, 0x75, 0x6C, 0x6C] ∧ ln = 4 ∧ cls = 0) := by
  unfold keywordOf at h
  split at h
  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨hb, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · split at h
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨hb, h.1.symm, h.2.1.symm, h.2.2.symm⟩)
    · split at h
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr (Or.inr ⟨hb, h.1.symm, h.2.1.symm, h.2.2.symm⟩)
      · simp at h

theorem parseNumberRev_fail {bsL : Bytes} {i : Nat} {acc : List Token} {accCount : Nat}
    (hscan : numScan bsL i = none) :
    parseNumberRev bsL i acc accCount = .fail (.invalid (.badNumber i)) := by
  rw [parseNumberRev.eq_def]
  split
  · rename_i hstop; rw [hscan] at hstop; cases hstop
  · rfl

theorem parseValueRev_number_fail {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {b : UInt8} (hget : bsL[i]? = some b)
    (hclass : (decide (b = 0x2D) || IsDigitB b) = true)
    (hscan : numScan bsL i = none) :
    parseValueRev bsL i depth acc accCount = .fail (.invalid (.badNumber i)) := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq
    exact absurd hclass (by decide)
  · rename_i heq
    rw [hget] at heq
    simp only [Option.some.injEq] at heq
    cases heq
    rw [ite_eq_left hclass]
    exact parseNumberRev_fail hscan

theorem parseValueRev_true_fail {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x74)
    (hpre : HasPrefixB bsL i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = false) :
    parseValueRev bsL i depth acc accCount
      = .fail (.invalid (.badLiteral i (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · unfold parseLiteralRev; rw [hpre]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_false_fail {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x66)
    (hpre : HasPrefixB bsL i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = false) :
    parseValueRev bsL i depth acc accCount
      = .fail (.invalid (.badLiteral i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]))) := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · unfold parseLiteralRev; rw [hpre]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem parseValueRev_null_fail {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} (hget : bsL[i]? = some 0x6E)
    (hpre : HasPrefixB bsL i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = false) :
    parseValueRev bsL i depth acc accCount
      = .fail (.invalid (.badLiteral i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]))) := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · unfold parseLiteralRev; rw [hpre]
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

theorem step_value_number_bad (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i ip ei : Nat) (hp : epAt ep n k = i) (hip : epAt ep n (k + 1) = ip)
    (hclass : (atB bs i = 0x2D || IsDigitB (atB bs i)) = true)
    (hbad : numGrammar ((bs.drop i).take (scalarEnd bs i ip - i)) = some ei) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .halt (refAt bs rBadNumber (i + ei)) := by
  have hb7 : atB bs i ≠ 0x7B := by
    intro h; rw [h] at hclass; exact absurd hclass (by decide)
  have hb5 : atB bs i ≠ 0x5B := by
    intro h; rw [h] at hclass; exact absurd hclass (by decide)
  have hb22 : atB bs i ≠ 0x22 := by
    intro h; rw [h] at hclass; exact absurd hclass (by decide)
  simp [step, scalarStep, hp, hip, hclass, hbad, hb7, hb5, hb22]

theorem step_value_literal_bad (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i ip : Nat) (lit : List UInt8) (ln cls ei : Nat)
    (hp : epAt ep n k = i) (hip : epAt ep n (k + 1) = ip)
    (hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false)
    (hkey : keywordOf (atB bs i) = some (lit, ln, cls))
    (hbad : neLitErr lit ((bs.drop i).take (scalarEnd bs i ip - i)) 0 = some ei)
    (hb7 : atB bs i ≠ 0x7B) (hb5 : atB bs i ≠ 0x5B) (hb22 : atB bs i ≠ 0x22) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .halt (refAt bs rBadLiteral (i + ei)) := by
  have hbad' : neLitErr ((bs.drop i).take (scalarEnd bs i ip - i)) lit 0 = some ei := by
    rw [neLitErr_comm]; exact hbad
  simp [step, scalarStep, hp, hip, hnum, hkey, hbad', hb7, hb5, hb22]

theorem step_value_unexpected (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i : Nat) (c : UInt8) (hp : epAt ep n k = i) (hgetb : atB bs i = c)
    (hb7 : c ≠ 0x7B) (hb5 : c ≠ 0x5B) (hb22 : c ≠ 0x22)
    (hnum : (c = 0x2D || IsDigitB c) = false) (hkw : keywordOf c = none) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .halt (refAt bs rUnexpectedByte i) := by
  have hc7 : atB bs i ≠ 0x7B := by rw [hgetb]; exact hb7
  have hc5 : atB bs i ≠ 0x5B := by rw [hgetb]; exact hb5
  have hc22 : atB bs i ≠ 0x22 := by rw [hgetb]; exact hb22
  have hnum' : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false := by
    rw [hgetb]; exact hnum
  have hkw' : keywordOf (atB bs i) = none := by rw [hgetb]; exact hkw
  simp [step, scalarStep, hp, hc7, hc5, hc22, hnum', hkw']

theorem step_value_depth_bracket (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i : Nat) (hp : epAt ep n k = i) (hbyte : atB bs i = 0x5B)
    (hdepth : depthLimit l ≤ sp) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .halt (.refused { status := statusDepthExceeded, reason := 0, offset := i }) := by
  simp [step, hbyte, hp, hdepth]

theorem step_value_depth_brace (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i : Nat) (hp : epAt ep n k = i) (hbyte : atB bs i = 0x7B)
    (hdepth : depthLimit l ≤ sp) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .halt (.refused { status := statusDepthExceeded, reason := 0, offset := i }) := by
  simp [step, hbyte, hp, hdepth]

/-- The number leaf's agreement at one value cursor.  `lexeme` carries the
grammar condition: the walk's own lexeme grammar accepts the whole scalar run,
and only under that condition does `span` claim the reference's accepted number
ends where the scalar run ends.  The scanner's failure case is **not** an
instance — a refusing scan cannot coexist with `lexeme` — it is
`value_phase_number_refusal`, which consumes the grammar rejection directly. -/
structure NumLeaf (bs : List UInt8) (p ip : Nat) : Prop where
  /-- The carried grammar condition: the scalar run's lexeme is well formed. -/
  lexeme : numGrammar ((bs.drop p).take (scalarEnd bs p ip - p)) = none
  /-- Under that condition, the reference's accepted number ends at the scalar
  run's end. -/
  span : ∀ stop : Nat, numScan (ByteString.literal bs) p = some stop →
    stop = scalarRunEnd bs p

/-- The walk's scalar span is the alignment's scalar run end. -/
theorem scalarEnd_eq_scalarRunEnd {bs : List UInt8} {ep : List Nat} {n k p ip : Nat}
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : p = epAt ep n k) (hip : ip = epAt ep n (k + 1))
    (hscalar : scalarAt bs p = true) :
    scalarEnd bs p ip = scalarRunEnd bs p := by
  subst hep
  subst hn
  have hple : p ≤ bs.length := by
    rw [hp]; exact epAt_entry_le bs k
  have hrge := scalarRunEnd_ge bs p
  have hrle := scalarRunEnd_le bs hple
  have hstop := scalarRunEnd_stop bs hple
  rcases Nat.lt_or_ge p (scalarRunEnd bs p) with hlt | hge
  · have hsucc := epAt_succ_of_scalar_skipFrom bs k p hp hscalar
    have hip' : ip = skipFrom (ByteString.literal bs) (scalarRunEnd bs p) := by
      rw [hip, hsucc]
    have hrip : scalarRunEnd bs p ≤ ip := by rw [hip']; exact skipFrom_ge _ _
    have hipn : ip ≤ bs.length := by
      rw [hip']
      exact skipFrom_le_length _ _ (by simpa [literal_length] using hrle)
    have hspace : SpaceAt (ByteString.literal bs) (scalarRunEnd bs p) ip := by
      rw [hip']; exact skipFrom_space _ _
    have hbefore : ∀ j, p ≤ j → j < scalarRunEnd bs p → isWsB (atB bs j) = false := by
      intro j hpj hjr
      have hjn : j < bs.length := by omega
      exact scalarAt_true_isWsB hjn (scalarRunEnd_scalar_before bs hple hpj hjr)
    unfold scalarEnd
    by_cases hcond : ip > p && !isWsB (atB bs (ip - 1))
    · rw [ite_eq_left hcond]
      have hlt' : p < ip := by
        have := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        omega
      have hns : isWsB (atB bs (ip - 1)) = false := by
        have h2 := (Bool.and_eq_true_iff.mp hcond).2
        cases hv : isWsB (atB bs (ip - 1)) with
        | false => rfl
        | true => rw [hv] at h2; simp at h2
      have hri : scalarRunEnd bs p = ip := by
        rcases Nat.lt_or_ge (scalarRunEnd bs p) ip with hlt2 | hge2
        · have hk_lt : ip - 1 < ip := by omega
          have hk_ge : scalarRunEnd bs p ≤ ip - 1 := by omega
          have hklen : ip - 1 < bs.length := by omega
          have hlook : (ByteString.literal bs)[ip - 1]? = some (atB bs (ip - 1)) :=
            literal_getElem?_atB hklen
          have hsp := hspace.2 (ip - 1) (atB bs (ip - 1)) hk_ge hk_lt hlook
          rw [isWsB_eq_IsSpaceB, hsp] at hns
          simp at hns
        · omega
      rw [hri]
    · rw [ite_eq_right hcond]
      apply scanNonWs_eq_of (hpr := by omega) (hrip := hrip) (hfuel := by omega)
        (hbefore := hbefore)
      by_cases hri : scalarRunEnd bs p = ip
      · exact Or.inl hri
      · right
        have hlt' : scalarRunEnd bs p < ip := by omega
        refine ⟨hlt', ?_⟩
        have hrlt : scalarRunEnd bs p < bs.length := by omega
        have hlook : (ByteString.literal bs)[scalarRunEnd bs p]? =
            some (atB bs (scalarRunEnd bs p)) := literal_getElem?_atB hrlt
        have hsp := hspace.2 (scalarRunEnd bs p) (atB bs (scalarRunEnd bs p))
          (Nat.le_refl _) hlt' hlook
        rw [isWsB_eq_IsSpaceB]
        exact hsp
  · have heq : p = scalarRunEnd bs p := by omega
    have hpn : p = bs.length := by
      rcases hstop with h | h
      · rw [← heq] at h; exact h
      · rw [← heq] at h
        rw [hscalar] at h
        simp at h
    rw [← heq, hpn]
    have hips : ip ≤ bs.length := by rw [hip]; exact epAt_entry_le bs (k + 1)
    unfold scalarEnd
    rw [ite_eq_right (by simp [show ¬ bs.length < ip from by omega])]
    exact scanNonWs_eq_self (by omega)

theorem value_phase_number
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount stop : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hscalar : scalarAt bs i = true)
    (hclass : (atB bs i = 0x2D || IsDigitB (atB bs i)) = true)
    (hleaf : NumLeaf bs i (epAt ep n (k + 1)))
    (hscan : numScan (ByteString.literal bs) i = some stop) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .afterValue ⟨k + 1, sp, frame, stk, i, recWord 9 i stop :: out⟩
      ∧ (∃ pv : ParsedRev i,
          parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
          pv.tokens = Token.number ⟨i, stop⟩ :: acc ∧
          pv.count = accCount + 1 ∧ pv.next = stop)
      ∧ (recWord 9 i stop :: out).map recordToken
          = Token.number ⟨i, stop⟩ :: out.map recordToken
      ∧ epAt ep n (k + 1) = skipFrom (ByteString.literal bs) stop := by
  subst hep
  subst hn
  have hse : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = scalarRunEnd bs i :=
    scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs) (n := bs.length) (k := k)
      (p := i) (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl hp.symm rfl hscalar
  have hsstop : scalarRunEnd bs i = stop := (hleaf.span stop hscan).symm
  have hend : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = stop := by
    rw [hse]; exact hsstop
  have hgr : numGrammar
      ((bs.drop i).take
        (scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) - i)) = none :=
    hleaf.lexeme
  have hgram : numGrammar ((bs.drop i).take (stop - i)) = none := by
    rw [← hend]
    exact hgr
  have his : i ≤ epAt (entryPositions bs) bs.length (k + 1) := by
    simpa [hp] using epAt_succ_ge bs k
  have hsle : stop ≤ bs.length := by
    have := (numScan_bound hscan).2
    simpa [literal_length] using this
  have hskip : skipWsTo bs stop (epAt (entryPositions bs) bs.length (k + 1)) =
      epAt (entryPositions bs) bs.length (k + 1) := by
    have hs := epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar
    rw [hs, hsstop]
    exact skipWsTo_skipFrom_eq hsle
  have hne : atB bs i ≠ 0 := by
    intro h0; rw [h0] at hclass; exact absurd hclass (by decide)
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hstop30 : stop < 2 ^ 30 := by omega
  have hget : (ByteString.literal bs)[i]? = some (atB bs i) := literal_getElem?_atB hi_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact step_value_number_ok l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      (epAt (entryPositions bs) bs.length (k + 1)) stop hp rfl hclass hend hgram hskip
  · exact parseValueRev_number hget hclass hscan
  · rw [List.map_cons, recordToken_number hi30 hstop30]
  · have hr : scalarRunEnd bs i = stop := hsstop
    rw [← hr]
    exact epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar

theorem value_phase_true
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hscalar : scalarAt bs i = true)
    (hbyte : atB bs i = 0x74)
    (hgram : neLitErr [0x74, 0x72, 0x75, 0x65]
      ((bs.drop i).take (scalarEnd bs i (epAt ep n (k + 1)) - i)) 0 = none) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .afterValue ⟨k + 1, sp, frame, stk, i, recWord 7 i (i + 4) :: out⟩
      ∧ (∃ pv : ParsedRev i,
          parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
          pv.tokens = Token.bool true ⟨i, i + 4⟩ :: acc ∧
          pv.count = accCount + 1 ∧ pv.next = i + 4)
      ∧ (recWord 7 i (i + 4) :: out).map recordToken
          = Token.bool true ⟨i, i + 4⟩ :: out.map recordToken
      ∧ epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (i + 4) := by
  subst hep
  subst hn
  have his : i ≤ epAt (entryPositions bs) bs.length (k + 1) := by
    simpa [hp] using epAt_succ_ge bs k
  have hipn : epAt (entryPositions bs) bs.length (k + 1) ≤ bs.length := epAt_entry_le bs (k + 1)
  have hse : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = scalarRunEnd bs i :=
    scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs) (n := bs.length) (k := k)
      (p := i) (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl hp.symm rfl hscalar
  have hend : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = i + 4 :=
    scalarEnd_eq_add_of_literal (bs := bs) (i := i)
      (ip := epAt (entryPositions bs) bs.length (k + 1))
      (lit := [0x74, 0x72, 0x75, 0x65]) (ln := 4) his hipn hgram (by rfl)
  have hgram4 : neLitErr [0x74, 0x72, 0x75, 0x65] ((bs.drop i).take 4) 0 = none := by
    have hsub : i + 4 - i = 4 := by omega
    rw [hend, hsub] at hgram
    exact hgram
  have hbody : (bs.drop i).take 4 = [0x74, 0x72, 0x75, 0x65] :=
    (neLitErr_eq_none_iff _ _ 0).mp hgram4
  have hpre : HasPrefixB (ByteString.literal bs) i
      (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = true :=
    (hasPrefixB_literal_iff bs [0x74, 0x72, 0x75, 0x65] i).mpr hbody
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hi4 : i + 4 < 2 ^ 30 := by
    have h := scalarEnd_le (bs := bs) his
    rw [hend] at h
    omega
  have hget : (ByteString.literal bs)[i]? = some 0x74 := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  have hkey : keywordOf (atB bs i) = some ([0x74, 0x72, 0x75, 0x65], 4, 1) := by
    rw [hbyte]; rfl
  have hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false := by rw [hbyte]; decide
  have htag : (if (1 : Nat) = 1 then 7 else if 1 = 2 then 8 else 6) = 7 := by decide
  have hb7 : atB bs i ≠ 0x7B := by rw [hbyte]; decide
  have hb5 : atB bs i ≠ 0x5B := by rw [hbyte]; decide
  have hb22 : atB bs i ≠ 0x22 := by rw [hbyte]; decide
  have hsk : skipWsTo bs (i + 4) (epAt (entryPositions bs) bs.length (k + 1)) =
      epAt (entryPositions bs) bs.length (k + 1) := by
    have hs := epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar
    have hr : scalarRunEnd bs i = i + 4 := by rw [← hse, hend]
    rw [hs, hr]
    exact skipWsTo_skipFrom_eq (by
      have h := scalarEnd_le (bs := bs) his
      rw [hend] at h
      omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact step_value_literal_ok l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      (epAt (entryPositions bs) bs.length (k + 1)) [0x74, 0x72, 0x75, 0x65] 4 1 7 hp rfl
      hnum hkey htag hend hgram4 hsk hb7 hb5 hb22
  · exact parseValueRev_true_done hget hpre
  · rw [List.map_cons, recordToken_bool_true hi30 hi4]
  · have hr : scalarRunEnd bs i = i + 4 := by rw [← hse, hend]
    rw [← hr]
    exact epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar

theorem value_phase_false
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hscalar : scalarAt bs i = true)
    (hbyte : atB bs i = 0x66)
    (hgram : neLitErr [0x66, 0x61, 0x6C, 0x73, 0x65]
      ((bs.drop i).take (scalarEnd bs i (epAt ep n (k + 1)) - i)) 0 = none) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .afterValue ⟨k + 1, sp, frame, stk, i, recWord 8 i (i + 5) :: out⟩
      ∧ (∃ pv : ParsedRev i,
          parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
          pv.tokens = Token.bool false ⟨i, i + 5⟩ :: acc ∧
          pv.count = accCount + 1 ∧ pv.next = i + 5)
      ∧ (recWord 8 i (i + 5) :: out).map recordToken
          = Token.bool false ⟨i, i + 5⟩ :: out.map recordToken
      ∧ epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (i + 5) := by
  subst hep
  subst hn
  have his : i ≤ epAt (entryPositions bs) bs.length (k + 1) := by
    simpa [hp] using epAt_succ_ge bs k
  have hipn : epAt (entryPositions bs) bs.length (k + 1) ≤ bs.length := epAt_entry_le bs (k + 1)
  have hse : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = scalarRunEnd bs i :=
    scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs) (n := bs.length) (k := k)
      (p := i) (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl hp.symm rfl hscalar
  have hend : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = i + 5 :=
    scalarEnd_eq_add_of_literal (bs := bs) (i := i)
      (ip := epAt (entryPositions bs) bs.length (k + 1))
      (lit := [0x66, 0x61, 0x6C, 0x73, 0x65]) (ln := 5) his hipn hgram (by rfl)
  have hgram5 : neLitErr [0x66, 0x61, 0x6C, 0x73, 0x65] ((bs.drop i).take 5) 0 = none := by
    have hsub : i + 5 - i = 5 := by omega
    rw [hend, hsub] at hgram
    exact hgram
  have hbody : (bs.drop i).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65] :=
    (neLitErr_eq_none_iff _ _ 0).mp hgram5
  have hpre : HasPrefixB (ByteString.literal bs) i
      (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = true :=
    (hasPrefixB_literal_iff bs [0x66, 0x61, 0x6C, 0x73, 0x65] i).mpr hbody
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hi5 : i + 5 < 2 ^ 30 := by
    have h := scalarEnd_le (bs := bs) his
    rw [hend] at h
    omega
  have hget : (ByteString.literal bs)[i]? = some 0x66 := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  have hkey : keywordOf (atB bs i) = some ([0x66, 0x61, 0x6C, 0x73, 0x65], 5, 2) := by
    rw [hbyte]; rfl
  have hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false := by rw [hbyte]; decide
  have htag : (if (2 : Nat) = 1 then 7 else if 2 = 2 then 8 else 6) = 8 := by decide
  have hb7 : atB bs i ≠ 0x7B := by rw [hbyte]; decide
  have hb5 : atB bs i ≠ 0x5B := by rw [hbyte]; decide
  have hb22 : atB bs i ≠ 0x22 := by rw [hbyte]; decide
  have hsk : skipWsTo bs (i + 5) (epAt (entryPositions bs) bs.length (k + 1)) =
      epAt (entryPositions bs) bs.length (k + 1) := by
    have hs := epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar
    have hr : scalarRunEnd bs i = i + 5 := by rw [← hse, hend]
    rw [hs, hr]
    exact skipWsTo_skipFrom_eq (by
      have h := scalarEnd_le (bs := bs) his
      rw [hend] at h
      omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact step_value_literal_ok l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      (epAt (entryPositions bs) bs.length (k + 1)) [0x66, 0x61, 0x6C, 0x73, 0x65] 5 2 8 hp rfl
      hnum hkey htag hend hgram5 hsk hb7 hb5 hb22
  · exact parseValueRev_false_done hget hpre
  · rw [List.map_cons, recordToken_bool_false hi30 hi5]
  · have hr : scalarRunEnd bs i = i + 5 := by rw [← hse, hend]
    rw [← hr]
    exact epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar

theorem value_phase_null
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hscalar : scalarAt bs i = true)
    (hbyte : atB bs i = 0x6E)
    (hgram : neLitErr [0x6E, 0x75, 0x6C, 0x6C]
      ((bs.drop i).take (scalarEnd bs i (epAt ep n (k + 1)) - i)) 0 = none) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .afterValue ⟨k + 1, sp, frame, stk, i, recWord 6 i (i + 4) :: out⟩
      ∧ (∃ pv : ParsedRev i,
          parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
          pv.tokens = Token.null ⟨i, i + 4⟩ :: acc ∧
          pv.count = accCount + 1 ∧ pv.next = i + 4)
      ∧ (recWord 6 i (i + 4) :: out).map recordToken
          = Token.null ⟨i, i + 4⟩ :: out.map recordToken
      ∧ epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (i + 4) := by
  subst hep
  subst hn
  have his : i ≤ epAt (entryPositions bs) bs.length (k + 1) := by
    simpa [hp] using epAt_succ_ge bs k
  have hipn : epAt (entryPositions bs) bs.length (k + 1) ≤ bs.length := epAt_entry_le bs (k + 1)
  have hse : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = scalarRunEnd bs i :=
    scalarEnd_eq_scalarRunEnd (bs := bs) (ep := entryPositions bs) (n := bs.length) (k := k)
      (p := i) (ip := epAt (entryPositions bs) bs.length (k + 1)) rfl rfl hp.symm rfl hscalar
  have hend : scalarEnd bs i (epAt (entryPositions bs) bs.length (k + 1)) = i + 4 :=
    scalarEnd_eq_add_of_literal (bs := bs) (i := i)
      (ip := epAt (entryPositions bs) bs.length (k + 1))
      (lit := [0x6E, 0x75, 0x6C, 0x6C]) (ln := 4) his hipn hgram (by rfl)
  have hgram4 : neLitErr [0x6E, 0x75, 0x6C, 0x6C] ((bs.drop i).take 4) 0 = none := by
    have hsub : i + 4 - i = 4 := by omega
    rw [hend, hsub] at hgram
    exact hgram
  have hbody : (bs.drop i).take 4 = [0x6E, 0x75, 0x6C, 0x6C] :=
    (neLitErr_eq_none_iff _ _ 0).mp hgram4
  have hpre : HasPrefixB (ByteString.literal bs) i
      (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = true :=
    (hasPrefixB_literal_iff bs [0x6E, 0x75, 0x6C, 0x6C] i).mpr hbody
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hi4 : i + 4 < 2 ^ 30 := by
    have h := scalarEnd_le (bs := bs) his
    rw [hend] at h
    omega
  have hget : (ByteString.literal bs)[i]? = some 0x6E := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  have hkey : keywordOf (atB bs i) = some ([0x6E, 0x75, 0x6C, 0x6C], 4, 0) := by
    rw [hbyte]; rfl
  have hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false := by rw [hbyte]; decide
  have htag : (if (0 : Nat) = 1 then 7 else if 0 = 2 then 8 else 6) = 6 := by decide
  have hb7 : atB bs i ≠ 0x7B := by rw [hbyte]; decide
  have hb5 : atB bs i ≠ 0x5B := by rw [hbyte]; decide
  have hb22 : atB bs i ≠ 0x22 := by rw [hbyte]; decide
  have hsk : skipWsTo bs (i + 4) (epAt (entryPositions bs) bs.length (k + 1)) =
      epAt (entryPositions bs) bs.length (k + 1) := by
    have hs := epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar
    have hr : scalarRunEnd bs i = i + 4 := by rw [← hse, hend]
    rw [hs, hr]
    exact skipWsTo_skipFrom_eq (by
      have h := scalarEnd_le (bs := bs) his
      rw [hend] at h
      omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact step_value_literal_ok l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      (epAt (entryPositions bs) bs.length (k + 1)) [0x6E, 0x75, 0x6C, 0x6C] 4 0 6 hp rfl
      hnum hkey htag hend hgram4 hsk hb7 hb5 hb22
  · exact parseValueRev_null_done hget hpre
  · rw [List.map_cons, recordToken_null hi30 hi4]
  · have hr : scalarRunEnd bs i = i + 4 := by rw [← hse, hend]
    rw [← hr]
    exact epAt_succ_of_scalar_skipFrom bs k i hp.symm hscalar

theorem value_phase_open_bracket
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x5B) (hdepth : sp < depthLimit l) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .arrFirst ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), i,
          recWord 0 i (i + 1) :: out⟩
      ∧ (recWord 0 i (i + 1) :: out).map recordToken
          = Token.punct Punct.openBracket ⟨i, i + 1⟩ :: out.map recordToken
      ∧ epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (i + 1) := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hi1 : i + 1 < 2 ^ 30 := by omega
  have hdelim : IsDelimB (alignByte bs i) = true := by
    rw [alignByte_eq_atB hi_lt, hbyte]; decide
  have hsucc := epAt_succ_of_delim bs k i hp.symm hdelim
  exact ⟨step_value_open_bracket l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      hp hbyte hdepth,
    by rw [List.map_cons, recordToken_openBracket hi30 hi1], hsucc⟩

theorem value_phase_open_brace
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x7B) (hdepth : sp < depthLimit l) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .objFirst ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), i,
          recWord 2 i (i + 1) :: out⟩
      ∧ (recWord 2 i (i + 1) :: out).map recordToken
          = Token.punct Punct.openBrace ⟨i, i + 1⟩ :: out.map recordToken
      ∧ epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (i + 1) := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hi1 : i + 1 < 2 ^ 30 := by omega
  have hdelim : IsDelimB (alignByte bs i) = true := by
    rw [alignByte_eq_atB hi_lt, hbyte]; decide
  have hsucc := epAt_succ_of_delim bs k i hp.symm hdelim
  exact ⟨step_value_open_brace l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      hp hbyte hdepth,
    by rw [List.map_cons, recordToken_openBrace hi30 hi1], hsucc⟩

theorem value_phase_string
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i depth : Nat)
    (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x22) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .stringValue ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩
      ∧ parseValueRev (ByteString.literal bs) i depth acc accCount
          = parseStringRev (ByteString.literal bs) i acc accCount := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hget : (ByteString.literal bs)[i]? = some 0x22 := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  exact ⟨step_value_string l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      hp hbyte, parseValueRev_string_eq hget⟩

theorem value_phase_empty_array
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i depth : Nat)
    (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x5B) (hdepth : sp < depthLimit l)
    (hdepthRef : depth ≠ 0)
    (hstk : sp = 0 → stk = []) (hframe : sp = 0 → frame = 0)
    (hclose : atB bs (epAt ep n (k + 1)) = 0x5D) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .arrFirst ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), i,
          recWord 0 i (i + 1) :: out⟩
      ∧ step l bs ep xp hi n .arrFirst
          ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), i,
            recWord 0 i (i + 1) :: out⟩ =
        .cont .closeArr ⟨k + 2, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
          epAt ep n (k + 1),
          recWord 1 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
            recWord 0 i (i + 1) :: out⟩
      ∧ step l bs ep xp hi n .closeArr
          ⟨k + 2, sp + 1, 1, (if sp = 0 then stk else frame :: stk), epAt ep n (k + 1),
            recWord 1 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
              recWord 0 i (i + 1) :: out⟩ =
        .cont .afterValue ⟨k + 2, sp, frame, stk, epAt ep n (k + 1),
          recWord 1 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
            recWord 0 i (i + 1) :: out⟩
      ∧ (∃ pv : ParsedRev i,
          parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
          pv.tokens =
            Token.punct Punct.closeBracket ⟨epAt ep n (k + 1), epAt ep n (k + 1) + 1⟩ ::
              Token.punct Punct.openBracket ⟨i, i + 1⟩ :: acc ∧
          pv.count = accCount + 2 ∧ pv.next = epAt ep n (k + 1) + 1)
      ∧ epAt ep n (k + 2) = skipFrom (ByteString.literal bs) (epAt ep n (k + 1) + 1) := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hi1 : i + 1 < 2 ^ 30 := by omega
  have hdelim : IsDelimB (alignByte bs i) = true := by
    rw [alignByte_eq_atB hi_lt, hbyte]; decide
  have hsucc := epAt_succ_of_delim bs k i hp.symm hdelim
  have hfirst : skipFrom (ByteString.literal bs) (i + 1) =
      epAt (entryPositions bs) bs.length (k + 1) := hsucc.symm
  have hstep1 := step_value_open_bracket l bs (entryPositions bs) xp hi (bs.length) k sp frame stk
    out i hp hbyte hdepth
  have hstep2 := step_arrFirst_close l bs (entryPositions bs) xp hi (bs.length) (k + 1) (sp + 1) 1
    (if sp = 0 then stk else frame :: stk) i (recWord 0 i (i + 1) :: out) hclose
  have hsp1 : sp + 1 ≠ 0 := by omega
  have hhead : (if sp = 0 then stk else frame :: stk).headD 0 = frame := by
    by_cases hsp : sp = 0
    · subst hsp; rw [ite_eq_left rfl, hstk rfl, hframe rfl]; rfl
    · rw [ite_eq_right hsp]; rfl
  have htail : (if sp = 0 then stk else frame :: stk).tail = stk := by
    by_cases hsp : sp = 0
    · subst hsp; rw [ite_eq_left rfl, hstk rfl]; rfl
    · rw [ite_eq_right hsp]; rfl
  have hstep3 : step l bs (entryPositions bs) xp hi (bs.length) .closeArr
      ⟨k + 2, sp + 1, 1, (if sp = 0 then stk else frame :: stk),
        epAt (entryPositions bs) bs.length (k + 1),
        recWord 1 (epAt (entryPositions bs) bs.length (k + 1))
            (epAt (entryPositions bs) bs.length (k + 1) + 1) ::
          recWord 0 i (i + 1) :: out⟩ =
      .cont .afterValue ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 1 (epAt (entryPositions bs) bs.length (k + 1))
            (epAt (entryPositions bs) bs.length (k + 1) + 1) ::
          recWord 0 i (i + 1) :: out⟩ := by
    have h := step_closeArr l bs (entryPositions bs) xp hi (bs.length) (k + 2) (sp + 1) 1
      (if sp = 0 then stk else frame :: stk) (epAt (entryPositions bs) bs.length (k + 1))
      (recWord 1 (epAt (entryPositions bs) bs.length (k + 1))
          (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 0 i (i + 1) :: out) hsp1
    rw [hhead, htail, show sp + 1 - 1 = sp from by omega] at h
    exact h
  have hget : (ByteString.literal bs)[i]? = some 0x5B := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  have hp_lt : epAt (entryPositions bs) bs.length (k + 1) < bs.length :=
    atB_lt_of_ne_zero (by rw [hclose]; decide)
  have hcloseRef : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) (i + 1))
      0x5D = true := by
    rw [hfirst, byteAtB_eq_true_iff, literal_getElem?_atB hp_lt, hclose]
  obtain ⟨pv, hdone, htokens, hcount, hnext⟩ :=
    parseValueRev_openBracket_done hget hdepthRef hcloseRef
  have hv : ∃ pv : ParsedRev i,
      parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
      pv.tokens = Token.punct Punct.closeBracket
          ⟨epAt (entryPositions bs) bs.length (k + 1),
            epAt (entryPositions bs) bs.length (k + 1) + 1⟩ ::
        Token.punct Punct.openBracket ⟨i, i + 1⟩ :: acc ∧
      pv.count = accCount + 2 ∧ pv.next = epAt (entryPositions bs) bs.length (k + 1) + 1 := by
    refine ⟨pv, hdone, ?_, hcount, ?_⟩
    · rw [← hfirst]; exact htokens
    · rw [← hfirst]; exact hnext
  have hdelim5D : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length (k + 1))) = true := by
    rw [alignByte_eq_atB hp_lt, hclose]; decide
  have hsucc2 := epAt_succ_of_delim bs (k + 1)
    (epAt (entryPositions bs) bs.length (k + 1)) rfl hdelim5D
  exact ⟨hstep1, hstep2, hstep3, hv, hsucc2⟩

theorem value_phase_empty_object
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i depth : Nat)
    (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x7B) (hdepth : sp < depthLimit l)
    (hdepthRef : depth ≠ 0)
    (hstk : sp = 0 → stk = []) (hframe : sp = 0 → frame = 0)
    (hclose : atB bs (epAt ep n (k + 1)) = 0x7D) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .cont .objFirst ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), i,
          recWord 2 i (i + 1) :: out⟩
      ∧ step l bs ep xp hi n .objFirst
          ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), i,
            recWord 2 i (i + 1) :: out⟩ =
        .cont .closeObj ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
          epAt ep n (k + 1),
          recWord 3 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
            recWord 2 i (i + 1) :: out⟩
      ∧ step l bs ep xp hi n .closeObj
          ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk), epAt ep n (k + 1),
            recWord 3 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
              recWord 2 i (i + 1) :: out⟩ =
        .cont .afterValue ⟨k + 2, sp, frame, stk, epAt ep n (k + 1),
          recWord 3 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
            recWord 2 i (i + 1) :: out⟩
      ∧ (∃ pv : ParsedRev i,
          parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
          pv.tokens =
            Token.punct Punct.closeBrace ⟨epAt ep n (k + 1), epAt ep n (k + 1) + 1⟩ ::
              Token.punct Punct.openBrace ⟨i, i + 1⟩ :: acc ∧
          pv.count = accCount + 2 ∧ pv.next = epAt ep n (k + 1) + 1)
      ∧ epAt ep n (k + 2) = skipFrom (ByteString.literal bs) (epAt ep n (k + 1) + 1) := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hi30 : i < 2 ^ 30 := by omega
  have hi1 : i + 1 < 2 ^ 30 := by omega
  have hdelim : IsDelimB (alignByte bs i) = true := by
    rw [alignByte_eq_atB hi_lt, hbyte]; decide
  have hsucc := epAt_succ_of_delim bs k i hp.symm hdelim
  have hfirst : skipFrom (ByteString.literal bs) (i + 1) =
      epAt (entryPositions bs) bs.length (k + 1) := hsucc.symm
  have hstep1 := step_value_open_brace l bs (entryPositions bs) xp hi (bs.length) k sp frame stk
    out i hp hbyte hdepth
  have hstep2 := step_objFirst_close l bs (entryPositions bs) xp hi (bs.length) (k + 1) (sp + 1) 0
    (if sp = 0 then stk else frame :: stk) i (recWord 2 i (i + 1) :: out) hclose
  have hsp1 : sp + 1 ≠ 0 := by omega
  have hhead : (if sp = 0 then stk else frame :: stk).headD 0 = frame := by
    by_cases hsp : sp = 0
    · subst hsp; rw [ite_eq_left rfl, hstk rfl, hframe rfl]; rfl
    · rw [ite_eq_right hsp]; rfl
  have htail : (if sp = 0 then stk else frame :: stk).tail = stk := by
    by_cases hsp : sp = 0
    · subst hsp; rw [ite_eq_left rfl, hstk rfl]; rfl
    · rw [ite_eq_right hsp]; rfl
  have hstep3 : step l bs (entryPositions bs) xp hi (bs.length) .closeObj
      ⟨k + 2, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
        epAt (entryPositions bs) bs.length (k + 1),
        recWord 3 (epAt (entryPositions bs) bs.length (k + 1))
            (epAt (entryPositions bs) bs.length (k + 1) + 1) ::
          recWord 2 i (i + 1) :: out⟩ =
      .cont .afterValue ⟨k + 2, sp, frame, stk, epAt (entryPositions bs) bs.length (k + 1),
        recWord 3 (epAt (entryPositions bs) bs.length (k + 1))
            (epAt (entryPositions bs) bs.length (k + 1) + 1) ::
          recWord 2 i (i + 1) :: out⟩ := by
    have h := step_closeObj l bs (entryPositions bs) xp hi (bs.length) (k + 2) (sp + 1) 0
      (if sp = 0 then stk else frame :: stk) (epAt (entryPositions bs) bs.length (k + 1))
      (recWord 3 (epAt (entryPositions bs) bs.length (k + 1))
          (epAt (entryPositions bs) bs.length (k + 1) + 1) :: recWord 2 i (i + 1) :: out) hsp1
    rw [hhead, htail, show sp + 1 - 1 = sp from by omega] at h
    exact h
  have hget : (ByteString.literal bs)[i]? = some 0x7B := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  have hp_lt : epAt (entryPositions bs) bs.length (k + 1) < bs.length :=
    atB_lt_of_ne_zero (by rw [hclose]; decide)
  have hcloseRef : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) (i + 1))
      0x7D = true := by
    rw [hfirst, byteAtB_eq_true_iff, literal_getElem?_atB hp_lt, hclose]
  obtain ⟨pv, hdone, htokens, hcount, hnext⟩ :=
    parseValueRev_openBrace_done hget hdepthRef hcloseRef
  have hv : ∃ pv : ParsedRev i,
      parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
      pv.tokens = Token.punct Punct.closeBrace
          ⟨epAt (entryPositions bs) bs.length (k + 1),
            epAt (entryPositions bs) bs.length (k + 1) + 1⟩ ::
        Token.punct Punct.openBrace ⟨i, i + 1⟩ :: acc ∧
      pv.count = accCount + 2 ∧ pv.next = epAt (entryPositions bs) bs.length (k + 1) + 1 := by
    refine ⟨pv, hdone, ?_, hcount, ?_⟩
    · rw [← hfirst]; exact htokens
    · rw [← hfirst]; exact hnext
  have hdelim5D : IsDelimB (alignByte bs (epAt (entryPositions bs) bs.length (k + 1))) = true := by
    rw [alignByte_eq_atB hp_lt, hclose]; decide
  have hsucc2 := epAt_succ_of_delim bs (k + 1)
    (epAt (entryPositions bs) bs.length (k + 1)) rfl hdelim5D
  exact ⟨hstep1, hstep2, hstep3, hv, hsucc2⟩

theorem value_phase_number_refusal
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount ei : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k = i)
    (hclass : (atB bs i = 0x2D || IsDigitB (atB bs i)) = true)
    (hscan : numScan (ByteString.literal bs) i = none)
    (hbad : numGrammar ((bs.drop i).take (scalarEnd bs i (epAt ep n (k + 1)) - i)) = some ei) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .halt (refAt bs rBadNumber (i + ei))
      ∧ parseValueRev (ByteString.literal bs) i depth acc accCount
          = .fail (.invalid (.badNumber i)) := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by
    intro h0; rw [h0] at hclass; exact absurd hclass (by decide)
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hget : (ByteString.literal bs)[i]? = some (atB bs i) := literal_getElem?_atB hi_lt
  refine ⟨?_, ?_⟩
  · exact step_value_number_bad l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      (epAt (entryPositions bs) bs.length (k + 1)) ei hp rfl hclass hbad
  · exact parseValueRev_number_fail hget hclass hscan

/-- Scan succeeds, the walk's lexeme grammar rejects: the walk halts with the
bad-number word at the grammar's error index, while the reference's value prefix
succeeds with the number token and `stop` as its next cursor.  No value-parse
failure is claimed; the reference document's refusal is the enclosing tail's or
the trailing-data check's, whose premise is `number_divergence_boundary`. -/
theorem value_phase_number_grammar_refusal
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount stop ei : Nat)
    (hp : epAt ep n k = i)
    (hclass : (atB bs i = 0x2D || IsDigitB (atB bs i)) = true)
    (hscan : numScan (ByteString.literal bs) i = some stop)
    (hbad : numGrammar ((bs.drop i).take (scalarEnd bs i (epAt ep n (k + 1)) - i)) = some ei) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .halt (refAt bs rBadNumber (i + ei))
      ∧ (∃ pv : ParsedRev i,
          parseValueRev (ByteString.literal bs) i depth acc accCount = .done pv ∧
          pv.tokens = Token.number ⟨i, stop⟩ :: acc ∧
          pv.count = accCount + 1 ∧ pv.next = stop) := by
  have hne : atB bs i ≠ 0 := by
    intro h0; rw [h0] at hclass; exact absurd hclass (by decide)
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hget : (ByteString.literal bs)[i]? = some (atB bs i) := literal_getElem?_atB hi_lt
  refine ⟨?_, ?_⟩
  · exact step_value_number_bad l bs ep xp hi n k sp frame stk out i
      (epAt ep n (k + 1)) ei hp rfl hclass hbad
  · exact parseValueRev_number hget hclass hscan

/-- The divergent class's boundary: the reference's next cursor lies strictly
inside the scalar run, so the byte there is a non-space scalar continuation and
neither a comma nor a closing bracket/brace, and `skipFrom` fixes `stop`.  This is
the premise the enclosing tail step or the top-level trailing-data check consumes
to refuse the document; it is not a value-parse failure. -/
theorem number_divergence_boundary {bs : List UInt8} {p stop : Nat}
    (hscan : numScan (ByteString.literal bs) p = some stop)
    (hgap : stop < scalarRunEnd bs p) :
    stop < bs.length
      ∧ skipFrom (ByteString.literal bs) stop = stop
      ∧ isWsB (atB bs stop) = false
      ∧ ByteAtB (ByteString.literal bs) stop 0x2C = false
      ∧ ByteAtB (ByteString.literal bs) stop 0x5D = false
      ∧ ByteAtB (ByteString.literal bs) stop 0x7D = false := by
  have hb := numScan_bound hscan
  have hstop_le : stop ≤ bs.length := by simpa [literal_length] using hb.2
  have hp_le : p ≤ bs.length := by omega
  have hstop_lt : stop < bs.length := by
    have hle := scalarRunEnd_le bs hp_le
    omega
  have hsat : scalarAt bs stop = true := scalarRunEnd_scalar_before bs hp_le hb.1 hgap
  have hws : isWsB (atB bs stop) = false := scalarAt_true_isWsB hstop_lt hsat
  have hdelim : IsDelimB (atB bs stop) = false := scalarAt_true_isDelimB hstop_lt hsat
  obtain ⟨hnc, -, -, hn7D, -, hn5D⟩ := IsDelimB_eq_false hdelim
  exact ⟨hstop_lt, skipFrom_eq_self_of_nonspace hstop_lt hws, hws,
    ByteAtB_literal_eq_false hstop_lt hnc,
    ByteAtB_literal_eq_false hstop_lt hn5D,
    ByteAtB_literal_eq_false hstop_lt hn7D⟩

theorem value_phase_literal_refusal
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (lit : List UInt8) (ln cls ei : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k = i)
    (hkey : keywordOf (atB bs i) = some (lit, ln, cls))
    (hbad : neLitErr lit
      ((bs.drop i).take (scalarEnd bs i (epAt ep n (k + 1)) - i)) 0 = some ei) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .halt (refAt bs rBadLiteral (i + ei))
      ∧ (HasPrefixB (ByteString.literal bs) i (ByteString.literal lit) = false →
          parseValueRev (ByteString.literal bs) i depth acc accCount
            = .fail (.invalid (.badLiteral i (ByteString.literal lit)))) := by
  subst hep
  subst hn
  have hne0 : atB bs i ≠ 0 := by
    intro h0
    rw [h0] at hkey
    simp [keywordOf] at hkey
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne0
  rcases keywordOf_cases hkey with ⟨hb, hlit, hln, hcls⟩ |
    ⟨hb, hlit, hln, hcls⟩ | ⟨hb, hlit, hln, hcls⟩
  · subst hlit; subst hln; subst hcls
    have hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false := by rw [hb]; decide
    have hb7 : atB bs i ≠ 0x7B := by rw [hb]; decide
    have hb5 : atB bs i ≠ 0x5B := by rw [hb]; decide
    have hb22 : atB bs i ≠ 0x22 := by rw [hb]; decide
    have hget : (ByteString.literal bs)[i]? = some 0x74 := by
      simpa [hb] using literal_getElem?_atB hi_lt
    refine ⟨?_, ?_⟩
    · exact step_value_literal_bad l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
        (epAt (entryPositions bs) bs.length (k + 1)) [0x74, 0x72, 0x75, 0x65] 4 1 ei
        hp rfl hnum hkey hbad hb7 hb5 hb22
    · intro hpre
      exact parseValueRev_true_fail hget hpre
  · subst hlit; subst hln; subst hcls
    have hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false := by rw [hb]; decide
    have hb7 : atB bs i ≠ 0x7B := by rw [hb]; decide
    have hb5 : atB bs i ≠ 0x5B := by rw [hb]; decide
    have hb22 : atB bs i ≠ 0x22 := by rw [hb]; decide
    have hget : (ByteString.literal bs)[i]? = some 0x66 := by
      simpa [hb] using literal_getElem?_atB hi_lt
    refine ⟨?_, ?_⟩
    · exact step_value_literal_bad l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
        (epAt (entryPositions bs) bs.length (k + 1)) [0x66, 0x61, 0x6C, 0x73, 0x65] 5 2 ei
        hp rfl hnum hkey hbad hb7 hb5 hb22
    · intro hpre
      exact parseValueRev_false_fail hget hpre
  · subst hlit; subst hln; subst hcls
    have hnum : (atB bs i = 0x2D || IsDigitB (atB bs i)) = false := by rw [hb]; decide
    have hb7 : atB bs i ≠ 0x7B := by rw [hb]; decide
    have hb5 : atB bs i ≠ 0x5B := by rw [hb]; decide
    have hb22 : atB bs i ≠ 0x22 := by rw [hb]; decide
    have hget : (ByteString.literal bs)[i]? = some 0x6E := by
      simpa [hb] using literal_getElem?_atB hi_lt
    refine ⟨?_, ?_⟩
    · exact step_value_literal_bad l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
        (epAt (entryPositions bs) bs.length (k + 1)) [0x6E, 0x75, 0x6C, 0x6C] 4 0 ei
        hp rfl hnum hkey hbad hb7 hb5 hb22
    · intro hpre
      exact parseValueRev_null_fail hget hpre

theorem value_phase_unexpected
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat) (c : UInt8)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k = i)
    (hget : (ByteString.literal bs)[i]? = some c)
    (hbrace : c ≠ 0x7B) (hbracket : c ≠ 0x5B) (hquote : c ≠ 0x22)
    (hkw : keywordOf c = none)
    (hnum : (c = 0x2D || IsDigitB c) = false) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .halt (refAt bs rUnexpectedByte i)
      ∧ parseValueRev (ByteString.literal bs) i depth acc accCount
          = .fail (.invalid (.unexpectedByte i c)) := by
  subst hep
  subst hn
  have hgetb : atB bs i = c := atB_eq_of_literal_getElem? hget
  exact ⟨step_value_unexpected l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i c
      hp hgetb hbrace hbracket hquote hnum hkw,
    parseValueRev_unexpected hget hbrace hbracket hquote hkw hnum⟩

theorem value_phase_unexpected_end
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k = i)
    (hget : (ByteString.literal bs)[i]? = none) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .halt (refAt bs rUnexpectedByte i)
      ∧ parseValueRev (ByteString.literal bs) i depth acc accCount
          = .fail (.invalid (.unexpectedEnd i)) := by
  subst hep
  subst hn
  have hge : bs.length ≤ i := by
    have := ge_of_getElem?_eq_none hget
    simpa [ByteString.size_literal] using this
  have hgetb : atB bs i = 0 := atB_eq_zero_of_ge hge
  exact ⟨step_value_unexpected l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i 0
      hp hgetb (by decide) (by decide) (by decide) (by decide) (by decide),
    parseValueRev_unexpectedEnd hget⟩

theorem value_phase_depth_bracket
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i depth : Nat)
    (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x5B)
    (hdepth : depthLimit l ≤ sp) (hdepthRef : depth = 0) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .halt (.refused { status := statusDepthExceeded, reason := 0, offset := i })
      ∧ parseValueRev (ByteString.literal bs) i depth acc accCount = .fail .depthExceeded := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hget : (ByteString.literal bs)[i]? = some 0x5B := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  exact ⟨step_value_depth_bracket l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      hp hbyte hdepth, parseValueRev_depth_bracket hget hdepthRef⟩

theorem value_phase_depth_brace
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (out : List UInt64) (i depth : Nat)
    (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k = i) (hbyte : atB bs i = 0x7B)
    (hdepth : depthLimit l ≤ sp) (hdepthRef : depth = 0) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
        .halt (.refused { status := statusDepthExceeded, reason := 0, offset := i })
      ∧ parseValueRev (ByteString.literal bs) i depth acc accCount = .fail .depthExceeded := by
  subst hep
  subst hn
  have hne : atB bs i ≠ 0 := by rw [hbyte]; decide
  have hi_lt : i < bs.length := atB_lt_of_ne_zero hne
  have hget : (ByteString.literal bs)[i]? = some 0x7B := by
    simpa [hbyte] using literal_getElem?_atB hi_lt
  exact ⟨step_value_depth_brace l bs (entryPositions bs) xp hi (bs.length) k sp frame stk out i
      hp hbyte hdepth, parseValueRev_depth_brace hget hdepthRef⟩

end LeanLLVM.Refinement
