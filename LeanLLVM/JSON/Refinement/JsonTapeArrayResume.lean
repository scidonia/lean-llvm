/-
The walk's after-value frame as a pending reference tail.

`JsonTapeProducer.step`'s `.afterValue` branch decides, from one staged entry
cursor, whether an array takes a comma into `value`, a closing bracket into
`closeArr`, an object takes a comma into `objKey` or a closing brace into
`closeObj`, and otherwise refuses with the expected-comma word at the same
offset.  The reference parser computes the same cursor itself: its element and
member tails (`parseElemsTailRev`/`parseMembersTailRev`) call `skipFrom` before
looking for the separator, and thread a *reverse-order* token accumulator with
a carried count.  This module relates the two.

Proved here:

* the record decodes (`recordToken (recWord tag start stop) = tokenOfKind tag
  start stop` and the comma, closing-bracket and closing-brace instances);
* the walk's seven `.afterValue` steps, the `closeArr` pop and the top-level
  accept and trailing-data words;
* the reverse reference tails' stop and comma branches as field projections,
  and their comma branches as verbatim-body equalities: at a comma the
  accumulator gains exactly the comma token (and, for an object, the key and
  colon) and the next value is entered at the reference's own skipped cursor;
  at a stop the accumulator and count are unchanged and the tail's `next` is
  the walk's entry cursor;
* the done forms of the comma joins;
* `ArrayTailResume`: the walk's entry cursor is the reference tail's skipped
  cursor, the reverse record list decodes to the reverse token accumulator,
  the carried count is the accumulator's length, and the walk's sentinel is
  the document's length.  The invariant is preserved by the four array
  after-value cases and the three object after-value cases (the drivers), and
  at the top-level accept it yields the returned records' token agreement
  (`out.reverse.map recordToken = acc.reverse`, `out.length = accCount`);
* nesting by instantiation: an array whose outer frame is an object closes,
  pops to frame `0`, and the object then closes or comma-continues at the
  aligned cursor (the outer close-brace span bound is an explicit hypothesis,
  `epAt ep n (k + 1) + 1 < 2 ^ 30`);
* the acceptance conditions at the closing bracket and at the top-level accept
  (`arrayClose_accept_iff`, `step_afterValue_top_accept_iff`).

Every declaration below is proved outright, and its axiom footprint is
inside the repository's allowed set `[propext, Classical.choice, Quot.sound]`; the test
pins each footprint.

Not declared at this revision; each is a named hypothesis where a theorem needs
it, or an explicit omission:

* R1 — staging alignment after a punctuation or container:
  `epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)`.
  It is a hypothesis of the nesting theorems (and of any next-frame driver); no
  lemma relates `entryPositions` to `skipFrom`.
* R2 — the value phase: `step … .value st` for `{`, `[`, `"` and scalar starts,
  their `recWord 2/0/10/9`, and the matching `parseValueRev` branches.
* R3 — the scalar and string/key-body phases: `scalarStep`'s number and keyword
  branches, `walkBody`'s refusals, and the
  `parseNumberRev`/`parseLiteralRev`/`parseStringRev`/`parseKeyRev` results.
* R4 — the object phases: `objFirst`, `objKey`, `keyBody`, `expectColon`,
  `closeObj`, beyond the after-value object steps below.
* R5 — the whole-run induction and the fuel: acceptance equivalence
  `(∃ ws, walkRun l bs st = .ok ws) ↔ (∃ t, parseBytes l (ByteString.literal bs) = .ok t)`
  for `stage l bs = .ok st`, and token agreement
  `parseBytes l (ByteString.literal bs) = .ok rt → walkRun l bs st = .ok ws → rt.tokens = ws.map recordToken`.
  Both need `step_rank`, `step_k_le` and `FuelSufficient` together with R1–R4;
  neither is declared.
* R6 — refusal-word divergence at a non-comma, including end of input: the walk
  says `refAt bs rExpectedComma p` where the reference's enclosing array branch
  says `expectedCloseBracket p`.  The public entry replays the reference's word,
  so the drivers claim outcome and offset agreement only.
* R7 — the enclosing value/object emissions and the member-tail internals:
  `parseValueRev`'s array/object close branches, and the key/colon/value inside
  the object member tail (R2/R3).  The drivers stop at the tail level and at the
  close test.  `nestedArray_object_close` and `nestedArray_object_comma` are
  declared: they compose the after-value array close, the `closeArr` pop to
  frame `0` and the after-value object close/comma step at the aligned cursor.
  The outer cursor's span bound `hq1 : epAt ep n (k + 1) + 1 < 2 ^ 30` is a
  staging premise (R1's territory), not a consequence of the frame.  What
  remains outside this entry is `parseValueRev`'s enclosing array/object close
  branches and the member tail's key/colon/value internals (R2/R3).
-/
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.TapePacked
import LeanLLVM.JSON.Refinement.JsonTapeProducer

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### Bridges between the byte list and the reference's `ByteString` -/

/-- The literal byte string's lookup is the list's lookup. -/
theorem literal_getElem?_eq (bs : List UInt8) (i : Nat) :
    (ByteString.literal bs)[i]? = bs[i]? := by
  rw [← ByteString.toList_getElem?_eq_getElem?, ByteString.toList_literal]

/-- A byte found through the list is the byte `atB` reads. -/
theorem atB_eq_of_getElem? {bs : List UInt8} {i : Nat} {c : UInt8}
    (h : bs[i]? = some c) : atB bs i = c := by
  unfold atB
  rw [List.getD_eq_getElem?_getD, h]
  rfl

/-- A non-zero byte read through `atB` is the byte the lookup found. -/
theorem getElem?_eq_some_of_atB_eq {bs : List UInt8} {i : Nat} {c : UInt8}
    (h : atB bs i = c) (hc : c ≠ 0) : bs[i]? = some c := by
  unfold atB at h
  cases hg : bs[i]? with
  | none =>
      rw [List.getD_eq_getElem?_getD, hg] at h
      exact absurd h.symm hc
  | some b =>
      rw [List.getD_eq_getElem?_getD, hg] at h
      simp only [Option.getD_some] at h
      subst h
      rfl

/-! ### The record decode -/

/-- A record inside the span bound decodes to the token of its tag and span. -/
theorem recordToken_recWord {tag start stop : Nat} (ht : tag < 16)
    (hs : start < 2 ^ 30) (he : stop < 2 ^ 30) :
    recordToken (recWord tag start stop) = tokenOfKind tag start stop := by
  rw [recordToken_eq_tokenOf]
  unfold LeanLLVM.Refinement.recWord LeanLLVM.JSON.tokenOf
  rw [kindOf_enc ht hs he, startOf_enc ht hs he, stopOf_enc ht hs he]

/-- The comma record decodes to the reference comma token. -/
theorem recordToken_recWord_comma {p : Nat} (h0 : p < 2 ^ 30) (h1 : p + 1 < 2 ^ 30) :
    recordToken (recWord 4 p (p + 1)) = Token.punct Punct.comma ⟨p, p + 1⟩ := by
  rw [recordToken_eq_tokenOf]
  exact tokenOf_recWord (t := Token.punct Punct.comma ⟨p, p + 1⟩) h0 h1

/-- The closing-bracket record decodes to the reference token. -/
theorem recordToken_recWord_closeBracket {p : Nat} (h0 : p < 2 ^ 30)
    (h1 : p + 1 < 2 ^ 30) :
    recordToken (recWord 1 p (p + 1)) = Token.punct Punct.closeBracket ⟨p, p + 1⟩ := by
  rw [recordToken_eq_tokenOf]
  exact tokenOf_recWord (t := Token.punct Punct.closeBracket ⟨p, p + 1⟩) h0 h1

/-- The closing-brace record decodes to the reference token. -/
theorem recordToken_recWord_closeBrace {p : Nat} (h0 : p < 2 ^ 30)
    (h1 : p + 1 < 2 ^ 30) :
    recordToken (recWord 3 p (p + 1)) = Token.punct Punct.closeBrace ⟨p, p + 1⟩ := by
  rw [recordToken_eq_tokenOf]
  exact tokenOf_recWord (t := Token.punct Punct.closeBrace ⟨p, p + 1⟩) h0 h1

/-! ### The walk's frames

Each lemma fixes one branch of `step`'s `.afterValue` case (and, for the close,
the pop it hands the enclosing frame) at the staged cursor `epAt ep n k`. -/

/-- Array after-value, comma: the walk enters `value` with the comma record. -/
theorem step_afterValue_array_comma (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k sp frame : Nat) (stk : List Nat)
    (p : Nat) (out : List UInt64) (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hbyte : atB bs (epAt ep n k) = 0x2C) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      .cont .value ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
  simp [step, hsp, hframe, hbyte]

/-- Array after-value, closing bracket: the walk enters `closeArr`. -/
theorem step_afterValue_array_close (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k sp frame : Nat) (stk : List Nat)
    (p : Nat) (out : List UInt64) (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hbyte : atB bs (epAt ep n k) = 0x5D) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeArr ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
  simp [step, hsp, hframe, hbyte]

/-- Array after-value, any other present byte: the walk refuses at the entry. -/
theorem step_afterValue_array_halt (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k sp frame : Nat) (stk : List Nat)
    (p : Nat) (out : List UInt64) (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hopen : atB bs (epAt ep n k) ≠ 0x5D)
    (hcomma : atB bs (epAt ep n k) ≠ 0x2C) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      .halt (refAt bs rExpectedComma (epAt ep n k)) := by
  simp [step, hsp, hframe, hopen, hcomma]

/-- Object after-value, comma: the walk enters `objKey` with the comma record. -/
theorem step_afterValue_object_comma (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k sp frame : Nat) (stk : List Nat)
    (p : Nat) (out : List UInt64) (hsp : sp ≠ 0) (hframe : frame = 0)
    (hbyte : atB bs (epAt ep n k) = 0x2C) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      .cont .objKey ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
  subst hframe
  simp [step, hsp, hbyte]

/-- Object after-value, closing brace: the walk enters `closeObj`. -/
theorem step_afterValue_object_close (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k sp frame : Nat) (stk : List Nat)
    (p : Nat) (out : List UInt64) (hsp : sp ≠ 0) (hframe : frame = 0)
    (hbyte : atB bs (epAt ep n k) = 0x7D) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      .cont .closeObj ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
  subst hframe
  simp [step, hsp, hbyte]

/-- Object after-value, any other present byte: the walk refuses at the entry. -/
theorem step_afterValue_object_halt (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k sp frame : Nat) (stk : List Nat)
    (p : Nat) (out : List UInt64) (hsp : sp ≠ 0) (hframe : frame = 0)
    (hclose : atB bs (epAt ep n k) ≠ 0x7D)
    (hcomma : atB bs (epAt ep n k) ≠ 0x2C) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      .halt (refAt bs rExpectedComma (epAt ep n k)) := by
  subst hframe
  simp [step, hsp, hclose, hcomma]

/-- The `closeArr` pop: the enclosing frame becomes current. -/
theorem step_closeArr (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat)
    (out : List UInt64) (hsp : sp ≠ 0) :
    step l bs ep xp hi n .closeArr ⟨k, sp, frame, stk, p, out⟩ =
      .cont .afterValue ⟨k, sp - 1, stk.headD 0, stk.tail, p, out⟩ := by
  simp [step, hsp]

/-- The top-level accept: an after-value frame with `sp = 0` and no entry left. -/
theorem step_afterValue_top_accept (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k frame : Nat) (stk : List Nat) (p : Nat)
    (out : List UInt64) (hge : n ≤ epAt ep n k) :
    step l bs ep xp hi n .afterValue ⟨k, 0, frame, stk, p, out⟩ =
      .halt (.ok out.reverse) := by
  simp [step, Nat.not_lt.mpr hge]

/-- The top-level trailing-data word: an after-value frame with `sp = 0` and an
entry left. -/
theorem step_afterValue_top_trailing (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k frame : Nat) (stk : List Nat) (p : Nat)
    (out : List UInt64) (h : epAt ep n k < n) :
    step l bs ep xp hi n .afterValue ⟨k, 0, frame, stk, p, out⟩ =
      .halt (refAt bs rTrailingData (epAt ep n k)) := by
  simp [step, h]

/-- The top-level after-value accept happens exactly when no entry is left. -/
theorem step_afterValue_top_accept_iff (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k frame : Nat) (stk : List Nat)
    (p : Nat) (out : List UInt64) :
    step l bs ep xp hi n .afterValue ⟨k, 0, frame, stk, p, out⟩ =
        .halt (.ok out.reverse) ↔ n ≤ epAt ep n k := by
  by_cases h : epAt ep n k < n
  · have hstep := step_afterValue_top_trailing l bs ep xp hi n k frame stk p out h
    constructor
    · intro heq
      rw [hstep] at heq
      cases heq
    · intro hge
      omega
  · constructor
    · intro _
      omega
    · intro hge
      exact step_afterValue_top_accept l bs ep xp hi n k frame stk p out hge

/-- The acceptance condition at a closing bracket: the walk's own top-level
accept test (`¬ epAt ep n (k + 1) < n`) is the reference's skipped cursor
reaching the document's end, which is the reference array parse's trailing-data
test.  The staging alignment `epAt ep n (k + 1) = skipFrom bsL (p + 1)` is the
hypothesis `hstage` (R1). -/
theorem arrayClose_accept_iff (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k : Nat) (out : List UInt64)
    (hbyte : atB bs (epAt ep n k) = 0x5D)
    (hstage : epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (epAt ep n k + 1))
    (hile : epAt ep n k + 1 ≤ (ByteString.literal bs).length)
    (hlen : n = (ByteString.literal bs).length) :
    (¬ epAt ep n (k + 1) < n) ↔
      (skipFrom (ByteString.literal bs) (epAt ep n k + 1) = (ByteString.literal bs).length) := by
  rw [hstage]
  have hle := skipFrom_le_length (ByteString.literal bs) (epAt ep n k + 1) hile
  constructor
  · intro h
    omega
  · intro h hlt
    omega

/-! ### The reverse reference tails

`parseElemsTailRev` and `parseMembersTailRev` compute `skipFrom` themselves and
cons the separator (and, for a member, the key and colon) on a reverse-order
accumulator.  The stop lemma fixes the accumulator and the resume byte; the
comma lemma exposes the entry into the next value; the unfold lemma states the
comma branch as the definition's own body, so the identity is definitional. -/

/-- The reverse element tail stops without a comma: the accumulator and count
are unchanged, and the tail's `next` is its skipped entry cursor. -/
theorem parseElemsTailRev_stop (bsL : Bytes) (i depth : Nat) (acc : List Token)
    (accCount : Nat) (hnc : bsL[skipFrom bsL i]? ≠ some 0x2C) (t : ArrayTailRev i)
    (h : parseElemsTailRev bsL i depth acc accCount = .done t) :
    t.tokens = acc ∧ t.count = accCount ∧ t.next = skipFrom bsL i := by
  rw [parseElemsTailRev.eq_def] at h
  split at h
  · rename_i heq
    exact absurd heq hnc
  · cases h
    exact ⟨rfl, rfl, rfl⟩

/-- The reverse element comma branch, read through its own fields. -/
theorem parseElemsTailRev_comma (bsL : Bytes) (i depth : Nat) (acc : List Token)
    (accCount : Nat) (hc : bsL[skipFrom bsL i]? = some 0x2C) (t' : ArrayTailRev i)
    (h : parseElemsTailRev bsL i depth acc accCount = .done t') :
    ∃ (pv : ParsedRev (skipFrom bsL (skipFrom bsL i + 1))) (t : ArrayTailRev pv.next),
      parseValueRev bsL (skipFrom bsL (skipFrom bsL i + 1)) depth
        (Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
        (accCount + 1) = .done pv ∧
      parseElemsTailRev bsL pv.next depth pv.tokens pv.count = .done t ∧
      t'.tokens = t.tokens ∧ t'.count = t.count ∧ t'.next = t.next := by
  rw [parseElemsTailRev.eq_def] at h
  split at h
  · rename_i heq
    split at h
    · cases h
    · rename_i pv hval
      split at h
      · cases h
      · rename_i t htail
        cases h
        exact ⟨pv, t, hval, htail, rfl, rfl, rfl⟩
  · rename_i hnc'
    exact absurd hc hnc'

/-- The reverse element comma branch, with the parser's own body on the right so
the equality is definitional.  (A `match` written in a declaration's type
elaborates to an auxiliary private to that declaration, so the drivers state
the same continuation through `parseElemsTailRev_comma`'s projections instead
of repeating this body.) -/
theorem parseElemsTailRev_comma_unfold (bsL : Bytes) (i depth : Nat)
    (acc : List Token) (accCount : Nat)
    (hc : bsL[skipFrom bsL i]? = some 0x2C) :
    parseElemsTailRev bsL i depth acc accCount =
      (have hpos : i < skipFrom bsL (skipFrom bsL i + 1) := by
         have h1 := skipFrom_ge bsL i
         have h2 := skipFrom_ge bsL (skipFrom bsL i + 1)
         omega
       match parseValueRev bsL (skipFrom bsL (skipFrom bsL i + 1)) depth
          (Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
          (accCount + 1) with
       | .fail e => .fail e
       | .done pv =>
         have hnext : i < pv.next := by have := pv.consumed; omega
         match parseElemsTailRev bsL pv.next depth pv.tokens pv.count with
         | .fail e => .fail e
         | .done t =>
           .done { tokens := t.tokens, count := t.count, next := t.next,
                   moved := by have := t.moved; omega }) := by
  rw [parseElemsTailRev.eq_def]
  split
  · rfl
  · rename_i hnc'
    exact absurd hc hnc'

/-- The reverse element comma branch's done form: with the next value and the
rest of the tail known, the tail is the join. -/
theorem parseElemsTailRev_comma_done (bsL : Bytes) (i depth : Nat) (acc : List Token)
    (accCount : Nat) (hc : bsL[skipFrom bsL i]? = some 0x2C)
    (pv : ParsedRev (skipFrom bsL (skipFrom bsL i + 1)))
    (t : ArrayTailRev pv.next)
    (hpv : parseValueRev bsL (skipFrom bsL (skipFrom bsL i + 1)) depth
        (Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
        (accCount + 1) = .done pv)
    (ht : parseElemsTailRev bsL pv.next depth pv.tokens pv.count = .done t) :
    parseElemsTailRev bsL i depth acc accCount =
      .done { tokens := t.tokens, count := t.count, next := t.next,
              moved := by
                have h1 := skipFrom_ge bsL i
                have h2 := skipFrom_ge bsL (skipFrom bsL i + 1)
                have h3 := pv.consumed
                have h4 := t.moved
                omega } := by
  rw [parseElemsTailRev.eq_def]
  split
  · rename_i heq
    simp only [hpv, ht]
  · rename_i hnc'
    exact absurd hc hnc'

/-- The reverse member tail stops without a comma: the accumulator and count
are unchanged, and the tail's `next` is its skipped entry cursor. -/
theorem parseMembersTailRev_stop (bsL : Bytes) (i depth : Nat) (acc : List Token)
    (accCount : Nat) (hnc : bsL[skipFrom bsL i]? ≠ some 0x2C) (t : ObjectTailRev i)
    (h : parseMembersTailRev bsL i depth acc accCount = .done t) :
    t.tokens = acc ∧ t.count = accCount ∧ t.next = skipFrom bsL i := by
  rw [parseMembersTailRev.eq_def] at h
  split at h
  · rename_i heq
    exact absurd heq hnc
  · cases h
    exact ⟨rfl, rfl, rfl⟩

/-- The reverse member comma branch, read through its own fields. -/
theorem parseMembersTailRev_comma (bsL : Bytes) (i depth : Nat) (acc : List Token)
    (accCount : Nat) (hc : bsL[skipFrom bsL i]? = some 0x2C) (t' : ObjectTailRev i)
    (h : parseMembersTailRev bsL i depth acc accCount = .done t') :
    ∃ (k : KeyRev (skipFrom bsL (skipFrom bsL i + 1)))
      (pv : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1)))
      (t : ObjectTailRev pv.next),
      parseKeyRev bsL (skipFrom bsL (skipFrom bsL i + 1)) = .done k ∧
      ByteAtB bsL (skipFrom bsL k.next) 0x3A = true ∧
      parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) depth
        (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
          k.token ::
          Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
        (accCount + 3) = .done pv ∧
      parseMembersTailRev bsL pv.next depth pv.tokens pv.count = .done t ∧
      t'.tokens = t.tokens ∧ t'.count = t.count ∧ t'.next = t.next := by
  rw [parseMembersTailRev.eq_def] at h
  split at h
  · rename_i heq
    split at h
    · cases h
    · rename_i k hkey
      split at h
      · cases h
      · rename_i hcolon
        have hcolon' : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true := by
          cases hb : ByteAtB bsL (skipFrom bsL k.next) 0x3A <;> simp_all
        split at h
        · cases h
        · rename_i pv hval
          split at h
          · cases h
          · rename_i t htail
            cases h
            exact ⟨k, pv, t, hkey, hcolon', hval, htail, rfl, rfl, rfl⟩
  · rename_i hnc'
    exact absurd hc hnc'

/-- The reverse member comma branch, with the parser's own body on the right so
the equality is definitional. -/
theorem parseMembersTailRev_comma_unfold (bsL : Bytes) (i depth : Nat)
    (acc : List Token) (accCount : Nat)
    (hc : bsL[skipFrom bsL i]? = some 0x2C) :
    parseMembersTailRev bsL i depth acc accCount =
      (have hpos : i < skipFrom bsL (skipFrom bsL i + 1) := by
         have h1 := skipFrom_ge bsL i
         have h2 := skipFrom_ge bsL (skipFrom bsL i + 1)
         omega
       match parseKeyRev bsL (skipFrom bsL (skipFrom bsL i + 1)) with
       | .fail e => .fail e
       | .done k =>
         have hknext : i < k.next := by have := k.consumed; omega
         have hcolon : i < skipFrom bsL k.next := by
           have h1 := skipFrom_ge bsL k.next; omega
         if !ByteAtB bsL (skipFrom bsL k.next) 0x3A then
           .fail (.invalid (.expectedColon (skipFrom bsL k.next)))
         else
           have hcolonpos : i < skipFrom bsL (skipFrom bsL k.next + 1) := by
             have h1 := skipFrom_ge bsL (skipFrom bsL k.next + 1)
             omega
           match parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) depth
              (Token.punct Punct.colon
                 ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
               k.token ::
               Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
              (accCount + 3) with
           | .fail e => .fail e
           | .done pv =>
             have hnext : i < pv.next := by
               have h1 := skipFrom_ge bsL (skipFrom bsL k.next + 1)
               have h2 := pv.consumed
               omega
             match parseMembersTailRev bsL pv.next depth pv.tokens pv.count with
             | .fail e => .fail e
             | .done t =>
               .done { tokens := t.tokens, count := t.count, next := t.next,
                       moved := by have := t.moved; omega }) := by
  rw [parseMembersTailRev.eq_def]
  split
  · rfl
  · rename_i hnc'
    exact absurd hc hnc'

/-- The reverse member comma branch's done form: with the key, the colon, the
next value and the rest of the tail known, the tail is the join. -/
theorem parseMembersTailRev_comma_done (bsL : Bytes) (i depth : Nat)
    (acc : List Token) (accCount : Nat) (hc : bsL[skipFrom bsL i]? = some 0x2C)
    (k : KeyRev (skipFrom bsL (skipFrom bsL i + 1)))
    (pv : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1)))
    (t : ObjectTailRev pv.next)
    (hk : parseKeyRev bsL (skipFrom bsL (skipFrom bsL i + 1)) = .done k)
    (hcolon : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true)
    (hpv : parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) depth
        (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
          k.token ::
          Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
        (accCount + 3) = .done pv)
    (ht : parseMembersTailRev bsL pv.next depth pv.tokens pv.count = .done t) :
    parseMembersTailRev bsL i depth acc accCount =
      .done { tokens := t.tokens, count := t.count, next := t.next,
              moved := by
                have h1 := skipFrom_ge bsL i
                have h2 := skipFrom_ge bsL (skipFrom bsL i + 1)
                have h3 := k.consumed
                have h4 := skipFrom_ge bsL k.next
                have h5 := skipFrom_ge bsL (skipFrom bsL k.next + 1)
                have h6 := pv.consumed
                have h7 := t.moved
                omega } := by
  rw [parseMembersTailRev.eq_def]
  split
  · rename_i heq
    simp only [hk, hcolon, hpv, ht]
    rfl
  · rename_i hnc'
    exact absurd hc hnc'

/-! ### The resume invariant -/

/-- The walk's after-value frame is the reference tail at the same byte: the
entry cursor is the tail's skipped cursor, the reverse records decode to the
reverse token accumulator, the carried count is its length, and the walk's
sentinel is the document's length. -/
structure ArrayTailResume (bs : List UInt8) (ep : List Nat) (n k i : Nat)
    (out : List UInt64) (acc : List Token) (accCount : Nat) : Prop where
  cursor : epAt ep n k = skipFrom (ByteString.literal bs) i
  output : out.map recordToken = acc
  count : accCount = acc.length
  len : n = bs.length

/-- The reference tail's byte at the walk's position is not a comma. -/
theorem tailByte_ne_comma {bs : List UInt8} {ep : List Nat} {n k i : Nat}
    {out : List UInt64} {acc : List Token} {accCount : Nat}
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (h : atB bs (epAt ep n k) ≠ 0x2C) :
    (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? ≠ some 0x2C := by
  intro hc
  rw [← hres.cursor, ByteString.getElem?_literal] at hc
  exact h (atB_eq_of_getElem? hc)

/-! ### The drivers -/

/-- Array comma: one walk step to `value` with the comma record, and the
reference tail enters the next value at the reference's skipped cursor with the
comma token on the accumulator. -/
theorem arrayTail_comma (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hbyte : atB bs (epAt ep n k) = 0x2C)
    (hp : epAt ep n k < 2 ^ 30) (hp1 : epAt ep n k + 1 < 2 ^ 30) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .value ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.comma ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) =
      skipFrom (ByteString.literal bs) (epAt ep n k + 1) ∧
    (∀ t, parseElemsTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      ∃ (pv : ParsedRev (skipFrom (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) i + 1)))
        (t0 : ArrayTailRev pv.next),
        parseValueRev (ByteString.literal bs)
            (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
            depth
            (Token.punct Punct.comma
                ⟨skipFrom (ByteString.literal bs) i,
                 skipFrom (ByteString.literal bs) i + 1⟩ :: acc)
            (accCount + 1) = .done pv ∧
        parseElemsTailRev (ByteString.literal bs) pv.next depth pv.tokens pv.count = .done t0 ∧
        t.tokens = t0.tokens ∧ t.count = t0.count ∧ t.next = t0.next) := by
  have hc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? = some 0x2C := by
    rw [← hres.cursor, ByteString.getElem?_literal]
    exact getElem?_eq_some_of_atB_eq hbyte (by decide)
  refine ⟨step_afterValue_array_comma l bs ep xp hi n k sp frame stk
      (epAt ep n k) out hsp hframe hbyte, ?_, ?_, ?_⟩
  · rw [List.map_cons, hres.output]
    exact congrArg (fun t => t :: acc) (recordToken_recWord_comma hp hp1)
  · rw [hres.cursor]
  · intro t ht
    exact parseElemsTailRev_comma (ByteString.literal bs) i depth acc accCount hc t ht

/-- Array close: the walk emits exactly the closing-bracket record and pops the
array frame; the reference tail stops at the same byte, keeping accumulator and
count, and the enclosing array's close test reads the same byte. -/
theorem arrayTail_close (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hbyte : atB bs (epAt ep n k) = 0x5D)
    (hp : epAt ep n k < 2 ^ 30) (hp1 : epAt ep n k + 1 < 2 ^ 30) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .cont .closeArr ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .closeArr
        ⟨k + 1, sp, frame, stk, epAt ep n k,
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    (∀ t, parseElemsTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k) ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x5D = true := by
  have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? ≠ some 0x2C := by
    rw [← hres.cursor, ByteString.getElem?_literal]
    intro hc
    have h' := atB_eq_of_getElem? hc
    rw [hbyte] at h'
    exact absurd h' (by decide)
  have hcl : (ByteString.literal bs)[epAt ep n k]? = some 0x5D := by
    rw [ByteString.getElem?_literal]
    exact getElem?_eq_some_of_atB_eq hbyte (by decide)
  refine ⟨step_afterValue_array_close l bs ep xp hi n k sp frame stk
      (epAt ep n k) out hsp hframe hbyte, ?_, ?_, ?_, ?_⟩
  · exact step_closeArr l bs ep xp hi n (k + 1) sp frame stk
      (epAt ep n k) (recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out) hsp
  · rw [List.map_cons, hres.output]
    exact congrArg (fun t => t :: acc) (recordToken_recWord_closeBracket hp hp1)
  · intro t ht
    have h := parseElemsTailRev_stop (ByteString.literal bs) i depth acc accCount hnc t ht
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2, hres.cursor]
  · rw [byteAtB_eq_true_iff]
    exact hcl

/-- Array refusal at a byte that is neither a comma nor a closing bracket: the
walk halts with the expected-comma word, the reference tail stops at the same
byte, and the close test is false. -/
theorem arrayTail_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hopen : atB bs (epAt ep n k) ≠ 0x5D)
    (hcomma : atB bs (epAt ep n k) ≠ 0x2C) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .halt (refAt bs rExpectedComma (epAt ep n k)) ∧
    (∀ t, parseElemsTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k) ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x5D = false := by
  have hnc := tailByte_ne_comma hres hcomma
  refine ⟨step_afterValue_array_halt l bs ep xp hi n k sp frame stk
      (epAt ep n k) out hsp hframe hopen hcomma, ?_, ?_⟩
  · intro t ht
    have h := parseElemsTailRev_stop (ByteString.literal bs) i depth acc accCount hnc t ht
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2, hres.cursor]
  · rw [byteAtB_eq_false_iff]
    intro hc
    rw [ByteString.getElem?_literal] at hc
    exact hopen (atB_eq_of_getElem? hc)

/-- End of input: the walk refuses at the document's end. -/
theorem arrayTail_endOfInput (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (out : List UInt64)
    (i : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hge : n ≤ epAt ep n k) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, frame, stk, epAt ep n k, out⟩ =
      .halt (refAt bs rExpectedComma (epAt ep n k)) := by
  have hle : bs.length ≤ epAt ep n k := by rw [← hres.len]; exact hge
  have h0 : atB bs (epAt ep n k) = 0 := atB_of_le hle
  exact step_afterValue_array_halt l bs ep xp hi n k sp frame stk
    (epAt ep n k) out hsp hframe (by rw [h0]; decide) (by rw [h0]; decide)

/-- Object comma: as the array comma, at frame `0` and on the member tail. -/
theorem objectTail_comma (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : sp ≠ 0) (hbyte : atB bs (epAt ep n k) = 0x2C)
    (hp : epAt ep n k < 2 ^ 30) (hp1 : epAt ep n k + 1 < 2 ^ 30) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, 0, stk, epAt ep n k, out⟩ =
      .cont .objKey ⟨k + 1, sp, 0, stk, epAt ep n k,
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.comma ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1) =
      skipFrom (ByteString.literal bs) (epAt ep n k + 1) ∧
    (∀ t, parseMembersTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      ∃ (k : KeyRev (skipFrom (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) i + 1)))
        (pv : ParsedRev (skipFrom (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) k.next + 1)))
        (t0 : ObjectTailRev pv.next),
        parseKeyRev (ByteString.literal bs)
            (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) =
          .done k ∧
        ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) k.next) 0x3A = true ∧
        parseValueRev (ByteString.literal bs)
            (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) k.next + 1))
            depth
            (Token.punct Punct.colon
               ⟨skipFrom (ByteString.literal bs) k.next,
                skipFrom (ByteString.literal bs) k.next + 1⟩ ::
             k.token ::
             Token.punct Punct.comma
               ⟨skipFrom (ByteString.literal bs) i,
                skipFrom (ByteString.literal bs) i + 1⟩ :: acc)
            (accCount + 3) = .done pv ∧
        parseMembersTailRev (ByteString.literal bs) pv.next depth pv.tokens pv.count = .done t0 ∧
        t.tokens = t0.tokens ∧ t.count = t0.count ∧ t.next = t0.next) := by
  have hc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? = some 0x2C := by
    rw [← hres.cursor, ByteString.getElem?_literal]
    exact getElem?_eq_some_of_atB_eq hbyte (by decide)
  refine ⟨step_afterValue_object_comma l bs ep xp hi n k sp 0 stk
      (epAt ep n k) out hsp rfl hbyte, ?_, ?_, ?_⟩
  · rw [List.map_cons, hres.output]
    exact congrArg (fun t => t :: acc) (recordToken_recWord_comma hp hp1)
  · rw [hres.cursor]
  · intro t ht
    exact parseMembersTailRev_comma (ByteString.literal bs) i depth acc accCount hc t ht

/-- Object close: the walk emits exactly the closing-brace record; the reference
member tail stops at the same byte, keeping accumulator and count, and the close
test reads the same byte. -/
theorem objectTail_close (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : sp ≠ 0) (hbyte : atB bs (epAt ep n k) = 0x7D)
    (hp : epAt ep n k < 2 ^ 30) (hp1 : epAt ep n k + 1 < 2 ^ 30) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, 0, stk, epAt ep n k, out⟩ =
      .cont .closeObj ⟨k + 1, sp, 0, stk, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.closeBrace ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    (∀ t, parseMembersTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k) ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x7D = true := by
  have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? ≠ some 0x2C := by
    rw [← hres.cursor, ByteString.getElem?_literal]
    intro hc
    have h' := atB_eq_of_getElem? hc
    rw [hbyte] at h'
    exact absurd h' (by decide)
  have hcl : (ByteString.literal bs)[epAt ep n k]? = some 0x7D := by
    rw [ByteString.getElem?_literal]
    exact getElem?_eq_some_of_atB_eq hbyte (by decide)
  refine ⟨step_afterValue_object_close l bs ep xp hi n k sp 0 stk
      (epAt ep n k) out hsp rfl hbyte, ?_, ?_, ?_⟩
  · rw [List.map_cons, hres.output]
    exact congrArg (fun t => t :: acc) (recordToken_recWord_closeBrace hp hp1)
  · intro t ht
    have h := parseMembersTailRev_stop (ByteString.literal bs) i depth acc accCount hnc t ht
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2, hres.cursor]
  · rw [byteAtB_eq_true_iff]
    exact hcl

/-- Object refusal at a byte that is neither a comma nor a closing brace. -/
theorem objectTail_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp : Nat) (stk : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : sp ≠ 0)
    (hclose : atB bs (epAt ep n k) ≠ 0x7D)
    (hcomma : atB bs (epAt ep n k) ≠ 0x2C) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, 0, stk, epAt ep n k, out⟩ =
      .halt (refAt bs rExpectedComma (epAt ep n k)) ∧
    (∀ t, parseMembersTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k) ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x7D = false := by
  have hnc := tailByte_ne_comma hres hcomma
  refine ⟨step_afterValue_object_halt l bs ep xp hi n k sp 0 stk
      (epAt ep n k) out hsp rfl hclose hcomma, ?_, ?_⟩
  · intro t ht
    have h := parseMembersTailRev_stop (ByteString.literal bs) i depth acc accCount hnc t ht
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2, hres.cursor]
  · rw [byteAtB_eq_false_iff]
    intro hc
    rw [ByteString.getElem?_literal] at hc
    exact hclose (atB_eq_of_getElem? hc)

/-- The invariant at the accept word: the top-level after-value accept returns
`out.reverse`, whose records decode to `acc.reverse` and whose length is the
carried count. -/
theorem accepted_tokens_of_resume (l : Limits) (bs : List UInt8)
    (ep xp : List Nat) (hi : Bool) (n k frame : Nat) (stk : List Nat)
    (out : List UInt64) (i : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hge : n ≤ epAt ep n k) :
    step l bs ep xp hi n .afterValue
        ⟨k, 0, frame, stk, epAt ep n k, out⟩ =
      .halt (.ok out.reverse) ∧
    out.reverse.map recordToken = acc.reverse ∧
    out.length = accCount := by
  refine ⟨step_afterValue_top_accept l bs ep xp hi n k frame stk
      (epAt ep n k) out hge, ?_, ?_⟩
  · rw [List.map_reverse, hres.output]
  · rw [hres.count, ← hres.output, List.length_map]

/-! ### Nesting by instantiation

The inner array's frame is the generic array frame with `stk = 0 :: stk'`; its
pop restores frame `0`, and the object tail then takes the aligned cursor.  The
outer close-brace record's span needs its own bound (`hq1`), which the caller
supplies from the staged stream's placement inside the input bound. -/

/-- An array nested in an object: the inner array closes (one after-value step
and the pop to the restored object frame), and the object then closes at the
aligned cursor.  The alignment `hnext` is R1; the reference element and member
tails stop at the two cursors with the close-bracket then close-brace delta. -/
theorem nestedArray_object_close
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp : Nat) (stk' : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : 2 ≤ sp) (hbyte : atB bs (epAt ep n k) = 0x5D)
    (hnext : epAt ep n (k + 1) =
      skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
    (houter : atB bs (epAt ep n (k + 1)) = 0x7D)
    (hq1 : epAt ep n (k + 1) + 1 < 2 ^ 30)
    (hp : epAt ep n k < 2 ^ 30) (hp1 : epAt ep n k + 1 < 2 ^ 30) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, 1, 0 :: stk', epAt ep n k, out⟩ =
      .cont .closeArr ⟨k + 1, sp, 1, 0 :: stk', epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .closeArr
        ⟨k + 1, sp, 1, 0 :: stk', epAt ep n k,
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, 0, stk', epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .afterValue
        ⟨k + 1, sp - 1, 0, stk', epAt ep n k,
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .closeObj ⟨k + 2, sp - 1, 0, stk', epAt ep n (k + 1),
        recWord 3 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 3 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.closeBrace ⟨epAt ep n (k + 1), epAt ep n (k + 1) + 1⟩ ::
        Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    (∀ t, parseElemsTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k) ∧
    (∀ t, parseMembersTailRev (ByteString.literal bs)
          (skipFrom (ByteString.literal bs) i + 1) depth
          (Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc)
          (accCount + 1) = .done t →
      t.tokens =
          Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
      t.count = accCount + 1 ∧
      t.next = skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)) := by
  have hsp0 : sp ≠ 0 := by omega
  have hsp1 : sp - 1 ≠ 0 := by omega
  have hq : epAt ep n (k + 1) < 2 ^ 30 := by omega
  have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? ≠ some 0x2C := by
    rw [← hres.cursor, ByteString.getElem?_literal]
    intro hc
    have h' := atB_eq_of_getElem? hc
    rw [hbyte] at h'
    exact absurd h' (by decide)
  have hbyte' : atB bs (skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) i + 1)) = 0x7D := by
    rw [← hnext]; exact houter
  have hnc' : (ByteString.literal bs)[skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) i + 1)]? ≠ some 0x2C := by
    intro hc
    rw [ByteString.getElem?_literal] at hc
    have h' := atB_eq_of_getElem? hc
    rw [hbyte'] at h'
    exact absurd h' (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := step_afterValue_array_close l bs ep xp hi n k sp 1 (0 :: stk')
      (epAt ep n k) out hsp0 (by decide) hbyte
    simpa using h
  · have h := step_closeArr l bs ep xp hi n (k + 1) sp 1 (0 :: stk')
      (epAt ep n k) (recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out) hsp0
    simpa using h
  · exact step_afterValue_object_close l bs ep xp hi n (k + 1) (sp - 1) 0 stk'
      (epAt ep n k) (recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out)
      hsp1 rfl houter
  · rw [List.map_cons, List.map_cons, hres.output]
    rw [recordToken_recWord_closeBrace hq hq1,
      recordToken_recWord_closeBracket hp hp1]
  · intro t ht
    have h := parseElemsTailRev_stop (ByteString.literal bs) i depth acc accCount hnc t ht
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2, hres.cursor]
  · intro t ht
    exact parseMembersTailRev_stop (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) i + 1) depth
      (Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc)
      (accCount + 1) hnc' t ht

/-- An array nested in an object, continuing with a comma: the inner array
closes, the pop restores frame `0`, and the object takes the comma into
`objKey`; the reference member tail's comma branch starts at the aligned cursor
with the comma token (then the close-bracket token) on the accumulator. -/
theorem nestedArray_object_comma
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp : Nat) (stk' : List Nat) (out : List UInt64)
    (i depth : Nat) (acc : List Token) (accCount : Nat)
    (hres : ArrayTailResume bs ep n k i out acc accCount)
    (hsp : 2 ≤ sp) (hbyte : atB bs (epAt ep n k) = 0x5D)
    (hnext : epAt ep n (k + 1) =
      skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1))
    (houter : atB bs (epAt ep n (k + 1)) = 0x2C)
    (hq1 : epAt ep n (k + 1) + 1 < 2 ^ 30)
    (hp : epAt ep n k < 2 ^ 30) (hp1 : epAt ep n k + 1 < 2 ^ 30) :
    step l bs ep xp hi n .afterValue
        ⟨k, sp, 1, 0 :: stk', epAt ep n k, out⟩ =
      .cont .closeArr ⟨k + 1, sp, 1, 0 :: stk', epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .closeArr
        ⟨k + 1, sp, 1, 0 :: stk', epAt ep n k,
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, 0, stk', epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .afterValue
        ⟨k + 1, sp - 1, 0, stk', epAt ep n k,
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .objKey ⟨k + 2, sp - 1, 0, stk', epAt ep n (k + 1),
        recWord 4 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 4 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) ::
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.comma ⟨epAt ep n (k + 1), epAt ep n (k + 1) + 1⟩ ::
        Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    (∀ t, parseElemsTailRev (ByteString.literal bs) i depth acc accCount = .done t →
      t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k) ∧
    (∀ t, parseMembersTailRev (ByteString.literal bs)
          (skipFrom (ByteString.literal bs) i + 1) depth
          (Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc)
          (accCount + 1) = .done t →
      ∃ (k' : KeyRev (skipFrom (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
                + 1)))
        (pv : ParsedRev (skipFrom (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) k'.next + 1)))
        (t0 : ObjectTailRev pv.next),
        parseKeyRev (ByteString.literal bs)
            (skipFrom (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) i + 1)
                + 1)) = .done k' ∧
        ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) k'.next) 0x3A = true ∧
        parseValueRev (ByteString.literal bs)
            (skipFrom (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) k'.next + 1)) depth
            (Token.punct Punct.colon
               ⟨skipFrom (ByteString.literal bs) k'.next,
                skipFrom (ByteString.literal bs) k'.next + 1⟩ ::
             k'.token ::
             Token.punct Punct.comma
               ⟨skipFrom (ByteString.literal bs)
                  (skipFrom (ByteString.literal bs) i + 1),
                skipFrom (ByteString.literal bs)
                  (skipFrom (ByteString.literal bs) i + 1) + 1⟩ ::
             Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc)
            (accCount + 1 + 3) = .done pv ∧
        parseMembersTailRev (ByteString.literal bs) pv.next depth pv.tokens pv.count =
          .done t0 ∧
        t.tokens = t0.tokens ∧ t.count = t0.count ∧ t.next = t0.next) := by
  have hsp0 : sp ≠ 0 := by omega
  have hsp1 : sp - 1 ≠ 0 := by omega
  have hq : epAt ep n (k + 1) < 2 ^ 30 := by omega
  have hnc : (ByteString.literal bs)[skipFrom (ByteString.literal bs) i]? ≠ some 0x2C := by
    rw [← hres.cursor, ByteString.getElem?_literal]
    intro hc
    have h' := atB_eq_of_getElem? hc
    rw [hbyte] at h'
    exact absurd h' (by decide)
  have hbyte' : atB bs (skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) i + 1)) = 0x2C := by
    rw [← hnext]; exact houter
  have hc' : (ByteString.literal bs)[skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) i + 1)]? = some 0x2C := by
    rw [ByteString.getElem?_literal]
    exact getElem?_eq_some_of_atB_eq hbyte' (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := step_afterValue_array_close l bs ep xp hi n k sp 1 (0 :: stk')
      (epAt ep n k) out hsp0 (by decide) hbyte
    simpa using h
  · have h := step_closeArr l bs ep xp hi n (k + 1) sp 1 (0 :: stk')
      (epAt ep n k) (recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out) hsp0
    simpa using h
  · exact step_afterValue_object_comma l bs ep xp hi n (k + 1) (sp - 1) 0 stk'
      (epAt ep n k) (recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out)
      hsp1 rfl houter
  · rw [List.map_cons, List.map_cons, hres.output]
    rw [recordToken_recWord_comma hq hq1,
      recordToken_recWord_closeBracket hp hp1]
  · intro t ht
    have h := parseElemsTailRev_stop (ByteString.literal bs) i depth acc accCount hnc t ht
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2, hres.cursor]
  · intro t ht
    exact parseMembersTailRev_comma (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) i + 1) depth
      (Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc)
      (accCount + 1) hc' t ht

end LeanLLVM.Refinement
