/-
The reverse-order implementation's contract.

`ParseRev.lean` is the value-free descent `parseBytes` is compiled to.  This
module proves it returns exactly the reference parser's result on every input:
the same tokens, the same end index, the same refusal.  The proof is the
reference recursion's own induction, with the reverse accumulator's
correspondence carried as the invariant: at every node, the accumulator is the
node's forward tokens reversed, followed by the caller's suffix.  The
boundary lemmas are `foldl_cons_eq` and `reverse_cons_fold` in
`TokenAssembly.lean`; `parseBytesRev_eq` is the whole-document statement.
-/
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.TokenAssembly

namespace LeanLLVM.JSON

/-! ### The reverse-accumulator view of a reference result -/

/-- The reverse-accumulator view of a parsed value: its forward tokens reversed
and placed before the caller's suffix, with the reference end and progress. -/
def Parsed.toRev (acc : List Token) (p : Parsed src) : ParsedRev src :=
  ⟨p.tokens.reverse ++ acc, p.next, p.consumed⟩

/-- The reverse-accumulator view of an element tail. -/
def ArrayTail.toRev (acc : List Token) (t : ArrayTail src) : ArrayTailRev src :=
  ⟨t.tokens.reverse ++ acc, t.next, t.moved⟩

/-- The reverse-accumulator view of a member tail. -/
def ObjectTail.toRev (acc : List Token) (t : ObjectTail src) : ObjectTailRev src :=
  ⟨t.tokens.reverse ++ acc, t.next, t.moved⟩

/-- The key view: the token and the end, without the decoded name. -/
def Key.toRev (k : Key src) : KeyRev src :=
  ⟨k.token, k.next, k.consumed⟩

/-- Map a reference value outcome to its reverse-accumulator view, leaving a
refusal alone. -/
def RevSpec (acc : List Token) : Step (Parsed src) → Step (ParsedRev src)
  | .done p => .done (p.toRev acc)
  | .fail e => .fail e

/-- Map a reference element-tail outcome to its reverse-accumulator view. -/
def RevSpecElems (acc : List Token) : Step (ArrayTail src) → Step (ArrayTailRev src)
  | .done t => .done (t.toRev acc)
  | .fail e => .fail e

/-- Map a reference member-tail outcome to its reverse-accumulator view. -/
def RevSpecMembers (acc : List Token) : Step (ObjectTail src) → Step (ObjectTailRev src)
  | .done t => .done (t.toRev acc)
  | .fail e => .fail e

/-- Map a reference key outcome to the name-free key. -/
def RevKeySpec : Step (Key src) → Step (KeyRev src)
  | .done k => .done k.toRev
  | .fail e => .fail e

/-! ### The leaves -/

theorem parseKey_rev (bs : Bytes) (i : Nat) :
    RevKeySpec (parseKey bs i) = parseKeyRev bs i := by
  rw [parseKey.eq_def, parseKeyRev.eq_def]
  split
  · split <;> rfl
  · rfl

theorem parseString_rev (bs : Bytes) (i : Nat) (acc : List Token) :
    RevSpec acc (parseString bs i) = parseStringRev bs i acc := by
  rw [parseString.eq_def, parseStringRev.eq_def]
  cases hk : parseKey bs i with
  | fail e =>
      have h := parseKey_rev bs i
      simp [hk] at h
      rw [← h]
      simp [RevSpec, RevKeySpec]
  | done k =>
      have h := parseKey_rev bs i
      simp [hk] at h
      rw [← h]
      simp [RevSpec, RevKeySpec, Key.toRev, Parsed.toRev,
        List.reverse_cons, List.append_assoc]

/-- **The lift.**  The reference leaf's reverse-accumulator view is the shipped
`parseNumberRev`, whose decision is the frozen span operation's.  This is the
only leaf the reverse descent changed: `parse_rev_agree` consumes it unchanged,
and `parseBytesRev_eq` is the whole-document statement. -/
theorem parseNumber_rev (bs : Bytes) (i : Nat) (acc : List Token) :
    RevSpec acc (parseNumber bs i) = parseNumberRev bs i acc := by
  rw [parseNumberRev.eq_def]
  split
  · rename_i stop hscan
    obtain ⟨p, hp, hnext, htokens, -⟩ := numScan_some_parseNumber hscan
    rw [hp]
    simp [RevSpec, Parsed.toRev, htokens, hnext, List.reverse_cons, List.append_assoc]
  · rename_i hscan
    rw [numScan_none_parseNumber hscan]
    simp [RevSpec]

/-- Error precedence survives the leaf's replacement: a malformed number refuses
with the reference's reason and offset, before and after. -/
theorem parseNumberRev_error_precedence {bs : Bytes} {i : Nat} {acc : List Token}
    {e : ParseError} (h : parseNumberRev bs i acc = .fail e) :
    e = .invalid (.badNumber i) ∧ RevSpec acc (parseNumber bs i) = .fail e := by
  refine ⟨parseNumberRev_fail_badNumber h, ?_⟩
  rw [parseNumber_rev, h]

theorem parseLiteral_rev (bs : Bytes) (i : Nat) (lit : Bytes) (tag : LitTag)
    (hlit : 0 < lit.length) (acc : List Token) :
    RevSpec acc (parseLiteral bs i lit tag hlit) = parseLiteralRev bs i lit tag hlit acc := by
  rw [parseLiteral.eq_def, parseLiteralRev.eq_def]
  split <;> simp_all [RevSpec, Parsed.toRev, List.reverse_cons, List.append_assoc]

/-! ### The recursion -/

private theorem parse_rev_agree (bs : Bytes) :
    (∀ i depth acc,
      RevSpec acc (parseValue bs i depth) = parseValueRev bs i depth acc) ∧
    (∀ j depth acc,
      RevSpecMembers acc (parseMembersTail bs j depth) =
        parseMembersTailRev bs j depth acc) ∧
    (∀ j depth acc,
      RevSpecElems acc (parseElemsTail bs j depth) =
        parseElemsTailRev bs j depth acc) := by
  refine parseValue.mutual_induct bs
    (fun i depth => ∀ acc,
      RevSpec acc (parseValue bs i depth) = parseValueRev bs i depth acc)
    (fun j depth => ∀ acc,
      RevSpecMembers acc (parseMembersTail bs j depth) = parseMembersTailRev bs j depth acc)
    (fun j depth => ∀ acc,
      RevSpecElems acc (parseElemsTail bs j depth) = parseElemsTailRev bs j depth acc)
    ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18
    ?c19 ?c20 ?c21 ?c22 ?c23 ?c24 ?c25 ?c26 ?c27 ?c28 ?c29 ?c30 ?c31
  case c1 =>
    intro i depth hb acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, Parsed.toRev, List.reverse_cons, List.append_assoc]
  case c2 =>
    intro i hb acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, Parsed.toRev, List.reverse_cons, List.append_assoc]
  case c3 =>
    intro i depth hb hd hi first hfirst hclose acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first]
  case c4 =>
    intro i depth hb hd hi first hfirst hnc e hcall ihm acc
    have hcallT : parseValueRev bs first (depth - 1)
        (.punct .openBracket ⟨i, i + 1⟩ :: acc) = .fail e := by
      have h := ihm (.punct .openBracket ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first]
  case c5 =>
    intro i depth hb hd hi first hfirst hnc pv hcall hpnext e htail ihm ihtm acc
    have hcallT : parseValueRev bs first (depth - 1)
        (.punct .openBracket ⟨i, i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .openBracket ⟨i, i + 1⟩ :: acc)) := by
      have h := ihm (.punct .openBracket ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseElemsTailRev bs pv.next (depth - 1)
        (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc) = .fail e := by
      have h := ihtm (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecElems] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first, Parsed.toRev]
  case c6 =>
    intro i depth hb hd hi first hfirst hnc pv hcall hpnext t htail hclose ihm ihtm acc
    have hcallT : parseValueRev bs first (depth - 1)
        (.punct .openBracket ⟨i, i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .openBracket ⟨i, i + 1⟩ :: acc)) := by
      have h := ihm (.punct .openBracket ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseElemsTailRev bs pv.next (depth - 1)
        (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc) =
          .done (t.toRev (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc)) := by
      have h := ihtm (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecElems] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first, Parsed.toRev, ArrayTail.toRev]
  case c7 =>
    intro i depth hb hd hi first hfirst hnc pv hcall hpnext t htail hnclose ihm ihtm acc
    have hcallT : parseValueRev bs first (depth - 1)
        (.punct .openBracket ⟨i, i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .openBracket ⟨i, i + 1⟩ :: acc)) := by
      have h := ihm (.punct .openBracket ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseElemsTailRev bs pv.next (depth - 1)
        (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc) =
          .done (t.toRev (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc)) := by
      have h := ihtm (pv.tokens.reverse ++ .punct .openBracket ⟨i, i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecElems] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first, Parsed.toRev, ArrayTail.toRev]
  case c8 =>
    intro i hb acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  case c9 =>
    intro i depth hb hd hi first hfirst hclose acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first]
  case c10 =>
    intro i depth hb hd hi first hfirst hnc e hkey acc
    have hkeyT : parseKeyRev bs first = .fail e := by
      have h := parseKey_rev bs first
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first]
  case c11 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon acc
    have hkeyT : parseKeyRev bs first = .done (k.toRev) := by
      have h := parseKey_rev bs first
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first]
  case c12 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 e hcall ihm acc
    have hkeyT : parseKeyRev bs first = .done (k.toRev) := by
      have h := parseKey_rev bs first
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1)
        (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc) = .fail e := by
      have h := ihm (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
        k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first]
  case c13 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 pv hcall hpnext e htail ihm ihtm acc
    have hkeyT : parseKeyRev bs first = .done (k.toRev) := by
      have h := parseKey_rev bs first
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1)
        (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
            k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)) := by
      have h := ihm (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
        k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseMembersTailRev bs pv.next (depth - 1)
        (pv.tokens.reverse ++ .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc) = .fail e := by
      have h := ihtm (pv.tokens.reverse ++
        .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecMembers] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first]
  case c14 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 pv hcall hpnext t htail hclose ihm ihtm acc
    have hkeyT : parseKeyRev bs first = .done (k.toRev) := by
      have h := parseKey_rev bs first
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1)
        (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
            k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)) := by
      have h := ihm (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
        k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseMembersTailRev bs pv.next (depth - 1)
        (pv.tokens.reverse ++ .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc) =
          .done (t.toRev (pv.tokens.reverse ++
            .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
              k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)) := by
      have h := ihtm (pv.tokens.reverse ++
        .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecMembers] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first, Parsed.toRev, ObjectTail.toRev, Key.toRev]
  case c15 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 pv hcall hpnext t htail hnclose ihm ihtm acc
    have hkeyT : parseKeyRev bs first = .done (k.toRev) := by
      have h := parseKey_rev bs first
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1)
        (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
            k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)) := by
      have h := ihm (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
        k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseMembersTailRev bs pv.next (depth - 1)
        (pv.tokens.reverse ++ .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc) =
          .done (t.toRev (pv.tokens.reverse ++
            .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
              k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)) := by
      have h := ihtm (pv.tokens.reverse ++
        .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecMembers] using h.symm
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, first, Parsed.toRev, ObjectTail.toRev, Key.toRev]
  case c16 =>
    intro i depth hb acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> first | exact parseString_rev bs i acc | simp_all [RevSpec]
  case c17 =>
    intro i depth hb acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> first | exact parseLiteral_rev bs i _ .true (by decide) acc | simp_all [RevSpec]
  case c18 =>
    intro i depth hb acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> first | exact parseLiteral_rev bs i _ .false (by decide) acc | simp_all [RevSpec]
  case c19 =>
    intro i depth hb acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> first | exact parseLiteral_rev bs i _ .null (by decide) acc | simp_all [RevSpec]
  case c20 =>
    intro i depth b hb91 hb123 hb34 hb116 hb102 hb110 hb hd acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, Parsed.toRev, List.reverse_cons, List.append_assoc]
    change RevSpec acc (parseNumber bs i) = parseNumberRev bs i acc
    exact parseNumber_rev bs i acc
  case c21 =>
    intro i depth b hb91 hb123 hb34 hb116 hb102 hb110 hb hd acc
    rw [parseValue.eq_def, parseValueRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  case c22 =>
    intro i depth hcomma hclt hilen hpos e hkey acc
    have hkeyT : parseKeyRev bs (skipFrom bs (skipFrom bs i + 1)) = .fail e := by
      have h := parseKey_rev bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  case c23 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon acc
    have hkeyT : parseKeyRev bs (skipFrom bs (skipFrom bs i + 1)) = .done (k.toRev) := by
      have h := parseKey_rev bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  case c24 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon hpos2 e hcall ihm acc
    have hkeyT : parseKeyRev bs (skipFrom bs (skipFrom bs i + 1)) = .done (k.toRev) := by
      have h := parseKey_rev bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs k.next + 1)) depth
        (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token ::
          .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) = .fail e := by
      have h := ihm (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
        k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  case c25 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon hpos2 pv hcall hpnext e htail ihm ihtm acc
    have hkeyT : parseKeyRev bs (skipFrom bs (skipFrom bs i + 1)) = .done (k.toRev) := by
      have h := parseKey_rev bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs k.next + 1)) depth
        (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token ::
          .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
            k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)) := by
      have h := ihm (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
        k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseMembersTailRev bs pv.next depth
        (pv.tokens.reverse ++ .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) = .fail e := by
      have h := ihtm (pv.tokens.reverse ++
        .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecMembers] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, Parsed.toRev]
  case c26 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon hpos2 pv hcall hpnext t htail ihm ihtm acc
    have hkeyT : parseKeyRev bs (skipFrom bs (skipFrom bs i + 1)) = .done (k.toRev) := by
      have h := parseKey_rev bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [RevKeySpec] using h.symm
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs k.next + 1)) depth
        (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token ::
          .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
            k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)) := by
      have h := ihm (.punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
        k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseMembersTailRev bs pv.next depth
        (pv.tokens.reverse ++ .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) =
          .done (t.toRev (pv.tokens.reverse ++
            .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
              k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)) := by
      have h := ihtm (pv.tokens.reverse ++
        .punct .colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩ ::
          k.token :: .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecMembers] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, Parsed.toRev, ObjectTail.toRev, Key.toRev]
  case c27 =>
    intro i depth hnc acc
    rw [parseMembersTail.eq_def, parseMembersTailRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  case c28 =>
    intro i depth hcomma hclt hilen hpos e hcall ihm acc
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs i + 1)) depth
        (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) = .fail e := by
      have h := ihm (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    rw [parseElemsTail.eq_def, parseElemsTailRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  case c29 =>
    intro i depth hcomma hclt hilen hpos pv hcall hpnext e htail ihm ihtm acc
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs i + 1)) depth
        (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)) := by
      have h := ihm (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseElemsTailRev bs pv.next depth
        (pv.tokens.reverse ++ .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) =
          .fail e := by
      have h := ihtm (pv.tokens.reverse ++
        .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecElems] using h.symm
    rw [parseElemsTail.eq_def, parseElemsTailRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, Parsed.toRev]
  case c30 =>
    intro i depth hcomma hclt hilen hpos pv hcall hpnext t htail ihm ihtm acc
    have hcallT : parseValueRev bs (skipFrom bs (skipFrom bs i + 1)) depth
        (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) =
          .done (pv.toRev (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)) := by
      have h := ihm (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [hcall] at h
      simpa [RevSpec] using h.symm
    have htailT : parseElemsTailRev bs pv.next depth
        (pv.tokens.reverse ++ .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc) =
          .done (t.toRev (pv.tokens.reverse ++
            .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)) := by
      have h := ihtm (pv.tokens.reverse ++
        .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
      simp [htail] at h
      simpa [RevSpecElems] using h.symm
    rw [parseElemsTail.eq_def, parseElemsTailRev.eq_def]
    split <;> simp_all [-ihm, -ihtm, RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, Parsed.toRev, ArrayTail.toRev]
  case c31 =>
    intro i depth hnc acc
    rw [parseElemsTail.eq_def, parseElemsTailRev.eq_def]
    split <;> simp_all [RevSpec, RevSpecElems, RevKeySpec, RevSpecMembers,
      ParsedRev, ArrayTailRev, ObjectTailRev, KeyRev,
      Parsed.toRev, ArrayTail.toRev, ObjectTail.toRev, Key.toRev,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- The whole-document agreement: the value-free, reverse-order parser returns
the reference parser's tape and refusal on every input. -/
theorem parseBytesRev_eq (l : Limits) (bs : Bytes) :
    parseBytesRev l bs = parseBytes l bs := by
  obtain ⟨hmain, -, -⟩ := parse_rev_agree bs
  unfold parseBytesRev parseBytes
  rw [← hmain (skipFrom bs 0) l.maxDepth []]
  cases h : parseValue bs (skipFrom bs 0) l.maxDepth with
  | fail e => rfl
  | done p =>
      simp [RevSpec, Parsed.toRev]
      rfl

end LeanLLVM.JSON


