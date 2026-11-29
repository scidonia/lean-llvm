/-
The tape route's refinement.

`parseValueTape` is the value-free descent `Parse.lean` ships behind
`implemented_by`; this module proves it agrees with the reference definition
`parseValue` on every input: the same tokens, the same end index, the same
refusal.  The proof is the reference recursion's own induction, with the value
fields projected away — so a later change to the grammar reopens `Parse.lean` and
this file, and nothing downstream.

`parseBytesTape_eq` is the whole-document statement, and the two theorems below
it restate the public obligations at the tape implementation without weakening
them: the tape's meaning is still `decodeTape`, and completeness still speaks of
the same `Value`.
-/
import LeanLLVM.JSON.Parse

namespace LeanLLVM.JSON

/-! ### Projections of the reference results -/

/-- The tape view of a parsed value: the tokens, the end, and the progress
proof; the value is what `decodeTape` reads from those tokens. -/
def Parsed.toTape (p : Parsed src) : ParsedTape src :=
  ⟨p.tokens, p.next, p.consumed⟩

/-- The tape view of an element tail. -/
def ArrayTail.toTape (t : ArrayTail src) : ArrayTailTape src :=
  ⟨t.tokens, t.next, t.moved⟩

/-- The tape view of a member tail. -/
def ObjectTail.toTape (t : ObjectTail src) : ObjectTailTape src :=
  ⟨t.tokens, t.next, t.moved⟩

/-- The tape view of a key. -/
def Key.toTape (k : Key src) : KeyTape src :=
  ⟨k.token, k.next, k.consumed⟩

/-- Map a parse outcome to its tape view, leaving a refusal alone. -/
def Step.mapParsed : Step (Parsed src) → Step (ParsedTape src)
  | .done p => .done p.toTape
  | .fail e => .fail e

/-- Map an element-tail outcome to its tape view. -/
def Step.mapElems : Step (ArrayTail src) → Step (ArrayTailTape src)
  | .done t => .done t.toTape
  | .fail e => .fail e

/-- Map a member-tail outcome to its tape view. -/
def Step.mapMembers : Step (ObjectTail src) → Step (ObjectTailTape src)
  | .done t => .done t.toTape
  | .fail e => .fail e

/-- Map a key outcome to its tape view. -/
def Step.mapKey : Step (Key src) → Step (KeyTape src)
  | .done k => .done k.toTape
  | .fail e => .fail e

/-! ### The leaves -/

theorem parseKey_tape (bs : Bytes) (i : Nat) :
    Step.mapKey (parseKey bs i) = parseKeyTape bs i := by
  rw [parseKey.eq_def, parseKeyTape.eq_def]
  split
  · split <;> rfl
  · rfl

theorem parseString_tape (bs : Bytes) (i : Nat) :
    Step.mapParsed (parseString bs i) = parseStringTape bs i := by
  rw [parseString.eq_def, parseStringTape.eq_def]
  cases hk : parseKey bs i with
  | fail e =>
      have h := parseKey_tape bs i
      simp [hk] at h
      rw [← h]
      simp [Step.mapParsed, Step.mapKey, Parsed.toTape]
  | done k =>
      have h := parseKey_tape bs i
      simp [hk] at h
      rw [← h]
      simp [Step.mapParsed, Step.mapKey, Key.toTape, Parsed.toTape]

theorem parseNumber_tape (bs : Bytes) (i : Nat) :
    Step.mapParsed (parseNumber bs i) = parseNumberTape bs i := by
  rw [parseNumber.eq_def, parseNumberTape.eq_def]
  by_cases h : numLexB (numRunFrom bs i) <;> simp [h, Step.mapParsed, Parsed.toTape]

theorem parseLiteral_tape (bs : Bytes) (i : Nat) (lit : Bytes) (tag : LitTag)
    (hlit : 0 < lit.length) :
    Step.mapParsed (parseLiteral bs i lit tag hlit) = parseLiteralTape bs i lit tag hlit := by
  rw [parseLiteral.eq_def, parseLiteralTape.eq_def]
  split <;> simp_all [Step.mapParsed, Parsed.toTape]

/-! ### The recursion -/

private theorem parse_tape_agree (bs : Bytes) :
    (∀ i depth,
      Step.mapParsed (parseValue bs i depth) = parseValueTape bs i depth) ∧
    (∀ j depth,
      Step.mapMembers (parseMembersTail bs j depth) = parseMembersTailTape bs j depth) ∧
    (∀ j depth,
      Step.mapElems (parseElemsTail bs j depth) = parseElemsTailTape bs j depth) := by
  refine parseValue.mutual_induct bs
    (fun i depth => Step.mapParsed (parseValue bs i depth) = parseValueTape bs i depth)
    (fun j depth => Step.mapMembers (parseMembersTail bs j depth) = parseMembersTailTape bs j depth)
    (fun j depth => Step.mapElems (parseElemsTail bs j depth) = parseElemsTailTape bs j depth)
    ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18
    ?c19 ?c20 ?c21 ?c22 ?c23 ?c24 ?c25 ?c26 ?c27 ?c28 ?c29 ?c30 ?c31
  case c1 =>
    intro i depth hb
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed]
  case c2 =>
    intro i hb
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed]
  case c3 =>
    intro i depth hb hd hi first hfirst hclose
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c4 =>
    intro i depth hb hd hi first hfirst hnc e hcall ihm
    have hcallT : parseValueTape bs first (depth - 1) = .fail e := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c5 =>
    intro i depth hb hd hi first hfirst hnc pv hcall hpnext e htail ihm ihtm
    have hcallT : parseValueTape bs first (depth - 1) =
        .done ⟨pv.tokens, pv.next, pv.consumed⟩ := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseElemsTailTape bs pv.next (depth - 1) = .fail e := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c6 =>
    intro i depth hb hd hi first hfirst hnc pv hcall hpnext t htail hclose ihm ihtm
    have hcallT : parseValueTape bs first (depth - 1) =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseElemsTailTape bs pv.next (depth - 1) =
        .done t.toTape := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c7 =>
    intro i depth hb hd hi first hfirst hnc pv hcall hpnext t htail hnclose ihm ihtm
    have hcallT : parseValueTape bs first (depth - 1) =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseElemsTailTape bs pv.next (depth - 1) =
        .done t.toTape := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c8 =>
    intro i hb
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c9 =>
    intro i depth hb hd hi first hfirst hclose
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c10 =>
    intro i depth hb hd hi first hfirst hnc e hkey
    have hkeyT : parseKeyTape bs first = .fail e := by
      have h := parseKey_tape bs first
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c11 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon
    have hkeyT : parseKeyTape bs first = .done k.toTape := by
      have h := parseKey_tape bs first
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c16 =>
    intro i depth hb
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> first | exact parseString_tape bs i | simp_all [Step.mapParsed]
  case c17 =>
    intro i depth hb
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> first | exact parseLiteral_tape bs i _ .true (by decide) | simp_all [Step.mapParsed]
  case c18 =>
    intro i depth hb
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> first | exact parseLiteral_tape bs i _ .false (by decide) | simp_all [Step.mapParsed]
  case c19 =>
    intro i depth hb
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> first | exact parseLiteral_tape bs i _ .null (by decide) | simp_all [Step.mapParsed]
  case c20 =>
    intro i depth b hb91 hb123 hb34 hb116 hb102 hb110 hb hd
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed]
    change Step.mapParsed (parseNumber bs i) = parseNumberTape bs i
    exact parseNumber_tape bs i
  case c21 =>
    intro i depth b hb91 hb123 hb34 hb116 hb102 hb110 hb hd
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c27 =>
    intro i depth hnc
    rw [parseMembersTail.eq_def, parseMembersTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c31 =>
    intro i depth hnc
    rw [parseElemsTail.eq_def, parseElemsTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c12 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 e hcall ihm
    have hkeyT : parseKeyTape bs first = .done k.toTape := by
      have h := parseKey_tape bs first
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) = .fail e := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c13 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 pv hcall hpnext e htail ihm ihtm
    have hkeyT : parseKeyTape bs first = .done k.toTape := by
      have h := parseKey_tape bs first
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseMembersTailTape bs pv.next (depth - 1) = .fail e := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c14 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 pv hcall hpnext t htail hclose ihm ihtm
    have hkeyT : parseKeyTape bs first = .done k.toTape := by
      have h := parseKey_tape bs first
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseMembersTailTape bs pv.next (depth - 1) = .done t.toTape := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c15 =>
    intro i depth hb hd hi first hfirst hnc k hkey hknext hkskip hncColon hpos2 pv hcall hpnext t htail hnclose ihm ihtm
    have hkeyT : parseKeyTape bs first = .done k.toTape := by
      have h := parseKey_tape bs first
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseMembersTailTape bs pv.next (depth - 1) = .done t.toTape := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseValue.eq_def, parseValueTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape, first]
  case c22 =>
    intro i depth hcomma hclt hilen hpos e hkey
    have hkeyT : parseKeyTape bs (skipFrom bs (skipFrom bs i + 1)) = .fail e := by
      have h := parseKey_tape bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c23 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon
    have hkeyT : parseKeyTape bs (skipFrom bs (skipFrom bs i + 1)) = .done k.toTape := by
      have h := parseKey_tape bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c24 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon hpos2 e hcall ihm
    have hkeyT : parseKeyTape bs (skipFrom bs (skipFrom bs i + 1)) = .done k.toTape := by
      have h := parseKey_tape bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs k.next + 1)) depth = .fail e := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c25 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon hpos2 pv hcall hpnext e htail ihm ihtm
    have hkeyT : parseKeyTape bs (skipFrom bs (skipFrom bs i + 1)) = .done k.toTape := by
      have h := parseKey_tape bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs k.next + 1)) depth =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseMembersTailTape bs pv.next depth = .fail e := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c26 =>
    intro i depth hcomma hclt hilen hpos k hkey hknext hkskip hncColon hpos2 pv hcall hpnext t htail ihm ihtm
    have hkeyT : parseKeyTape bs (skipFrom bs (skipFrom bs i + 1)) = .done k.toTape := by
      have h := parseKey_tape bs (skipFrom bs (skipFrom bs i + 1))
      simp [hkey] at h
      simpa [Step.mapKey, Key.toTape] using h.symm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs k.next + 1)) depth =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseMembersTailTape bs pv.next depth = .done t.toTape := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseMembersTail.eq_def, parseMembersTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c28 =>
    intro i depth hcomma hclt hilen hpos e hcall ihm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs i + 1)) depth = .fail e := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    rw [parseElemsTail.eq_def, parseElemsTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c29 =>
    intro i depth hcomma hclt hilen hpos pv hcall hpnext e htail ihm ihtm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs i + 1)) depth =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseElemsTailTape bs pv.next depth = .fail e := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseElemsTail.eq_def, parseElemsTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]
  case c30 =>
    intro i depth hcomma hclt hilen hpos pv hcall hpnext t htail ihm ihtm
    have hcallT : parseValueTape bs (skipFrom bs (skipFrom bs i + 1)) depth =
        .done pv.toTape := by
      have h := ihm
      simp [hcall] at h
      simpa [Step.mapParsed, Parsed.toTape] using h.symm
    have htailT : parseElemsTailTape bs pv.next depth = .done t.toTape := by
      have h := ihtm
      simp [htail] at h
      simpa [Step.mapElems, Step.mapMembers, ArrayTail.toTape, ObjectTail.toTape,
        Parsed.toTape] using h.symm
    rw [parseElemsTail.eq_def, parseElemsTailTape.eq_def]
    split <;> simp_all [Step.mapParsed, Step.mapElems, Step.mapKey, Step.mapMembers, Parsed.toTape, ArrayTail.toTape, ObjectTail.toTape, Key.toTape]

/-- The whole-document agreement: the value-free parser returns the reference
parser's tape and refusal, on every input. -/
theorem parseBytesTape_eq (l : Limits) (bs : Bytes) :
    parseBytesTape l bs = parseBytes l bs := by
  obtain ⟨hmain, -, -⟩ := parse_tape_agree bs
  unfold parseBytesTape parseBytes
  rw [← hmain (skipFrom bs 0) l.maxDepth]
  cases h : parseValue bs (skipFrom bs 0) l.maxDepth with
  | fail e => rfl
  | done p =>
      simp [Step.mapParsed, Parsed.toTape]
      rfl

end LeanLLVM.JSON
