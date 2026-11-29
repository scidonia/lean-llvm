/-
The walk's plain/arena decision, and the narrowing it forces.

`Stage2Records` (`JsonStage2Hsem`) admits two forms for one string token:
`strPlain`, whose length is the raw body's byte count and whose span field is the
document's body start with the top bit set, and `strArena`, whose length is the
decoded body's byte count and whose field is an arena offset.  The relation does
not choose between them, and `records_exists`
(`JsonStage2NoEventWalkRecordSupplyOfParse`) emits only the plain one, so the
relation's arena form has no producer and a general arena claim —
`Stage2OutcomeEvidence`'s `ndst' = ndst0 + arenaExtent rs` together with the
destination read — cannot be discharged for an escaped body.

`esc_form_not_determined` (`JsonEventPremisesEscaped`) is the counterexample: one
escaped document relates at a three-byte arena and at the empty one, with records
whose reported extents differ (`3` against `0`).

The walk's own definition settles it.  `stage2.c`'s string arm classifies the
body from the stage-1 escape list (`s2_string_body`: form 1 when no listed
position lies inside the body, form 2 otherwise) and writes two different
records:

* form 1 (`plain`) writes the raw body length and `(p + 1) | (1ULL << 63)`, the
  input span with the top bit set, and leaves the arena cursor alone;
* form 2 (`escaped`) writes the decoded length `outn`, the arena cursor
  `z->alen`, and advances the cursor by `outn`.

So for a body that holds an escape the walk emits the arena form, and the
relation's plain form is a form the walk cannot produce.  This module states that
as the relation `Stage2FormedRecords`: `Stage2Records` with the arena cursor
threaded, the form decided by the body's escape structure, the arena row's `len`
the decoded body's encoded byte count and its `off` the cursor it is written at,
and its write the encoding at that cursor.  It then

* **narrows**: `toRecords` forgets the decision, so every formed trace is a
  `Stage2Records` trace and the formed relation is the narrow one;
* **determines the form**: `not_plain` proves that an escaped body's plain record
  has no formed derivation, so `esc_form_not_determined`'s ambiguity is not an
  ambiguity of the formed relation;
* **accounts**: `extent` proves the final cursor is the start cursor plus
  `arenaExtent rs`, so the extent equation is a consequence of the trace rather
  than a promise beside it;
* **reads back**: `escapeCodePoints_from_write` derives the arena slice's
  `escapeCodePoints` clause from the written encoding at the decoded byte count;
* **lifts the evidence that has no string record**: `of_noStr` turns a
  `Stage2Records` trace with no string record into a formed one at an unchanged
  cursor, which is the shape `[1]`'s evidence has;
* **narrows the obligation**: `Stage2ArenaEvidence` is `Stage2OutcomeEvidence`
  with the formed relation in place of the free extent equation, and
  `stage2OutcomeEvidence_of_arenaEvidence` forgets the decision, so the standing
  pipeline theorems are available at the narrowed premise too.

The arm's source text is pinned (`#guard occurs`), and `stringArm` is the arm's
two branches as a function; `stringArm_formed_arena` is the bridge from that
model to the relation.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.JsonEventPremisesEscaped
import LeanLLVM.JSON.Refinement.JsonStage2Body

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonUtf8IR

/-! ### The escape decision on a string body

A strict JSON string body's escapes all begin with the escape marker `\`, and the
marker appears in the body only as the first byte of an escape (`\/`, `\\` and
the rest each spend one backslash to start, and no other production admits the
byte).  So a body holds an escape exactly when its raw bytes hold the marker, and
that is the document-side spelling of `s2_string_body`'s form decision at the
stage-1 escape list. -/

/-- The raw bytes of a string token's body: the document's bytes between the
opening quote and the closing quote. -/
def rawBody (bs : List UInt8) (s : Span) : List UInt8 :=
  (bs.drop (s.start + 1)).take (s.stop - s.start - 2)

/-- **The escape decision.**  The body holds the escape marker `\` (`0x5C`). -/
def bodyHasEscape (bs : List UInt8) (s : Span) : Bool :=
  decide (0x5C ∈ rawBody bs s)

/-- The decision read as its negation. -/
theorem bodyHasEscape_eq_false_iff {bs : List UInt8} {s : Span} :
    bodyHasEscape bs s = false ↔ 0x5C ∉ rawBody bs s := by
  unfold bodyHasEscape
  simp

/-- The decision read positively. -/
theorem bodyHasEscape_eq_true_iff {bs : List UInt8} {s : Span} :
    bodyHasEscape bs s = true ↔ 0x5C ∈ rawBody bs s := by
  unfold bodyHasEscape
  simp

/-! ### The plain form's field is never an arena offset

`plainSpan a` is `a + 2 ^ 63`, so it is never below `2 ^ 63`; the relation's
arena constructor requires its offset below that bound, which is what makes the
plain field and the arena offset disjoint. -/

theorem plainSpan_ge (a : Nat) : 2 ^ 63 ≤ plainSpan a := by
  unfold plainSpan
  omega

/-! ### The formed relation: the walk's trace with its form decision

One row per value class, as `Stage2Records` has, but indexed by the arena cursor
at the row's start and at its end.  A separator, a container byte, a literal or a
number leaves the cursor alone; a plain string also leaves it alone and its
length is the raw body's; an escaped string names the encoded byte count, the
cursor it is written at, and advances the cursor by that count. -/

inductive Stage2FormedRecords (bs arena : List UInt8) :
    Nat → Nat → List EventRecord → List Token → Prop where
  /-- No records, no tokens, no cursor movement. -/
  | nil {c : Nat} : Stage2FormedRecords bs arena c c [] []
  /-- A comma separator has no record. -/
  | comma {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ rs (.punct .comma s :: toks)
  /-- A colon separator has no record. -/
  | colon {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ rs (.punct .colon s :: toks)
  /-- `{` (`T_OBJ = 1`) at a one-byte span. -/
  | openBrace {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (hbyte : bs[s.start]? = some 0x7B) (hspan : s.stop = s.start + 1)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ (EventRecord.tag 1 :: rs) (.punct .openBrace s :: toks)
  /-- `}` (`T_OBJ_END = 2`). -/
  | closeBrace {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (hbyte : bs[s.start]? = some 0x7D) (hspan : s.stop = s.start + 1)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ (EventRecord.tag 2 :: rs) (.punct .closeBrace s :: toks)
  /-- `[` (`T_ARR = 3`). -/
  | openBracket {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (hbyte : bs[s.start]? = some 0x5B) (hspan : s.stop = s.start + 1)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ (EventRecord.tag 3 :: rs) (.punct .openBracket s :: toks)
  /-- `]` (`T_ARR_END = 4`). -/
  | closeBracket {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (hbyte : bs[s.start]? = some 0x5D) (hspan : s.stop = s.start + 1)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ (EventRecord.tag 4 :: rs) (.punct .closeBracket s :: toks)
  /-- `true` (`T_TRUE = 8`). -/
  | trueTag {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (hbytes : (bs.drop s.start).take 4 = [0x74, 0x72, 0x75, 0x65])
      (hspan : s.stop = s.start + 4)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ (EventRecord.tag 8 :: rs) (.bool true s :: toks)
  /-- `false` (`T_FALSE = 9`). -/
  | falseTag {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (hbytes : (bs.drop s.start).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65])
      (hspan : s.stop = s.start + 5)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ (EventRecord.tag 9 :: rs) (.bool false s :: toks)
  /-- `null` (`T_NULL = 10`). -/
  | nullTag {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      (hbytes : (bs.drop s.start).take 4 = [0x6E, 0x75, 0x6C, 0x6C])
      (hspan : s.stop = s.start + 4)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁ (EventRecord.tag 10 :: rs) (.null s :: toks)
  /-- A number (`T_NUM = 7`). -/
  | number {c₀ c₁ : Nat} {s : Span} {rs : List EventRecord} {toks : List Token}
      {d : Decimal} {lex : Bytes}
      (hread : StrtodReader.reader lex = some d)
      (hspan : s.stop = s.start + lex.length)
      (hlexeme : (bs.drop s.start).take (s.stop - s.start) = lex.data.toList)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁
        (EventRecord.number (strtodSpec d).toBits :: rs) (.number s :: toks)
  /-- A key or string written in the plain form: it holds no escape, its length
  is the raw body's byte count, its field is the document's body start with the
  top bit set, and the arena cursor does not move. -/
  | strPlain {c₀ c₁ : Nat} {key : Bool} {s : Span} {rs : List EventRecord}
      {toks : List Token} {len : Nat} {cs : List Nat}
      (hquote : bs[s.start]? = some 0x22)
      (hspan : s.stop = s.start + 2 + len)
      (hcode : bodyCodePoints bs s = some cs)
      (hform : bodyHasEscape bs s = false)
      (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁
        (EventRecord.str key len (plainSpan (s.start + 1)) :: rs) (.string s :: toks)
  /-- A key or string written in the arena form: it holds an escape, its length
  is the decoded body's encoded byte count, its field is the cursor it is written
  at, the arena holds that encoding there, and the cursor advances by the length. -/
  | strArena {c₀ c₁ : Nat} {key : Bool} {s : Span} {rs : List EventRecord}
      {toks : List Token} {len off : Nat} {cs : List Nat}
      (hquote : bs[s.start]? = some 0x22)
      (hspan : s.start + 2 ≤ s.stop)
      (hcode : bodyCodePoints bs s = some cs)
      (hform : bodyHasEscape bs s = true)
      (hoff : off = c₀)
      (hlen : len = (cs.map utf8Encode).flatten.length)
      (hbelow : off < 2 ^ 63)
      (hcp : ∀ cp ∈ cs, cp ≤ 0x10FFFF)
      (hwrite : arena.drop off =
        (cs.map utf8Encode).flatten ++ arena.drop (off + len))
      (h : Stage2FormedRecords bs arena (c₀ + len) c₁ rs toks) :
      Stage2FormedRecords bs arena c₀ c₁
        (EventRecord.str key len off :: rs) (.string s :: toks)

namespace Stage2FormedRecords

/-- **The written encoding is the arena slice's reading.**  The relation's arena
row asks `escapeCodePoints ((arena.drop off).take len) = some cs`; at the encoded
byte count that is the encoding's own reading, which `escapeCodePoints_encode`
supplies. -/
theorem escapeCodePoints_from_write {bc rest : List UInt8} {cs : List Nat}
    {len : Nat} (hlen : len = (cs.map utf8Encode).flatten.length)
    (hwrite : bc = (cs.map utf8Encode).flatten ++ rest)
    (hcp : ∀ cp ∈ cs, cp ≤ 0x10FFFF) :
    escapeCodePoints (bc.take len) = some cs := by
  subst hwrite
  rw [hlen]
  rw [List.take_left]
  exact escapeCodePoints_encode cs hcp

/-- **The narrow relation forgets to the standing one.**  Every formed trace is a
`Stage2Records` trace; the arena row's slice clause is derived from the written
encoding, so the formed relation is a refinement and not a second vocabulary. -/
theorem toRecords {bs arena : List UInt8} {c₀ c₁ : Nat} {rs : List EventRecord}
    {toks : List Token} (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
    Stage2Records bs arena rs toks := by
  induction h with
  | nil => exact .nil
  | comma _ ih => exact .comma ih
  | colon _ ih => exact .colon ih
  | openBrace hb hs _ ih => exact .openBrace hb hs ih
  | closeBrace hb hs _ ih => exact .closeBrace hb hs ih
  | openBracket hb hs _ ih => exact .openBracket hb hs ih
  | closeBracket hb hs _ ih => exact .closeBracket hb hs ih
  | trueTag hb hs _ ih => exact .trueTag hb hs ih
  | falseTag hb hs _ ih => exact .falseTag hb hs ih
  | nullTag hb hs _ ih => exact .nullTag hb hs ih
  | number hr hs hl _ ih => exact .number hr hs hl ih
  | strPlain hq hs hc _ _ ih => exact .strPlain hq hs hc ih
  | strArena hq hs hc _ _ hlen hbelow hcp hwrite _ ih =>
      refine .strArena hq hs hc hbelow ?_ ih
      exact escapeCodePoints_from_write hlen hwrite hcp

/-- A tag row adds nothing to the accounting. -/
theorem arenaExtent_cons_tag (t : Nat) (rs : List EventRecord) :
    arenaExtent (EventRecord.tag t :: rs) = arenaExtent rs := rfl

/-- A number row adds nothing to the accounting. -/
theorem arenaExtent_cons_number (b : Nat) (rs : List EventRecord) :
    arenaExtent (EventRecord.number b :: rs) = arenaExtent rs := rfl

/-- A string row with the plain field's shape adds nothing to the accounting. -/
theorem arenaExtent_str_plain (key : Bool) (len a : Nat) (rs : List EventRecord) :
    arenaExtent (EventRecord.str key len (plainSpan a) :: rs) = arenaExtent rs := by
  show (if plainSpan a < 2 ^ 63 then len else 0) + arenaExtent rs = arenaExtent rs
  rw [ite_eq_right (by have := plainSpan_ge a; omega), Nat.zero_add]

/-- An arena row adds its length to the accounting. -/
theorem arenaExtent_str_arena (key : Bool) (len off : Nat) (rs : List EventRecord)
    (h : off < 2 ^ 63) :
    arenaExtent (EventRecord.str key len off :: rs) = len + arenaExtent rs := by
  show (if off < 2 ^ 63 then len else 0) + arenaExtent rs = len + arenaExtent rs
  rw [ite_eq_left h]

/-- **The accounting is the cursor difference.**  A formed trace's end cursor is
its start cursor plus `arenaExtent rs`: each arena row adds its encoded byte count
and every other row adds nothing (`arenaExtent` reads the top bit of the field,
which the plain row sets and the arena row clears).  So the evidence's extent
equation is a consequence of the trace. -/
theorem extent {bs arena : List UInt8} {c₀ c₁ : Nat} {rs : List EventRecord}
    {toks : List Token} (h : Stage2FormedRecords bs arena c₀ c₁ rs toks) :
    c₁ = c₀ + arenaExtent rs := by
  induction h with
  | nil => simp [arenaExtent]
  | comma _ ih => exact ih
  | colon _ ih => exact ih
  | openBrace _ _ _ ih => rw [arenaExtent_cons_tag]; exact ih
  | closeBrace _ _ _ ih => rw [arenaExtent_cons_tag]; exact ih
  | openBracket _ _ _ ih => rw [arenaExtent_cons_tag]; exact ih
  | closeBracket _ _ _ ih => rw [arenaExtent_cons_tag]; exact ih
  | trueTag _ _ _ ih => rw [arenaExtent_cons_tag]; exact ih
  | falseTag _ _ _ ih => rw [arenaExtent_cons_tag]; exact ih
  | nullTag _ _ _ ih => rw [arenaExtent_cons_tag]; exact ih
  | number _ _ _ _ ih => rw [arenaExtent_cons_number]; exact ih
  | strPlain _ _ _ _ _ ih =>
      rw [arenaExtent_str_plain]
      exact ih
  | strArena _ _ _ _ _ _ hbelow _ _ _ ih =>
      rw [arenaExtent_str_arena _ _ _ _ hbelow]
      omega

/-- **A string row's form is its escape decision.**  Inversion at a string record
whose field is `plainSpan`'s shape: the plain row carries the escape decision, and
the arena row's field bound contradicts the plain shape.  The field is a separate
variable so the inversion's token index needs no span-field arithmetic. -/
theorem strPlain_field {bs arena : List UInt8} {c₀ c₁ : Nat} {key : Bool} {s : Span}
    {len field : Nat} {rs : List EventRecord} {toks : List Token}
    (hfield : field = plainSpan (s.start + 1))
    (h : Stage2FormedRecords bs arena c₀ c₁
        (EventRecord.str key len field :: rs) (.string s :: toks)) :
    bodyHasEscape bs s = false := by
  cases h with
  | strPlain _ _ _ hform _ => exact hform
  | strArena _ _ _ _ _ _ hb _ _ _ =>
      rw [hfield] at hb
      exact absurd hb (by have := plainSpan_ge (s.start + 1); omega)

/-- **An escaped body has no plain record.**  The narrow relation's plain row
requires the body to hold no escape, so at a body that holds one the plain form
is not derivable — this is the form determination the standing relation lacks. -/
theorem not_plain {bs arena : List UInt8} {c₀ c₁ : Nat} {key : Bool} {s : Span}
    {len : Nat} {rs : List EventRecord} {toks : List Token}
    (hesc : bodyHasEscape bs s = true) :
    ¬ Stage2FormedRecords bs arena c₀ c₁
        (EventRecord.str key len (plainSpan (s.start + 1)) :: rs) (.string s :: toks) := by
  intro h
  have hf := strPlain_field (field := plainSpan (s.start + 1)) rfl h
  rw [hesc] at hf
  cases hf

/-- **An escape-free body's plain record is the formed one.** -/
theorem strPlain_formed {bs arena : List UInt8} {c : Nat} {key : Bool} {s : Span}
    {len : Nat} {cs : List Nat} {rs : List EventRecord} {toks : List Token}
    (hquote : bs[s.start]? = some 0x22)
    (hspan : s.stop = s.start + 2 + len)
    (hcode : bodyCodePoints bs s = some cs)
    (hform : bodyHasEscape bs s = false)
    (h : Stage2FormedRecords bs arena c c rs toks) :
    Stage2FormedRecords bs arena c c
      (EventRecord.str key len (plainSpan (s.start + 1)) :: rs) (.string s :: toks) :=
  .strPlain hquote hspan hcode hform h

/-- **A trace with no string record lifts at one cursor.**  The standing
evidence's instances have no string row (`[1]` has three records and none is a
key or string), so the formed relation is inhabited at them without a cursor
movement. -/
theorem of_noStr {bs arena : List UInt8} {c : Nat} {rs : List EventRecord}
    {toks : List Token} (h : Stage2Records bs arena rs toks) :
    (∀ r ∈ rs, ∀ (key : Bool) (len field : Nat),
        r ≠ EventRecord.str key len field) →
    Stage2FormedRecords bs arena c c rs toks := by
  induction h with
  | nil => intro _; exact .nil
  | comma _ ih => intro hno; exact .comma (ih hno)
  | colon _ ih => intro hno; exact .colon (ih hno)
  | openBrace hb hs _ ih =>
      intro hno
      exact .openBrace hb hs
        (ih (fun r hr key len field => hno r (List.mem_cons_of_mem _ hr) key len field))
  | closeBrace hb hs _ ih =>
      intro hno
      exact .closeBrace hb hs
        (ih (fun r hr key len field => hno r (List.mem_cons_of_mem _ hr) key len field))
  | openBracket hb hs _ ih =>
      intro hno
      exact .openBracket hb hs
        (ih (fun r hr key len field => hno r (List.mem_cons_of_mem _ hr) key len field))
  | closeBracket hb hs _ ih =>
      intro hno
      exact .closeBracket hb hs
        (ih (fun r hr key len field => hno r (List.mem_cons_of_mem _ hr) key len field))
  | trueTag hb hs _ ih =>
      intro hno
      exact .trueTag hb hs
        (ih (fun r hr key len field => hno r (List.mem_cons_of_mem _ hr) key len field))
  | falseTag hb hs _ ih =>
      intro hno
      exact .falseTag hb hs
        (ih (fun r hr key len field => hno r (List.mem_cons_of_mem _ hr) key len field))
  | nullTag hb hs _ ih =>
      intro hno
      exact .nullTag hb hs
        (ih (fun r hr key len field => hno r (List.mem_cons_of_mem _ hr) key len field))
  | number hr hs hl _ ih =>
      intro hno
      exact .number hr hs hl
        (ih (fun r hr' key len field => hno r (List.mem_cons_of_mem _ hr') key len field))
  | strPlain _ _ _ _ _ =>
      intro hno
      exact absurd rfl (hno (EventRecord.str _ _ _) List.mem_cons_self _ _ _)
  | strArena _ _ _ _ _ _ _ =>
      intro hno
      exact absurd rfl (hno (EventRecord.str _ _ _) List.mem_cons_self _ _ _)

end Stage2FormedRecords

/-! ### The walk's arm, from its pinned source

The string arm is `stage2.c`'s `case '"'`; its two branches are the `form` test
and the record writes below.  `s2_string_body` answers form 1 when no stage-1
escape position lies in the body and form 2 otherwise, so the branch is the body's
escape structure.  The pins are the text the model below reads. -/

-- The form decision's own line: no listed position inside the body is form 1.
#guard occurs stage2Src "if (!(*xj < nxp && (uint64_t)xp[*xj] < pos0 + len)) {"
-- Form 1's length is the raw body's.
#guard occurs stage2Src "*outn = (size_t)len;"
-- Form 1's branch: the plain record.
#guard occurs stage2Src "(form == 1)"
#guard occurs stage2Src "/* plain: a span into the input */"
-- The plain record's field is the body start with the top bit set.
#guard occurs stage2Src "rec = (uint64_t)(p + 1) | (1ULL << 63);"
-- Form 2's branch: the arena record.
#guard occurs stage2Src "/* escaped: bytes in the arena */"
-- The arena record's length is the decoded byte count.
#guard occurs stage2Src "ol = (uint32_t)outn;"
-- The arena record's field is the cursor, and the cursor advances by the length.
#guard occurs stage2Src "rec = z->alen;"
#guard occurs stage2Src "z->alen += outn;"

/-- **The walk's string arm.**  At a body and the arena cursor: the record the
arm appends and the cursor after it.  The escape branch writes the encoded byte
count and the cursor and advances; the plain branch writes the raw body's count
and the document's span and leaves the cursor. -/
def stringArm (bs : List UInt8) (s : Span) (cs : List Nat) (cursor : Nat) :
    EventRecord × Nat :=
  if bodyHasEscape bs s then
    (EventRecord.str false (cs.map utf8Encode).flatten.length cursor,
      cursor + (cs.map utf8Encode).flatten.length)
  else
    (EventRecord.str false (s.stop - s.start - 2) (plainSpan (s.start + 1)), cursor)

/-- **The escaped branch is the arena record at the cursor, with the encoded
length, and the cursor advances by it.** -/
theorem stringArm_escaped {bs : List UInt8} {s : Span} {cs : List Nat} {cursor : Nat}
    (h : bodyHasEscape bs s = true) :
    (stringArm bs s cs cursor).1 =
      EventRecord.str false (cs.map utf8Encode).flatten.length cursor ∧
    (stringArm bs s cs cursor).2 =
      cursor + (cs.map utf8Encode).flatten.length := by
  simp [stringArm, h]

/-- **The plain branch is the document span at the raw length, and the cursor
does not move.** -/
theorem stringArm_plain {bs : List UInt8} {s : Span} {cs : List Nat} {cursor : Nat}
    (h : bodyHasEscape bs s = false) :
    (stringArm bs s cs cursor).1 =
      EventRecord.str false (s.stop - s.start - 2) (plainSpan (s.start + 1)) ∧
    (stringArm bs s cs cursor).2 = cursor := by
  simp [stringArm, h]

/-- **The arm's escaped branch is the narrow relation's arena row.**  At the
written encoding the arm's record and cursor are the relation's. -/
theorem stringArm_formed_arena {bs arena : List UInt8} {s : Span} {cs : List Nat}
    {cursor c₁ : Nat} {rs : List EventRecord} {toks : List Token}
    (h : bodyHasEscape bs s = true)
    (hquote : bs[s.start]? = some 0x22) (hspan : s.start + 2 ≤ s.stop)
    (hcode : bodyCodePoints bs s = some cs)
    (hbelow : cursor < 2 ^ 63)
    (hcp : ∀ cp ∈ cs, cp ≤ 0x10FFFF)
    (hwrite : arena.drop cursor =
      (cs.map utf8Encode).flatten ++
        arena.drop (cursor + (cs.map utf8Encode).flatten.length))
    (htail : Stage2FormedRecords bs arena
      (cursor + (cs.map utf8Encode).flatten.length) c₁ rs toks) :
    Stage2FormedRecords bs arena cursor c₁
      ((stringArm bs s cs cursor).1 :: rs) (.string s :: toks) := by
  obtain ⟨hrec, -⟩ := stringArm_escaped h
  rw [hrec]
  exact .strArena hquote hspan hcode h rfl rfl hbelow hcp hwrite htail

/-- **The arm's plain branch is the narrow relation's plain row.** -/
theorem stringArm_formed_plain {bs arena : List UInt8} {s : Span} {cs : List Nat}
    {cursor c₁ : Nat} {rs : List EventRecord} {toks : List Token}
    (h : bodyHasEscape bs s = false)
    (hquote : bs[s.start]? = some 0x22)
    (hspan : s.stop = s.start + 2 + (s.stop - s.start - 2))
    (hcode : bodyCodePoints bs s = some cs)
    (htail : Stage2FormedRecords bs arena cursor c₁ rs toks) :
    Stage2FormedRecords bs arena cursor c₁
      ((stringArm bs s cs cursor).1 :: rs) (.string s :: toks) := by
  obtain ⟨hrec, -⟩ := stringArm_plain h
  rw [hrec]
  exact .strPlain hquote hspan hcode h htail

/-! ### The falsification's documents, closed

The escaped-class test's two documents relate at both forms under
`Stage2Records`.  Under the formed relation only the arena form is derivable: the
arena record is at the cursor, its length is the encoding's, and the plain record
is refuted by `not_plain`. -/

/-- The arena body's code points are scalars. -/
theorem escCps_le (cp : Nat) (h : cp ∈ escCps) : cp ≤ 0x10FFFF := by
  simp [escCps] at h
  omega

theorem esc2Cps_le (cp : Nat) (h : cp ∈ esc2Cps) : cp ≤ 0x10FFFF := by
  simp [esc2Cps] at h
  omega

/-- **The escaped document's formed trace.**  The arena record at the start
cursor, length `3` (the encoded body's byte count), written at `0`. -/
theorem esc_formed_records :
    Stage2FormedRecords escDoc escArena 0 3 [.str false 3 0] escTokens := by
  refine .strArena (c₀ := 0) (c₁ := 3) (key := false) (s := ⟨0, 6⟩) (len := 3)
    (off := 0) (cs := escCps) (by decide) (by decide) esc_bodyCodePoints
    (by decide) rfl (by decide) (by decide) escCps_le (by decide) .nil

/-- **The extent equation at the escaped document.**  The trace's accounting is
the encoded body's byte count, `3`, and the cursor moved by exactly that. -/
theorem esc_formed_extent :
    Stage2FormedRecords escDoc escArena 0 3 [.str false 3 0] escTokens ∧
    arenaExtent [.str false 3 0] = 3 :=
  ⟨esc_formed_records, by decide⟩

/-- **The plain form of the escaped document is not a formed trace.**  This is
`esc_form_not_determined`'s plain conjunct refused at the narrow relation: the
document holds an escape, so the walk has no plain record for it. -/
theorem esc_formed_plain_not :
    ¬ Stage2FormedRecords escDoc [] 0 0 [.str false 4 (plainSpan 1)] escTokens :=
  Stage2FormedRecords.not_plain (bs := escDoc) (s := ⟨0, 6⟩) (by decide)

/-- **The longer escaped document's formed trace.**  Length `5` is the encoded
body's byte count (`é` is two bytes), written at `0`. -/
theorem esc2_formed_records :
    Stage2FormedRecords esc2Doc esc2Arena 0 5 [.str false 5 0] esc2Tokens := by
  refine .strArena (c₀ := 0) (c₁ := 5) (key := false) (s := ⟨0, 12⟩) (len := 5)
    (off := 0) (cs := esc2Cps) (by decide) (by decide) esc2_bodyCodePoints
    (by decide) rfl (by decide) (by decide) esc2Cps_le (by decide) .nil

/-- **The extent equation at the longer document.** -/
theorem esc2_formed_extent :
    Stage2FormedRecords esc2Doc esc2Arena 0 5 [.str false 5 0] esc2Tokens ∧
    arenaExtent [.str false 5 0] = 5 :=
  ⟨esc2_formed_records, by decide⟩

/-- **The longer document's plain form is not a formed trace.** -/
theorem esc2_formed_plain_not :
    ¬ Stage2FormedRecords esc2Doc [] 0 0 [.str false 10 (plainSpan 1)] esc2Tokens :=
  Stage2FormedRecords.not_plain (bs := esc2Doc) (s := ⟨0, 12⟩) (by decide)

/-! ### The narrowed obligation

`Stage2OutcomeEvidence` states the extent equation beside the trace but not the
walk's decision, so both of the falsification's traces satisfy it.  The evidence
below names the formed trace instead: the equation is then `extent`'s, the arena
row is the walk's, and a plain record at an escaped body is excluded.  The
standing evidence is the forgetful image of this one, so every pipeline theorem
stated at `Stage2OutcomeEvidence` is available at the narrowed premise. -/

/-- **The walk's evidence at one outcome, with the form decision.**  As
`Stage2OutcomeEvidence`, but the accepted branch's trace is a formed one whose
start cursor is the staged one and whose end cursor is the reported extent. -/
def Stage2ArenaEvidence (base : Nat) (args : List Value) (mem : Mem)
    (ndst' nev' : Nat) (o : Outcome) : Prop :=
  match o, args with
  | .ret (some (.int 64 verdict)) m,
    [.ptr _, .int 64 n, .ptr _, .ptr _, .ptr _, .ptr _, .int 64 _, .ptr _, .ptr _,
     .int 64 _, .ptr _, .ptr _, .ptr dst, .int 64 _, .ptr ndst, .ptr ev, .int 64 _,
     .ptr _, .ptr err, .int 64 _] =>
      ∃ bs : List UInt8,
        n.toNat = bs.length ∧
        readBytes mem base n.toNat = some bs ∧
        ((verdict = 1 ∧
            utf8WinPrefix (utf8Window bs bs.length (pipelineBlocks bs.length)) ∧
            ∃ (t : Tape) (rs : List EventRecord) (arena evs : List UInt8),
              parseBytes Limits.default (ByteString.literal bs) = .ok t ∧
              readBytes m dst ndst' = some arena ∧
              readBytes m ev nev' = some evs ∧
              evs = (rs.map EventRecord.encodedBytes).flatten ∧
              Stage2Records bs arena rs t.tokens ∧
              ∃ ndst0 : Nat,
                readBytes mem ndst 8 = some (wordBytes 8 ndst0) ∧
                Stage2FormedRecords bs arena ndst0 ndst' rs t.tokens) ∨
          (verdict = 0 ∧
            RefusalOffsetPolicy bs m err ∧
            ¬ ∃ t : Tape, parseBytes Limits.default (ByteString.literal bs) = .ok t))
  | _, _ => False

/-- **The narrowed evidence is the standing one.**  The formed trace's `extent`
is the equation the standing evidence states, so forgetting the decision yields
`Stage2OutcomeEvidence`. -/
theorem stage2OutcomeEvidence_of_arenaEvidence {base : Nat} {args : List Value}
    {mem : Mem} {ndst' nev' : Nat} {o : Outcome}
    (h : Stage2ArenaEvidence base args mem ndst' nev' o) :
    Stage2OutcomeEvidence base args mem ndst' nev' o := by
  unfold Stage2ArenaEvidence at h
  split at h
  · obtain ⟨bs, hlen, hread, hcase⟩ := h
    unfold Stage2OutcomeEvidence
    refine ⟨bs, hlen, hread, ?_⟩
    rcases hcase with
      ⟨hv, hutf8, t, rs, arena, evs, hparse, hdst, hev, hrecs, hrel,
        ndst0, hndst0read, hformed⟩ |
      ⟨hv, hpol, hno⟩
    · exact Or.inl ⟨hv, hutf8, t, rs, arena, evs, hparse, hdst, hev, hrecs, hrel,
        ⟨ndst0, hndst0read, hformed.extent⟩⟩
    · exact Or.inr ⟨hv, hpol, hno⟩
  · exact h.elim

/-- **The parser half at the narrowed evidence.**  `ParserHalfForOutcome` reads
only the standing evidence, so the implication is the whole bridge. -/
theorem parserHalfForOutcome_of_arenaEvidence {base : Nat} {args : List Value}
    {mem : Mem} {ndst' nev' : Nat} {o : Outcome}
    (h : Stage2ArenaEvidence base args mem ndst' nev' o) :
    ParserHalfForOutcome stage2EventRel base args mem ndst' nev' o :=
  parserHalfForOutcome_of_evidence (stage2OutcomeEvidence_of_arenaEvidence h)

/-- **`hsem` at the narrowed evidence.** -/
theorem hsem_of_arenaEvidence {calls : Calls} {f : Function} {tab base : Nat}
    (hev : ∀ (args : List Value) (mem : Mem) (next : Nat) (o : Outcome)
      (ndst' nev' : Nat),
      pipelineStaging tab base args mem →
      BehFromState calls f (EntryState f args mem next) o →
      pipelineOutputExtents args o ndst' nev' →
      Stage2ArenaEvidence base args mem ndst' nev' o) :
    ∀ (args : List Value) (mem : Mem) (next : Nat) (o : Outcome)
      (ndst' nev' : Nat),
      pipelineStaging tab base args mem →
      BehFromState calls f (EntryState f args mem next) o →
      pipelineOutputExtents args o ndst' nev' →
      ParserHalfForOutcome stage2EventRel base args mem ndst' nev' o :=
  fun args mem next o ndst' nev' hst hbeh hext =>
    parserHalfForOutcome_of_arenaEvidence (hev args mem next o ndst' nev' hst hbeh hext)

/-- **The pipeline's stage-2 record at the narrowed evidence.**  The units'
record and the narrowed per-outcome evidence give the same specification the
standing evidence gives, with the walk's form decision as part of the premise. -/
theorem pipeline_satisfies_stage2_of_arenaEvidence {calls : Calls} {f : Function}
    {tab base : Nat}
    (hunits : Satisfies calls f (Γ_pipeline_units tab base))
    (hev : ∀ (args : List Value) (mem : Mem) (next : Nat) (o : Outcome)
      (ndst' nev' : Nat),
      pipelineStaging tab base args mem →
      BehFromState calls f (EntryState f args mem next) o →
      pipelineOutputExtents args o ndst' nev' →
      Stage2ArenaEvidence base args mem ndst' nev' o) :
    Satisfies calls f (Γ_pipeline_stage2 tab base) :=
  pipeline_satisfies_stage2 hunits (hsem_of_arenaEvidence hev)

/-! ### Axiom footprints -/

#print axioms Stage2FormedRecords.toRecords
#print axioms Stage2FormedRecords.extent
#print axioms Stage2FormedRecords.not_plain
#print axioms Stage2FormedRecords.of_noStr
#print axioms stringArm_formed_arena
#print axioms esc_formed_records
#print axioms esc_formed_plain_not
#print axioms esc2_formed_records
#print axioms esc2_formed_plain_not
#print axioms stage2OutcomeEvidence_of_arenaEvidence
#print axioms pipeline_satisfies_stage2_of_arenaEvidence

end LeanLLVM.Refinement
