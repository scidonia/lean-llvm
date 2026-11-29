/-
The generalisation test the `[1]` slice names: an escaped-string document whose
arena output is not empty.

`JsonEventPremisesOne`/`JsonEventPremisesOneParse` close the event route at `[1]`,
a document whose three records carry no string body: its arena is `[]` and its
arena accounting is zero.  Those facts are true of `[1]` and of no escaped
string, so they do not test the destination-buffer obligation.  This module takes
an escaped document — and a longer one whose decoded body needs a two-byte UTF-8
arena entry — and computes, at the public entry, exactly what the event route's
relation asks of it:

* `parseBytes Limits.default (ByteString.literal escDoc) = .ok escTape` — the
  public entry, at the document;
* the tape's one token, its span `⟨0, 6⟩`, and the span's discipline;
* `decodeTape escTape = some (.string escCps)` — the decoded value, read from
  the bytes through the span;
* the stage-2 record the escaped form relates at a non-empty arena,
  `Stage2Records escDoc escArena [.str false 3 0] [.string ⟨0, 6⟩]`, with
  `escArena` the UTF-8 encoding of `escCps`, so the record's length is `3` and
  its offset `0`; and `arenaExtent` of that trace is `3 ≠ 0`;
* the same document's **plain** form at the empty arena, `.str false 4
  (plainSpan 1)`, which the relation also admits, with `arenaExtent = 0`.

The last two are the point of the test.  `Stage2Records` (and the byte-level
`Stage2EventRel`) has two string constructors, `strPlain` and `strArena`, and
neither is preferred: this escaped document satisfies both, at two different
arenas, with two different reported extents.  So the public-entry tape and the
relation do not decide whether an escaped string is written to the arena, and the
non-empty arena cannot be derived from them.  The missing general invariant is
named at the end: a theorem tying the walk's plain/arena choice — hence its
reported `ndst` — to the document's escape structure.  This module is the
counterexample that isolates it, not a producer.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.JsonStage2Hsem

set_option autoImplicit false

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The document `"a\nb"` and its decoded body -/

/-- The escaped document `"a\nb"`: quote, `a`, the `\n` escape, `b`, quote. -/
def escDoc : List UInt8 := [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]

/-- The body's decoded code points: `a`, the newline, `b`. -/
def escCps : List Nat := [0x61, 0x0A, 0x62]

/-- The document's spelling, so a branch hypothesis can be read as the list. -/
theorem escDoc_def : escDoc = [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22] := rfl

/-- The opening quote is the byte at `0`, which is the branch `parseKey` and
`decodeValue` take. -/
theorem esc_get0 : (ByteString.literal escDoc)[0]? = some 0x22 := by decide

/-- **The string scan, computed.**  `scanCharsEnd` is structural on the body's
length, so the kernel reduces it: the body's one escape decodes to `0x0A` and
the closing quote is at `6`. -/
theorem esc_scan :
    scanCharsEnd (ByteString.literal escDoc) 1 0 =
      .ok (escCps, ⟨6, by decide⟩) := by
  decide

/-- **The token's bytes are a strict string literal.**  The scanner's soundness
turns the computed scan into the grammar's `StringAt`, so the token carries its
class's bytes without a second scanner. -/
theorem esc_stringAt : StringAt .strict (ByteString.literal escDoc) 0 6 escCps := by
  refine ⟨esc_get0, ?_⟩
  obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound esc_scan
  exact ⟨rest, (scanChars_iff _ _ _).mp (by rw [scanChars_eq]; exact hfrom), hdrop⟩

/-! ### The parser's own run at the letter

`parseBytes` reaches `parseValue`, a well-founded recursion the kernel does not
reduce; the proof cases the generated equations branch by branch, as the `[1]`
slice does.  The document is six bytes, so the recursion is three steps: the
string branch, `parseKey`'s scan, and the whole-document checks. -/

/-- The tape's one token: the string at `0..6`. -/
def escTokens : List Token := [.string ⟨0, 6⟩]

/-- The parser's tape at the document. -/
def escTape : Tape := ⟨ByteString.literal escDoc, escTokens⟩

/-- `parseKey` at the opening quote: the scan's code points and stop, and the
token's span `0..6`. -/
theorem esc_parseKey :
    parseKey (ByteString.literal escDoc) 0 =
      .done { token := .string ⟨0, 6⟩, name := escCps, next := 6,
              consumed := by decide } := by
  simp only [parseKey]
  split
  · split
    · rename_i e he
      rw [esc_scan] at he
      cases he
    · rename_i cs stop hs
      rw [esc_scan] at hs
      injection hs with hpair
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨hcs, hstop⟩ := hpair
      subst hcs
      subst hstop
      rfl
  · rename_i hb
    rw [esc_get0] at hb
    simp at hb

/-- `parseString` is `parseKey` with the name kept as a value. -/
theorem esc_parseString :
    parseString (ByteString.literal escDoc) 0 =
      .done { tokens := escTokens, value := .string escCps, next := 6,
              consumed := by decide } := by
  unfold parseString
  rw [esc_parseKey]
  rfl

/-- `parseValue` at the opening quote: every other byte branch contradicts the
document's byte at `0`, and the string branch is `esc_parseString`. -/
theorem esc_parseValue_zero :
    parseValue (ByteString.literal escDoc) 0 128 =
      .done { tokens := escTokens, value := .string escCps, next := 6,
              consumed := by decide } := by
  rw [parseValue.eq_def]
  split
  · exfalso; rename_i heq; rw [esc_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc_get0] at heq; simp at heq
  · exact esc_parseString
  · exfalso; rename_i heq; rw [esc_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc_get0] at heq; simp at heq
  · rename_i heq
    rw [esc_get0] at heq
    simp only [Option.some.injEq] at heq
    subst heq
    simp_all

/-- **The public entry at the document.**  The length and byte-order-mark
branches are both false, the value parser returns the string record above, the
parse consumed the document, and the one-token tape fits. -/
theorem esc_parse :
    parseBytes Limits.default (ByteString.literal escDoc) = .ok escTape := by
  unfold parseBytes
  rw [ite_eq_right (by decide :
    ¬ (ByteString.literal escDoc).length > Limits.default.maxInput)]
  rw [ite_eq_right (fun h => (by decide :
    ¬ (ByteString.literal escDoc).take 3 = ByteString.literal [0xEF, 0xBB, 0xBF])
    (hasBOMB_take.mp h))]
  rw [show parseValue (ByteString.literal escDoc)
        (skipFrom (ByteString.literal escDoc) 0) Limits.default.maxDepth =
      .done { tokens := escTokens, value := .string escCps, next := 6,
              consumed := by decide } from esc_parseValue_zero]
  dsimp only
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
  rfl

/-! ### The tape's properties, read from the public entry

The decoded value is the escape-aware scan of the bytes through the span, and
the span discipline holds.  Each is a closed computation at the tape `esc_parse`
returns. -/

/-- **The decoded value.**  `decodeTape` reads the span's bytes through the
strict scanner; the escape `\n` is one code point, `0x0A`. -/
theorem esc_decodeTape : decodeTape escTape = some (.string escCps) := by
  unfold decodeTape
  dsimp only [escTape]
  rw [show skipFrom (ByteString.literal escDoc) 0 = 0 from by decide]
  rw [decodeValue.eq_def]
  dsimp only [escTokens]
  rw [esc_scan]
  decide

/-- **The span discipline.**  One span, inside the input, non-empty. -/
theorem esc_spans : spansWellFormed escTape = true := by
  decide

/-- **The token's bytes.**  The opening quote and the strict literal
`esc_stringAt`; this is the per-token fact `records_exists` consumes. -/
theorem esc_tokenBytes : TokenBytes (ByteString.literal escDoc) (.string ⟨0, 6⟩) :=
  ⟨esc_get0, escCps, esc_stringAt⟩

/-- **The byte-count of the raw body.**  The plain form's `len` is the raw body's
extent, four bytes (`a`, `\`, `n`, `b`), not the decoded count. -/
theorem esc_plain_len : 6 = 0 + 2 + 4 := rfl

/-! ### The arena's encoding of the decoded body -/

/-- The arena the escaped string writes: the UTF-8 encoding of the decoded code
points.  All three are below `0x80`, so the encoding is the code points
themselves. -/
def escArena : List UInt8 := (escCps.map utf8Encode).flatten

/-- The arena's bytes, computed. -/
theorem escArena_eq : escArena = [0x61, 0x0A, 0x62] := by
  decide

/-- The arena's extent is the decoded byte count, `3`, and it is not empty. -/
theorem escArena_length : escArena.length = 3 := by decide

theorem escArena_ne_nil : escArena ≠ [] := by decide

/-- The body's code points, as the relation's `hcode` asks them at the token's
span. -/
theorem esc_bodyCodePoints : bodyCodePoints escDoc ⟨0, 6⟩ = some escCps := by
  decide

/-- **The arena slice reads back as the body's code points.**  This is
`Stage2Records.strArena`'s `harena` at offset `0` and the encoded length. -/
theorem esc_escapeCodePoints :
    escapeCodePoints ((escArena.drop 0).take 3) = some escCps := by
  decide

/-- The record's length is the decoded byte count and its offset is `0`. -/
theorem esc_len_lt : (3 : Nat) < 2 ^ 32 := by decide

theorem esc_off_lt : (0 : Nat) < 2 ^ 63 := by decide

/-- **The escaped string's record, at the non-empty arena.**  The arena form of
`Stage2Records` at `escArena`, length `3`, offset `0`: the destination-buffer
obligation the `[1]` slice satisfies with `[]`. -/
theorem esc_records_arena :
    Stage2Records escDoc escArena [.str false 3 0] escTokens := by
  refine Stage2Records.strArena (key := false) (s := ⟨0, 6⟩) (len := 3) (off := 0)
    (cs := escCps) (by decide) (by decide) esc_bodyCodePoints esc_off_lt
    esc_escapeCodePoints Stage2Records.nil

/-- **The trace's arena accounting is positive.**  `arenaExtent` of the
one-record trace is the record's decoded length, `3`, and not zero. -/
theorem esc_arenaExtent : arenaExtent [.str false 3 0] = 3 := by decide

theorem esc_arenaExtent_ne_zero : arenaExtent [.str false 3 0] ≠ 0 := by decide

/-! ### The same document in the plain form, at the empty arena

`Stage2Records.strPlain` asks only the raw body's span and the escape-aware scan;
it does not require the raw body to contain no escape.  So the same escaped
document relates at `[]`, with the plain form and its raw body's extent. -/

/-- **The escaped string's record, in the plain form.**  The document's own body
at `plainSpan 1`, length `4`, at the empty arena. -/
theorem esc_records_plain :
    Stage2Records escDoc [] [.str false 4 (plainSpan 1)] escTokens := by
  refine Stage2Records.strPlain (key := false) (s := ⟨0, 6⟩) (len := 4)
    (cs := escCps) (by decide) esc_plain_len esc_bodyCodePoints Stage2Records.nil

/-- **The trace's arena accounting is zero in the plain form.**  The same
document, the same token, and a different reported extent. -/
theorem esc_arenaExtent_plain : arenaExtent [.str false 4 (plainSpan 1)] = 0 := by
  decide

/-- **The relation does not decide the form.**  One document and one token list
relate at a non-empty arena and at the empty one, with records whose reported
extents differ (`3` against `0`).  Hence neither `Stage2Records` nor the
public-entry tape says whether the escaped body was written to the arena. -/
theorem esc_form_not_determined :
    Stage2Records escDoc escArena [.str false 3 0] escTokens ∧
    Stage2Records escDoc [] [.str false 4 (plainSpan 1)] escTokens ∧
    arenaExtent [.str false 3 0] ≠ arenaExtent [.str false 4 (plainSpan 1)] :=
  ⟨esc_records_arena, esc_records_plain, by decide⟩

/-! ### The longer document `"a\nb\u00e9"`, with a multi-byte arena entry

The short document's arena is three ASCII bytes, so it does not exercise the
UTF-8 encoding of a decoded code point.  This document adds a `\u00e9` escape:
its decoded value's last code point is `0xE9`, which the arena holds as the two
bytes `0xC3 0xA9`.  The record's length is therefore the encoded byte count `5`,
not the code-point count `4`, and `escapeCodePoints` must decode the two-byte
sequence back to the one code point. -/

/-- The escaped document `"a\nb\u00e9"`. -/
def esc2Doc : List UInt8 :=
  [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x5C, 0x75, 0x30, 0x30, 0x65, 0x39, 0x22]

/-- The decoded code points: `a`, newline, `b`, `é`. -/
def esc2Cps : List Nat := [0x61, 0x0A, 0x62, 0xE9]

theorem esc2Doc_def :
    esc2Doc = [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x5C, 0x75, 0x30, 0x30, 0x65, 0x39, 0x22] :=
  rfl

theorem esc2_get0 : (ByteString.literal esc2Doc)[0]? = some 0x22 := by decide

/-- **The scan of the longer body, computed.**  The `\u00e9` escape decodes to
the one code point `0xE9` and the closing quote is at `12`. -/
theorem esc2_scan :
    scanCharsEnd (ByteString.literal esc2Doc) 1 0 =
      .ok (esc2Cps, ⟨12, by decide⟩) := by
  decide

theorem esc2_stringAt : StringAt .strict (ByteString.literal esc2Doc) 0 12 esc2Cps := by
  refine ⟨esc2_get0, ?_⟩
  obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound esc2_scan
  exact ⟨rest, (scanChars_iff _ _ _).mp (by rw [scanChars_eq]; exact hfrom), hdrop⟩

/-- The tape's one token: the string at `0..12`. -/
def esc2Tokens : List Token := [.string ⟨0, 12⟩]

def esc2Tape : Tape := ⟨ByteString.literal esc2Doc, esc2Tokens⟩

theorem esc2_parseKey :
    parseKey (ByteString.literal esc2Doc) 0 =
      .done { token := .string ⟨0, 12⟩, name := esc2Cps, next := 12,
              consumed := by decide } := by
  simp only [parseKey]
  split
  · split
    · rename_i e he
      rw [esc2_scan] at he
      cases he
    · rename_i cs stop hs
      rw [esc2_scan] at hs
      injection hs with hpair
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨hcs, hstop⟩ := hpair
      subst hcs
      subst hstop
      rfl
  · rename_i hb
    rw [esc2_get0] at hb
    simp at hb

theorem esc2_parseString :
    parseString (ByteString.literal esc2Doc) 0 =
      .done { tokens := esc2Tokens, value := .string esc2Cps, next := 12,
              consumed := by decide } := by
  unfold parseString
  rw [esc2_parseKey]
  rfl

theorem esc2_parseValue_zero :
    parseValue (ByteString.literal esc2Doc) 0 128 =
      .done { tokens := esc2Tokens, value := .string esc2Cps, next := 12,
              consumed := by decide } := by
  rw [parseValue.eq_def]
  split
  · exfalso; rename_i heq; rw [esc2_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc2_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc2_get0] at heq; simp at heq
  · exact esc2_parseString
  · exfalso; rename_i heq; rw [esc2_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc2_get0] at heq; simp at heq
  · exfalso; rename_i heq; rw [esc2_get0] at heq; simp at heq
  · rename_i heq
    rw [esc2_get0] at heq
    simp only [Option.some.injEq] at heq
    subst heq
    simp_all

/-- **The public entry at the longer document.** -/
theorem esc2_parse :
    parseBytes Limits.default (ByteString.literal esc2Doc) = .ok esc2Tape := by
  unfold parseBytes
  rw [ite_eq_right (by decide :
    ¬ (ByteString.literal esc2Doc).length > Limits.default.maxInput)]
  rw [ite_eq_right (fun h => (by decide :
    ¬ (ByteString.literal esc2Doc).take 3 = ByteString.literal [0xEF, 0xBB, 0xBF])
    (hasBOMB_take.mp h))]
  rw [show parseValue (ByteString.literal esc2Doc)
        (skipFrom (ByteString.literal esc2Doc) 0) Limits.default.maxDepth =
      .done { tokens := esc2Tokens, value := .string esc2Cps, next := 12,
              consumed := by decide } from esc2_parseValue_zero]
  dsimp only
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
  rfl

theorem esc2_decodeTape : decodeTape esc2Tape = some (.string esc2Cps) := by
  unfold decodeTape
  dsimp only [esc2Tape]
  rw [show skipFrom (ByteString.literal esc2Doc) 0 = 0 from by decide]
  rw [decodeValue.eq_def]
  dsimp only [esc2Tokens]
  rw [esc2_scan]
  decide

theorem esc2_spans : spansWellFormed esc2Tape = true := by decide

theorem esc2_tokenBytes : TokenBytes (ByteString.literal esc2Doc) (.string ⟨0, 12⟩) :=
  ⟨esc2_get0, esc2Cps, esc2_stringAt⟩

theorem esc2_plain_len : 12 = 0 + 2 + 10 := rfl

/-- The arena: the UTF-8 encoding of the decoded code points, so the last one is
two bytes. -/
def esc2Arena : List UInt8 := (esc2Cps.map utf8Encode).flatten

theorem esc2Arena_eq : esc2Arena = [0x61, 0x0A, 0x62, 0xC3, 0xA9] := by decide

theorem esc2Arena_length : esc2Arena.length = 5 := by decide

theorem esc2_bodyCodePoints : bodyCodePoints esc2Doc ⟨0, 12⟩ = some esc2Cps := by
  decide

/-- **The two-byte arena entry decodes back to `é`.**  `escapeCodePoints` reads
the UTF-8 sequence, so the relation's `harena` at the encoded byte length holds. -/
theorem esc2_escapeCodePoints :
    escapeCodePoints ((esc2Arena.drop 0).take 5) = some esc2Cps := by
  decide

/-- **The longer escaped string's record, at the non-empty arena.**  Length `5`
is the encoded byte count, offset `0`. -/
theorem esc2_records_arena :
    Stage2Records esc2Doc esc2Arena [.str false 5 0] esc2Tokens := by
  refine Stage2Records.strArena (key := false) (s := ⟨0, 12⟩) (len := 5) (off := 0)
    (cs := esc2Cps) (by decide) (by decide) esc2_bodyCodePoints (by decide)
    esc2_escapeCodePoints Stage2Records.nil

theorem esc2_arenaExtent : arenaExtent [.str false 5 0] = 5 := by decide

/-- **The longer document in the plain form**, at the empty arena, with the raw
body's extent `10`. -/
theorem esc2_records_plain :
    Stage2Records esc2Doc [] [.str false 10 (plainSpan 1)] esc2Tokens := by
  refine Stage2Records.strPlain (key := false) (s := ⟨0, 12⟩) (len := 10)
    (cs := esc2Cps) (by decide) esc2_plain_len esc2_bodyCodePoints Stage2Records.nil

theorem esc2_arenaExtent_plain : arenaExtent [.str false 10 (plainSpan 1)] = 0 := by
  decide

/-- **The same ambiguity at the longer document.**  Both forms relate; the
reported extents differ (`5` against `0`). -/
theorem esc2_form_not_determined :
    Stage2Records esc2Doc esc2Arena [.str false 5 0] esc2Tokens ∧
    Stage2Records esc2Doc [] [.str false 10 (plainSpan 1)] esc2Tokens ∧
    arenaExtent [.str false 5 0] ≠ arenaExtent [.str false 10 (plainSpan 1)] :=
  ⟨esc2_records_arena, esc2_records_plain, by decide⟩

/-! ### The missing general invariant

The `[1]` slice's arena fact is `ndst = 0`, and here the same obligation is
`ndst = 3` at the arena form and `ndst = 0` at the plain form.  Nothing in the
public-entry tape (`esc_parse`, `esc_decodeTape`) or in `Stage2Records` chooses
between the two: `records_exists` — the generic producer over every accepted
tape — always emits `strPlain`, so the arena is empty for every document,
escaped or not.  The invariant that would close the escaped case is therefore a
statement about the **walk**, not about the relation or the parser:

* if the string body contains an escape, the walk writes its decoded bytes to the
  arena and emits `.str key len off` with `off` at its arena cursor and `len` the
  encoded byte count; if it contains none, the walk emits the plain form and
  appends nothing; and
* the walk's final arena cursor is `arenaExtent` of its trace (`ndst' = ndst0 +
  arenaExtent rs`, `Stage2OutcomeEvidence`'s accepted clause) and the arena
  readback `readBytes m dst ndst'` is the encoding of the trace's code points.

The second is stated by `Stage2OutcomeEvidence` already; the first is not
present.  `records_exists` proves only the plain direction (every string has a
plain record), and `esc_form_not_determined` shows the relation cannot supply the
arena direction, because it also holds at the empty arena.  That is the missing
lemma this test produces: **the escape unit's plain/arena decision, and its
agreement with `arenaExtent` and the destination readback** — a general
statement over the document's escape structure, not a per-document witness.

**The decision is the walk's, and the relation is narrowed to it.**
`JsonStage2ArenaDecision` pins `stage2.c`'s form test (`s2_string_body` answers
form 1 only when no stage-1 escape position lies in the body) and its two record
writes, and states `Stage2FormedRecords`: the trace with the cursor threaded, an
arena row iff the body holds an escape, that row's length the decoded body's
encoded byte count and its field the cursor, and its write the encoding.  The
two traces above are therefore not both formed: `esc_formed_records` inhabits the
arena form and `esc_formed_plain_not` refuses the plain one (likewise
`esc2_formed_records` / `esc2_formed_plain_not`), and `Stage2ArenaEvidence`
narrows the per-outcome evidence to the formed trace, so the extent equation is
`extent`'s rather than a promise beside a free relation. -/

/-- info: 'LeanLLVM.Refinement.esc_get0' does not depend on any axioms -/
#guard_msgs in
#print axioms esc_get0

/-- info: 'LeanLLVM.Refinement.esc_scan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms esc_scan

/-- info: 'LeanLLVM.Refinement.esc_stringAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc_stringAt

/-- info: 'LeanLLVM.Refinement.esc_parse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc_parse

/-- info: 'LeanLLVM.Refinement.esc_decodeTape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc_decodeTape

/-- info: 'LeanLLVM.Refinement.esc_records_arena' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc_records_arena

/-- info: 'LeanLLVM.Refinement.esc_records_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc_records_plain

/-- info: 'LeanLLVM.Refinement.esc_form_not_determined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc_form_not_determined


/-- info: 'LeanLLVM.Refinement.esc2_get0' does not depend on any axioms -/
#guard_msgs in
#print axioms esc2_get0

/-- info: 'LeanLLVM.Refinement.esc2_scan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms esc2_scan

/-- info: 'LeanLLVM.Refinement.esc2_stringAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc2_stringAt

/-- info: 'LeanLLVM.Refinement.esc2_parse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc2_parse

/-- info: 'LeanLLVM.Refinement.esc2_decodeTape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc2_decodeTape

/-- info: 'LeanLLVM.Refinement.esc2_records_arena' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc2_records_arena

/-- info: 'LeanLLVM.Refinement.esc2_records_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc2_records_plain

/-- info: 'LeanLLVM.Refinement.esc2_form_not_determined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esc2_form_not_determined

end LeanLLVM.Refinement
