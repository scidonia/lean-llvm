/-
The law a string-body scan replacement must meet, and what of the windowed model
carries over to it.

`scanCharsEnd` is the parser's own body scan: from the cursor just past an
opening quote it returns the code points of the body and the index just past the
closing quote, or a `ScanError` naming the refusal at a body-relative offset.
`ScanBlocks.lean` has a windowed model of the same walk, `scanStringBlocks`, and
proves the accepting direction against `scanCharsEnd` (`scan_simd_refines_scalar`).
That is not yet the law a replacement needs: a replacement may drop the code
points, but it must also refuse exactly where the reference refuses, with the
same reason and the same offset.

This module states the missing law (`StringBodyStopLaw`), proves the reference
inhabits it, records the consequence a descent consumes (same stop, same
constructor, same offset, and the stop is a buffer position — no copy), and fixes
the boundary of what the shipped window model already gives.  The last section is
the obstruction: the window model is deliberately *not* an inhabitant, because it
carries no escape or policy layer, so the half that remains is a string-stage
layer above `bodyStep`, not a lemma in `ScanBlocks.lean`.

### Window-lemma inventory (`ScanBlocks.lean` at this revision)

| Lemma | Statement | Carries over to the law? |
|---|---|---|
| `run_step`, `run_close`, `bodyRun_zero/succ/add` | the byte rule's equations | unchanged: the replacement's per-byte step is the same rule |
| `run_content_list`, `run_escape`, `run_two/three/four/uchar/pair`, `run_utf8Char`, `run_strChar`, `run_of_strChars` | a reference character is a run of the byte rule | unchanged: the accepting half |
| `bodyRun_closed_quote`, `bodyRun_closed_mono`, `bodyRun_bound` | a closing run's last byte is the quote; fuel monotonicity; bounds | unchanged: they give the stop and the buffer bound for the accepting half |
| `windowAt_stop_byte`, `lane_getElem?` | a closing lane names a quote of the carrier | unchanged for `.close`; **needs a case** for `.refuse` (no lane-to-refusal-byte lemma exists) |
| `scanWindow_stop` | one window is one advance of the byte rule | unchanged for `.close`; **needs a case** for `.refuse` |
| `scanStringAt_ok_of_bodyRun_closed`, `scanStringAt_ok_spec` | the window scan accepts exactly a closing run | unchanged: the accepting half |
| `scan_simd_refines_scalar`, `scanStringBlocks_ok_of_scanCharsEnd` | `scanCharsEnd` ok ⇒ the model ok at the same stop | unchanged: this is the ok half of the law |
| — | `scanCharsEnd` refusal ⇒ the model refusal with the same `ScanError` and offset | **missing, and false as stated**: see `scanStringBlocks_badEscape_not_lawful` |
| — | a `.refuse` lane names the reference's refusal byte and relative offset | **missing**: `BodyStop` has no `badEscape`/`unpairedSurrogate`/`noncharacter` and its positions are absolute |

`BodyStop` is `ended | control | badUtf8` (`ScanBody.lean:106`) and
`BodyState` carries no escape or surrogate state, so the window model can accept
bodies the reference refuses.  `StringBodyStopLaw` therefore ranges over full body
scanners, not over `scanStringBlocks`; the window model proves its accepting half,
and the error half belongs to the string stage's policy layer.
-/
import LeanLLVM.JSON.Scan
import LeanLLVM.JSON.ScanBlocks

namespace LeanLLVM.JSON

open ByteString

set_option maxRecDepth 20000

/-! ### The law -/

/-- The stop-only observation of the reference body scan: the index just past the
closing quote, or the refusal.  The accepted code points are dropped, which is
what lets a replacement avoid materialising them. -/
def scanCharsEndStop (bs : Bytes) (i off : Nat) : Except ScanError Nat :=
  match scanCharsEnd bs i off with
  | .error e => .error e
  | .ok p => .ok p.2.val

/-- **The substitution law.**  A body scanner `f`, given bytes and the cursor just
past the opening quote, returns exactly the reference scan's stop, or exactly the
reference scan's `ScanError` with the same constructor and the same body-relative
offset.  It returns no code-point list, so the statement is only about where the
body ends and why it was refused; the decoded name is recovered downstream when a
consumer needs it.

`off = 0` is the body's first byte, so the errors are relative to `i` and match
the offsets `parseKey` turns into `Reject` positions through `rejectOf`. -/
def StringBodyStopLaw (f : Bytes → Nat → Except ScanError Nat) : Prop :=
  ∀ (bs : Bytes) (i : Nat), f bs i = scanCharsEndStop bs i 0

/-- The reference inhabits its own law. -/
theorem scanCharsEndStop_law :
    StringBodyStopLaw (fun bs i => scanCharsEndStop bs i 0) := fun _ _ => rfl

/-! ### What the law gives a caller

The law is an equality, so it hands the descent three things separately: the same
accepting stop, the same refusal, and — through the reference's subtype — the
proof that the stop is a position in the input. -/

/-- The observation is `ok stop` exactly when the reference scan is `ok` at the
same stop. -/
theorem scanCharsEndStop_ok_iff {bs : Bytes} {i off stop : Nat} :
    scanCharsEndStop bs i off = .ok stop ↔
      ∃ (cs : List Nat) (p : { n : Nat // n ≤ bs.size }),
        scanCharsEnd bs i off = .ok (cs, p) ∧ p.val = stop := by
  unfold scanCharsEndStop
  constructor
  · intro h
    cases hc : scanCharsEnd bs i off with
    | error e => simp only [hc] at h; exact absurd h (by simp)
    | ok p => exact ⟨p.1, p.2, rfl, by simp only [hc] at h; simpa using h⟩
  · rintro ⟨cs, p, hc, hp⟩
    simp only [hc]
    simp [hp]

/-- The observation is `.error e` exactly when the reference scan is. -/
theorem scanCharsEndStop_error_iff {bs : Bytes} {i off : Nat} {e : ScanError} :
    scanCharsEndStop bs i off = .error e ↔ scanCharsEnd bs i off = .error e := by
  unfold scanCharsEndStop
  cases hc : scanCharsEnd bs i off with
  | error a => simp
  | ok p => simp

/-- A successful reference stop is at or past the cursor it started from.  It is
where the law's buffer bound comes from: the reference stop is a subtype of
`bs.size`. -/
theorem scanCharsEnd_ok_le {bs : Bytes} {i off : Nat} {cs : List Nat}
    {stop : { n : Nat // n ≤ bs.size }} (h : scanCharsEnd bs i off = .ok (cs, stop)) :
    i ≤ stop.val := by
  obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound h
  have hstr := scanCharsFrom_sound hfrom
  have hlt := strChars_suffix_lt hstr
  rw [ByteString.length_drop] at hlt
  have hlen : (bs.drop stop.val).length = bs.length - stop.val :=
    ByteString.length_drop bs stop.val
  rw [hdrop] at hlen
  have hle := stop.2
  omega

/-- The bound a leaf definition needs to turn a raw `Nat` stop into a `KeyRev`'s
progress proof. -/
def StringBodyStopBound (f : Bytes → Nat → Except ScanError Nat) : Prop :=
  ∀ (bs : Bytes) (j stop : Nat), f bs j = .ok stop → j ≤ stop

/-- The law implies the bound: a replacement's `ok` stop is a reference stop, and
a reference stop is at or past its cursor. -/
theorem StringBodyStopLaw.bound {f : Bytes → Nat → Except ScanError Nat}
    (h : StringBodyStopLaw f) : StringBodyStopBound f := by
  intro bs j stop hj
  obtain ⟨cs, p, hp, hval⟩ := (scanCharsEndStop_ok_iff).1 (by rw [← h bs j]; exact hj)
  have := scanCharsEnd_ok_le hp
  omega

/-- Same refusal, as the caller reads it: a replacement's error is the reference's
`ScanError` with the same constructor and offset. -/
theorem StringBodyStopLaw.error_corresponds {f : Bytes → Nat → Except ScanError Nat}
    (h : StringBodyStopLaw f) (bs : Bytes) (i : Nat) (e : ScanError) :
    f bs i = .error e ↔ scanCharsEnd bs i 0 = .error e := by
  rw [h bs i]
  exact scanCharsEndStop_error_iff

/-- Same stop, as the caller reads it: a replacement's `ok` is a reference `ok`
whose code points are dropped and whose stop is the same buffer position. -/
theorem StringBodyStopLaw.ok_corresponds {f : Bytes → Nat → Except ScanError Nat}
    (h : StringBodyStopLaw f) (bs : Bytes) (i stop : Nat) :
    f bs i = .ok stop ↔
      ∃ (cs : List Nat) (p : { n : Nat // n ≤ bs.size }),
        scanCharsEnd bs i 0 = .ok (cs, p) ∧ p.val = stop := by
  rw [h bs i]
  exact scanCharsEndStop_ok_iff

/-! ### What the windowed model already gives

The accepting half of the law is `scan_simd_refines_scalar`'s first conjunct,
restated in the law's own coordinates (`q` the opening quote, body at `q + 1`).
It is the only half `ScanBlocks.lean` proves, and it does carry over unchanged. -/

/-- The accepting half of the law at the windowed model: a reference success at
`q + 1` is the model's success at the same stop. -/
theorem scanStringBlocks_ok_of_law {bs : Bytes} {q : Nat} {cs : List Nat}
    {stop : { n : Nat // n ≤ bs.size }}
    (hq : bs[q]? = some 0x22) (h : scanCharsEnd bs (q + 1) 0 = .ok (cs, stop)) :
    scanStringBlocks bs q = .ok stop.val :=
  scanStringBlocks_ok_of_scanCharsEnd hq h

/-! ### The boundary cases, stated as evaluations

Full blocks, a tail, an escape whose second byte crosses a block boundary, an
empty body, and an unterminated string.  Each is a computation on concrete bytes;
the first four agree, and the last shows the model's extra absolute position,
which has no `ScanError` counterpart. -/

/-- A full pair of blocks: sixty-four content bytes and the closing quote. -/
example :
    scanCharsEndStop (ByteString.literal
      (0x22 :: List.replicate 64 0x61 ++ [0x22])) 1 0 = .ok 66 := by
  rfl

example :
    scanStringBlocks (ByteString.literal
      (0x22 :: List.replicate 64 0x61 ++ [0x22])) 0 = .ok 66 := by
  rfl

/-- A tail shorter than one block. -/
example :
    scanCharsEndStop (ByteString.literal
      (0x22 :: List.replicate 5 0x61 ++ [0x22])) 1 0 = .ok 7 := by
  rfl

example :
    scanStringBlocks (ByteString.literal
      (0x22 :: List.replicate 5 0x61 ++ [0x22])) 0 = .ok 7 := by
  rfl

/-- An escape whose second byte is the first lane of the next block: the
backslash is lane 31 of the window at `1`, and `n` is lane 0 of the window at
`33`. -/
example :
    scanCharsEndStop (ByteString.literal
      (0x22 :: List.replicate 31 0x61 ++ [0x5C, 0x6E, 0x22])) 1 0 = .ok 35 := by
  rfl

example :
    scanStringBlocks (ByteString.literal
      (0x22 :: List.replicate 31 0x61 ++ [0x5C, 0x6E, 0x22])) 0 = .ok 35 := by
  rfl

/-- An empty body: the closing quote is the first byte after the cursor. -/
example :
    scanCharsEndStop (ByteString.literal [0x22, 0x22]) 1 0 = .ok 2 := by
  rfl

example : scanStringBlocks (ByteString.literal [0x22, 0x22]) 0 = .ok 2 := by
  rfl

/-- An unterminated body: both refuse, but the model's refusal also carries an
absolute position, which is outside the law's `ScanError`. -/
example :
    scanCharsEndStop (ByteString.literal [0x22, 0x61, 0x61, 0x61]) 1 0 =
      .error .ended := by
  rfl

example :
    scanStringBlocks (ByteString.literal [0x22, 0x61, 0x61, 0x61]) 0 =
      .error (.ended, 1) := by
  rfl

/-! ### The obstruction

The window model is not an inhabitant of `StringBodyStopLaw`, and not because a
lemma is missing in isolation: its refusal type and its state deliberately omit
the string stage's policy.  These counterexamples are the exact boundary. -/

/-- A malformed escape the reference refuses with `badEscape 0`; the window
model sees a backslash lane and an ordinary content lane, then the quote, and
accepts. -/
theorem scanStringBlocks_badEscape_not_lawful :
    scanCharsEnd (ByteString.literal [0x22, 0x5C, 0x78, 0x22]) 1 0 =
        .error (.badEscape 0) ∧
      scanStringBlocks (ByteString.literal [0x22, 0x5C, 0x78, 0x22]) 0 = .ok 4 := by
  constructor <;> rfl

/-- An escaped noncharacter: the reference refuses it at the policy layer; the
window model walks the six escape bytes as content and accepts. -/
theorem scanStringBlocks_noncharacter_not_lawful :
    scanCharsEnd (ByteString.literal
        [0x22, 0x5C, 0x75, 0x46, 0x46, 0x46, 0x46, 0x22]) 1 0 =
        .error (.noncharacter 0) ∧
      scanStringBlocks (ByteString.literal
        [0x22, 0x5C, 0x75, 0x46, 0x46, 0x46, 0x46, 0x22]) 0 = .ok 8 := by
  constructor <;> rfl

/-- A raw control byte: both refuse, but the model's reason is `BodyStop.control`
at the absolute carrier position, not `ScanError.controlCharacter` at the
body-relative offset.  The constructors are not the same type, so no injective
map along `Scanner` can turn one into the other at the same offset. -/
theorem scanStringBlocks_control_not_same_error :
    scanCharsEnd (ByteString.literal [0x22, 0x01, 0x22]) 1 0 =
        .error (.controlCharacter 0) ∧
      scanStringBlocks (ByteString.literal [0x22, 0x01, 0x22]) 0 =
        .error (.control, 1) := by
  constructor <;> rfl

/-- A raw invalid UTF-8 byte: the model's `badUtf8` is at the absolute position,
the reference's `badUTF8` at the body-relative offset. -/
theorem scanStringBlocks_badUtf8_not_same_error :
    scanCharsEnd (ByteString.literal [0x22, 0x80, 0x22]) 1 0 =
        .error (.badUTF8 0) ∧
      scanStringBlocks (ByteString.literal [0x22, 0x80, 0x22]) 0 =
        .error (.badUtf8, 1) := by
  constructor <;> rfl

/-! ### Axiom footprint -/

/- info: 'LeanLLVM.JSON.scanCharsEndStop_law' does not depend on any axioms -/
#print axioms scanCharsEndStop_law

/- info: 'LeanLLVM.JSON.scanCharsEndStop_ok_iff' does not depend on any axioms -/
#print axioms scanCharsEndStop_ok_iff

/- info: 'LeanLLVM.JSON.scanCharsEndStop_error_iff' does not depend on any axioms -/
#print axioms scanCharsEndStop_error_iff

/- info: 'LeanLLVM.JSON.scanCharsEnd_ok_le' depends on axioms: [propext, Quot.sound] -/
#print axioms scanCharsEnd_ok_le

/- info: 'LeanLLVM.JSON.StringBodyStopLaw.bound' depends on axioms: [propext, Quot.sound] -/
#print axioms StringBodyStopLaw.bound

/- info: 'LeanLLVM.JSON.StringBodyStopLaw.error_corresponds' does not depend on any axioms -/
#print axioms StringBodyStopLaw.error_corresponds

/- info: 'LeanLLVM.JSON.StringBodyStopLaw.ok_corresponds' does not depend on any axioms -/
#print axioms StringBodyStopLaw.ok_corresponds

/- info: 'LeanLLVM.JSON.scanStringBlocks_ok_of_law' depends on axioms: [propext, Quot.sound] -/
#print axioms scanStringBlocks_ok_of_law

/- info: 'LeanLLVM.JSON.scanStringBlocks_badEscape_not_lawful' does not depend on any axioms -/
#print axioms scanStringBlocks_badEscape_not_lawful

end LeanLLVM.JSON
