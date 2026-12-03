/-
The C producer against the reference parser: the staging universally, the
records on a pinned fixture.

`kernel/json/tape_flat.c` is the whole-document producer behind the ABI's
`parseBytesNativeTape`: one staging pass over the document, then
`kernel/json/tape_flat_walk.c`'s grammar over the staged entry stream.  This
module writes that producer down as an executable model — staging included, not
assumed — and proves the staging is the transcribed block loop's result for every
document (`kStage_eq`).  The records and their refinement to `parseBytes` and
`decodeTape` are stated on a fixture pinned from the producer itself, and the
fixture's staged stream is retained as corroboration of the universal statement.

# What is modelled

* **Staging.**  `stage1Word` (`JsonEntSpec.lean`) is the entry word of a
  sixty-four-byte block: the unescaped quotes, the delimiters outside strings
  and the scalar run starts of `JsonScanSpec`'s masks, clamped to the document's
  end.  `entryPositions` reads the stream the emitter writes: the set lanes of
  each block's word, in block order.  The escape list is `escapePositions` on
  the zero-padded window, which is what the producer's block loop reads — the
  padding's zero bytes are control bytes, and inside an unterminated string they
  are positions too.
* **The gate order.**  `inputTooLong`, then the byte-order mark, then the
  document's UTF-8 verdict — the DFA's `klStage` (accumulator plus
  `kl_tail_byte`) and `tape_utf8_tail_complete` at the calls `tape_flat.c`
  makes, not a second RFC transcription.  The order is
  the C's and is checked adversarially below (`gate_order_witness`).
* **Record emission.**  The walk's grammar, translated label by label from
  `tape_flat_walk.c`: the entry stream read with the document's length as its
  sentinel, the separator records written where the grammar consumes them, the
  number grammar, the keyword comparison, and the body validation through
  `escapeDecode` (`JsonEscapeSpec.lean`) followed by the decoded-body scan of
  `tape_bodyscan.h`.  Every refusal carries the producer's own word: status,
  reason, offset, `found` and `lit`.

# What is proved, and what is pinned

The staging is proved universally: `kEntryWord`/`kEntryWords` are the block
loop's entry words at the six classifier words, `kEntryPositions` its emitted
stream, `kEscapePositions` the concatenation its per-block escape calls write,
`kAnyHi` its prefilter, and `kStage_eq` says the loop's staging equals the
model's for every document and every limit.  The capture below is then a
corroboration: `fixture_staging` still checks the universal statement's instance
against the bytes the producer wrote.  The walk's rank decrease (`step_rank`),
cursor bound (`step_k_le`), the native token-view implication
(`NativeWords.decode`, conditional on the assumed buffer shape `NativeWords`),
and the producer theorem (`producer_native_refinement`, which consumes
`StagedTokensRefine`) are stated for every document.  `FuelSufficient` is the
open fuel boundary (the halt word's separation from the fuel word), and the
only inhabitant of `NativeWords` is `NativeEntry.nativeWords_of_run`, which
rests on the refused `NativeRunRefines`, so the token view is not claimed as
delivered.

`parseBytes` does not reduce in the kernel — `tests/counterexamples/parser-half-outcome.lean`
records the fact — so no proof below evaluates the reference parser.  The
reference side of every row is therefore a `#guard`: the compiled evaluator runs
`parseBytes` when this module elaborates, and the producer side is proved from
the model.  The split is deliberate: a `#guard`-pinned fixture, and a theorem
over the producer's side; what ties it to the reference tokens is the guard's
observation, not the theorem.

The pins are produced by `probes/bench/native-tape/capture.sh`, which compiles
`tape_flat.c` with `FLAT_DUMP_IR` and reads the staged stream and the record
words out of the producer itself.  The fixture's bytes are
`probes/bench/native-tape/fixture.json` (sha256
`7ecb63ed9db90c45c771d196a088954f24b7b30640d6c8f5d812e60c1dd1f6ff`).

# The delivery entry

`leanllvm_json_tape_flat_delivery` shares the staging block loop and the record
shape, skips the escape list (the materialiser validates a body in the decode
that copies its code points), and withholds the number-lexeme check — the
documented reason its acceptance on its own is wider than the reference
(`ParseNative.lean`).  `capture.sh` prints its staged entry positions beside the
certified entry's; the refinement below is stated for the entry whose refusals
are the producer's own, the certified one.

# The gaps, stated

* **The records, not the universe.**  The staging is universal (`kStage_eq`),
  and so are the walk's rank and cursor statements (`step_rank`,
  `step_k_le`) and the decoder-level token view
  (`NativeWords.decode`, whose premise `NativeWords` is inhabited only from the
  refused `NativeRunRefines`, via `NativeEntry.nativeWords_of_run`).  The
  token-by-token agreement with the reference parse is not
  proved for all documents: `producer_native_refinement` consumes
  `StagedTokensRefine` as its exact assumption, and `fixture_producer`,
  `fixture_steps` and `fixture_refinement` remain the pinned instances, with
  `refusal_pins` and `refusal_rows` on the sixteen minimized ones.
* **The fuel's last separation.**  `step_rank` and `step_k_le` bound a run by
  the start's rank `2 * |ep|`, so `2 * |ep| + 1` steps reach a halt.  What is
  open is that the halting `step` is never the fuel's word: the body branch's
  error word is a `walkBody` result, and its reason field is not case-split
  here.  `FuelSufficient` states exactly that assumption with the real fuel-0
  word.  The regression `#guard`s pin the accepted ladders and the refused
  all-opens runs at the bound.
* **The staging's named semantics.**  The six block words are the classifier's
  `spec*64` masks, which `s1_masks_refines` relates to the extracted mask unit
  and `specMask64_getLsbD_lo`/`_hi` read lane by lane; the emitters are
  `entry_b8_refines`/`entry_pos8_refines`; the escape list's per-call post is
  `escape_positions_satisfies`.  The block loop's composition of those calls is
  proved here, not assumed, but the emitted text those units come from is the
  tree's own pinned bodies.
* **The whole-block tail reading.**  The DFA's verdict is `Utf8Chars` on a
  padded window (`utf8_stage_refines_chars`) and `ValidPrefix` at a whole block
  count (`utf8_stage_refines_mod0`); `klStage` adds `kl_tail_byte` there, and
  `kUtf8Verdict` adds `tape_utf8_tail_complete`, which is what makes that case a
  document rather than a prefix.  The equality of the two readings is cited, not re-proved here.
* **The window is the caller's.**  The bytes past the document are the zero
  padding `padded` writes and the caller's readable window; `kUtf8Verdict`'s DFA
  reads exactly that window, the premise `utf8_stage_refines` carries.  The
  escape record's capacity, count bound and region disjointness are the caller's
  staging too.
* **The reference side is a `#guard`.**  `parseBytes` does not reduce in the
  kernel, so every reference observation is the compiled evaluator's, run when
  this module elaborates; the theorems' premises name those observations and
  the producer side is proved.
* **The fast path only.**  The model is the entry's `cap >= n` and
  `max_tokens >= n` branch.  The delegate branch, taken when those bounds are
  not met, is the committed producer's and is not modelled.
* **The body scan is a transcription.**  `bodyScanGo` follows
  `tape_bodyscan.h`; the `0xEE`-as-four-byte advance it once carried was
  refuted in `JsonTapeBodyScan` and is corrected here with the kernel.  None of
  the pinned bodies reaches that lead.
* **`od_gap_recover` is not modelled.**  On a failing scalar with internal
  whitespace (e.g. `1 x`) the committed walk re-scans to the second token and
  reports that offset; the model refuses at the grammar's own index.  None of
  the pinned documents reaches that branch, and the entry's observation is the
  reference's either way, since a refusal is replayed.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.TapePacked
import LeanLLVM.JSON.Refinement.JsonEntSpec
import LeanLLVM.JSON.Refinement.JsonEscapeSpec
import LeanLLVM.JSON.Refinement.JsonUtf8Spec

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonUtf8Spec

/-! ### The producer's words -/

/-- A refusal word: the ABI's `status | reason << 8 | found << 16 | lit << 24`
with its offset and record count. -/
structure PRefusal where
  status : Nat
  reason : Nat
  offset : Nat
  found : Nat := 0
  lit : Nat := 0
  count : Nat := 0
deriving DecidableEq, Repr

/-- The producer's outcome: the packed records, or a refusal word. -/
inductive POut where
  | ok (records : List UInt64)
  | refused (r : PRefusal)
deriving DecidableEq, Repr

/-- One record, `TapePacked.enc tag start stop` as one word.  `TW_REC` in
`tape_flat_walk.c` writes the same fields with `|`; the two forms agree inside
the 30-bit offset bound because the fields are disjoint there. -/
def recWord (tag start stop : Nat) : UInt64 :=
  enc tag start stop

/-- The ABI's status words. -/
def statusOk : Nat := 0
def statusInvalid : Nat := 1
def statusInputTooLong : Nat := 2
def statusDepthExceeded : Nat := 3
def statusOutOfCapacity : Nat := 4

/-- The code point of a three-byte sequence's bytes, as the body scan reads it. -/
def producerCp3 (b0 b1 b2 : UInt8) : Nat :=
  ((b0.toNat &&& 0x0F) <<< 12) ||| ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F)

/-- The code point of a four-byte sequence's bytes, as the body scan reads it. -/
def producerCp4 (b0 b1 b2 b3 : UInt8) : Nat :=
  ((b0.toNat &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3F) <<< 12) |||
    ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)

/-- The producer's reason words, `tape_native.h`'s order. -/
def rUnexpectedEnd : Nat := 1
def rUnexpectedByte : Nat := 2
def rBadLiteral : Nat := 3
def rBadNumber : Nat := 4
def rUnterminatedString : Nat := 5
def rBadEscape : Nat := 6
def rBadUtf8 : Nat := 7
def rUnpairedSurrogate : Nat := 8
def rNoncharacter : Nat := 9
def rControlCharacter : Nat := 10
def rExpectedColon : Nat := 11
def rExpectedComma : Nat := 12
def rExpectedCloseBracket : Nat := 13
def rExpectedCloseBrace : Nat := 14
def rTrailingData : Nat := 15
def rByteOrderMark : Nat := 16

/-! ### The document gate

`tape_flat.c` has two calls before the walk: the table DFA
`leanllvm_json_utf8(win, n, 0)` over the padded window, and the scalar
`tape_utf8_tail_complete` on the document's final character.  The gate is their
conjunction, and the model below is written at those calls rather than at a
second RFC transcription: `klStage` is that call's specification in
`JsonUtf8Spec` — the accumulator's error word, and `kl_tail_byte`'s test when
`n % 64 = 0` — so `decide (klStage bs bs.length true = 0)` is the first call, and
`kTailComplete` is the second, transcribed from `tape_flat.c` itself. -/

/-- The tail test's required byte count: one for ASCII, two for a `C2..DF` lead,
three for `E0..EF`, four for `F0..F4`, and zero for a byte that begins nothing. -/
def kUtf8TailNeed (c : UInt8) : Nat :=
  if c < 0x80 then 1
  else if decide (0xC2 ≤ c) && decide (c ≤ 0xDF) then 2
  else if decide (0xE0 ≤ c) && decide (c ≤ 0xEF) then 3
  else if decide (0xF0 ≤ c) && decide (c ≤ 0xF4) then 4
  else 0

/-- `tape_utf8_tail_complete`'s backward walk: step back over at most three
continuation bytes, from `i`, without crossing the document's first byte. -/
def kTailBack (bs : List UInt8) : Nat → Nat → Nat → Nat
  | 0, _, i => i
  | f + 1, cont, i =>
      if 0 < i ∧ (bs.getD i 0 &&& 0xC0) = 0x80 ∧ cont < 3 then
        kTailBack bs f (cont + 1) (i - 1)
      else i

/-- `tape_utf8_tail_complete`: the document's final character is complete. -/
def kTailComplete (bs : List UInt8) : Bool :=
  let n := bs.length
  if n = 0 then true
  else
    let i := kTailBack bs n 0 (n - 1)
    let need := kUtf8TailNeed (bs.getD i 0)
    decide (need ≠ 0) && decide (n - i = need)

/-- **The document gate's verdict.**  The first call is `klStage`: the
accumulator's error word, or `kl_tail_byte`'s test when the document is a whole
number of blocks (`kernel/json/utf8.c:157`).  The second call accepts.
`klStage`'s window is the ABI's: three zero prefix bytes, the document, and zero
padding to `(n + 63) / 64` blocks. -/
def kUtf8Verdict (bs : List UInt8) : Bool :=
  decide (klStage bs bs.length true = 0) && kTailComplete bs

/-! ### Staging

`tape_flat.c`'s block loop, in `JsonEntSpec`'s vocabulary.  The window is the
document padded to a whole number of blocks; the entry word of the last block is
clamped at the document's last byte, and the entry stream is every block's set
lanes from its own base.  The walk reads the stream with the document's length
as its end: the producer writes `n` into the slots past the last entry.

The staging model is now the compiled loop's result, stated universally below at
the named lane semantics `BitLanes` fixes.  The old fixture-only staging pins are
kept as corroboration, not as the statement. -/

/-- The producer's entry stream: the set lanes of each block's entry word, in
block order. -/
def entryPositions (bs : List UInt8) : List Nat :=
  ((List.range (blocksOf bs.length)).map
    (fun i => positionsOf (stage1Word bs i) (64 * i))).flatten

/-- The block's unescaped-quote mask, at the carry the document's prefix leaves. -/
def quoteWord (bs : List UInt8) (i : Nat) : BitVec 64 :=
  specQuote64 (blockLo (padded bs) i) (blockHi (padded bs) i)
    (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))

/-- The producer's prefilter: the document held a string (a quote lane anywhere)
and a `0xB7` or `0xBF` byte, so a source body may hold a noncharacter. -/
def anyHi (bs : List UInt8) : Bool :=
  ((List.range (blocksOf bs.length)).any (fun i => decide (quoteWord bs i ≠ 0))) &&
    bs.any (fun b => b = 0xB7 || b = 0xBF)

/-- The staged escape list: the escape positions of the padded window. -/
def stagedEscapes (bs : List UInt8) : List Nat := escapePositions (padded bs)

/-- The staging outcome the walk consumes. -/
structure Staged where
  ep : List Nat
  xp : List Nat
  hi : Bool
deriving DecidableEq, Repr

/-- **The gate, in the producer's order.**  `inputTooLong` first (the caller's
bound, then the ABI's `TAPE_INPUT_BOUND`), the byte-order mark second, the
document's UTF-8 verdict third.  The C stages between the second check and the
third; staging has no observable effect on a refusal, so the outcome is the
model's here. -/
def stageGate (l : Limits) (bs : List UInt8) : Except PRefusal Unit :=
  if bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1 then
    .error { status := statusInputTooLong, reason := 0, offset := bs.length }
  else if bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
      bs[2]? = some 0xBF then
    .error { status := statusInvalid, reason := rByteOrderMark, offset := 0 }
  else if !kUtf8Verdict bs then
    .error { status := statusInvalid, reason := rBadUtf8, offset := bs.length }
  else .ok ()

/-- **Staging, and the gate order before it.**  The three document checks are
the producer's, in its order; a document that passes them is staged. -/
def stage (l : Limits) (bs : List UInt8) : Except PRefusal Staged :=
  match stageGate l bs with
  | .error r => .error r
  | .ok _ => .ok { ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs }

/-! ### The compiled staging loop

`tape_flat.c`'s block loop is the object the staging above is a model of.  The
loop reads the padded window a block at a time, forms the block's entry word from
the classifier's masks, emits its set lanes, and hands the block's masks and the
carried pair to `leanllvm_json_escape_list`; the document gate follows the
staging.  This section states the loop at the instruction boundary `BitLanes`
names and proves the staging above is its result for every document.

**The word's instructions.**  A block is two thirty-two-byte halves read by
`leanllvm_json_s1_masks`; `specQuote64`, `specDelimiter64`, `specInString64`,
`specSpace64`, `specBackslash64` and `specControl64` are the six lane words the
unit computes, joined from the halves' packed words.  `s1_masks_refines` relates
the extracted mask unit to those words and `specMask64_getLsbD_lo`/`_hi` read
them lane by lane; that is the **named instruction semantics** the words rest on,
and no axiom is introduced for it.  The C's composition
`S = ~(qm | sm | im | ws)`, `e = qm | (sm & ~im) | S & ~((S << 1) | prevS)` is
`entryMask64` with `prevS` the previous block's lane sixty-three, and the
`(1 << lim) - 1` clamp is `limMask`.

**The emission.**  `leanllvm_json_entry_b8` writes the set lanes of each word, in
increasing lane order, at the block's base; `positionsOf` is that reading.
`entry_b8_refines` and `entry_pos8_refines` are the two emitters proved against
it.  **The escape list.**  `leanllvm_json_escape_list` is called once per block
with the block's backslash, control and in-string words, the block index, the
stream cursor and the carried pair.  `escape_positions_satisfies` states the
call's post: the positions it appends are `escapePositionsFrom (block64 lo hi) st`
at the block's base, and the carry it leaves is the block's outgoing pair.  The
loop's stream is therefore the concatenation `kEscapePositions` below; the
composition across blocks is proved here, the per-call statement is the record's.

**The document gate.**  The first call is `klStage` — the accumulator,
`klErrAll`, plus `kl_tail_byte` at a whole block count — and the second is
`kTailComplete`; `kUtf8Verdict` is their conjunction.  The DFA's
verdict is `Utf8Chars` of the document on a padded window
(`utf8_stage_refines_chars`, `validPrefix_padded_iff_utf8Chars`); at a whole block
count the padding is empty, so the tail test is what restores the final
character's completeness — the caller's own rule, stated in `tape_flat.c`.

**The premises that stay premises.**  The window's bytes past the document are the
zero padding `padded` writes, and the bytes the DFA reads are the caller's
readable window — the same premise `utf8_stage_refines` carries.  The escape
record's capacity, count bound and region disjointness are the caller's staging.
The six words are the classifier's, not re-derived from a second emission.
-/

/-- The compiled loop's block `i`: the sixty-four bytes the classifier reads. -/
def kBlock (bs : List UInt8) (i : Nat) : List UInt8 :=
  List.ofFn (blockLo (padded bs) i) ++ List.ofFn (blockHi (padded bs) i)

theorem kBlock_length (bs : List UInt8) (i : Nat) : (kBlock bs i).length = 64 := by
  simp [kBlock]

/-- The classifier carry entering block `i`: the fold over the padded window's
first `64 * i` bytes. -/
def kCarry (bs : List UInt8) (i : Nat) : ClassState :=
  classCarryAt (padded bs) ⟨false, false⟩ (64 * i)

/-- The block's scalar word, `S = ~(qm | sm | im | ws)`. -/
def kScalarWord (bs : List UInt8) (i : Nat) : BitVec 64 :=
  specScalar64 (blockLo (padded bs) i) (blockHi (padded bs) i) (kCarry bs i)

/-- The block's entry word, `ent[i]`: the C's `e`, clamped at the document's
end.  `prevS` is the previous block's scalar lane sixty-three. -/
def kEntryWord (bs : List UInt8) (i : Nat) (prevS : Bool) : BitVec 64 :=
  entryMask64 (blockLo (padded bs) i) (blockHi (padded bs) i) (kCarry bs i) prevS &&&
    limMask (bs.length - 64 * i)

/-- The block loop's entry words, carrying the previous block's lane sixty-three
in the register the C keeps. -/
def kEntryWordsGo (bs : List UInt8) : Nat → Nat → Bool → List (BitVec 64)
  | 0, _, _ => []
  | f + 1, i, prevS =>
      kEntryWord bs i prevS ::
        kEntryWordsGo bs f (i + 1) ((kScalarWord bs i).getLsbD 63)

/-- The document's entry words, as the loop emits them. -/
def kEntryWords (bs : List UInt8) : List (BitVec 64) :=
  kEntryWordsGo bs (blocksOf bs.length) 0 false

/-- **The loop's word at block `i`.**  With the carry the loop actually holds —
the previous block's lane sixty-three — the word is `stage1Word`. -/
theorem kEntryWord_stage1 (bs : List UInt8) (i : Nat) :
    kEntryWord bs i (stage1PrevS bs i) = stage1Word bs i := rfl

/-- One block's word and the rest of the loop, at a shifted index. -/
theorem range_map_shift (g : Nat → BitVec 64) (f i : Nat) :
    (List.range (f + 1)).map (fun t => g (i + t)) =
      g i :: (List.range f).map (fun t => g ((i + 1) + t)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_apply]
  congr 1
  omega

/-- The carry the loop passes on is the previous block's top scalar lane. -/
theorem kScalarWord_getLsbD_63 (bs : List UInt8) (i : Nat) :
    (kScalarWord bs i).getLsbD 63 = stage1PrevS bs (i + 1) := by
  simp [kScalarWord, kCarry, stage1PrevS]

/-- **The loop's words are the document's.** -/
theorem kEntryWordsGo_eq (bs : List UInt8) :
    ∀ f i prevS, prevS = stage1PrevS bs i →
      kEntryWordsGo bs f i prevS =
        (List.range f).map (fun t => stage1Word bs (i + t)) := by
  intro f
  induction f with
  | zero =>
      intro i prevS _
      simp [kEntryWordsGo]
  | succ f ih =>
      intro i prevS hprev
      rw [kEntryWordsGo, hprev, kEntryWord_stage1, kScalarWord_getLsbD_63, ih (i + 1) _ rfl]
      exact (range_map_shift (fun t => stage1Word bs t) f i).symm

/-- **The compiled loop stages the document's entry words.** -/
theorem kEntryWords_eq (bs : List UInt8) : kEntryWords bs = stage1Words bs := by
  unfold kEntryWords stage1Words
  rw [kEntryWordsGo_eq bs (blocksOf bs.length) 0 false (by simp [stage1PrevS])]
  apply List.map_congr_left
  intro t _
  congr 1
  omega

theorem kEntryWords_length (bs : List UInt8) :
    (kEntryWords bs).length = blocksOf bs.length := by
  rw [kEntryWords_eq, stage1Words_length]

/-- The entry stream the emitter writes for the loop's words. -/
def kEntryPositions (bs : List UInt8) : List Nat :=
  ((List.range (kEntryWords bs).length).map
    (fun i => positionsOf ((kEntryWords bs).getD i 0) (64 * i))).flatten

/-- **The compiled entry stream is the document's.** -/
theorem kEntryPositions_eq (bs : List UInt8) :
    kEntryPositions bs = entryPositions bs := by
  unfold kEntryPositions entryPositions
  rw [kEntryWords_eq, stage1Words_length]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have hi' : i < blocksOf bs.length := List.mem_range.mp hi
  have hilen : i < (stage1Words bs).length := by
    rw [stage1Words_length]
    exact hi'
  have hget : (stage1Words bs).getD i 0 = stage1Word bs i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilen, Option.getD_some]
    simpa using stage1Words_getElem bs hi'
  rw [hget]

/-! #### The escape list -/

/-- The compiled loop's escape positions for block `i`. -/
def kEscapeBlock (bs : List UInt8) (i : Nat) : List Nat :=
  escapePositionsFrom (kBlock bs i) (kCarry bs i)

/-- The loop's escape stream, one block at a time. -/
def kEscapeGo (bs : List UInt8) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, i =>
      (kEscapeBlock bs i).map (fun p => 64 * i + p) ++ kEscapeGo bs f (i + 1)

/-- The staged escape list as the compiled loop writes it. -/
def kEscapePositions (bs : List UInt8) : List Nat :=
  kEscapeGo bs (blocksOf bs.length) 0

/-- A fold of `classStep` over a truncated list is the fold over the list. -/
theorem classCarryAt_take (bs : List UInt8) (st : ClassState) (k : Nat) :
    classCarryAt (bs.take k) st k = classCarryAt bs st k := by
  unfold classCarryAt
  rw [List.take_take, Nat.min_self]

/-- The carry composes over a block boundary. -/
theorem classCarryAt_drop (bs : List UInt8) (st : ClassState) (a b : Nat) :
    classCarryAt bs st (a + b) =
      classCarryAt (bs.drop a) (classCarryAt bs st a) b := by
  unfold classCarryAt
  rw [List.take_add, List.foldl_append]

/-- The padded window's block `i` is its first sixty-four bytes at that offset. -/
theorem kBlock_take (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length) :
    ((padded bs).drop (64 * i)).take 64 = kBlock bs i := by
  unfold kBlock
  rw [show 64 = 32 + 32 from rfl, List.take_add, take32_blockLo bs hi]
  rw [List.drop_drop, take32_blockHi bs hi]

/-- The carry the loop holds at block `i + 1` is the fold over block `i`. -/
theorem kCarry_succ (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length) :
    kCarry bs (i + 1) = classCarryAt (kBlock bs i) (kCarry bs i) 64 := by
  unfold kCarry
  rw [show 64 * (i + 1) = 64 * i + 64 from by omega, classCarryAt_drop]
  rw [← classCarryAt_take, kBlock_take bs hi]

/-- `List.range` at a split index. -/
theorem range_add_eq (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun t => a + t) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append,
        List.append_assoc]
      congr 1

/-- A filter over a split range, in the second half's own index. -/
theorem filter_range_add (p : Nat → Bool) (a b : Nat) :
    (List.range (a + b)).filter p =
      (List.range a).filter p ++
        ((List.range b).filter (fun t => p (a + t))).map (fun t => a + t) := by
  rw [range_add_eq, List.filter_append, List.filter_map]
  congr 1

/-- **The escape positions of a concatenation.**  The first list's positions are
computed at the entry carry, and the second's at the carry the first leaves; the
second list's positions are shifted by the first's length. -/
theorem escapePositionsFrom_append (l r : List UInt8) (st : ClassState) :
    escapePositionsFrom (l ++ r) st =
      escapePositionsFrom l st ++
        (escapePositionsFrom r (classCarryAt l st l.length)).map
          (fun p => l.length + p) := by
  unfold escapePositionsFrom
  rw [List.length_append, filter_range_add]
  congr 1
  · apply List.filter_congr
    intro k hk
    have hklt : k < l.length := List.mem_range.mp hk
    have hbyte : (l ++ r)[k]? = l[k]? := by
      rw [List.getElem?_append]
      rw [ite_eq_left hklt]
    have hcarry : classCarryAt (l ++ r) st k = classCarryAt l st k := by
      unfold classCarryAt
      rw [List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt hklt)]
      simp
    rw [hbyte, hcarry]
  · apply congrArg (List.map (fun p => l.length + p))
    apply List.filter_congr
    intro j hj
    have hjlt : j < r.length := List.mem_range.mp hj
    have hbyte : (l ++ r)[l.length + j]? = r[j]? := by
      rw [List.getElem?_append]
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    have hcarry : classCarryAt (l ++ r) st (l.length + j) =
        classCarryAt r (classCarryAt l st l.length) j := by
      rw [classCarryAt_drop]
      congr 1
      · rw [List.drop_append, Nat.sub_self, List.drop_zero]
        simp
      · unfold classCarryAt
        rw [List.take_append, Nat.sub_self, List.take_zero, List.append_nil,
          List.take_length]
    rw [hbyte, hcarry]

/-- **The loop's escape stream, at a suffix.**  With `f` blocks left from `i`,
the stream is the suffix's positions shifted by the suffix's base. -/
theorem kEscapeGo_eq (bs : List UInt8) :
    ∀ f i, i + f = blocksOf bs.length →
      kEscapeGo bs f i =
        (escapePositionsFrom ((padded bs).drop (64 * i)) (kCarry bs i)).map
          (fun p => 64 * i + p) := by
  intro f
  induction f with
  | zero =>
      intro i hi
      have him : i = blocksOf bs.length := by omega
      subst him
      have hdrop : (padded bs).drop (64 * blocksOf bs.length) = [] :=
        List.drop_eq_nil_of_le (by rw [padded_length]; exact Nat.le_refl _)
      simp [kEscapeGo, hdrop, escapePositionsFrom]
  | succ f ih =>
      intro i hi
      have him : i < blocksOf bs.length := by omega
      have hdrop : (padded bs).drop (64 * i) =
          kBlock bs i ++ (padded bs).drop (64 * (i + 1)) := by
        calc
          (padded bs).drop (64 * i)
              = ((padded bs).drop (64 * i)).take 64 ++
                  ((padded bs).drop (64 * i)).drop 64 :=
                (List.take_append_drop 64 ((padded bs).drop (64 * i))).symm
          _ = kBlock bs i ++ (padded bs).drop (64 * (i + 1)) := by
                rw [kBlock_take bs him, List.drop_drop]
                congr 1
      rw [hdrop, escapePositionsFrom_append, kBlock_length, ← kCarry_succ bs him]
      rw [kEscapeGo, List.map_append]
      congr 1
      have hif : (i + 1) + f = blocksOf bs.length := by
        rw [Nat.add_assoc, Nat.add_comm 1 f]
        exact hi
      rw [ih (i + 1) hif]
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      dsimp only [Function.comp_apply]
      omega

/-- **The compiled escape stream is the document's.** -/
theorem kEscapePositions_eq (bs : List UInt8) :
    kEscapePositions bs = stagedEscapes bs := by
  unfold kEscapePositions stagedEscapes escapePositions
  rw [kEscapeGo_eq bs (blocksOf bs.length) 0 (by omega)]
  simp [kCarry, classCarryAt]

/-! #### The prefilter and the gate outcome -/

/-- The loop's quote lane OR, read off the same words the classifier writes. -/
def kQuoteAny (bs : List UInt8) : Bool :=
  (List.range (blocksOf bs.length)).any (fun i => decide (quoteWord bs i ≠ 0))

/-- The loop's noncharacter-byte probe, over the document's bytes. -/
def kNoncharByte (bs : List UInt8) : Bool :=
  bs.any (fun b => b = 0xB7 || b = 0xBF)

/-- The compiled prefilter. -/
def kAnyHi (bs : List UInt8) : Bool := kQuoteAny bs && kNoncharByte bs

theorem kAnyHi_eq (bs : List UInt8) : kAnyHi bs = anyHi bs := rfl

/-- The compiled staging, at the producer's own outcome shape. -/
def kStage (l : Limits) (bs : List UInt8) : Except PRefusal Staged :=
  match stageGate l bs with
  | .error r => .error r
  | .ok _ => .ok { ep := kEntryPositions bs, xp := kEscapePositions bs, hi := kAnyHi bs }

/-- **The compiled staging is the model's, for every document.**  The entry
stream, the escape stream, the prefilter and the gate outcome are the loop's. -/
theorem kStage_eq (l : Limits) (bs : List UInt8) : kStage l bs = stage l bs := by
  unfold kStage stage
  cases stageGate l bs with
  | error r => rfl
  | ok _ => rw [kEntryPositions_eq, kEscapePositions_eq, kAnyHi_eq]

/-! #### The gate order, checked adversarially -/

/-- `inputTooLong` is the first arm: a document over the caller's bound is
refused for length before either later check is consulted. -/
theorem stageGate_inputTooLong (l : Limits) (bs : List UInt8)
    (h : bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) :
    stageGate l bs =
      .error { status := statusInputTooLong, reason := 0, offset := bs.length } := by
  simp [stageGate, h]

/-- The byte-order mark is the second arm. -/
theorem stageGate_bom (l : Limits) (bs : List UInt8)
    (h1 : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (h2 : (bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
      bs[2]? = some 0xBF) = true) :
    stageGate l bs =
      .error { status := statusInvalid, reason := rByteOrderMark, offset := 0 } := by
  simp [stageGate, h1, h2]

/-- The document's UTF-8 verdict is the third arm. -/
theorem stageGate_badUtf8 (l : Limits) (bs : List UInt8)
    (h1 : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1))
    (h2 : (bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
      bs[2]? = some 0xBF) = false)
    (h3 : kUtf8Verdict bs = false) :
    stageGate l bs =
      .error { status := statusInvalid, reason := rBadUtf8, offset := bs.length } := by
  simp [stageGate, h1, h2, h3]

/-- A document that is too long, BOM-prefixed and not valid UTF-8 is refused for
length: the gate order is not symmetric, and this is the document that shows a
BOM-first or UTF-8-first order would answer differently. -/
theorem gate_order_witness :
    stageGate { maxInput := 3, maxDepth := 128, maxTokens := 1048576 }
        [0xEF, 0xBB, 0xBF, 0xFF] =
      .error { status := statusInputTooLong, reason := 0, offset := 4 } := by
  simp [stageGate]

/-- The same document, at a bound that admits it, is refused for the BOM; a
UTF-8-first order would have said `rBadUtf8`. -/
theorem gate_order_witness_bom :
    stageGate { maxInput := 4, maxDepth := 128, maxTokens := 1048576 }
        [0xEF, 0xBB, 0xBF, 0xFF] =
      .error { status := statusInvalid, reason := rByteOrderMark, offset := 0 } := by
  simp [stageGate]

/-! ### The grammar's helpers -/

/-- The four JSON whitespace bytes. -/
def isWsB (b : UInt8) : Bool :=
  b = 0x20 || b = 0x09 || b = 0x0A || b = 0x0D

/-- The byte at an index, `0` past the end: the producer reads the zero padding
there. -/
def atB (bs : List UInt8) (i : Nat) : UInt8 := bs.getD i 0

/-- The entry stream's value at an index, the document's length past the end. -/
def epAt (ep : List Nat) (n k : Nat) : Nat := ep.getD k n

/-- `i` advanced past the ASCII digits at `i`. -/
def skipDigits (p : List UInt8) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i =>
      if h : i < p.length then
        (if IsDigitB p[i] then skipDigits p f (i + 1) else i)
      else i

/-- The exponent part and the end test, from a fraction boundary. -/
def numExp (p : List UInt8) (i : Nat) : Option Nat :=
  let n := p.length
  if decide (i < n) && (decide (p.getD i 0 = 0x65) || decide (p.getD i 0 = 0x45)) then
    let i := i + 1
    let i := if decide (i < n) &&
        (decide (p.getD i 0 = 0x2B) || decide (p.getD i 0 = 0x2D)) then i + 1 else i
    if decide (i < n) && IsDigitB (p.getD i 0) then
      let i := skipDigits p (n + 1) i
      if i = n then none else some i
    else some i
  else if i = n then none else some i

/-- The number grammar's tail from `i`: the fraction, then the exponent and the
end test.  `some e` is a refusal at `e`, `none` a well-formed lexeme. -/
def numTail (p : List UInt8) (i : Nat) : Option Nat :=
  let n := p.length
  if decide (i < n) && decide (p.getD i 0 = 0x2E) then
    let i := i + 1
    if decide (i < n) && IsDigitB (p.getD i 0) then
      numExp p (skipDigits p (n + 1) i)
    else some i
  else numExp p i

/-- **The number grammar.**  `none` is a well-formed lexeme; `some e` is a
refusal at `e`, which is `num_grammar`'s `*err`. -/
def numGrammar (p : List UInt8) : Option Nat :=
  let n := p.length
  let i0 := if decide (0 < n) && decide (p.getD 0 0 = 0x2D) then 1 else 0
  if decide (i0 ≥ n) then some i0
  else
    let b0 := p.getD i0 0
    if b0 = 0x30 then numTail p (i0 + 1)
    else if IsDigitB b0 then numTail p (skipDigits p (n + 1) (i0 + 1))
    else some i0

/-- The keyword comparison: `none` when `p` is exactly `lit`, `some e` at the
first difference or at the length mismatch, which is `ne_lit`'s `*ei`. -/
def neLitErr : List UInt8 → List UInt8 → Nat → Option Nat
  | [], q, i => if q.isEmpty then none else some i
  | _ :: _, [], i => some i
  | l :: ls, b :: qs, i => if b = l then neLitErr ls qs (i + 1) else some i

/-- A non-whitespace scan from `i`, no further than `ip`. -/
def scanNonWs (bs : List UInt8) (i ip : Nat) : Nat → Nat
  | 0 => i
  | f + 1 => if i < ip && !isWsB (atB bs i) then scanNonWs bs (i + 1) ip f else i

/-- The scalar's end: the next entry if it directly follows, else the first
whitespace before it. -/
def scalarEnd (bs : List UInt8) (p ip : Nat) : Nat :=
  if ip > p && !isWsB (atB bs (ip - 1)) then ip
  else scanNonWs bs p ip (ip - p + 1)

/-- A whitespace scan from `q`, no further than `ip`. -/
def skipWsFrom (bs : List UInt8) (q ip : Nat) : Nat → Nat
  | 0 => q
  | f + 1 => if q < ip && isWsB (atB bs q) then skipWsFrom bs (q + 1) ip f else q

/-- `i` advanced past whitespace, no further than `ip`. -/
def skipWsTo (bs : List UInt8) (i ip : Nat) : Nat := skipWsFrom bs i ip (ip - i + 1)

/-- The keyword a first byte starts: its bytes, its length, and its class
(0 null, 1 true, 2 false). -/
def keywordOf (b : UInt8) : Option (List UInt8 × Nat × Nat) :=
  if b = 0x74 then some ([0x74, 0x72, 0x75, 0x65], 4, 1)
  else if b = 0x66 then some ([0x66, 0x61, 0x6C, 0x73, 0x65], 5, 2)
  else if b = 0x6E then some ([0x6E, 0x75, 0x6C, 0x6C], 4, 0)
  else none

/-- Scan back over ASCII letters, `tape_literal_of`'s word walk. -/
def backLetters (bs : List UInt8) : Nat → Nat → Nat
  | i, 0 => i
  | i, f + 1 =>
      if i > 0 then
        let c := atB bs (i - 1)
        if (0x61 ≤ c && c ≤ 0x7A) || (0x41 ≤ c && c ≤ 0x5A) then backLetters bs (i - 1) f else i
      else i

/-- The literal a `badLiteral` refusal was checking, `tape_literal_of`'s rule:
0 null, 1 true, 2 false. -/
def literalOf (bs : List UInt8) (off : Nat) : Nat :=
  if bs.length = 0 then 0
  else
    let i0 := if off ≥ bs.length then bs.length - 1 else off
    let i := backLetters bs i0 (bs.length + 1)
    if atB bs i = 0x6E then 0 else if atB bs i = 0x74 then 1 else if atB bs i = 0x66 then 2 else 0

/-! ### The body scan

`tw_body_scan`'s one pass: a surrogate's byte index and a noncharacter's, when
either was found.  A surrogate ends the scan. -/

/-- The decoded-body scan's answer. -/
structure ProducerBodyScan where
  sur : Option Nat := none
  nc : Option Nat := none
deriving DecidableEq, Repr

/-- The next byte at or above `0xED`, the body scan's candidate filter. -/
def findCand (p : List UInt8) (i : Nat) : Nat → Nat
  | 0 => i
  | f + 1 => if i < p.length && atB p i < 0xED then findCand p (i + 1) f else i

/-- `tw_body_scan` from `i`, with fuel for the index walk. -/
def bodyScanGo (p : List UInt8) : Nat → Nat → ProducerBodyScan → ProducerBodyScan
  | 0, _, acc => acc
  | f + 1, i, acc =>
      let n := p.length
      let j := findCand p i n
      if j < n then
        let c := atB p j
        if c = 0xED then
          if decide (j + 1 < n) && decide (0xA0 ≤ atB p (j + 1)) &&
              decide (atB p (j + 1) ≤ 0xBF) then
            { acc with sur := some j }
          else bodyScanGo p f (j + 3) acc
        else if c < 0xF0 then
          let acc :=
            if decide (j + 2 < n) then
              let cp := producerCp3 c (atB p (j + 1)) (atB p (j + 2))
              if (cp ≥ 0xFDD0 && cp ≤ 0xFDEF) || (cp &&& 0xFFFE) = 0xFFFE then
                if acc.nc.isSome then acc else { acc with nc := some j }
              else acc
            else acc
          bodyScanGo p f (j + 3) acc
        else if c < 0xF5 then
          let acc :=
            if decide (j + 3 < n) then
              let cp := producerCp4 c (atB p (j + 1)) (atB p (j + 2)) (atB p (j + 3))
              if 0xD800 ≤ cp && cp ≤ 0xDFFF then
                { acc with sur := some j }
              else if (cp ≥ 0xFDD0 && cp ≤ 0xFDEF) || (cp &&& 0xFFFE) = 0xFFFE then
                if acc.nc.isSome then acc else { acc with nc := some j }
              else acc
            else acc
          bodyScanGo p f (j + 4) acc
        else
          bodyScanGo p f (j + 1) acc
      else acc

/-- The scan of a whole body. -/
def bodyScan (p : List UInt8) : ProducerBodyScan := bodyScanGo p (p.length + 4) 0 {}

/-- A hexadecimal digit's value, `0` for a non-digit (the expander has already
validated the four it reads). -/
def hexv (c : UInt8) : Nat :=
  if 0x30 ≤ c && c ≤ 0x39 then c.toNat - 0x30
  else if 0x61 ≤ c && c ≤ 0x66 then c.toNat - 0x61 + 10
  else if 0x41 ≤ c && c ≤ 0x46 then c.toNat - 0x41 + 10
  else 0

/-- The four hex digits at `j`, big-endian. -/
def hex4At (body : List UInt8) (j : Nat) : Nat :=
  (hexv (atB body j) <<< 12) ||| (hexv (atB body (j + 1)) <<< 8) |||
    (hexv (atB body (j + 2)) <<< 4) ||| hexv (atB body (j + 3))

/-- The source byte that produced decoded byte `d`, `tw_source_offset`'s second
pass over the body.  A refusal is its only caller. -/
def sourceOffsetGo (body : List UInt8) (d : Nat) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | s, dec, f + 1 =>
      if s < body.length then
        if atB body s ≠ 0x5C then
          if dec = d then s else sourceOffsetGo body d (s + 1) (dec + 1) f
        else if decide (s + 5 < body.length) && decide (atB body (s + 1) = 0x75) then
          let cpv := hex4At body (s + 2)
          let width :=
            if cpv ≥ 0xD800 && cpv ≤ 0xDBFF && s + 11 < body.length &&
                atB body (s + 6) = 0x5C && atB body (s + 7) = 0x75 then 4
            else if cpv < 0x80 then 1 else if cpv < 0x800 then 2 else 3
          if dec ≤ d && d < dec + width then s
          else sourceOffsetGo body d (s + (if width = 4 then 12 else 6)) (dec + width) f
        else if dec = d then s else sourceOffsetGo body d (s + 2) (dec + 1) f
      else 0

def sourceOffset (body : List UInt8) (d : Nat) : Nat :=
  sourceOffsetGo body d 0 0 (2 * body.length + 4)

/-! ### The walk -/

/-- The walk's state: the entry cursor, the depth and its frame stack, the
current start, and the records in reverse. -/
structure WSt where
  k : Nat := 0
  sp : Nat := 0
  frame : Nat := 0
  stk : List Nat := []
  p : Nat := 0
  out : List UInt64 := []
deriving Repr

/-- The walk's labels, `tape_flat_walk.c`'s. -/
inductive Phase where
  | value | objFirst | objKey | keyBody | stringValue | expectColon
  | arrFirst | afterValue | closeObj | closeArr | accept
deriving DecidableEq, Repr

/-- One step's answer. -/
inductive WRes where
  | cont (ph : Phase) (s : WSt)
  | halt (o : POut)

/-- A refusal word, with `found` and `lit` filled from the rule the C uses. -/
def refAt (bs : List UInt8) (reason offset : Nat) : POut :=
  .refused
    { status := statusInvalid, reason := reason, offset := offset,
      found := if reason = rUnexpectedByte then (atB bs offset).toNat else 0,
      lit := if reason = rBadLiteral then literalOf bs offset else 0 }

/-- The escape positions of a body, relative to its first byte. -/
def bodyEscapes (xp : List Nat) (quote close : Nat) : List Nat :=
  (xp.filter (fun q => decide (quote + 1 ≤ q) && decide (q < close))).map
    (fun q => q - (quote + 1))

/-- One key's or string's body: validate it the way the certified walk does.
A body with no escape-list entry is delivered as its source bytes (with the
source noncharacter policy only on the guarded walk); an escaped body is decoded
by the certified expander and the decoded bytes are scanned for the surrogate
and noncharacter policies. -/
def walkBody (bs : List UInt8) (xp : List Nat) (hi : Bool) (quote close : Nat) :
    Except PRefusal Unit :=
  let pos0 := quote + 1
  let len := close - pos0
  let body := (bs.drop pos0).take len
  let ps := bodyEscapes xp quote close
  if ps.isEmpty then
    if hi then
      match (bodyScan body).nc with
      | some ncat =>
          .error { status := statusInvalid, reason := rNoncharacter, offset := pos0 + ncat }
      | none => .ok ()
    else .ok ()
  else
    match escapeDecode body ps with
    | .refused q _ =>
        let off := pos0 + q
        .error
          { status := statusInvalid,
            reason := if atB bs off < 0x20 then rControlCharacter else rBadEscape,
            offset := off }
    | .decoded bytes _ =>
        let sc := bodyScan bytes
        match sc.sur with
        | some sur =>
            .error { status := statusInvalid, reason := rUnpairedSurrogate, offset := pos0 + sur }
        | none =>
            match sc.nc with
            | some nc =>
                .error { status := statusInvalid, reason := rNoncharacter,
                         offset := pos0 + sourceOffset body nc }
            | none => .ok ()

/-- The walk's depth bound: `MAXD` is 520 and the call's limit is clamped to
it. -/
def depthLimit (l : Limits) : Nat := min l.maxDepth 520

/-- The scalar label: `step` dispatches to it so the number and keyword bodies
live in one place.  The state is destructured once, so a kernel reduction of the
walk forces each step's state a single time rather than once per field. -/
def scalarStep (bs : List UInt8) (ep : List Nat) (n : Nat) : WSt → WRes
  | ⟨k, sp, frame, stk, p, out⟩ =>
      let ip := epAt ep n k
      let ee := scalarEnd bs p ip
      let body := (bs.drop p).take (ee - p)
      let c0 := atB bs p
      if c0 = 0x2D || IsDigitB c0 then
        match numGrammar body with
        | some ei => .halt (refAt bs rBadNumber (p + ei))
        | none =>
            let st : WSt := ⟨k, sp, frame, stk, p, recWord 9 p ee :: out⟩
            if ee < ip then
              let q := skipWsTo bs ee ip
              if q < ip then .halt (refAt bs rUnexpectedByte q) else .cont .afterValue st
            else .cont .afterValue st
      else
        match keywordOf c0 with
        | none => .halt (refAt bs rUnexpectedByte p)
        | some (lit, ln, cls) =>
            match neLitErr body lit 0 with
            | some ei => .halt (refAt bs rBadLiteral (p + ei))
            | none =>
                let tag := if cls = 1 then 7 else if cls = 2 then 8 else 6
                let st : WSt := ⟨k, sp, frame, stk, p, recWord tag p (p + ln) :: out⟩
                if ee < ip then
                  let q := skipWsTo bs ee ip
                  if q < ip then .halt (refAt bs rUnexpectedByte q)
                  else .cont .afterValue st
                else .cont .afterValue st

/-- One step of the grammar. -/
def step (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    Phase → WSt → WRes
  | .value, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      let c := atB bs p
      if c = 0x7B then
        if sp ≥ depthLimit l then
          .halt (.refused { status := statusDepthExceeded, reason := 0, offset := p })
        else
          .cont .objFirst
            ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), p,
             recWord 2 p (p + 1) :: out⟩
      else if c = 0x5B then
        if sp ≥ depthLimit l then
          .halt (.refused { status := statusDepthExceeded, reason := 0, offset := p })
        else
          .cont .arrFirst
            ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), p,
             recWord 0 p (p + 1) :: out⟩
      else if c = 0x22 then .cont .stringValue ⟨k + 1, sp, frame, stk, p, out⟩
      else scalarStep bs ep n ⟨k + 1, sp, frame, stk, p, out⟩
  | .objFirst, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p = 0x7D then
        .cont .closeObj ⟨k + 1, sp, frame, stk, p, recWord 3 p (p + 1) :: out⟩
      else if atB bs p ≠ 0x22 then .halt (refAt bs rUnexpectedByte p)
      else .cont .keyBody ⟨k + 1, sp, frame, stk, p, out⟩
  | .objKey, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p ≠ 0x22 then .halt (refAt bs rUnexpectedByte p)
      else .cont .keyBody ⟨k + 1, sp, frame, stk, p, out⟩
  | .keyBody, ⟨k, sp, frame, stk, p, out⟩ =>
      let close := epAt ep n k
      if close ≥ n then
        .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p })
      else
        match walkBody bs xp hi p close with
        | .error r => .halt (.refused r)
        | .ok () =>
            .cont .expectColon ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩
  | .stringValue, ⟨k, sp, frame, stk, p, out⟩ =>
      let close := epAt ep n k
      if close ≥ n then
        .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p })
      else
        match walkBody bs xp hi p close with
        | .error r => .halt (.refused r)
        | .ok () =>
            .cont .afterValue ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩
  | .expectColon, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p ≠ 0x3A then .halt (refAt bs rExpectedColon p)
      else .cont .value ⟨k + 1, sp, frame, stk, p, recWord 5 p (p + 1) :: out⟩
  | .arrFirst, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p = 0x5D then
        .cont .closeArr ⟨k + 1, sp, frame, stk, p, recWord 1 p (p + 1) :: out⟩
      else .cont .value ⟨k, sp, frame, stk, p, out⟩
  | .afterValue, ⟨k, sp, frame, stk, _, out⟩ =>
      if sp = 0 then
        let next := epAt ep n k
        if next < n then .halt (refAt bs rTrailingData next)
        else .halt (.ok out.reverse)
      else
        let p := epAt ep n k
        if frame = 0 then
          if atB bs p = 0x7D then
            .cont .closeObj ⟨k + 1, sp, frame, stk, p, recWord 3 p (p + 1) :: out⟩
          else if atB bs p ≠ 0x2C then .halt (refAt bs rExpectedComma p)
          else .cont .objKey ⟨k + 1, sp, frame, stk, p, recWord 4 p (p + 1) :: out⟩
        else
          if atB bs p = 0x5D then
            .cont .closeArr ⟨k + 1, sp, frame, stk, p, recWord 1 p (p + 1) :: out⟩
          else if atB bs p ≠ 0x2C then .halt (refAt bs rExpectedComma p)
          else .cont .value ⟨k + 1, sp, frame, stk, p, recWord 4 p (p + 1) :: out⟩
  | .closeObj, ⟨k, sp, frame, stk, p, out⟩ =>
      if sp = 0 then .cont .afterValue ⟨k, 0, frame, stk, p, out⟩
      else .cont .afterValue ⟨k, sp - 1, stk.headD 0, stk.tail, p, out⟩
  | .closeArr, ⟨k, sp, frame, stk, p, out⟩ =>
      if sp = 0 then .cont .afterValue ⟨k, 0, frame, stk, p, out⟩
      else .cont .afterValue ⟨k, sp - 1, stk.headD 0, stk.tail, p, out⟩
  | .accept, s => .halt (.ok s.out.reverse)

def walkGo (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    Nat → Phase → WSt → POut
  | 0, _, _ => .refused { status := statusInvalid, reason := 0, offset := 0 }
  | f + 1, ph, s =>
      let r :=
        match ph with
        | .accept => WRes.halt (.ok s.out.reverse)
        | _ => step l bs ep xp hi n ph s
      match r with
      | .cont ph' s' => walkGo l bs ep xp hi n f ph' s'
      | .halt o => o

/-- **The walk's fuel.**  A consumed entry is one step; a container's close is a
further step, at most one per entry that opened it; the halt is the last.
`2 * |ep| + 1` is that accounting — `|ep|` consuming steps, at most
`opens + closes ≤ |ep|` non-consuming ones, and the halt.  Accepted runs need at
most `2 * |ep|` steps, so the `+ 1` is the refused all-opens case: `[[[[[`
(five entries) needs eleven steps and returns its own refusal word rather than
the out-of-fuel fallback.  The previous `|ep| + 8` ran out on accepted documents
once they reached nine entries; `[[[[1]]]]` is the smallest, at eighteen steps,
while `[1,2,3,4]` is also nine entries and needs twelve, so the failure is not a
property of the count alone.  The pins below include the smallest accepted
instances and the all-opens refusal as regressions. -/
def walkRun (l : Limits) (bs : List UInt8) (st : Staged) : POut :=
  walkGo l bs st.ep st.xp st.hi bs.length (2 * st.ep.length + 1) .value {}

/-- **The producer.**  The staging gates, then the walk over the staged stream. -/
def producer (l : Limits) (bs : List UInt8) : POut :=
  match stage l bs with
  | .error r => .refused r
  | .ok st => walkRun l bs st

/-- The producer's header word for an outcome. -/
def producerHead : POut → PRefusal
  | .ok ws => { status := statusOk, reason := 0, offset := 0, count := ws.length }
  | .refused r => r

/-! ### The native tape's token view

`parseBytesNativeTape` returns a packed buffer whose header names a record
count and whose tail is one little-endian word per record.  The record's own
algebra is `TapePacked`'s; the producer writes the same word with `recWord`.
The statements below say that a packed buffer holding the walk's records decodes
through `NativeTape.token` to those records' tokens and that its extent is
exactly `16 + 8 * count`.  `NativeWords` is an **open premise**: no inhabitant
is constructed here, and it is not linked to `parseBytesNativeTape`'s allocated
object.  The kind bound is a property of the decoder (an unknown tag decodes to
`null`), not of the format; the spans are not tied to the input. -/

/-- The entry's `recordToken` is the record module's `tokenOf`. -/
theorem recordToken_eq_tokenOf (w : UInt64) :
    recordToken w = tokenOf w := rfl

/-- **The decoder's kind range.**  Every 64-bit word decodes to a token whose
kind is one of the reference grammar's eleven (six punctuation kinds, three
literals, the number and the string).  This is the decoder's image for an
*arbitrary* word — tags 11–15 fall to `null` — not a format constraint on the
producer's records.  The corresponding property of the walk's own words (that
`step` emits tags in 0..10) is the open claim here, not this theorem. -/
theorem recordToken_tag_le (w : UInt64) : (recordToken w).tag ≤ 10 := by
  rw [recordToken_eq_tokenOf]
  unfold tokenOf tokenOfKind
  split <;> simp [Token.tag]

/-- A packed tape's words, named: the count, the extent `16 + 8 * count`, and
the record at every counted offset.  This is an **open premise**, an assumed
buffer shape with no provenance claim: nothing here constructs an inhabitant,
derives the extent from a decode, or relates the buffer to
`parseBytesNativeTape`'s allocation. -/
structure NativeWords (t : NativeTape) (ws : List UInt64) : Prop where
  /-- The header's count is the record list's length. -/
  count_eq : t.count = ws.length
  /-- Assumed, not derived: the object's bytes are the header and the records.
  Nothing here relates `t` to `decodeNativeOut` or `parseBytesNativeTape`'s
  allocation; the predicate is a buffer-shape premise. -/
  extent : t.buffer.size = 16 + 8 * t.count
  /-- Record `i` is the `i`-th word. -/
  words_eq : ∀ (i : Nat) (h : i < ws.length), t.word i = ws[i]'h

/-- **The token view.**  A packed tape whose records are `ws` exposes exactly
`ws` decoded by `recordToken`, in document order. -/
theorem NativeWords.tokens_eq {t : NativeTape} {ws : List UInt64}
    (h : NativeWords t ws) : t.tokens = ws.map recordToken := by
  unfold NativeTape.tokens
  apply List.ext_getElem
  · simp [h.count_eq]
  · intro i hi₁ hi₂
    have hi : i < ws.length := by simpa [h.count_eq, List.length_range] using hi₁
    simp only [List.getElem_map, List.getElem_range]
    rw [NativeTape.token, h.words_eq i hi]

/-- The extent is `recordOffset` of the count: the records are the object's
tail. -/
theorem NativeWords.extent_eq {t : NativeTape} {ws : List UInt64}
    (h : NativeWords t ws) : t.buffer.size = recordOffset t.count := by
  unfold recordOffset
  rw [h.extent]

/-- **Successful writes decode through the native token view.**  The tape's
tokens are the records' tokens; the record count is the token count; the buffer
is exactly the header followed by the records.  The kind clause is the
decoder's range fact (`recordToken_tag_le`), vacuous as a format statement, and
the spans are not tied to the input here; extent and record count are the
substantive content. -/
theorem NativeWords.decode {t : NativeTape} {ws : List UInt64}
    (h : NativeWords t ws) :
    t.tokens = ws.map recordToken ∧ t.buffer.size = recordOffset t.count ∧
      t.tokens.length = t.count ∧ ∀ tok ∈ t.tokens, tok.tag ≤ 10 := by
  refine ⟨h.tokens_eq, h.extent_eq, ?_, ?_⟩
  · rw [h.tokens_eq, List.length_map, h.count_eq]
  · intro tok htok
    rw [h.tokens_eq, List.mem_map] at htok
    obtain ⟨w, -, rfl⟩ := htok
    exact recordToken_tag_le w

/-! ### The walk's fuel

`walkRun` gives the walk `2 * |ep| + 1` steps.  The bound is not a budget the
walk could exceed: the rank below drops on every non-halting transition, and the
start's rank is `2 * |ep|`, so the `+ 1` is the halting call.  The three
non-consuming phases carry a weight of one, which is what makes the
value/first-element alternation of an opening array drop the rank. -/

/-- The non-consuming phases' weight: `arrFirst` tests its first entry without
consuming it, and the two close phases turn the stack without reading an entry.
Every other phase consumes (or halts). -/
def fuelRank : Phase → Nat
  | .arrFirst | .closeObj | .closeArr => 1
  | _ => 0

/-- The entry value past the stream's end is the document's length. -/
theorem epAt_of_le {ep : List Nat} {n k : Nat} (h : ep.length ≤ k) :
    epAt ep n k = n := by
  unfold epAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h]
  rfl

/-- The byte past the document is the zero padding the producer reads. -/
theorem atB_of_le {bs : List UInt8} {i : Nat} (h : bs.length ≤ i) :
    atB bs i = 0 := by
  unfold atB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h]
  rfl

/-- The out-of-fuel outcome: exactly the word `walkGo` returns at fuel zero. -/
def fuelFallback : POut :=
  .refused { status := statusInvalid, reason := 0, offset := 0,
             found := 0, lit := 0, count := 0 }

/-- **A step is a rank decrease.**  From a state whose cursor is inside the
stream, every non-halting transition drops `2 * (|ep| - k) + fuelRank` by at
least one: a consuming step drops two (three when it leaves `value`), an
opening array turns `value` into `arrFirst` for a single entry's drop, a close
drops the phase's weight or the stack, and `arrFirst`'s first-element switch
drops its weight. -/
theorem step_rank (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) (ph : Phase) (s : WSt) (ph' : Phase) (s' : WSt)
    (hk : s.k ≤ ep.length) (hn : bs.length ≤ n)
    (h : step l bs ep xp hi n ph s = .cont ph' s') :
    2 * (ep.length - s'.k) + fuelRank ph' + 1 ≤
      2 * (ep.length - s.k) + fuelRank ph := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  have hk' : k ≤ ep.length := hk
  by_cases hkm : k < ep.length
  · cases ph <;>
      simp only [step, scalarStep] at h <;>
      (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
      (try (cases h)) <;>
      simp only [fuelRank, WSt.k] at * <;>
      omega
  · have hk_eq : k = ep.length := by omega
    subst k
    cases ph <;>
      simp only [epAt_of_le (Nat.le_refl _), atB_of_le hn, step, scalarStep,
        walkBody, refAt, keywordOf, isWsB, IsDigitB, depthLimit] at h <;>
      (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
      (try (cases h)) <;>
      simp only [fuelRank] at * <;>
      (try omega) <;> (try simp_all)

/-- A non-halting step keeps the cursor inside the stream. -/
theorem step_k_le (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n : Nat) (ph : Phase) (s : WSt) (ph' : Phase) (s' : WSt)
    (hk : s.k ≤ ep.length) (hn : bs.length ≤ n)
    (h : step l bs ep xp hi n ph s = .cont ph' s') : s'.k ≤ ep.length := by
  rcases s with ⟨k, sp, frame, stk, p, out⟩
  have hk' : k ≤ ep.length := hk
  by_cases hkm : k < ep.length
  · cases ph <;>
      simp only [step, scalarStep] at h <;>
      (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
      (try (cases h)) <;>
      simp only [WSt.k] at * <;>
      omega
  · have hk_eq : k = ep.length := by omega
    subst k
    cases ph <;>
      simp only [epAt_of_le (Nat.le_refl _), atB_of_le hn, step, scalarStep,
        walkBody, refAt, keywordOf, isWsB, IsDigitB, depthLimit] at h <;>
      (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;> (try (split at h)) <;>
      (try (cases h)) <;>
      (try omega) <;> (try simp_all)


/-- **The one open fuel obligation, exactly stated.**  The rank lemmas above
prove that a run starting at rank `2 * |ep|` is bounded by `2 * |ep| + 1` steps:
`step_rank` drops `2 * (|ep| - k) + fuelRank` by at least one on every
non-halting transition, and `step_k_le` keeps the cursor inside the stream.
What is not closed here is the last separation: a leaving `step` must not return
the fuel's word.  Its refusals carry status 3 or a nonzero reason and count
zero, and the fuel word is status 1 with reason zero, but the key/string body
branch's error word is a `walkBody` result, and case-splitting that transcription
to read its count is not done in this module.  This predicate is that exact
assumption, with the real fuel-0 word (count 0), not a renamed hypothesis. -/
def FuelSufficient (l : Limits) (bs : List UInt8) (st : Staged) : Prop :=
  walkRun l bs st ≠ fuelFallback

/-- **The boundary the reference tape's tokens need.**  The staged stream is
the reference parse's token sequence: on every document the reference accepts,
its tokens are the records the walk writes, decoded by `recordToken`.  This is
the staging-to-grammar link `JsonTapeValidate`'s body sentence and
`JsonTapeSegment`'s span transfer do not supply; it is stated exactly and taken
as the theorem's hypothesis.  Its only real instance above is the fixture (`#guard`): on the
sixteen minimized documents the reference refuses, so they exercise the
refusal rows, not this implication. -/
def StagedTokensRefine (l : Limits) (bs : List UInt8) (ws : List UInt64) : Prop :=
  ∀ t, parseBytes l (ByteString.literal bs) = .ok t → t.tokens = ws.map recordToken

/-- **The producer theorem.**  From the staged run's success, the producer's
outcome is that success; the native tape holding its records (`NativeWords`)
decodes through `NativeTape.token` to the reference parser's tokens, its buffer
is exactly the header and the records, and every decoded kind is one of the
grammar's eleven.  It consumes `NativeWords.decode` (the token view, extent and
kinds) and the reference-side boundary `StagedTokensRefine`; the run's outcome
is in the conclusion, not assumed away. -/
theorem producer_native_refinement (l : Limits) (bs : List UInt8) (st : Staged)
    (ws : List UInt64) (t : NativeTape) (rt : Tape)
    (hstage : stage l bs = .ok st)
    (hprod : walkRun l bs st = .ok ws)
    (hnat : NativeWords t ws)
    (href : parseBytes l (ByteString.literal bs) = .ok rt)
    (halign : StagedTokensRefine l bs ws) :
    producer l bs = .ok ws ∧ t.tokens = rt.tokens ∧
      t.buffer.size = recordOffset t.count ∧
      t.tokens.length = t.count ∧ ∀ tok ∈ t.tokens, tok.tag ≤ 10 := by
  have hrun : producer l bs = .ok ws := by
    unfold producer
    rw [hstage]
    exact hprod
  have hview := hnat.decode
  refine ⟨hrun, ?_, hview.2.1, hview.2.2.1, hview.2.2.2⟩
  rw [hview.1, halign rt href]

/-! ### The reference observation

`parseBytes` does not reduce in the kernel, so the reference side is evaluated
by the compiler at elaboration (`#guard` below) and these definitions are the
names the theorems read that observation through. -/

/-- The reference parser's tape, or its error. -/
def referenceTape (l : Limits) (bs : Bytes) : Option Tape :=
  match parseBytes l bs with
  | .ok t => some t
  | .error _ => none

/-- The reference parser's outcome, at the ABI's observation: the token list it
produced, or its error. -/
def referenceOutcome (l : Limits) (bs : Bytes) : Except ParseError (List Token) :=
  match parseBytes l bs with
  | .ok t => .ok t.tokens
  | .error e => .error e

/-- The entry's observation on the model's outcome: on an acceptance the
producer's records, on a refusal the reference parser's error — which is what
`decodeNativeOut` returns, since the producer decides refusal and the reference
supplies the word. -/
def entryOutcome (l : Limits) (bs : Bytes) : Except ParseError (List UInt64) :=
  match producer l bs.data.toList with
  | .ok ws => .ok ws
  | .refused r =>
      match parseBytes l bs with
      | .ok _ =>
          .error (producerRefusal r.status r.reason r.offset.toUInt64
            (UInt8.ofNat r.found) r.lit)
      | .error e => .error e

/-! ### The fixture -/

/-- The pinned document, `probes/bench/native-tape/fixture.json`. -/
def fixtureBytes : List UInt8 :=
  [   0x7B, 0x22, 0x6B, 0x22, 0x3A, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37,
   0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39,
   0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30, 0x31,
   0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30, 0x31, 0x32, 0x33,
   0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
   0x36, 0x37, 0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37,
   0x38, 0x39, 0x30, 0x2C, 0x22, 0x73, 0x22, 0x3A, 0x22, 0xC3, 0xA9, 0x22,
   0x2C, 0x22, 0x71, 0x22, 0x3A, 0x22, 0x61, 0x5C, 0x75, 0x30, 0x30, 0x65,
   0x39, 0x5C, 0x6E, 0x22, 0x2C, 0x22, 0x65, 0x22, 0x3A, 0x6E, 0x75, 0x6C,
   0x6C, 0x2C, 0x22, 0x74, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D,]

/-- The fixture as the parser's carrier. -/
def fixture : Bytes := ByteString.literal fixtureBytes

-- The pins below are the capture's words; the `#guard`s check the model and
-- the reference against them.

/-- The staged entry positions, from `capture.sh`. -/
def fixtureEp : List Nat :=
  [0, 1, 3, 4, 5, 75, 76, 78, 79, 80, 83, 84, 85, 87, 88, 89, 99, 100, 101,
   103, 104, 105, 109, 110, 112, 113, 114, 118]

/-- The staged escape positions, from `capture.sh`. -/
def fixtureXp : List Nat := [91, 97]

/-- The producer's records on the fixture, from `capture.sh`. -/
def fixtureWords : List UInt64 :=
  [0x0000000400000002, 0x000000100000001a, 0x0000001400000045,
   0x0000012c00000059, 0x00000130000004b4, 0x0000013c000004ca,
   0x00000140000004f5, 0x000001500000050a, 0x0000015400000544,
   0x000001600000055a, 0x0000016400000585, 0x000001900000059a,
   0x0000019400000644, 0x000001a00000065a, 0x000001a400000685,
   0x000001b400000696, 0x000001b8000006d4, 0x000001c4000006ea,
   0x000001c800000715, 0x000001d800000727, 0x000001dc00000763]

/-! ### The sixteen minimized refusal documents

`probes/bench/native-tape-errors/`, the documents `docs/json-native-tape-pipeline.md`
records.  The producer's words are the capture's; the entry's observation is the
reference's by the replay, which the theorem below states. -/

def refusalDocs : List (List UInt8) :=
  [[0x22, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A, 0x22],
   [0x22, 0x5C, 0x75, 0x31, 0x32, 0x22],
   [0x6E, 0x75, 0x6C],
   [0x6E, 0x75, 0x6C, 0x6C, 0x00],
   [0x22, 0x61, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22],
   [0x31, 0x2E],
   [0x30, 0x78, 0x31, 0x30],
   [0x30, 0x31],
   [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x20, 0x22, 0x62, 0x22, 0x3A, 0x32, 0x7D],
   [0x5B, 0x31, 0x20, 0x32, 0x5D],
   [0x22, 0x5C, 0x6E, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22],
   [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30],
   [0x22, 0xE3],
   [0x22, 0xFF, 0x22],
   [0xC8],
   [0x30, 0x31, 0xC8]]

/-- The producer's refusal words on `refusalDocs`, from `capture.sh`. -/
def refusalPins : List PRefusal :=
  [ { status := 1, reason := 6, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 6, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 3, offset := 3, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 3, offset := 4, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 9, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 4, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 4, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 4, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 12, offset := 7, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 12, offset := 3, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 8, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 1, offset := 0, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 3, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 3, found := 0, lit := 0, count := 0 } ]

/-! ### Model against capture -/

-- The staging pins: the model's staged stream is the producer's.
#guard (match stage Limits.default fixtureBytes with
  | .ok s => decide (s.ep = fixtureEp ∧ s.xp = fixtureXp ∧ s.hi = false)
  | .error _ => false)

-- The fuel bound's regressions: the first accepted documents the old
-- `|ep| + 8` could not finish.  `[[[[1]]]]` is the smallest (nine entries,
-- eighteen steps); the empty-array ladders and the mixed case follow it.
#guard (match producer Limits.default
  [0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D] with
  | .ok _ => true | .refused _ => false)
#guard (match producer Limits.default
  [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] with
  | .ok _ => true | .refused _ => false)
#guard (match producer Limits.default
  [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] with
  | .ok _ => true | .refused _ => false)
#guard (match producer Limits.default
  [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B,
    0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] with
  | .ok _ => true | .refused _ => false)
#guard (match producer Limits.default
  [0x5B, 0x5B, 0x5B, 0x5B, 0x5D, 0x5D, 0x2C, 0x5B, 0x5D, 0x5D, 0x5D] with
  | .ok _ => true | .refused _ => false)

-- The tight case is a refusal, not an acceptance: an all-opens run needs
-- `2E + 1` steps and returns its own refusal word only at that bound (at `2E`
-- the walk falls back to reason zero).
#guard (match producer Limits.default
  [0x5B, 0x5B, 0x5B, 0x5B, 0x5B] with
  | .refused r => r.reason != 0
  | .ok _ => false)
#guard (match producer Limits.default
  [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] with
  | .refused r => r.reason != 0
  | .ok _ => false)

-- The gate's first call is `klStage`, not the accumulator alone: at a whole
-- block count a dead-lead final byte is `klStage`'s own rejection, which the
-- bare accumulator does not see.
#guard (klStage (List.replicate 63 0x00 ++ [0xC0]) 64 true = 1)
#guard ((klAll true (List.replicate 63 0x00 ++ [0xC0])).all
  (fun x => decide (x = 0x00)) = true)
#guard (kUtf8Verdict (List.replicate 63 0x00 ++ [0xC0]) = false)

-- The record pins: the model's words are the producer's.
#guard decide (producer Limits.default fixtureBytes = .ok fixtureWords)

-- The refusal pins: the model's words are the producer's on all sixteen.
#guard decide (refusalDocs.map (fun d => producerHead (producer Limits.default d)) = refusalPins)

-- The reference pins, evaluated by the compiler: `parseBytes` does not reduce.
#guard (match parseBytes Limits.default fixture with
  | .ok t => decide (t.tokens = fixtureWords.map recordToken)
  | .error _ => false)

#guard (refusalDocs.all (fun d =>
  match parseBytes Limits.default (ByteString.literal d) with
  | .error _ => true
  | .ok _ => false))

-- The entry's rows on the sixteen: the reference's error, as `decodeNativeOut`
-- returns it.
#guard (refusalDocs.all (fun d => match entryOutcome Limits.default (ByteString.literal d) with
  | .error _ => true
  | .ok _ => false))

/-! ### The theorems -/

/-- **The staging is the producer's.**  The model's staged stream on the fixture
is the entry and escape stream `capture.sh` read out of `tape_flat.c`. -/
theorem fixture_staging :
    (match stage Limits.default fixtureBytes with
     | .ok s => (s.ep, s.xp, s.hi)
     | .error _ => ([], [], true)) = (fixtureEp, fixtureXp, false) := by
  decide

/-- **The records are the producer's.**  The model's outcome on the fixture is
the acceptance and the twenty-one record words the producer wrote. -/
theorem fixture_producer :
    producer Limits.default fixtureBytes = .ok fixtureWords := by
  decide

/-- **The records decode to the reference's tokens.**  This is the steps
theorem: from the pinned fixture through the model's staging and grammar, the
record stream is the reference parser's token list.  The reference side is the
`#guard` above, `parseBytes`'s compiled evaluation; this theorem proves the
producer side. -/
theorem fixture_steps (_h : referenceOutcome Limits.default fixture =
    .ok (fixtureWords.map recordToken)) :
    (match producer Limits.default fixtureBytes with
     | .ok ws => some (ws.map recordToken)
     | .refused _ => none) = some (fixtureWords.map recordToken) := by
  rw [fixture_producer]

/-- **The refinement to `parseBytes` and `decodeTape` on the fixture.**  Given
the reference parser's observation — the tape the `#guard` above pins — the
producer's records decode to that tape's tokens, and the meaning read back from
the packed tape is the meaning read back from the reference tape. -/
theorem fixture_refinement (t : Tape)
    (h : referenceTape Limits.default fixture = some t)
    (hin : t.input = fixture)
    (ht : t.tokens = fixtureWords.map recordToken) :
    producer Limits.default fixtureBytes = .ok fixtureWords ∧
      decodeTape ⟨fixture, fixtureWords.map recordToken⟩ = decodeTape t := by
  refine ⟨fixture_producer, ?_⟩
  cases t with
  | mk inp toks =>
    simp only at hin ht
    subst hin
    subst ht
    rfl

/-- The producer refused a document exactly when the model's outcome is a
refusal. -/
def producerRefused (d : List UInt8) : Bool :=
  match producer Limits.default d with
  | .ok _ => false
  | .refused _ => true

/-- **The model refuses all sixteen.**  The compiled decision over the pinned
set. -/
theorem refusal_all : refusalDocs.all producerRefused = true := by
  decide

/-- **The model's refusal rows are the producer's.**  Status, reason, offset,
`found` and `lit` on all sixteen are the words `capture.sh` read out of the
producer. -/
theorem refusal_pins :
    refusalDocs.map (fun d => producerHead (producer Limits.default d)) = refusalPins := by
  decide

/-- A member of the pinned set is refused by the model. -/
theorem refusal_refused (d : List UInt8) (hd : d ∈ refusalDocs) :
    ∃ r, producer Limits.default d = .refused r := by
  have h := (List.all_eq_true.mp refusal_all) d hd
  unfold producerRefused at h
  cases hp : producer Limits.default d with
  | ok ws => rw [hp] at h; exact absurd h (by simp)
  | refused r => exact ⟨r, rfl⟩

/-- The entry's error on a refused document is the reference parser's error: the
producer decides the refusal and `decodeNativeOut` supplies the reference's
word, which is `entryOutcome`'s second branch. -/
theorem entry_error_is_reference (d : List UInt8) (r : PRefusal)
    (hrej : producer Limits.default d = .refused r) (e : ParseError)
    (href : parseBytes Limits.default (ByteString.literal d) = .error e) :
    entryOutcome Limits.default (ByteString.literal d) = .error e := by
  unfold entryOutcome
  have hd : (ByteString.literal d).data.toList = d := rfl
  rw [hd, hrej, href]

/-- **The refusal rows are the reference's, on all sixteen documents.**  The
model's refusal word is the producer's (`refusal_pins`), and wherever the
reference parser refuses one of the pinned documents — the `#guard` above
shows it does on every one — the entry's observation is that same error. -/
theorem refusal_rows :
    ∀ d ∈ refusalDocs, ∀ e : ParseError,
      parseBytes Limits.default (ByteString.literal d) = .error e →
      entryOutcome Limits.default (ByteString.literal d) = .error e := by
  intro d hd e he
  obtain ⟨r, hr⟩ := refusal_refused d hd
  exact entry_error_is_reference d r hr e he

/-- The fixture's record stream is not empty: twenty-one records, one per
reference token. -/
theorem fixture_record_count : fixtureWords.length = 21 := by
  decide

/-- The refused set is the sixteen minimized documents. -/
theorem refusal_set_size : refusalDocs.length = 16 := by
  decide

/-- Decoding the packed records yields the same number of tokens, so the
refinement's left side is a real token list and not the empty one. -/
theorem fixture_decoded_count : (fixtureWords.map recordToken).length = 21 := by
  decide

#print axioms fixture_staging
#print axioms fixture_producer
#print axioms fixture_steps
#print axioms fixture_refinement
#print axioms refusal_all
#print axioms refusal_pins
#print axioms refusal_refused
#print axioms entry_error_is_reference
#print axioms refusal_rows
#print axioms fixture_record_count
#print axioms refusal_set_size
#print axioms fixture_decoded_count

-- The walk's universal statements: the rank decrease and cursor bound, the
-- native token view, and the producer theorem.
#print axioms step_rank
#print axioms step_k_le
#print axioms recordToken_tag_le
#print axioms NativeWords.decode
#print axioms producer_native_refinement

-- The universal staging pins: the compiled loop's words, streams and result.
#print axioms kEntryWords_eq
#print axioms kEntryPositions_eq
#print axioms kEscapePositions_eq
#print axioms kAnyHi_eq
#print axioms kStage_eq
#print axioms gate_order_witness
#print axioms gate_order_witness_bom

end LeanLLVM.Refinement

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement

/-! ### The producer's agreement with the reference

The entry-side predicates that `NativeEntry` assembles: the staging gate's
refusals, the walk's decision and the staged records.  They live below the
producer model so that both `JsonTapeOutcome` and `NativeEntry` can name them
without an import cycle. -/

/-- The walk's decision is the reference's on every document the gate staged. -/
def WalkDecidesLikeReference (l : Limits) : Prop :=
  ∀ (bs : List UInt8) (st : Staged), stage l bs = .ok st →
    ((∃ ws : List UInt64, walkRun l bs st = .ok ws) ↔
      (∃ t : Tape, parseBytes l (ByteString.literal bs) = .ok t))

/-- The staged records decode to the reference's tokens, for the words a
successful producer outcome returned. -/
def StagedTokensAgree (l : Limits) : Prop :=
  ∀ (bs : List UInt8) (ws : List UInt64),
    producer l bs = .ok ws → StagedTokensRefine l bs ws

/-- Every refusal the producer model constructs carries a non-zero status, so
`decodeNativeOut` takes its replay branch on it.  This is a property of the
staging gate's and the walk's refusal constructors, not of the reference.
`JsonTapeOutcome.modelRefusalStatus` proves it for every limit. -/
def ModelRefusalStatus (l : Limits) : Prop :=
  ∀ (bs : List UInt8) (r : PRefusal), producer l bs = .refused r → r.status ≠ 0

end LeanLLVM.JSON.Refinement
