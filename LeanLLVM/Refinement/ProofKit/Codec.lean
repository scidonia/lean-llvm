/-
The record codec both packed producers use.

A record is a tag followed by two offsets, each field a fixed width and stored
least significant first.  `Codec` is the two widths; everything else is a
projection, an encoding, or a law about them:

* `tag`, `start`, `stop` project a word onto its three fields;
* `record` encodes the three fields back into one word;
* `width` is the word width the record occupies, `tagWidth + 2 * spanWidth`;
* `extent` is the same record written as `tag + tagMod * (start + spanMod * stop)`,
  the form `record_eq_extent` proves equal to the stored field layout.

The laws are the ones an instance needs and nothing more.  `tag_record`,
`start_record` and `stop_record` are the projections on an encoded record;
`record_roundtrip` composes them; `tag_injective` and `record_injective` say the
encoding is injective on fields that fit; `Fits` is that fit, and
`fits_record`/`record_lt_two_pow_width` are the buffer-extent result: a fitting
record is strictly below `2 ^ width`.  The extent is a lemma derived from the
fit, not a field a caller must supply when building an instance.
-/
set_option autoImplicit false

namespace LeanLLVM.Refinement.ProofKit

/-- The widths of a record: a tag, then a start offset, then a stop offset. -/
structure Codec where
  tagWidth : Nat
  spanWidth : Nat
deriving DecidableEq, Repr

namespace Codec

/-- The number of distinct tags. -/
def tagMod (c : Codec) : Nat := 2 ^ c.tagWidth

/-- The number of distinct offsets in each span field. -/
def spanMod (c : Codec) : Nat := 2 ^ c.spanWidth

/-- The record's tag field. -/
def tag (c : Codec) (w : Nat) : Nat := w % c.tagMod

/-- The record's start field. -/
def start (c : Codec) (w : Nat) : Nat := w / c.tagMod % c.spanMod

/-- The record's stop field. -/
def stop (c : Codec) (w : Nat) : Nat := w / (c.tagMod * c.spanMod) % c.spanMod

/-- Encode a tag and two offsets as one record.  The fields are disjoint, so the
additions never carry into one another while the values fit. -/
def record (c : Codec) (tag start stop : Nat) : Nat :=
  tag + start * c.tagMod + stop * (c.tagMod * c.spanMod)

/-- The word width a record occupies. -/
def width (c : Codec) : Nat := c.tagWidth + 2 * c.spanWidth

/-- The record written as a tag over one span-scaled sum. -/
def extent (c : Codec) (tag start stop : Nat) : Nat :=
  tag + c.tagMod * (start + c.spanMod * stop)

/-- The largest offset a span field holds. -/
def spanBound (c : Codec) : Nat := c.spanMod - 1

/-- A span fits when both offsets are below the span field's bound. -/
def Fits (c : Codec) (start stop : Nat) : Prop :=
  start < c.spanMod ∧ stop < c.spanMod

theorem tagMod_pos (c : Codec) : 0 < c.tagMod := by
  unfold tagMod
  exact Nat.pow_pos (n := c.tagWidth) (by decide : 0 < 2)

theorem spanMod_pos (c : Codec) : 0 < c.spanMod := by
  unfold spanMod
  exact Nat.pow_pos (n := c.spanWidth) (by decide : 0 < 2)

theorem two_pow_width (c : Codec) :
    2 ^ c.width = c.tagMod * c.spanMod * c.spanMod := by
  unfold width tagMod spanMod
  rw [show c.tagWidth + 2 * c.spanWidth = c.tagWidth + c.spanWidth + c.spanWidth
    from by omega]
  rw [Nat.pow_add, Nat.pow_add]

/-- The buffer-extent formula: the field layout is the tag over one span-scaled
sum. -/
theorem record_eq_extent (c : Codec) (tag start stop : Nat) :
    c.record tag start stop = c.extent tag start stop := by
  unfold record extent
  rw [Nat.mul_add]
  ac_rfl

theorem spanBound_lt (c : Codec) : c.spanBound < c.spanMod := by
  unfold spanBound
  exact Nat.sub_lt c.spanMod_pos (by decide)

theorem le_spanBound_iff (c : Codec) {n : Nat} :
    n ≤ c.spanBound ↔ n < c.spanMod := by
  unfold spanBound
  have h : 0 < c.spanMod := c.spanMod_pos
  constructor
  · intro hn; exact Nat.lt_of_le_of_lt hn (Nat.sub_lt h (by decide))
  · intro hn; exact Nat.le_sub_one_of_lt hn

theorem tag_record (c : Codec) {tag start stop : Nat} (ht : tag < c.tagMod)
    (hs : start < c.spanMod) (he : stop < c.spanMod) :
    c.tag (c.record tag start stop) = tag := by
  unfold LeanLLVM.Refinement.ProofKit.Codec.tag
  rw [c.record_eq_extent]
  unfold LeanLLVM.Refinement.ProofKit.Codec.extent
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem start_record (c : Codec) {tag start stop : Nat} (ht : tag < c.tagMod)
    (hs : start < c.spanMod) (he : stop < c.spanMod) :
    c.start (c.record tag start stop) = start := by
  unfold LeanLLVM.Refinement.ProofKit.Codec.start
  rw [c.record_eq_extent]
  unfold LeanLLVM.Refinement.ProofKit.Codec.extent
  rw [Nat.add_mul_div_left _ _ c.tagMod_pos,
    Nat.div_eq_of_lt ht, Nat.zero_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

theorem stop_record (c : Codec) {tag start stop : Nat} (ht : tag < c.tagMod)
    (hs : start < c.spanMod) (he : stop < c.spanMod) :
    c.stop (c.record tag start stop) = stop := by
  unfold LeanLLVM.Refinement.ProofKit.Codec.stop
  have hpos : 0 < c.tagMod * c.spanMod :=
    Nat.mul_pos c.tagMod_pos c.spanMod_pos
  have hbound : tag + start * c.tagMod < c.tagMod * c.spanMod := by
    calc tag + start * c.tagMod
        < c.tagMod + start * c.tagMod := Nat.add_lt_add_right ht _
      _ = c.tagMod * (start + 1) := by
            rw [Nat.mul_succ]
            ac_rfl
      _ ≤ c.tagMod * c.spanMod :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hs)
  unfold record
  rw [Nat.mul_comm stop (c.tagMod * c.spanMod), Nat.add_mul_div_left _ _ hpos,
    Nat.div_eq_of_lt hbound, Nat.zero_add, Nat.mod_eq_of_lt he]

/-- Encoding and decoding are inverse on fields that fit. -/
theorem record_roundtrip (c : Codec) {tag start stop : Nat} (ht : tag < c.tagMod)
    (hs : start < c.spanMod) (he : stop < c.spanMod) :
    c.record (c.tag (c.record tag start stop))
      (c.start (c.record tag start stop)) (c.stop (c.record tag start stop)) =
        c.record tag start stop := by
  rw [c.tag_record ht hs he, c.start_record ht hs he, c.stop_record ht hs he]

/-- The tag field is injective on a fixed span. -/
theorem tag_injective (c : Codec) {tag tag' start stop : Nat} (ht : tag < c.tagMod)
    (ht' : tag' < c.tagMod) (hs : start < c.spanMod) (he : stop < c.spanMod)
    (h : c.record tag start stop = c.record tag' start stop) : tag = tag' := by
  rw [← c.tag_record ht hs he, h, c.tag_record ht' hs he]

/-- The whole record is injective on fields that fit. -/
theorem record_injective (c : Codec) {tag tag' start start' stop stop' : Nat}
    (ht : tag < c.tagMod) (ht' : tag' < c.tagMod)
    (hs : start < c.spanMod) (hs' : start' < c.spanMod)
    (he : stop < c.spanMod) (he' : stop' < c.spanMod)
    (h : c.record tag start stop = c.record tag' start' stop') :
    tag = tag' ∧ start = start' ∧ stop = stop' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← c.tag_record ht hs he, h, c.tag_record ht' hs' he']
  · rw [← c.start_record ht hs he, h, c.start_record ht' hs' he']
  · rw [← c.stop_record ht hs he, h, c.stop_record ht' hs' he']

/-- A fitting record is strictly inside the codec's word width. -/
theorem record_lt_two_pow_width (c : Codec) {tag start stop : Nat} (ht : tag < c.tagMod)
    (hs : start < c.spanMod) (he : stop < c.spanMod) :
    c.record tag start stop < 2 ^ c.width := by
  rw [c.record_eq_extent, c.two_pow_width]
  have hX : start + c.spanMod * stop < c.spanMod * c.spanMod := by
    calc start + c.spanMod * stop
        < c.spanMod + c.spanMod * stop := Nat.add_lt_add_right hs _
      _ = c.spanMod * (stop + 1) := by
            rw [Nat.mul_succ]
            ac_rfl
      _ ≤ c.spanMod * c.spanMod :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt he)
  calc tag + c.tagMod * (start + c.spanMod * stop)
      < c.tagMod + c.tagMod * (start + c.spanMod * stop) :=
        Nat.add_lt_add_right ht _
    _ = c.tagMod * ((start + c.spanMod * stop) + 1) := by
          rw [Nat.mul_succ]
          ac_rfl
    _ ≤ c.tagMod * (c.spanMod * c.spanMod) := by
          exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hX)
    _ = c.tagMod * c.spanMod * c.spanMod := by rw [Nat.mul_assoc]

/-- A span that fits produces a record inside the codec's word width. -/
theorem fits_record (c : Codec) {tag start stop : Nat} (ht : tag < c.tagMod)
    (h : c.Fits start stop) : c.record tag start stop < 2 ^ c.width :=
  c.record_lt_two_pow_width ht h.1 h.2

theorem fits_iff_le_spanBound (c : Codec) (start stop : Nat) :
    c.Fits start stop ↔ start ≤ c.spanBound ∧ stop ≤ c.spanBound := by
  unfold Fits
  rw [c.le_spanBound_iff, c.le_spanBound_iff]

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.two_pow_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms two_pow_width

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.record_eq_extent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms record_eq_extent

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.tag_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tag_record

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.start_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms start_record

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.stop_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stop_record

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.record_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms record_roundtrip

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.tag_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tag_injective

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.record_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms record_injective

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.record_lt_two_pow_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms record_lt_two_pow_width

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.fits_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fits_record

end Codec

end LeanLLVM.Refinement.ProofKit

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.spanBound_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.ProofKit.Codec.spanBound_lt

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.le_spanBound_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.ProofKit.Codec.le_spanBound_iff

/-- info: 'LeanLLVM.Refinement.ProofKit.Codec.fits_iff_le_spanBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.ProofKit.Codec.fits_iff_le_spanBound
