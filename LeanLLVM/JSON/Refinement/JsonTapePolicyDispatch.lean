/-
The dispatch's equivalence: clearing the prefilter on a clean document scan
preserves the producer's outcome.

`kernel/json/tape_flat.c` at base `649ec5b`, lines 519-526, is the dispatch
this module covers:

    if (any_hi) {
        size_t nc, sur;
        if (!(tw_body_scan(win, n, &nc, &sur) & TW_BODY_NONCHARACTER))
            any_hi = 0;
    }

`any_hi` is then handed to the walk (`tape_flat_walk.c`, `tw.any_hi = any_hi`)
and gates only the source-span noncharacter scan for an unescaped body
(`tw_body`, `span == LOADS_SPAN_INPUT && t->any_hi`).  The escaped-body path
scans the decoded bytes unconditionally, which is why an ASCII `\uFFFF` in a
document whose prefilter came from an ordinary continuation byte is still
refused after the clear.

The model extension is stated apart from the equivalence: `dispatchedHi` is the
flag the compiled dispatch computes, and `producerDispatched` is the producer
with that flag.  The dispatch lemma `producer_dispatch_equiv` is about those two
definitions, and the scan premise it consumes is `JsonTapePolicyScan`'s
`twBodyScan_slice_nonchar_false`, transported to the walk's own scan by
`bodyScan_slice_nc_none`.

The model's `twBodyScan` is the kernel's `tw_body_scan`:
`JsonTapeBodyScan.kBodyScan_reported` says the compiled model's reported result
is the transcription's, at `TW_BODY_VECTOR_TAIL = 0` (the header's default, and
what `tape_flat.c` compiles).
-/
import LeanLLVM.JSON.Refinement.JsonTapePolicyStep
import LeanLLVM.JSON.Refinement.JsonTapePolicyLink
import LeanLLVM.JSON.Refinement.JsonTapeValueResumeUniversal

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

set_option autoImplicit false
set_option maxRecDepth 8000

/-! ### The dispatched flag, kept apart from the equivalence -/

/-- The flag the script at `tape_flat.c` hands the walk after the whole-document
scan: the prefilter's answer, cleared when the document scan reports no
noncharacter. -/
def dispatchedHi (bs : List UInt8) : Bool := anyHi bs && (twBodyScan bs).nonchar

/-- The producer with the compiled dispatch's flag.  This is the model
extension: `stage` is unchanged, and only the `hi` field of its staged result is
replaced by `dispatchedHi`. -/
def producerDispatched (l : Limits) (bs : List UInt8) : POut :=
  match stage l bs with
  | .error r => .refused r
  | .ok st => walkRun l bs { st with hi := dispatchedHi bs }

/-! ### The dispatch preserves the producer's outcome -/

/-- **Claim 2, the dispatch equivalence.**  Clearing the prefilter on a clean
whole-document scan leaves the producer's observable outcome — its accepted
record stream and its refusal word — unchanged.  No hypothesis: a document the
gate refuses never reaches the walk, and a document it admits is a complete
UTF-8 text by `stage_ok_utf8Chars`, so Claim 1 supplies the clean slices. -/
theorem producer_dispatch_equiv (l : Limits) (bs : List UInt8) :
    producerDispatched l bs = producer l bs := by
  unfold producerDispatched producer
  cases h : stage l bs with
  | error r => rfl
  | ok st =>
      have hutf8 := stage_ok_utf8Chars l bs st h
      obtain ⟨hep, hxp, hhi⟩ := stage_ok_fields l bs st h
      obtain ⟨ep, xp, hi⟩ := st
      simp only at hep hxp hhi
      subst hep
      subst hxp
      subst hhi
      by_cases ha : anyHi bs
      · by_cases hnc : (twBodyScan bs).nonchar
        · simp only [dispatchedHi, ha, hnc, Bool.and_true]
        · have hnc' : (twBodyScan bs).nonchar = false := by
            cases hv : (twBodyScan bs).nonchar <;> simp_all
          have hclean : (bodyScan bs).nc = none :=
            (bodyScan_nc_none_iff_twBodyScan_clean_of_no_surrogate bs
              (twBodyScan_sur_false_of_utf8Chars hutf8)).mpr hnc'
          have hslice := bodyScan_slice_nc_none hutf8 hclean
          simp only [dispatchedHi, ha, hnc, Bool.and_false]
          exact (walkRun_hi_eq l bs (entryPositions bs) (stagedEscapes bs) hslice).symm
      · simp only [dispatchedHi, ha, Bool.false_and]

/-- The compiled staging (`kStage`, `tape_flat.c`'s block loop) with the
dispatch's flag is the model producer's outcome.  `kStage_eq` identifies the
compiled staging with `stage`, so the dispatch lemma already covers the compiled
site; this corollary states it at the staging model that names the C loop. -/
theorem kStage_dispatch_equiv (l : Limits) (bs : List UInt8) :
    (match kStage l bs with
     | .error r => POut.refused r
     | .ok st => walkRun l bs { st with hi := dispatchedHi bs }) =
    (match kStage l bs with
     | .error r => POut.refused r
     | .ok st => walkRun l bs st) := by
  rw [kStage_eq]
  exact producer_dispatch_equiv l bs

/-! ### Regression witnesses

The four shapes the work order names.  They are evaluated (`#guard`) rather than
proved by `decide`, the tree's idiom for the producer's well-founded recursions.
-/

/-- `["÷"]`: a string whose only non-ASCII character is `U+00F7`, encoded
`C3 B7`.  The `B7` continuation byte is an ordinary prefilter hit; the document
holds no noncharacter, so the dispatch clears the flag. -/
def docPrefilter : List UInt8 :=
  [0x5B, 0x22, 0xC3, 0xB7, 0x22, 0x5D]

/-- `["÷","\uFFFF"]`: the prefilter hit is the ordinary `B7` byte, the document
scan is clean, the dispatch clears `any_hi`, and the walk still refuses the
escaped noncharacter through the decoded-body scan. -/
def docEscaped : List UInt8 :=
  [0x5B, 0x22, 0xC3, 0xB7, 0x22, 0x2C, 0x22, 0x5C, 0x75,
   0x46, 0x46, 0x46, 0x46, 0x22, 0x5D]

/-- `["\uFFFE"]`: a raw noncharacter.  The document scan reports it, so the
dispatch keeps `any_hi` and the guarded walk refuses. -/
def docRaw : List UInt8 :=
  [0x5B, 0x22, 0xEF, 0xBF, 0xBE, 0x22, 0x5D]

/-- 31 spaces, then `["÷","\uFFFF"]`: the `B7` continuation byte sits at offset
33 and the string straddles the 32-byte block boundary; the document scan and the
escaped-body scan see it across blocks. -/
def docBoundary : List UInt8 :=
  List.replicate 31 0x20 ++ docEscaped

/-- 29 spaces, then `["\uFFFE"]`: the raw noncharacter's lead `EF` sits at lane
31 of the first 32-byte block and the scan must find it across the block edge. -/
def docBoundaryRaw : List UInt8 :=
  List.replicate 29 0x20 ++ docRaw

#guard (anyHi docPrefilter, (twBodyScan docPrefilter).nonchar) = (true, false)
#guard dispatchedHi docPrefilter = false
#guard (anyHi docEscaped, (twBodyScan docEscaped).nonchar) = (true, false)
#guard dispatchedHi docEscaped = false
#guard (match producerDispatched Limits.default docEscaped with
  | .refused r => r.reason = rNoncharacter
  | .ok _ => false)
#guard (anyHi docRaw, (twBodyScan docRaw).nonchar) = (true, true)
#guard dispatchedHi docRaw = true
#guard (match producerDispatched Limits.default docRaw with
  | .refused r => r.reason = rNoncharacter
  | .ok _ => false)
#guard (anyHi docBoundary, (twBodyScan docBoundary).nonchar) = (true, false)
#guard dispatchedHi docBoundary = false
#guard (match producerDispatched Limits.default docBoundary with
  | .refused r => r.reason = rNoncharacter
  | .ok _ => false)
#guard (anyHi docBoundaryRaw, (twBodyScan docBoundaryRaw).nonchar) = (true, true)
#guard dispatchedHi docBoundaryRaw = true
#guard (match producerDispatched Limits.default docBoundaryRaw with
  | .refused r => r.reason = rNoncharacter
  | .ok _ => false)

/- The scanner's surrogate early exit, and why the gate rules it out on admitted
input: `ED A0 80` is a raw surrogate, the scan stops there and does not report
the `U+FFFE` after it, and a document holding the surrogate fails the gate. -/
#guard (twBodyScan [0xED, 0xA0, 0x80, 0xEF, 0xBF, 0xBE]).surrogate = true
#guard (twBodyScan [0xED, 0xA0, 0x80, 0xEF, 0xBF, 0xBE]).nonchar = false
#guard kUtf8Verdict [0x22, 0xED, 0xA0, 0x80, 0x22] = false

/-- The kernel scan the dispatch models is `twBodyScan`'s: the compiled
`kBodyScan` reports it (`kBodyScan_reported`), so the flag expression above is
the C's `tw_body_scan & TW_BODY_NONCHARACTER` at its default tail arm. -/
theorem dispatchedHi_eq_kernel (bs : List UInt8) :
    dispatchedHi bs = (anyHi bs && (kBodyScan bs false).reported.nonchar) := by
  simp [dispatchedHi, kBodyScan_reported]

/-! ### Non-vacuity and axiom reports

The equivalence instantiates at the concrete gated documents above; the raw
noncharacter document keeps the guarded walk, the prefilter-hit documents clear
it, and `docEscaped` still refuses only because the decoded-body scan runs on the
escape path.  The axioms are the repository's allowed set. -/

example : producerDispatched Limits.default docPrefilter =
    producer Limits.default docPrefilter :=
  producer_dispatch_equiv _ _

example : producerDispatched Limits.default docEscaped =
    producer Limits.default docEscaped :=
  producer_dispatch_equiv _ _

example : producerDispatched Limits.default docRaw =
    producer Limits.default docRaw :=
  producer_dispatch_equiv _ _

#guard (match producerDispatched Limits.default docPrefilter with
  | .ok ws => !ws.isEmpty
  | .refused _ => false)

/-- info: 'LeanLLVM.Refinement.producer_dispatch_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms producer_dispatch_equiv

/-- info: 'LeanLLVM.Refinement.walkRun_hi_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkRun_hi_eq

/-- info: 'LeanLLVM.Refinement.dispatchedHi_eq_kernel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms dispatchedHi_eq_kernel

end LeanLLVM.Refinement
