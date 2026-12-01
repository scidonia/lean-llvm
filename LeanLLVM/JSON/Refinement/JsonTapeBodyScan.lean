/-
The decoded-body policy scan, as a specification, and where the kernel does not
meet it.

`kernel/json/tape_bodyscan.h`'s `tw_body_scan` is the pass the certified walk runs
over a decoded string body (and the sink over a source span): it reports a
surrogate encoding `ED A0..BF` and a noncharacter, and the walk refuses on either.
The pipeline's policy (`Scan.lean`, `IsNoncharacter`) refuses the same two classes
at the code-point level.  This module states the scan as a function over a byte
list, `twBodyScan`, mirroring the kernel's control flow, and checks it against the
policy the tree states.

What is *not* here: any claim that the kernel equals the policy.  The kernel's
advance is three bytes for a `0xED` or `0xEF` lead and four bytes for every other
byte at or above `0xED`; the two three-byte leads `0xEE` and `0xEF` are both
three-byte characters, but only `0xEF` is treated as one.  A `0xEE` lead is read as
a four-byte lead, so the scan consumes the next character's first byte as a
continuation.  Two counterexamples, both checked by the kernel below:

* the private-use character `U+E3FF` followed by `~` (`EE 8F BF 7E`) is reported as
  a noncharacter at index 0, while its code points `U+E3FF, U+007E` are clean;
* `U+E000` followed by `U+FFFE` (`EE 80 80 EF BF BE`) is reported clean, while
  `U+FFFE` is a noncharacter.

The first is a false refusal on a document the reference accepts; the second is a
false acceptance.  Both are what `tw_body_scan` does, so the specification half of
the source-scan debt cannot be discharged as a refinement of the kernel until the
kernel's advance is fixed (three bytes for `0xEE`/`0xEF`, four for `0xF0..0xF4`).

The vector loop is not modelled separately: it advances to the first byte at or
above `0xED`, exactly the scalar skip, so `twBodyScan` is the kernel's control flow
with that find written byte-wise.  A refinement of the vector loop to the same
predicate is a separate, mechanical obligation.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValidate

set_option autoImplicit false
set_option maxRecDepth 8000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The scan -/

/-- The scan's answer: `(noncharacter found, its first lead byte, surrogate found)`.
The kernel returns on a surrogate, so a `true` third field means the walk stopped
there; `nc` is the first noncharacter's lead byte and `0` when none was found,
which is the kernel's `*nc = 0` initial value. -/
abbrev ScanResult := Bool × Nat × Bool

/-- The kernel loop with `n` steps of fuel: the C's `while (i < n)` body, the
scalar candidate skip (`p[i] < 0xED`), and the three arms `0xED`, `0xEF`, other.
The kernel's vector loop is the same candidate test in 32-byte blocks. -/
def scanGo : Nat → List UInt8 → Nat → Bool → Nat → ScanResult
  | 0, _, _, nf, nc => (nf, nc, false)
  | n + 1, bs, i, nf, nc =>
      match bs[i]? with
      | none => (nf, nc, false)
      | some c =>
          if c < 0xED then
            scanGo n bs (i + 1) nf nc
          else if c = 0xED then
            match bs[i + 1]? with
            | some b1 =>
                if 0xA0 ≤ b1 && b1 ≤ 0xBF then (nf, nc, true)
                else scanGo n bs (i + 3) nf nc
            | none => (nf, nc, false)
          else if c = 0xEF then
            match bs[i + 1]?, bs[i + 2]? with
            | some b1, some b2 =>
                let cp := ((c.toNat &&& 0x0F) <<< 12) |||
                  ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F)
                let hit : Bool :=
                  decide (0xFDD0 ≤ cp ∧ cp ≤ 0xFDEF) ||
                    decide ((cp &&& 0xFFFE) = 0xFFFE)
                scanGo n bs (i + 3) (nf || hit) (if hit && !nf then i else nc)
            | _, _ => (nf, nc, false)
          else
            match bs[i + 1]?, bs[i + 2]?, bs[i + 3]? with
            | some b1, some b2, some b3 =>
                let cp := ((c.toNat &&& 0x07) <<< 18) |||
                  ((b1.toNat &&& 0x3F) <<< 12) |||
                  ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)
                let hit : Bool := decide ((cp &&& 0xFFFE) = 0xFFFE)
                scanGo n bs (i + 4) (nf || hit) (if hit && !nf then i else nc)
            | _, _, _ => (nf, nc, false)

/-- `tw_body_scan` over a body.  One step per candidate (or per skipped byte), so
the body's length is more fuel than the scan can spend. -/
def twBodyScan (bs : List UInt8) : ScanResult :=
  scanGo (bs.length + 1) bs 0 false 0

/-! ### The two counterexamples -/

/-- `U+E3FF` then `~`, the body the kernel reports as a noncharacter. -/
def falsePositiveBody : List UInt8 := [0xEE, 0x8F, 0xBF, 0x7E]

/-- `U+E000` then `U+FFFE`, the body the kernel reports clean. -/
def falseNegativeBody : List UInt8 := [0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBE]

/-- The kernel's answer on the false-positive body. -/
theorem twBodyScan_falsePositive :
    twBodyScan falsePositiveBody = (true, 0, false) := by
  decide

/-- The body reads as two clean code points: private use is not a noncharacter. -/
theorem falsePositiveBody_reads :
    escapeCodePoints falsePositiveBody = some [0xE3FF, 0x007E] := by
  decide

/-- The kernel's answer on the false-negative body. -/
theorem twBodyScan_falseNegative :
    twBodyScan falseNegativeBody = (false, 0, false) := by
  decide

/-- The body's last code point is `U+FFFE`, which the policy refuses. -/
theorem falseNegativeBody_reads :
    escapeCodePoints falseNegativeBody = some [0xE000, 0xFFFE] := by
  decide

/-- `U+FFFE` is a noncharacter in the tree's own predicate. -/
theorem isNoncharacter_FFFE : IsNoncharacter 0xFFFE = true := by
  decide

/-- **The kernel is not the policy.**  There is a body the scan reports clean whose
reading holds a noncharacter.  This is the source-scan debt's obstruction: a
refinement of `tw_body_scan` to the policy's verdict is false of the kernel as
written. -/
theorem twBodyScan_not_policy_sound :
    ¬ (∀ (bs : List UInt8) (cps : List Nat),
        twBodyScan bs = (false, 0, false) →
          escapeCodePoints bs = some cps → AllClean cps) := by
  intro h
  have hc := h falseNegativeBody [0xE000, 0xFFFE] (by decide) (by decide)
  have hnc : IsNoncharacter 0xFFFE = false := (hc 0xFFFE (by decide)).2
  exact absurd hnc (by decide)

/-- **The kernel can refuse a clean body.**  The false-positive body's reading is
clean, yet the scan reports a noncharacter: the certified walk and the delivery
walk both refuse a document the reference accepts. -/
theorem twBodyScan_refuses_clean_body :
    twBodyScan falsePositiveBody = (true, 0, false) ∧
      ∃ cps, escapeCodePoints falsePositiveBody = some cps ∧ AllClean cps := by
  refine ⟨by decide, [0xE3FF, 0x007E], by decide, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · constructor <;> decide
  · constructor <;> decide

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.twBodyScan_falsePositive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms twBodyScan_falsePositive

/-- info: 'LeanLLVM.Refinement.twBodyScan_not_policy_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twBodyScan_not_policy_sound

end LeanLLVM.Refinement
