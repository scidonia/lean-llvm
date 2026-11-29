/-
The tape implementation's contract.

`ParseTape.lean` proves `parseBytesTape` returns exactly the reference parser's
result; this module states the two public obligations at that implementation, so
the entry whose cost is measured is the entry whose theorems are named.  Nothing
is weakened: the successful result is still a tape over the caller's bytes whose
`decodeTape` is a value `ValidDocument` assigns to them, and completeness still
produces a tape decoding to the very `v` the premises name.  The value is read
from the tape, which is the projection the contract documents.
-/
import LeanLLVM.JSON.Correct
import LeanLLVM.JSON.ParseTape

namespace LeanLLVM.JSON

/-- Soundness at the value-free entry.  Same statement as `parseRef_sound`, with
`parseBytesTape` in place of the reference definition; the agreement theorem is
the only thing between them. -/
theorem parseBytesTape_sound (l : Limits) (bs : Bytes) :
    (∀ t : Tape, parseBytesTape l bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytesTape l bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) := by
  rw [parseBytesTape_eq l bs]
  exact parseRef_sound l bs

/-- Completeness at the value-free entry.  The premises are the input's own
facts, as at the reference entry; the conclusion is the same tape and the same
interpretation. -/
theorem parseBytesTape_complete (l : Limits) (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ l.maxInput)
    (hdepth : v.depth ≤ l.maxDepth)
    (htokens : v.tokenCount ≤ l.maxTokens) :
    ∃ t : Tape, parseBytesTape l bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v := by
  obtain ⟨t, hok, hin, hdec⟩ :=
    parseRef_complete l bs v hvalid hinput hdepth htokens
  exact ⟨t, by rw [parseBytesTape_eq l bs]; exact hok, hin, hdec⟩

/-- The released configuration's soundness at the value-free entry. -/
theorem parseBytesTape_default_sound (bs : Bytes) :
    (∀ t : Tape, parseBytesTape Limits.default bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytesTape Limits.default bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) :=
  parseBytesTape_sound Limits.default bs

/-- The released configuration's completeness at the value-free entry. -/
theorem parseBytesTape_default_complete (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ Limits.default.maxInput)
    (hdepth : v.depth ≤ Limits.default.maxDepth)
    (htokens : v.tokenCount ≤ Limits.default.maxTokens) :
    ∃ t : Tape, parseBytesTape Limits.default bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v :=
  parseBytesTape_complete Limits.default bs v hvalid hinput hdepth htokens

end LeanLLVM.JSON
