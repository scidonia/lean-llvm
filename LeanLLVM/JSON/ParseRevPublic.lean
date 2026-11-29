/-
The shipped entry's public obligations.

`parseBytes` is compiled to `parseBytesRev` (the value-free, reverse-order
descent).  The reference definition and every theorem about it are unchanged;
`parseBytesRev_eq` is the agreement theorem.  The statements below restate the
public obligations at the implementation the executable actually runs, without
weakening them: a successful result is still a tape over the caller's bytes
whose `decodeTape` is a value `ValidDocument` assigns to them, and completeness
still produces the same `v` the premises name.
-/
import LeanLLVM.JSON.Correct
import LeanLLVM.JSON.ParseRevCorrect

namespace LeanLLVM.JSON

/-- Soundness at the value-free, reverse-order entry.  The statement is
`parseRef_sound`'s, with `parseBytesRev` in place of the reference definition;
`parseBytesRev_eq` is the only thing between them. -/
theorem parseBytesRev_sound (l : Limits) (bs : Bytes) :
    (∀ t : Tape, parseBytesRev l bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytesRev l bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) := by
  rw [parseBytesRev_eq l bs]
  exact parseRef_sound l bs

/-- Completeness at the value-free, reverse-order entry.  The premises are the
input's own facts; the conclusion is the same tape and interpretation. -/
theorem parseBytesRev_complete (l : Limits) (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ l.maxInput)
    (hdepth : v.depth ≤ l.maxDepth)
    (htokens : v.tokenCount ≤ l.maxTokens) :
    ∃ t : Tape, parseBytesRev l bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v := by
  obtain ⟨t, hok, hin, hdec⟩ :=
    parseRef_complete l bs v hvalid hinput hdepth htokens
  exact ⟨t, by rw [parseBytesRev_eq l bs]; exact hok, hin, hdec⟩

/-- The released configuration's soundness at the value-free, reverse-order
entry. -/
theorem parseBytesRev_default_sound (bs : Bytes) :
    (∀ t : Tape, parseBytesRev Limits.default bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytesRev Limits.default bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) :=
  parseBytesRev_sound Limits.default bs

/-- The released configuration's completeness at the value-free, reverse-order
entry. -/
theorem parseBytesRev_default_complete (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ Limits.default.maxInput)
    (hdepth : v.depth ≤ Limits.default.maxDepth)
    (htokens : v.tokenCount ≤ Limits.default.maxTokens) :
    ∃ t : Tape, parseBytesRev Limits.default bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v :=
  parseBytesRev_complete Limits.default bs v hvalid hinput hdepth htokens

end LeanLLVM.JSON
