/-
The public entry with the mask operation selected, and the frozen contract's
two theorems restated at it.

`Public.lean` states soundness and completeness about `parseBytes`, the scalar
entry.  `parseBytes_op` is the same parser written at the `SkipOp` interface,
and `parseBytes_op_eq` proves it equal to `parseBytes` for every operation that
satisfies the law.  This module selects the mask kernel's operation
(`maskSkipSelectedOp`, whose law is `maskSkipSelected_eq`) and restates the
contract at the resulting entry, so the shipped program's theorem is the same
statement with the native skip in place.

Nothing here is re-proved: the equality is the substitution lemma, and the two
theorems are `parseBytes_default_sound` / `parseBytes_default_complete`
transported across it.  The premises remain `ValidDocument` and the three limit
facts; the parser's own success is not among them.
-/
import LeanLLVM.JSON.Public
import LeanLLVM.JSON.SkipOp
import LeanLLVM.JSON.SkipNative

namespace LeanLLVM.JSON

/-- The released entry with the mask operation selected.  The selection is
compile-time: the operation value is a `def`, not a runtime choice, so the
parser's recursion calls one skip and the linked unit names one kernel. -/
def parseBytesNative (l : Limits) (bs : Bytes) : ParseResult :=
  parseBytes_op maskSkipSelectedOp l bs

/-- The native entry has the scalar entry's result on every byte string: the
substitution lemma at the selected operation's law.  No document, alignment or
success premise appears. -/
theorem parseBytesNative_eq (l : Limits) (bs : Bytes) :
    parseBytesNative l bs = parseBytes l bs :=
  parseBytes_op_eq maskSkipSelectedOp l bs

/-! ### The contract at the native entry -/

/-- Soundness at the released native entry: for every byte string a successful
parse yields a tape over the very bytes handed in whose decode is a value the
accepted language assigns to them, and a syntax refusal proves that no value
does. -/
theorem parseBytesNative_sound (l : Limits) (bs : Bytes) :
    (∀ t : Tape, parseBytesNative l bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytesNative l bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) := by
  rw [parseBytesNative_eq]
  exact parseBytes_sound l bs

/-- Completeness at the released native entry: every valid document within the
configured limits parses to a tape over the same bytes that decodes to the same
interpretation. -/
theorem parseBytesNative_complete (l : Limits) (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ l.maxInput)
    (hdepth : v.depth ≤ l.maxDepth)
    (htokens : v.tokenCount ≤ l.maxTokens) :
    ∃ t : Tape, parseBytesNative l bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v := by
  rw [parseBytesNative_eq]
  exact parseBytes_complete l bs v hvalid hinput hdepth htokens

/-- Soundness of the released configuration, for every byte string. -/
theorem parseBytesNative_default_sound (bs : Bytes) :
    (∀ t : Tape, parseBytesNative Limits.default bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytesNative Limits.default bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) :=
  parseBytesNative_sound Limits.default bs

/-- Completeness of the released configuration.  The premises are the input's
own facts: validity, input size, nesting depth, token count.  None mentions a
parse, a successful run, or the parser. -/
theorem parseBytesNative_default_complete (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ Limits.default.maxInput)
    (hdepth : v.depth ≤ Limits.default.maxDepth)
    (htokens : v.tokenCount ≤ Limits.default.maxTokens) :
    ∃ t : Tape, parseBytesNative Limits.default bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v :=
  parseBytesNative_complete Limits.default bs v hvalid hinput hdepth htokens

end LeanLLVM.JSON
