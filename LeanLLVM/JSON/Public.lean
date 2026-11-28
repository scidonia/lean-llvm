/-
The public JSON entry: `parseBytes` at the caller's boundary, with its
soundness and completeness restated there rather than re-proved.

`Parse.lean` defines `parseBytes (l : Limits) (bs : Bytes) : ParseResult`;
`Correct.lean` proves `parseRef_sound` and `parseRef_complete` about it.  This
module is the composition the release names: both directions are quantified over
every byte string, and the release configuration `Limits.default` is fixed for
the callers that use it.  No premise below mentions the parser's own success —
the premises are `ValidDocument` and the three limit facts, which are properties
of the input alone.  The result type and the error policy are `ParseResult`'s:
`ok` carries a source-backed tape, `invalid` is a proof of no `ValidDocument`,
and a limit outcome (`inputTooLong`, `depthExceeded`, `outOfCapacity`) carries
no syntax verdict.
-/
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.Correct

namespace LeanLLVM.JSON

/-! ### Soundness, quantified over every input -/

/-- `parseBytes` soundness at the public entry: for every byte string and every
limit configuration, a successful parse yields a tape over the very bytes handed
in whose decode is a value the accepted language assigns to them, and a syntax
refusal is a proof that no value does.  The limit outcomes make no validity
claim, which is why they are absent from both conjuncts. -/
theorem parseBytes_sound (l : Limits) (bs : Bytes) :
    (∀ t : Tape, parseBytes l bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytes l bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) :=
  parseRef_sound l bs

/-- `parseBytes` completeness at the public entry: every valid document that fits
the configured input, nesting and token limits is parsed to a tape over the same
bytes that decodes to the same interpretation.  A `ValidDocument` that fits no
limit is outside the premise, not outside the language. -/
theorem parseBytes_complete (l : Limits) (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ l.maxInput)
    (hdepth : v.depth ≤ l.maxDepth)
    (htokens : v.tokenCount ≤ l.maxTokens) :
    ∃ t : Tape, parseBytes l bs = .ok t ∧ t.input = bs ∧ decodeTape t = some v :=
  parseRef_complete l bs v hvalid hinput hdepth htokens

/-! ### The release configuration

`Limits.default` is the frozen configuration (1 MiB input, 128 levels, 1 Mi
tokens).  These are the two theorems above read at that configuration, so a
caller of the released entry states no `l` of its own. -/

/-- Soundness of the released entry, for every byte string. -/
theorem parseBytes_default_sound (bs : Bytes) :
    (∀ t : Tape, parseBytes Limits.default bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytes Limits.default bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) :=
  parseBytes_sound Limits.default bs

/-- Completeness of the released entry, for every byte string and value.  The
premises are the input's own facts: validity, input size, nesting depth, token
count.  None mentions a parse, a successful run, or the parser. -/
theorem parseBytes_default_complete (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ Limits.default.maxInput)
    (hdepth : v.depth ≤ Limits.default.maxDepth)
    (htokens : v.tokenCount ≤ Limits.default.maxTokens) :
    ∃ t : Tape, parseBytes Limits.default bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v :=
  parseBytes_complete Limits.default bs v hvalid hinput hdepth htokens

end LeanLLVM.JSON
