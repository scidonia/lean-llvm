/-
Arm B's Lean-facing interface: one call per document into the simdjson C++
adapter, returning the structural summary both arms must agree on.

This module declares the boundary and nothing else.  The adapter lane implements
the two `LEAN_EXPORT` symbols; the pair executable links their object.  The
arm-A-only driver does not import this module, so a build without the adapter
still produces the arm-A instrument.

## The call

    @[extern "leanllvm_json_simdjson_summary"]
    opaque simdjsonSummaryRun (input : @& ByteArray) : ByteArray

One call, one document.  An FFI call per token would benchmark the adapter
design, not the parser, so the adapter traverses the whole document inside the
call.

## The returned object

Exactly 32 bytes, four little-endian 64-bit words:

    word 0   status | err << 8
                status 0 = ok
                       1 = invalid            (err = simdjson error_code)
                       2 = inputTooLong       (len > Limits.default.maxInput)
                       3 = depthExceeded
                       4 = outOfCapacity
             err is the adapter's own diagnostic code; the harness records it
             and never derives a Lean `Reject` from it.
    word 1   byte offset of the refusal, or 0 on success
    word 2   event count: the number of tags the summary emitted
    word 3   digest: the FNV-1a 64 fold over those tags

The tags, their order and the fold are `StructuralSummary`'s, not the adapter's
to choose:

    '{' 0x7B  '}' 0x7D  '[' 0x5B  ']' 0x5D  'k' 0x6B  '"' 0x22
    '#' 0x23  't' 0x74  'f' 0x66  'n' 0x6E

separators emit nothing, a string is a key exactly when it is an object member
name, and

    h = 0xcbf29ce484222325
    h = (h XOR tag) * 0x100000001b3     (modulo 2^64)

The adapter must validate the whole input, including UTF-8 and trailing input,
under `Limits.default` (`maxInput = 1048576`, `maxDepth = 128`,
`maxTokens = 1048576`).  A fast refusal is a refusal, not a parse win: the
status and offset are reported on the refusal rows, not folded into the accepted
rows.

## Ownership

* `input` is **borrowed** for the call (`@& ByteArray`).  The adapter must not
  `lean_dec` it, must not retain the pointer or the object past the call, and
  must not mutate it.  If the adapter needs padding, it copies into its own
  buffer.
* The returned 32-byte `ByteArray` is **owned by the caller**.  The adapter
  allocates it (`lean_alloc_sarray(1, 32, 32)`), fills it, and returns it; it
  must be a fresh object on every call, never a cached or shared one.  The
  adapter may reuse its own scratch, parser and padding buffers between calls.
* A staging allocation failure may panic the runtime (`lean_internal_panic_out_of_memory`);
  it must not be reported as a fifth status, because `parseBytes` has no such
  outcome.

## Reuse policy (recorded for the gate)

Arm A allocates a fresh packed tape per call (`parseBytesNativeTape`), owns no
state between calls, and memoises nothing; its C producer allocates its own
staging per call.

Arm B **may** retain, for the life of the process, one `simdjson::dom::parser`
and one padded input buffer, and may grow that buffer.  Every call must still
write the whole input into the padded buffer and parse it; the parser's DOM is
overwritten by each `parse` and is never carried across documents as a result.
The retained capacity and the parser are reported as part of arm B's row.

## The wrapper the adapter lane writes

```c
LEAN_EXPORT lean_obj_res leanllvm_json_simdjson_summary(b_lean_obj_arg input) {
    size_t n = lean_sarray_size(input);
    const uint8_t *p = lean_sarray_cptr(input);
    uint64_t count = 0, digest = 0, offset = 0;
    uint32_t err = 0;
    uint32_t status = ll_simdjson_summary(p, n, &count, &digest, &err, &offset);
    lean_object *out = lean_alloc_sarray(1, 32, 32);
    uint8_t *d = lean_sarray_cptr(out);
    ((uint64_t *)(void *)d)[0] = (uint64_t)status | ((uint64_t)err << 8);
    ((uint64_t *)(void *)d)[1] = offset;
    ((uint64_t *)(void *)d)[2] = count;
    ((uint64_t *)(void *)d)[3] = digest;
    return out;
}
```

`ll_simdjson_summary` is the adapter's own C ABI; the wrapper above is the only
Lean-facing symbol the harness links.

## Parse-only row

    @[extern "leanllvm_json_simdjson_parse_only"]
    opaque simdjsonParseOnlyRun (input : @& ByteArray) : ByteArray

The same 32-byte object, with the same status and offset words.  On success
word 2 is the size in bytes of the validated representation the adapter holds
(the DOM's tape length), which is the value the timed loop consumes so the
parse cannot be eliminated; word 3 is 0.  This row ends when the representation
is ready; it does not traverse it to the summary.  An adapter that cannot expose
a parse-without-walk entry reports status 4 and the pair driver prints the row
as unavailable rather than substituting a summary row.
-/
import LeanLLVM.JSON.StructuralSummary
import LeanLLVM.JSON.StructuralDriver

namespace LeanLLVM.JSON.StructuralArmB

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralDriver

/-- The one-call summary entry the adapter implements. -/
@[extern "leanllvm_json_simdjson_summary"]
opaque simdjsonSummaryRun (input : @& ByteArray) : ByteArray

/-- The parse-only entry, for the split row. -/
@[extern "leanllvm_json_simdjson_parse_only"]
opaque simdjsonParseOnlyRun (input : @& ByteArray) : ByteArray

/-- Decode the 32-byte result object.  A malformed object is an error, not a
summary. -/
def decode (out : ByteArray) : Except String (Summary × Nat × Nat) :=
  if out.size != 32 then
    .error s!"adapter returned {out.size} bytes, expected 32"
  else
    let w0 := readWord out 0
    let status := (w0 &&& 0xFF).toNat
    let err := ((w0 >>> 8) &&& 0xFF).toNat
    let offset := (readWord out 8).toNat
    let count := (readWord out 16).toNat
    let digest := readWord out 24
    match status with
    | 0 => .ok ({ count := count, digest := digest }, offset, 0)
    | 1 => .error s!"invalid err={err} offset={offset}"
    | 2 => .error s!"inputTooLong offset={offset}"
    | 3 => .error s!"depthExceeded offset={offset}"
    | 4 => .error s!"outOfCapacity offset={offset}"
    | s => .error s!"unknown status {s} offset={offset}"

/-- The adapter's summary of one document, or the refusal it reported. -/
def simdjsonSummary (input : ByteArray) : Except String Summary :=
  match decode (simdjsonSummaryRun input) with
  | .ok (s, _, _) => .ok s
  | .error e => .error e

/-- The adapter's parse-only force value: the representation's byte size. -/
def simdjsonParseOnly (input : ByteArray) : Except String Nat :=
  let out := simdjsonParseOnlyRun input
  if out.size != 32 then
    .error s!"adapter returned {out.size} bytes, expected 32"
  else
    let w0 := readWord out 0
    let status := (w0 &&& 0xFF).toNat
    match status with
    | 0 => .ok (readWord out 16).toNat
    | _ => .error s!"refused status={status}"


/-! ### The arm -/

/-- One adapter summary call, as an IO action, returning the 32-byte result
object.  Two calls are two executions. -/
@[noinline] def armBBuffer (doc : ByteArray) : IO ByteArray :=
  pure (simdjsonSummaryRun doc)

/-- Arm B as the structural driver runs it.  The adapter may retain its parser
and padding buffer, but every call returns a fresh 32-byte result object. -/
def armB : Arm where
  name := "B-simdjson"
  reuse := "dom-parser+pad-retained"
  summaryCore := fun doc => do
    match simdjsonSummary doc with
    | .ok s => pure (.ok s)
    | .error e => pure (.error e)
  parseOnlyCore := fun doc => do
    match simdjsonParseOnly doc with
    | .ok v => pure (.ok v)
    | .error e => pure (.error e)
  freshAddr := fun doc => do
    let b1 ← armBBuffer doc
    let b2 ← armBBuffer doc
    pure (byteArrayAddr b1, byteArrayAddr b2)

end LeanLLVM.JSON.StructuralArmB
