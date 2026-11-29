/* tape_native.h -- the packed tape's C entry.

   `kernel/json/tape_native.c` assembles the measured path from the units that
   exist: the proved stage-1 blocks (`s1_block`, `entry`, `escape`, `utf8`), the
   sink-driven no-event walk (`tape_walk.c`), and a sink that writes the packed
   tape.  It is the caller `experiments/python-loads/walk/loads_run.c` is, with
   the boxed-value sink replaced by one that emits `LeanLLVM/JSON/TapePacked`'s
   records.

   ## The record

   One 64-bit word per token, in document order:

     bits  0..3   kind, `LeanLLVM.JSON.Token.tag`: 0 `[`, 1 `]`, 2 `{`, 3 `}`,
                  4 `,`, 5 `:`, 6 null, 7 true, 8 false, 9 number, 10 string
     bits  4..33  start, the first byte of the token's span
     bits 34..63  stop, one past the last byte

   `LeanLLVM/JSON/TapePacked.lean`'s `enc` adds the same three fields shifted,
   which is the same word because the fields do not overlap while both offsets
   are below `2^30`.  A string record's span carries its quotes, as
   `parseBytes`' token does; the walk delivers the body, so the sink derives the
   span (see `tape_native.c`).

   ## The caller stages the output

   `rec` is the caller's array of `cap` words, written in document order and
   never read back.  `cap` must be at least the token count; a caller that
   stages `n` words is always sufficient, because a token's span is non-empty
   and the tokens are in order without overlap, so there are at most `n` of
   them.  A call that under-stages the array refuses with
   `TAPE_STATUS_OUT_OF_CAPACITY` and writes no records.

   ## Outcome

   The return is the status; `out` carries the rest on every call.  `count` is
   the record count on `TAPE_STATUS_OK` and 0 otherwise.  `reason` is a
   `TAPE_REJECT_*` word on `TAPE_STATUS_INVALID` and `TAPE_REJECT_NONE`
   otherwise.  `found` is the offending byte of `unexpectedByte` and `lit` the
   keyword of `badLiteral` (0 null, 1 true, 2 false); both are 0 for every other
   reason.  `offset` is the byte the refusal names.

   The status set is `ParseError`'s plus one: `TAPE_STATUS_NO_MEMORY` is a
   staging allocation the caller cannot attribute to the document, and the Lean
   adapter turns it into the runtime's own out-of-memory panic rather than a
   parse outcome.

   The entry is pure C: it enters no language runtime, releases no lock, and has
   no re-entry or thread state.  Different calls share nothing. */
#ifndef LEANLLVM_KERNEL_JSON_TAPE_NATIVE_H
#define LEANLLVM_KERNEL_JSON_TAPE_NATIVE_H

#include <stdint.h>

/* The status word.  0 is acceptance; 1..4 are `ParseError`'s four outcomes in
   its own order; 5 is the staging allocation. */
#define TAPE_STATUS_OK 0
#define TAPE_STATUS_INVALID 1
#define TAPE_STATUS_INPUT_TOO_LONG 2
#define TAPE_STATUS_DEPTH_EXCEEDED 3
#define TAPE_STATUS_OUT_OF_CAPACITY 4
#define TAPE_STATUS_NO_MEMORY 5

/* The reason word, in `Reject`'s constructor order. */
#define TAPE_REJECT_NONE 0
#define TAPE_REJECT_UNEXPECTED_END 1
#define TAPE_REJECT_UNEXPECTED_BYTE 2
#define TAPE_REJECT_BAD_LITERAL 3
#define TAPE_REJECT_BAD_NUMBER 4
#define TAPE_REJECT_UNTERMINATED_STRING 5
#define TAPE_REJECT_BAD_ESCAPE 6
#define TAPE_REJECT_BAD_UTF8 7
#define TAPE_REJECT_UNPAIRED_SURROGATE 8
#define TAPE_REJECT_NONCHARACTER 9
#define TAPE_REJECT_CONTROL_CHARACTER 10
#define TAPE_REJECT_EXPECTED_COLON 11
#define TAPE_REJECT_EXPECTED_COMMA 12
#define TAPE_REJECT_EXPECTED_CLOSE_BRACKET 13
#define TAPE_REJECT_EXPECTED_CLOSE_BRACE 14
#define TAPE_REJECT_TRAILING_DATA 15
#define TAPE_REJECT_BYTE_ORDER_MARK 16

typedef struct tape_outcome {
    uint64_t status;
    uint64_t reason;
    uint64_t found;
    uint64_t lit;
    uint64_t offset;
    uint64_t count;
} tape_outcome;

/* The packed tape's own bound: a record holds 30-bit offsets, and an input at
   or above 2^30 bytes cannot be taped without truncating a span.  The entry
   refuses it as `inputTooLong` before any byte is examined. */
#define TAPE_INPUT_BOUND 1073741823ULL

/* Parse `data[0 .. n)` and write its packed tape to `rec[0 .. cap)`.  See the
   header comment for the record, the staging obligation and the outcome. */
uint64_t leanllvm_json_tape(const uint8_t *data, uint64_t n,
                            uint64_t max_input, uint64_t max_depth,
                            uint64_t max_tokens, uint64_t *rec, uint64_t cap,
                            tape_outcome *out);

#endif /* LEANLLVM_KERNEL_JSON_TAPE_NATIVE_H */
