/* loads.h -- the frozen entry the CPython extension calls.

   Python surface (frozen):

       from leanllvm_json_loads import loads, JSONDecodeError
       loads(data: bytes, /) -> None | bool | int | float | str | list | dict

   `loads` takes one positional bytes object and no options.  It returns an
   ordinary Python value or raises JSONDecodeError (a ValueError subclass with
   .msg, .pos and .reason), or MemoryError if the build fails.  The Python
   module owns that surface; this header owns the C entry beneath it.

   loads_run() drives one sink over one document.  It borrows `data` and never
   writes it; the document is immutable for the call and the sink's INPUT spans
   borrow it.  `limits == NULL` selects loads_limits_default.  The sink and every
   one of its callbacks are non-NULL.  `err` is non-NULL and is written on every
   return; the return value equals err->result.

   The walk itself allocates nothing.  Any scratch it needs is private, its
   capacity is not part of this interface, and its contents have no meaning
   after a callback returns.  The call does not release the GIL, does not enter
   Python, and does not permit re-entry.  The same bytes and limits give the
   same callbacks in the same order.

   Diagnostic promise.  err->reason is a stable tag; the Python module exposes it
   as the lowercase name without the LOADS_REASON_ prefix.  err->offset is a byte
   offset in [0, length]: for a walk-owned refusal it is the byte the walk
   refused at, for input_too_long it is length, for a document-level UTF-8
   refusal it is length (the stage reports the document's end, not the bad byte),
   and for a sink abort it is the event's own offset (loads_sink.h).  The exact
   offset is diagnostic: no theorem backs it, and a refusal with the same reason
   at a different offset is not a behaviour change.  Only the reason set below
   and the accept/refuse split are contractual.

   Value-layer policy sits above this entry.  The builder turns an integer
   lexeme into an exact Python int and a fraction/exponent lexeme into a
   binary64, refusing overflow; a refusal there is the builder's error, raised
   before it returns LOADS_SINK_ABORT, so loads_run reports LOADS_ABORTED and
   the Python-layer tag (float_overflow) never appears in err->reason.

   Refusal rules, all inherited from the reference parser at fb9124e with the
   named deltas in README.md:

     - length must be below 2^32; a larger document is input_too_long.
     - max_input_bytes is checked first, before any byte is examined.
     - max_depth counts container nesting with the root container at 1; the
       container whose opening bracket would make the depth limit+1 is refused.
       The walk's compiled container capacity bounds the request: a document
       deeper than min(max_depth, capacity) is refused.
     - max_tokens counts sink calls, one per callback, which is the no-event
       walk's `tokens` count.  The event that would be number max_tokens+1 is not
       delivered; a prefix may already have been delivered.
     - A UTF-8-invalid document is refused before the walk, with offset length. */
#ifndef LEANLLVM_PYLOADS_LOADS_H
#define LEANLLVM_PYLOADS_LOADS_H

#include <stddef.h>
#include <stdint.h>

#include "loads_sink.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct loads_limits {
    uint64_t max_input_bytes; /* document length in bytes */
    uint64_t max_depth;       /* container nesting, root container at 1 */
    uint64_t max_tokens;      /* sink calls, one per event */
} loads_limits;

/* The reference configuration: 1 MiB, 128 levels, 1 Mi tokens. */
static const loads_limits loads_limits_default = {
    1048576u, 128u, 1048576u
};

typedef enum loads_result {
    LOADS_OK = 0,
    LOADS_INVALID = 1,   /* not a JSON text under the stated policy */
    LOADS_LIMIT = 2,     /* a limit refused a syntactically readable document */
    LOADS_ABORTED = 3,   /* the sink returned LOADS_SINK_ABORT */
    LOADS_NO_MEMORY = 4  /* the sink returned LOADS_SINK_NO_MEMORY */
} loads_result;

typedef enum loads_reason {
    LOADS_REASON_NONE = 0,
    /* Walk-owned refusals. */
    LOADS_REASON_UNEXPECTED_END,
    LOADS_REASON_UNEXPECTED_BYTE,
    LOADS_REASON_BAD_LITERAL,
    LOADS_REASON_BAD_NUMBER,
    LOADS_REASON_UNTERMINATED_STRING,
    LOADS_REASON_BAD_ESCAPE,
    LOADS_REASON_BAD_UTF8,
    LOADS_REASON_UNPAIRED_SURROGATE,
    LOADS_REASON_CONTROL_CHARACTER,
    LOADS_REASON_EXPECTED_COLON,
    LOADS_REASON_EXPECTED_COMMA,
    LOADS_REASON_EXPECTED_CLOSE_BRACKET,
    LOADS_REASON_EXPECTED_CLOSE_BRACE,
    LOADS_REASON_TRAILING_DATA,
    LOADS_REASON_BYTE_ORDER_MARK,
    /* Limit refusals. */
    LOADS_REASON_INPUT_TOO_LONG,
    LOADS_REASON_DEPTH_EXCEEDED,
    LOADS_REASON_TOKEN_LIMIT,
    /* Transport. */
    LOADS_REASON_SINK_ABORT,
    LOADS_REASON_NO_MEMORY
} loads_reason;

typedef struct loads_error {
    loads_result result;
    loads_reason reason;
    uint64_t offset;
} loads_error;

/* Parse data[0 .. length) and deliver it to sink.  See the header comment. */
loads_result loads_run(const uint8_t *data, size_t length,
                       const loads_limits *limits, const loads_sink *sink,
                       loads_error *err);

#ifdef __cplusplus
}
#endif

#endif /* LEANLLVM_PYLOADS_LOADS_H */
