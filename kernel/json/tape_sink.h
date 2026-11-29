/* tape_sink.h -- the sink-driven walk's output surface and its entry.

   The names and the contract are `experiments/python-loads/include/loads.h` and
   `loads_sink.h`, with the deltas this tree's consumer needs:

     - a key or string's closing quote is delivered beside its body, so a sink
       that writes the token's span does not scan the source for it;
     - `LOADS_REASON_NONCHARACTER` carries `Scan.lean`'s policy refusal, which
       the walk applies to a decoded body in the pass it already makes;
     - the walk's call sites are macros, so `tape_native.c` can include the
       walk (`TAPE_WALK_DIRECT`) and call its own writer directly, while the
       standalone compilation still calls through the table.

   The `loads_` prefix is kept because renaming every use would be an edit to
   the walk text.  Nothing else in this tree includes both this header and
   `loads.h`.

   One callback per event, made synchronously in document order.  The callbacks
   spell the document:

     value  := open_object member* close_object
             | open_array value* close_array
             | string | number | boolean | null
     member := key value

   Exactly one value tree is delivered per successful call.  On a refusal, or a
   non-OK sink return, no further callback is made; open containers are NOT
   closed, so the sink unwinds its own stack.  Whitespace is never delivered.

   Byte spans, and when each expires:

     LOADS_SPAN_INPUT    p borrows the `doc` passed to `leanllvm_json_walk`.
                         Those bytes are immutable for the whole call and stay
                         valid until the walk returns; a sink that keeps one must
                         copy it.
     LOADS_SPAN_SCRATCH  p is a decoded string body (escapes expanded) in the
                         walk's scratch and is valid only until this callback
                         returns.  The source body is not this span, so a sink
                         that wants the source extent scans it from `offset`.

   `offset` is the source byte offset of the event: the bracket for a container
   event, the first lexeme byte for number/boolean/null, and the first body byte
   for key/string (the byte after the opening quote, so the opening quote is at
   `offset - 1`).  `close` is the key or string's closing quote, which the entry
   stream already carries; a sink that wants the token's span does not scan for
   it, and a body this header reports as decoded has no source length to add.

   A callback never decides document validity: acceptance is the walk's
   decision, and the return value is the failure channel only. */
#ifndef LEANLLVM_KERNEL_JSON_TAPE_SINK_H
#define LEANLLVM_KERNEL_JSON_TAPE_SINK_H

#include <stddef.h>
#include <stdint.h>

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
    /* The policy above the grammar (`Scan.lean`): a decoded body contains a
       noncharacter.  Reported by the walk, which already visits the decoded
       bytes for the surrogate rule. */
    LOADS_REASON_NONCHARACTER,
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

typedef enum loads_span {
    LOADS_SPAN_INPUT = 0,
    LOADS_SPAN_SCRATCH = 1
} loads_span;

typedef enum loads_sink_status {
    LOADS_SINK_OK = 0,
    LOADS_SINK_ABORT = 1,
    LOADS_SINK_NO_MEMORY = 2
} loads_sink_status;

typedef struct loads_sink {
    void *ctx;
    loads_sink_status (*open_object)(void *ctx, uint64_t offset);
    loads_sink_status (*close_object)(void *ctx, uint64_t offset);
    loads_sink_status (*open_array)(void *ctx, uint64_t offset);
    loads_sink_status (*close_array)(void *ctx, uint64_t offset);
    loads_sink_status (*key)(void *ctx, uint64_t offset, uint64_t close,
                             const uint8_t *p, size_t n, loads_span span);
    loads_sink_status (*string)(void *ctx, uint64_t offset, uint64_t close,
                                const uint8_t *p, size_t n, loads_span span);
    loads_sink_status (*number)(void *ctx, uint64_t offset, const uint8_t *p,
                                size_t n);
    loads_sink_status (*boolean)(void *ctx, uint64_t offset, int value);
    loads_sink_status (*null)(void *ctx, uint64_t offset);
} loads_sink;

/* Walk `doc` using the entry stream `ep[0 .. nep)` and the stage-1 escape list
   `xp[0 .. nxp)` that `win` produced.  `scratch` carries `scratchcap` writable
   bytes; every reached body with source length `len` needs `len + US_SLACK`,
   and a caller that stages `n + US_SLACK` satisfies every body.  The walk
   allocates nothing: every buffer it writes is the caller's. */
loads_result leanllvm_json_walk(const uint8_t *doc, const uint8_t *win,
                                uint64_t n, const uint32_t *ep, uint64_t nep,
                                const uint32_t *xp, uint64_t nxp,
                                uint8_t *scratch, uint64_t scratchcap,
                                const loads_limits *lim,
                                const loads_sink *sink, loads_error *err);

#ifdef __cplusplus
}
#endif

#endif /* LEANLLVM_KERNEL_JSON_TAPE_SINK_H */
