/* loads_sink.h -- the only output surface of the walk.

   One callback per event, made synchronously in document order, with the GIL
   held by the caller of loads_run().  The callbacks spell the document:

     value  := open_object member* close_object
             | open_array value* close_array
             | string | number | boolean | null
     member := key value

   Exactly one value tree is delivered per successful call.  On a refusal, or a
   non-OK sink return, no further callback is made; open containers are NOT
   closed, so the builder unwinds its own stack.  Whitespace is never delivered.

   Byte spans, and when each expires:

     LOADS_SPAN_INPUT    p borrows the `data` passed to loads_run().  Those bytes
                         are immutable for the whole call and stay valid until
                         loads_run() returns.  Copy what you keep.
     LOADS_SPAN_SCRATCH  p is a decoded string body (escapes expanded) in the
                         walk's scratch.  It is valid only until this callback
                         returns; the next escaped body overwrites it.  Copy
                         what you keep.

   Every span is length-delimited, may contain 0x00, and has a non-NULL p even
   when n == 0.  Key and string spans are always escape-decoded, valid UTF-8,
   and contain no surrogate code points: the walk refuses those before the
   callback.  A number span is always LOADS_SPAN_INPUT and is the source lexeme,
   never a double; integer and fraction/exponent forms differ only in its bytes.

   `offset` is the source byte offset of the event: the bracket for a container
   event, the first lexeme byte for number/boolean/null, and the first body byte
   for key/string (the byte after the opening quote, which for an empty body is
   the closing quote's offset).

   The return value is the failure channel.  LOADS_SINK_ABORT means the builder
   failed and stops the call; the builder owns its error and the partially built
   stack, and loads_run() reports LOADS_ABORTED.  A sink never decides document
   validity: acceptance is the walk's decision.  The value-layer rules (exact
   integers, binary64 floats, overflow refused) run in the builder and are
   stated in README.md. */
#ifndef LEANLLVM_PYLOADS_LOADS_SINK_H
#define LEANLLVM_PYLOADS_LOADS_SINK_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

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
    loads_sink_status (*key)(void *ctx, uint64_t offset, const uint8_t *p,
                             size_t n, loads_span span);
    loads_sink_status (*string)(void *ctx, uint64_t offset, const uint8_t *p,
                                size_t n, loads_span span);
    loads_sink_status (*number)(void *ctx, uint64_t offset, const uint8_t *p,
                                size_t n);
    loads_sink_status (*boolean)(void *ctx, uint64_t offset, int value);
    loads_sink_status (*null)(void *ctx, uint64_t offset);
} loads_sink;

#ifdef __cplusplus
}
#endif

#endif /* LEANLLVM_PYLOADS_LOADS_SINK_H */
