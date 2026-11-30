/* tape_visitor.h -- the construction callback a visitor entry drives.

   `leanllvm_json_tape_visit` runs the same staging and the same grammar as
   `leanllvm_json_tape_flat` and `leanllvm_json_tape_deliver`, and writes no
   record at all.  Every value the grammar accepts is handed to `emit` at the
   point the grammar produces it, so a caller that constructs its own value
   graph does so in one pass over the document: nothing is recorded, and
   nothing is read twice.

   `emit` receives the event and, for a value, either its converted payload or
   its bytes:

       ARRAY_OPEN / ARRAY_CLOSE / OBJECT_OPEN / OBJECT_CLOSE
                                `o` is the bracket's document offset
       KEY                      `p`/`n` are the key's UTF-8 body, already
                                decoded if the source body was escaped
       STRING                   the same, for a string value
       INT                      `payload` is the two's-complement int64 bits
       FLOAT                    `payload` is the IEEE binary64 bits
       BIGINT                   `p`/`n` are the integer lexeme's source span;
                                no corpus document reaches this event, and it
                                exists so acceptance is the certified entry's
       BOOL                     `payload` is 0 or 1
       NULL                     nothing

   The bytes passed for KEY, STRING and BIGINT are only valid for the duration
   of the call: an unescaped body points into the walk's padded window, and a
   decoded body into the caller's arena, which the next decoded body reuses.

   `emit` returns 0 to continue and non-zero to stop the walk.  A non-zero
   return ends the call with a sink abort; the caller is expected to have
   recorded its own reason (a Python exception, in this harness) and to
   ignore the tape outcome. */
#ifndef LEANLLVM_KERNEL_JSON_TAPE_VISITOR_H
#define LEANLLVM_KERNEL_JSON_TAPE_VISITOR_H

#include <stdint.h>

#include "tape_native.h"

enum {
    TAPE_VISIT_ARRAY_OPEN = 0,
    TAPE_VISIT_ARRAY_CLOSE = 1,
    TAPE_VISIT_OBJECT_OPEN = 2,
    TAPE_VISIT_OBJECT_CLOSE = 3,
    TAPE_VISIT_KEY = 4,
    TAPE_VISIT_STRING = 5,
    TAPE_VISIT_INT = 6,
    TAPE_VISIT_FLOAT = 7,
    TAPE_VISIT_BIGINT = 8,
    TAPE_VISIT_BOOL = 9,
    TAPE_VISIT_NULL = 10
};

typedef struct tape_visitor {
    void *ctx;
    int (*emit)(void *ctx, unsigned kind, uint64_t o, const uint8_t *p,
                uint64_t n, uint64_t payload);
} tape_visitor;

/* The whole-document visitor entry: the certified grammar, the certified
   refusals, and one `emit` call per accepted value in document order.  `arena`
   holds decoded string bodies and must have `arena_cap >= n + 64`; `rec` and
   `cap` are unused and may be null and zero. */
uint64_t leanllvm_json_tape_visit(const uint8_t *data, uint64_t n,
                                  uint64_t max_input, uint64_t max_depth,
                                  uint64_t max_tokens, uint64_t *rec,
                                  uint64_t cap, uint8_t *arena,
                                  uint64_t arena_cap, uint64_t *arena_used,
                                  const tape_visitor *vis, tape_outcome *out);

#endif /* LEANLLVM_KERNEL_JSON_TAPE_VISITOR_H */
