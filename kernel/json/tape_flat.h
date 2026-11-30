/* tape_flat.h -- the whole-document flat tape producer's C entry.

   `leanllvm_json_tape_flat` has the same input, the same packed records and the
   same outcome words as `leanllvm_json_tape`.  It differs only in how the walk
   consumes the entry stream: the whole document is staged once, the walk then
   reads it without per-event stream, token or capacity tests, writes each
   record at the grammar point that produces it (separators included), and
   decodes a body only when the stage-1 escape list names a special byte in it.

   The general ABI remains the committed producer's: a call that stages fewer
   than `n` records or a token limit smaller than `n` is handed to
   `leanllvm_json_tape` unchanged, so an under-staged or limit-bounded caller
   sees exactly the committed behaviour. */
#ifndef LEANLLVM_KERNEL_JSON_TAPE_FLAT_H
#define LEANLLVM_KERNEL_JSON_TAPE_FLAT_H

#include <stdint.h>

#include "tape_native.h"

/* Parse `data[0 .. n)` and write its packed tape to `rec[0 .. cap)`.  The
   record layout and the outcome words are `tape_native.h`'s.  The fast path is
   taken when `cap >= n` and `max_tokens >= n`; otherwise the committed entry
   is called. */
uint64_t leanllvm_json_tape_flat(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, tape_outcome *out);

/* The delivery variant: the same staging and records, over a walk that
   delivers a body as its source span after validating it from the escape list
   (the materialiser's decode is then the only one).  The number grammar is the
   materialiser's: this producer emits the span and checks no lexeme. */
uint64_t leanllvm_json_tape_flat_delivery(const uint8_t *data, uint64_t n,
                                          uint64_t max_input,
                                          uint64_t max_depth,
                                          uint64_t max_tokens, uint64_t *rec,
                                          uint64_t cap, tape_outcome *out);

#endif /* LEANLLVM_KERNEL_JSON_TAPE_FLAT_H */
