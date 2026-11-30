/* tape_deliver.h -- the carried-value delivery producer's C entry.

   `leanllvm_json_tape_deliver` is a second entry point compiled from the same
   staging and walk text as `leanllvm_json_tape_flat`.  It has the same input,
   the same grammar, the same refusals and the same outcome words; only the
   records it writes differ, in the ways a Python value builder needs and a
   validator does not:

     - no separator record: `,` and `:` are consumed and checked by the walk
       but never written, so a container's members follow one another with no
       interleaved punctuation to skip;
     - a number carries its converted value, not its lexeme.  The tag is
       TAPE_DELIVER_NUMBER_INT for a lexeme without '.', 'e' or 'E' whose value
       fits a signed 64-bit integer, and TAPE_DELIVER_NUMBER_FLOAT for a lexeme
       with any of them.  Such a record is two words:
           word 0 = tag | (payload << 4)
           word 1 = (payload >> 60) | (source_start << 4)
       so the builder reconstructs the payload as
           (word0 >> 4) | ((word1 & 0xF) << 60)
       and reads a signed integer or an IEEE binary64 from those bits.  A
       negative decimal is carried as its two's-complement int64; a decimal is
       carried as the binary64 the certified number rule delivers (correctly
       rounded, overflow to infinity included, which the builder refuses as
       before).  word 1's source start is the refusal offset for that infinity.
     - an integer lexeme that does not fit a signed 64-bit integer is
       TAPE_DELIVER_NUMBER_BIGINT: one ordinary span record, so the builder can
       hand the lexeme to Python's arbitrary-precision integer parser.  This is
       the only record whose value is still text, and it exists so acceptance is
       exactly the certified entry's; no corpus document reaches it.
     - a string whose source body has no stage-1 special byte is
       TAPE_DELIVER_STRING with the source span (quotes included), as before.  A
       string whose body was escaped is TAPE_DELIVER_STRING_ARENA, whose start
       and stop are an offset and one-past-the-end into the caller's scratch
       arena, where the walk wrote the decoded bytes.  Keys use the same tags.

   ## The deliberate semantic difference

   This entry gives up lexeme fidelity.  An integer and a decimal come back as
   the Python `int` and `float` values yyjson's DOM delivers, not as the source
   text of the token.  A caller that must reproduce the lexeme (its spelling,
   exponent, or the difference between `-0` and `0`) cannot use this entry; the
   certified tape and the Lean paths keep the source spans and are unchanged.

   ## Staging

   The entry requires `cap >= 2 * n` (a number record is two words, and a
   document of `n` bytes has fewer than `n` tokens), `max_tokens >= n`, and
   `arena_cap >= n + 64` (every decoded body is no longer than its source body,
   so their total is at most `n`; the last decode writes the decoder's 64-byte
   slack past its extent).  Outside those bounds the entry refuses with
   TAPE_STATUS_OUT_OF_CAPACITY rather than falling back to the committed
   producer, whose records are a different shape.  `arena_used` receives the
   number of bytes written to the arena on acceptance and 0 otherwise. */
#ifndef LEANLLVM_KERNEL_JSON_TAPE_DELIVER_H
#define LEANLLVM_KERNEL_JSON_TAPE_DELIVER_H

#include <stdint.h>

#include "tape_native.h"

/* Number tags.  The decimal tag is the integer tag with bit 2 set, so a
   builder may test the bit instead of comparing the whole tag. */
#define TAPE_DELIVER_NUMBER_INT   9u
#define TAPE_DELIVER_NUMBER_FLOAT 13u
#define TAPE_DELIVER_NUMBER_FLOAT_BIT 4u
#define TAPE_DELIVER_NUMBER_BIGINT 11u

/* String tags.  The arena tag is the source tag with bit 1 set. */
#define TAPE_DELIVER_STRING       10u
#define TAPE_DELIVER_STRING_ARENA 12u

uint64_t leanllvm_json_tape_deliver(const uint8_t *data, uint64_t n,
                                    uint64_t max_input, uint64_t max_depth,
                                    uint64_t max_tokens, uint64_t *rec,
                                    uint64_t cap, uint8_t *arena,
                                    uint64_t arena_cap, uint64_t *arena_used,
                                    tape_outcome *out);

#endif /* LEANLLVM_KERNEL_JSON_TAPE_DELIVER_H */
