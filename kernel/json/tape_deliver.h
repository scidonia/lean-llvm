/* tape_deliver.h -- the delivery-shaped producer's C entry.

   `leanllvm_json_tape_deliver` is a second entry point compiled from the same
   staging and walk text as `leanllvm_json_tape_flat`.  It has the same input,
   the same grammar, the same refusals and the same outcome words; only the
   records it writes differ, in two ways a value builder needs and a validator
   does not:

     - no separator record: `,` and `:` are consumed and checked by the walk
       but never written, so a container's members follow one another with no
       interleaved punctuation to skip;
     - a number record carries its type.  The tag is
       TAPE_DELIVER_NUMBER_INT for a lexeme without '.', 'e' or 'E' and
       TAPE_DELIVER_NUMBER_FLOAT for one with any of them -- that is, the
       certified number rule, decided once in the producer from the validated
       lexeme.  A builder reads the tag and never re-scans the text.

   Every other tag is the flat tape's: `[` 0, `]` 1, `{` 2, `}` 3, null 6,
   true 7, false 8, string 10.  A string's and a number's record still carries
   the source span, not a decoded or converted value.

   The entry requires `cap >= n` and `max_tokens >= n`, exactly the bound at
   which the flat entry takes its fast path.  Outside it the entry refuses with
   TAPE_STATUS_OUT_OF_CAPACITY rather than falling back to the committed
   producer, whose records are a different shape. */
#ifndef LEANLLVM_KERNEL_JSON_TAPE_DELIVER_H
#define LEANLLVM_KERNEL_JSON_TAPE_DELIVER_H

#include <stdint.h>

#include "tape_native.h"

/* Number tags.  The decimal tag is the integer tag with bit 2 set, so a
   builder may test the bit instead of comparing the whole tag. */
#define TAPE_DELIVER_NUMBER_INT   9u
#define TAPE_DELIVER_NUMBER_FLOAT 13u
#define TAPE_DELIVER_NUMBER_FLOAT_BIT 4u

uint64_t leanllvm_json_tape_deliver(const uint8_t *data, uint64_t n,
                                    uint64_t max_input, uint64_t max_depth,
                                    uint64_t max_tokens, uint64_t *rec,
                                    uint64_t cap, tape_outcome *out);

#endif /* LEANLLVM_KERNEL_JSON_TAPE_DELIVER_H */
