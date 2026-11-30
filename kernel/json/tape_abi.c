/* tape_abi.c -- the Lean adapter over `leanllvm_json_tape`.

   One call, one object: the caller's `ByteArray` in, a new `ByteArray` out.  The
   output is the packed tape's own buffer, laid out as

     bytes  0..7    status | reason << 8 | found << 16 | lit << 24
     bytes  8..15   offset
     bytes 16..     one little-endian 64-bit record per token, in document order

   with the object's size set to `16 + 8 * count`, so the records are the
   object's tail and no second copy is made.

   The capacity is the input's length in words: a token's span is non-empty and
   the spans are in order without overlap, so a document of `n` bytes has at
   most `n` tokens, and `tape_native.h` states the same bound.  A document over
   the entry's own bound of `2^30 - 1` bytes is refused before the buffer is
   written, so the record fields never truncate.

   Ownership.  `input` is passed owned by the Lean runtime and released here
   after the last read; nothing borrows it past the call.  The returned object
   is owned by the caller.  A staging allocation failure panics the runtime
   instead of being reported: `parseBytes` has no such outcome, and returning
   one would put a non-parse result in a parse result's type.  The adapter
   enters no other runtime code, takes no lock, and has no state between
   calls. */
#include <lean/lean.h>

#include "tape_flat.h"
#include "tape_native.h"

typedef uint64_t (*tape_entry_fn)(const uint8_t *, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t *, uint64_t,
                                  tape_outcome *);

static lean_obj_res run_tape_entry(lean_obj_arg input, uint64_t max_input,
                                   uint64_t max_depth, uint64_t max_tokens,
                                   tape_entry_fn run) {
    size_t n = lean_sarray_size(input);
    const uint8_t *data = lean_sarray_cptr(input);
    size_t cap = n;
    lean_object *out;
    uint8_t *dst;
    uint64_t *rec;
    tape_outcome o;
    uint64_t w0;

    out = lean_alloc_sarray(1, 16, 16 + 8 * cap);
    dst = lean_sarray_cptr(out);
    rec = (uint64_t *)(void *)(dst + 16);

    run(data, (uint64_t)n, max_input, max_depth, max_tokens, rec,
        (uint64_t)cap, &o);

    lean_dec(input);

    if (o.status == TAPE_STATUS_NO_MEMORY)
        lean_internal_panic_out_of_memory();

    w0 = o.status | (o.reason << 8) | (o.found << 16) | (o.lit << 24);
    ((uint64_t *)(void *)dst)[0] = w0;
    ((uint64_t *)(void *)dst)[1] = o.offset;
    lean_sarray_set_size(out, 16 + 8 * (size_t)o.count);
    return out;
}

LEAN_EXPORT lean_obj_res leanllvm_json_tape_native(lean_obj_arg input,
                                                   uint64_t max_input,
                                                   uint64_t max_depth,
                                                   uint64_t max_tokens) {
    return run_tape_entry(input, max_input, max_depth, max_tokens,
                          leanllvm_json_tape_flat);
}

/* The delivery entry: the same object, the same outcome words and the same
   refusal channel, over the walk that validates a body from its escape list
   without materialising it. */
LEAN_EXPORT lean_obj_res leanllvm_json_tape_native_delivery(
    lean_obj_arg input, uint64_t max_input, uint64_t max_depth,
    uint64_t max_tokens) {
    return run_tape_entry(input, max_input, max_depth, max_tokens,
                          leanllvm_json_tape_flat_delivery);
}
