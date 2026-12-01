/* tape_abi.c -- the Lean adapter over `leanllvm_json_tape`.

   One call, one object: the caller's `ByteArray` in, a new `ByteArray` out.  The
   output is the packed object's own buffer, laid out as

     bytes  0..7    status | reason << 8 | found << 16 | lit << 24
     bytes  8..15   offset
     bytes 16..     one little-endian 64-bit record per token, in document order

   with the object's size set to `16 + 8 * count`, so the records are the
   object's tail and no second copy is made.

   ## The input-memory relation

   The walk's base is selected by `FLAT_PADDED_BASE` in
   `kernel/json/tape_flat_walk.c`; the shipped recipes compile it at 0
   (`probes/bench/native-tape.sh`), so the walk's base is the caller's `doc`:

     - base 0 (shipped): the walk reads `doc[0, n)` and the sentinel at
       `doc[n]`.  The sentinel index is outside the caller's `n`-byte frame,
       and the load is unguarded: it is the defect bounded by item P12,
       "Bound the walk's sentinel read" (`kernel/json/tape_flat_walk.c`).
       `tape_flat.c` writes the sentinel value `n` into the entry stream and
       the arm does not use the padded window as its base (`b = doc`).
     - base 1: the walk reads the staged window of `TAPE_PAD_BEFORE` zero
       bytes, the document, and `TAPE_PAD_AFTER` zero bytes; the sentinel there
       is the window's first trailing zero.

   Beyond the in-frame reads the entry makes earlier (the staging copy, the
   noncharacter prefilter and the BOM check), the post-walk caller reads are
   these two: `found`, which is `data[offset]` only when `offset < n`, and the
   literal discriminator, which scans backwards from `min offset (n - 1)` and
   stops at index zero.

   `NativeEntry.lean` states the two arms as `PaddedInputFrame` (base 1),
   `ShippedReadFrame` (base 0) and `BuildReads`.  The input bound is checked
   before either allocation: an input the producer's own record could not index
   (`n > TAPE_INPUT_BOUND`) or one over the caller's `max_input` becomes the
   header-only `inputTooLong` object, with no record buffer and no producer
   call.

   The capacity is the input's length in words: a token's span is non-empty and
   the spans are in order without overlap, so a document of `n` bytes has at
   most `n` tokens, and `tape_native.h` states the same bound.  A document over
   the entry's own bound of `2^30 - 1` bytes is refused before the buffer is
   written, so the record fields never truncate.

   Ownership.  `input` is passed owned by the Lean runtime and released here
   after the last read; nothing borrows it past the call.  The returned object
   is owned by the caller.  The adapter allocates it once, in one of two
   shapes: the fast path allocates `lean_alloc_sarray(1, 16, 16 + 8*cap)`,
   writes the header and the records, and sets the size to `16 + 8*count`; the
   `inputTooLong` pre-check allocates the header-only
   `lean_alloc_sarray(1, 16, 16)` and writes only the two header words.  In
   both shapes no pointer into the input or any other object is returned.  A
   staging allocation failure panics the runtime instead of being reported:
   `parseBytes` has no such outcome, and returning one would put a non-parse
   result in a parse result's type.  The adapter enters no other runtime code,
   takes no lock, and has no state between calls. */
#include <lean/lean.h>
#include <stdint.h>

#include "tape_flat.h"
#include "tape_native.h"

/* The packed object's header and record sizes; `ParseNative.lean`'s
   `tapeHeaderBytes` and `tapeRecordBytes` are the same numbers. */
#define TAPE_ABI_HEADER_BYTES 16u
#define TAPE_ABI_RECORD_BYTES 8u

_Static_assert(sizeof(uint64_t) == TAPE_ABI_RECORD_BYTES,
               "a packed record is one 64-bit word");

typedef uint64_t (*tape_entry_fn)(const uint8_t *, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t *, uint64_t,
                                  tape_outcome *);

/* A header-only refusal object: status `inputTooLong`, the offset at the
   input's length, and no records.  This is the producer's own first check
   (`stageGate`), made before the staging allocation so the object's extent is
   the header on this path too. */
static lean_obj_res tape_abi_input_too_long(size_t n) {
    lean_object *out;
    uint8_t *dst;

    out = lean_alloc_sarray(1, TAPE_ABI_HEADER_BYTES, TAPE_ABI_HEADER_BYTES);
    dst = lean_sarray_cptr(out);
    ((uint64_t *)(void *)dst)[0] = TAPE_STATUS_INPUT_TOO_LONG;
    ((uint64_t *)(void *)dst)[1] = (uint64_t)n;
    lean_sarray_set_size(out, TAPE_ABI_HEADER_BYTES);
    return out;
}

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

    if ((uint64_t)n > max_input || (uint64_t)n > TAPE_INPUT_BOUND) {
        out = tape_abi_input_too_long(n);
        lean_dec(input);
        return out;
    }

    /* `cap = n <= TAPE_INPUT_BOUND`, so the record extent fits a 64-bit
       `size_t`; the guard keeps a 32-bit build from wrapping the multiplication
       rather than allocating a buffer the producer would overrun. */
    if (cap > (SIZE_MAX - TAPE_ABI_HEADER_BYTES) / TAPE_ABI_RECORD_BYTES)
        lean_internal_panic_out_of_memory();

    out = lean_alloc_sarray(1, TAPE_ABI_HEADER_BYTES,
                            TAPE_ABI_HEADER_BYTES +
                                TAPE_ABI_RECORD_BYTES * cap);
    dst = lean_sarray_cptr(out);
    rec = (uint64_t *)(void *)(dst + TAPE_ABI_HEADER_BYTES);

    run(data, (uint64_t)n, max_input, max_depth, max_tokens, rec,
        (uint64_t)cap, &o);

    lean_dec(input);

    if (o.status == TAPE_STATUS_NO_MEMORY)
        lean_internal_panic_out_of_memory();

    w0 = o.status | (o.reason << 8) | (o.found << 16) | (o.lit << 24);
    ((uint64_t *)(void *)dst)[0] = w0;
    ((uint64_t *)(void *)dst)[1] = o.offset;
    lean_sarray_set_size(out, TAPE_ABI_HEADER_BYTES +
                              TAPE_ABI_RECORD_BYTES * (size_t)o.count);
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
