/* tape_variants.c -- output-ownership variants over the one tape producer.

   Every entry here calls `leanllvm_json_tape` unchanged: the parser, the
   packed record layout and the outcome words are the measured producer's.  What
   differs is the buffer the records are written into, who owns it, and how long
   it lives.

     V1  producer-retained   one buffer kept across calls and grown to the
                             high-water mark; a call returns `status | count<<8`
                             and `v1_view` hands back the shared buffer, valid
                             only until the next call.
     V2  caller-owned        the caller allocates a full-size buffer with
                             `v2_alloc` and passes it in; the entry writes into
                             it and returns `status | count<<8`.  The caller
                             owns it and decides how long it lives.
     V3  session arena       one C-owned arena, grown to the high-water mark;
                             the entry writes the tape there and a C fold reads
                             it directly.  No Lean object is returned.

   The `alloc` entries exist only for the attribution build: they let one
   session time the pieces of the shipped adapter (an empty call, the output
   allocation alone, the allocation plus the header, and the allocation plus a
   copy of a real tape's bytes) so the call's cost is bracketed by measured
   arms rather than inferred from a composition.  They are not part of any
   variant's contract.

   All entries are single-threaded and hold no lock.  `seed`/`prime` are
   `StructuralSummary`'s; the fold reproduces `stepRecord` kind for kind. */
#include "tape_variants.h"

#include "tape_native.h"

#include <stdlib.h>
#include <string.h>

#define TV_SEED 0xcbf29ce484222325ULL
#define TV_PRIME 1099511628211ULL

#define TV_HDR 16u

/* The tape's capacity in bytes for an `n`-byte document: `tape_native.h`'s
   bound is `n` records, one word each, after a two-word header. */
static size_t tv_need(uint64_t n) { return TV_HDR + 8 * (size_t)n; }

static void tv_write_header(uint8_t *dst, const tape_outcome *o) {
    uint64_t *w = (uint64_t *)(void *)dst;
    w[0] = o->status | (o->reason << 8) | (o->found << 16) | (o->lit << 24);
    w[1] = o->offset;
}

/* ---------------------------------------------------------------- V1 ---- */

/* The retained object and its byte size.  The global holds one reference for
   the lifetime of the process.  The object is allocated at its full
   high-water size, so a call never changes its size and no shared object is
   mutated; a call returns `status | count << 8` and `v1_view` hands back the
   buffer the records are in. */
static lean_object *v1_buf = NULL;
static size_t v1_size = 0;

LEAN_EXPORT uint64_t leanllvm_json_tape_v1(lean_obj_arg input,
                                           uint64_t max_input,
                                           uint64_t max_depth,
                                           uint64_t max_tokens) {
    size_t n = lean_sarray_size(input);
    const uint8_t *data = lean_sarray_cptr(input);
    size_t need = tv_need(n);
    uint8_t *dst;
    tape_outcome o;

    if (need > v1_size) {
        lean_object *nb = lean_alloc_sarray(1, need, need);
        if (v1_buf != NULL)
            lean_dec(v1_buf);
        v1_buf = nb;
        v1_size = need;
    }
    dst = lean_sarray_cptr(v1_buf);

    leanllvm_json_tape(data, (uint64_t)n, max_input, max_depth, max_tokens,
                       (uint64_t *)(void *)(dst + TV_HDR), (uint64_t)n, &o);

    lean_dec(input);
    if (o.status == TAPE_STATUS_NO_MEMORY)
        lean_internal_panic_out_of_memory();

    tv_write_header(dst, &o);
    return o.status | (o.count << 8);
}

/* The view of the retained buffer for the call that just returned `packed`.
   The document and the packed result are the ordering arguments: the view is
   always read after the call whose records it holds. */
LEAN_EXPORT lean_obj_res leanllvm_json_tape_v1_view(b_lean_obj_arg doc,
                                                    uint64_t packed) {
    (void)doc;
    (void)packed;
    lean_inc(v1_buf);
    return v1_buf;
}

/* ---------------------------------------------------------------- V2 ---- */

/* The caller's buffer: allocated at full size by the entry the harness calls
   when it grows, so its size bounds every record the producer writes and the
   fold reads. */
LEAN_EXPORT lean_obj_res leanllvm_json_tape_v2_alloc(lean_obj_arg input) {
    size_t n = lean_sarray_size(input);
    size_t need = tv_need(n);
    lean_object *out = lean_alloc_sarray(1, need, need);
    lean_dec(input);
    return out;
}

/* Write the tape into the caller's buffer and return `status | count << 8`.
   The buffer's own size is left alone: it is the caller's, it was allocated
   at capacity, and mutating a shared object's size would be a write the Lean
   runtime does not permit. */
LEAN_EXPORT uint64_t leanllvm_json_tape_v2(lean_obj_arg input,
                                           b_lean_obj_arg buf,
                                           uint64_t max_input,
                                           uint64_t max_depth,
                                           uint64_t max_tokens) {
    size_t n = lean_sarray_size(input);
    const uint8_t *data = lean_sarray_cptr(input);
    size_t cap_bytes = lean_sarray_size(buf);
    size_t cap_words = cap_bytes >= TV_HDR ? (cap_bytes - TV_HDR) / 8 : 0;
    uint8_t *dst = lean_sarray_cptr(buf);
    tape_outcome o;

    leanllvm_json_tape(data, (uint64_t)n, max_input, max_depth, max_tokens,
                       (uint64_t *)(void *)(dst + TV_HDR), (uint64_t)cap_words,
                       &o);

    lean_dec(input);
    if (o.status == TAPE_STATUS_NO_MEMORY)
        lean_internal_panic_out_of_memory();

    tv_write_header(dst, &o);
    return o.status | (o.count << 8);
}

/* ---------------------------------------------------------------- V3 ---- */

static uint8_t *v3_arena = NULL;
static size_t v3_cap = 0;
static uint64_t v3_count = 0;
static uint64_t v3_tags = 0;

LEAN_EXPORT uint64_t leanllvm_json_tape_v3(lean_obj_arg input,
                                           uint64_t max_input,
                                           uint64_t max_depth,
                                           uint64_t max_tokens) {
    size_t n = lean_sarray_size(input);
    const uint8_t *data = lean_sarray_cptr(input);
    size_t need = tv_need(n);
    tape_outcome o;

    if (need > v3_cap) {
        uint8_t *na = (uint8_t *)realloc(v3_arena, need);
        if (na == NULL)
            lean_internal_panic_out_of_memory();
        v3_arena = na;
        v3_cap = need;
    }

    leanllvm_json_tape(data, (uint64_t)n, max_input, max_depth, max_tokens,
                       (uint64_t *)(void *)(v3_arena + TV_HDR), (uint64_t)n,
                       &o);

    lean_dec(input);
    if (o.status == TAPE_STATUS_NO_MEMORY)
        lean_internal_panic_out_of_memory();

    tv_write_header(v3_arena, &o);
    v3_count = o.count;
    return o.status;
}

LEAN_EXPORT uint64_t leanllvm_json_tape_v3_count(b_lean_obj_arg doc,
                                                  uint64_t status) {
    (void)doc;
    (void)status;
    return v3_count;
}

/* `StructuralSummary.stepRecord` over the arena's records: kind 0..3 and 6..10
   emit a tag (a string is a key when the next record's kind is 5), 4 and 5
   emit nothing, an unknown kind emits the null tag.  The tag count is kept in
   `v3_tags` for the caller to read. */
LEAN_EXPORT uint64_t leanllvm_json_tape_v3_fold(b_lean_obj_arg doc,
                                                uint64_t count,
                                                uint64_t status) {
    (void)doc;
    (void)status;
    const uint64_t *rec =
        (const uint64_t *)(const void *)(v3_arena + TV_HDR);
    uint64_t h = TV_SEED, tags = 0, i;

    for (i = 0; i < count; i++) {
        uint64_t kind = rec[i] & 0xF;
        uint8_t tag;
        switch (kind) {
        case 0: tag = '['; break;
        case 1: tag = ']'; break;
        case 2: tag = '{'; break;
        case 3: tag = '}'; break;
        case 4: continue;
        case 5: continue;
        case 6: tag = 'n'; break;
        case 7: tag = 't'; break;
        case 8: tag = 'f'; break;
        case 9: tag = '#'; break;
        case 10:
            tag = (i + 1 < count && (rec[i + 1] & 0xF) == 5) ? 'k' : '"';
            break;
        default: tag = 'n'; break;
        }
        h = (h ^ (uint64_t)tag) * TV_PRIME;
        tags++;
    }
    v3_tags = tags;
    return h;
}

LEAN_EXPORT uint64_t leanllvm_json_tape_v3_tags(b_lean_obj_arg doc,
                                                uint64_t digest) {
    (void)doc;
    (void)digest;
    return v3_tags;
}

LEAN_EXPORT size_t leanllvm_json_tape_v3_addr(b_lean_obj_arg doc) {
    (void)doc;
    return (size_t)(uintptr_t)v3_arena;
}

/* ----------------------------------------------------- attribution arms -- */

/* A ByteArray that costs one reference to return. */
static lean_object *empty_array(void) {
    static lean_object *empty = NULL;
    if (empty == NULL)
        empty = lean_alloc_sarray(1, 0, 0);
    lean_inc(empty);
    return empty;
}

/* The call and the crossing, with no work of the call's own. */
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_nop(lean_obj_arg input) {
    lean_dec(input);
    return empty_array();
}

/* The shipped adapter's output allocation, and nothing written into it. */
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_raw(lean_obj_arg input) {
    size_t n = lean_sarray_size(input);
    lean_object *out = lean_alloc_sarray(1, TV_HDR, tv_need(n));
    lean_dec(input);
    return out;
}

/* The allocation plus the adapter's header write and size update. */
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_hdr(lean_obj_arg input) {
    size_t n = lean_sarray_size(input);
    lean_object *out = lean_alloc_sarray(1, TV_HDR, tv_need(n));
    uint8_t *dst = lean_sarray_cptr(out);
    ((uint64_t *)(void *)dst)[0] = 0;
    ((uint64_t *)(void *)dst)[1] = 0;
    lean_dec(input);
    lean_sarray_set_size(out, TV_HDR);
    return out;
}

/* The allocation plus a copy of a real tape's bytes, header included: the
   byte volume an `n`-record tape actually occupies, moved into a fresh
   object.  `src` is borrowed and is a tape the producer wrote. */
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_copy(lean_obj_arg input,
                                                  b_lean_obj_arg src) {
    size_t n = lean_sarray_size(input);
    size_t used = lean_sarray_size(src);
    lean_object *out = lean_alloc_sarray(1, TV_HDR, tv_need(n));
    uint8_t *dst = lean_sarray_cptr(out);
    memcpy(dst, lean_sarray_cptr(src), used);
    lean_dec(input);
    lean_sarray_set_size(out, used);
    return out;
}
