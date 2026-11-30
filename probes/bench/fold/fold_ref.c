/* fold_ref.c -- the reference fold in C over a packed tape.
 *
 * The tape is the one `kernel/json/tape_native.c` wrote: a two-word header and
 * one little-endian 64-bit record per token, kind in bits 0..3.  This fold is
 * `StructuralSummary.stepRecord` kind for kind, so a digest difference is a
 * difference about the tape, not about the fold.
 *
 * `leanllvm_fold_ref(buf, count, out)` returns FNV-1a's digest and writes the
 * emitted-tag count at `out[0..8)`; the caller allocated `out` outside the
 * timed region.  The record word is one unaligned 64-bit load, which is what
 * Lean cannot express over a `ByteArray`.
 */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

#define FOLD_SEED  0xcbf29ce484222325ULL
#define FOLD_PRIME 1099511628211ULL
#define FOLD_HDR   16u

static inline uint64_t fold_load64(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, 8);
    return v;
}

static inline uint8_t fold_tag(uint64_t kind) {
    switch (kind) {
    case 0: return '[';
    case 1: return ']';
    case 2: return '{';
    case 3: return '}';
    case 4: return 0;
    case 5: return 0;
    case 6: return 'n';
    case 7: return 't';
    case 8: return 'f';
    case 9: return '#';
    case 10: return '"';
    default: return 'n';
    }
}

LEAN_EXPORT uint64_t leanllvm_fold_ref(b_lean_obj_arg buf, uint64_t count,
                                       b_lean_obj_arg out) {
    const uint8_t *base = lean_sarray_cptr(buf);
    uint8_t *o = lean_sarray_cptr(out);
    uint64_t h = FOLD_SEED, tags = 0, i;

    for (i = 0; i < count; i++) {
        uint64_t kind = fold_load64(base + FOLD_HDR + 8 * i) & 0xF;
        uint8_t tag;
        if (kind == 10) {
            tag = (i + 1 < count &&
                   (fold_load64(base + FOLD_HDR + 8 * (i + 1)) & 0xF) == 5)
                      ? 'k'
                      : '"';
        } else {
            tag = fold_tag(kind);
        }
        if (tag != 0) {
            h = (h ^ (uint64_t)tag) * FOLD_PRIME;
            tags++;
        }
    }
    memcpy(o, &tags, 8);
    memcpy(o + 8, &h, 8);
    return h;
}
