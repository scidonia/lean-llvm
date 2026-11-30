/* entry.c -- the entry unit of the measured SIMD JSON pipeline: the `ent` word's
   position emitters, and the table one of them reads.

   The table, its initialiser and the two measured kernels are the measured text
   of kernel/json/measured/xlist.h and kernel/json/measured/s1fuse.h, at the
   line ranges README.md's identity list records, with the arms the measured
   build did not take and the emitters this unit is not deleted (README.md's
   `entry` deletion list; `identity/source-identity.sh --unit entry` applies it
   and diffs).  The two measured kernels and both block loops keep their
   measured names, signatures, formatting and comments, so the token diff and
   the IR diff compare the measured functions rather than a re-spelling of them.
   The third emitter kernel, `s1f_ke_b3`, is this unit's own text, derived from
   the bench prototype `bc_emit3` (README.md records its provenance); it keeps
   the shared block loop and nothing else, and the identity arm lists it as
   extra.  The per-block dispatch below is this unit's own text as well, and is
   extra for the same reason.

   What the measured header calls the entry emitter is a pipeline: the `ent`
   word is computed inline in three places (`s1f_ent_probe`, `s1f_build`,
   `s1f_build2`, none of which is a function over one block), a selector picks a
   kernel per document, and a dispatcher calls it per chunk.  This unit is the
   emitters and nothing else: the word is not computed here, no per-document
   selector is here, and neither the escape list nor the inline emitter of
   `s1f_build` is here.  All four kernels are exported, because proving
   emitters of one stream is the point and the choice between them is not this
   unit's to make.  The fourth, `s1f_k_auto`, is not that selector: it is one
   stream's emitter whose block loop reads the block's own mask count and calls
   the measured kernel that is cheapest at it, a rule measured on the emitters
   alone.

   The four kernels write the same position stream -- the gate compares the
   streams byte for byte -- and differ only in how a block's entry mask becomes
   positions:

     pos8  one 32-byte store per mask byte through the byte table: eight stores
           per block whatever its mask holds, and no serial advance chain.
     b8    eight fixed tzcnt/blsr slots, then a scalar tail.
     b3    three fixed tzcnt/blsr slots, four more above three lanes, then a
           scalar tail above seven; the sparse-document shape.

   `S1F_DEFINE_KERNEL` wraps a kernel into the block loop both share: one mask
   word per block, the base `(uint32_t)((blk0 + i) << 6)`, and the cursor `k`
   threaded through.  It is `noinline` so a caller's chunk costs one call and
   the kernel is a body of its own rather than inlined into every caller.

   The new text is the functions at the end of this file: the four wrappers,
   which restate the block loop's parameters with `const` on `ent`, and
   `leanllvm_json_entry_table`, which fills a caller's 8 KiB from the unit's own
   table so a route can compare the table's content without a second model of
   it.  The pos8 wrapper and the per-block wrapper also check the table's ready
   word and trap when it is clear: the table is filled only by
   `leanllvm_json_entry_table`, and a run that skipped the fill would otherwise
   read zeros and emit a well-formed but wrong position stream. */
#include "entry.h"

#include <immintrin.h>
#include <stdint.h>

/* ----------------------------------------------------------------- table -- */
/* POS8: for each eight-bit mask, the offsets of its set bits, in order, padded
   to eight entries.  A store of a whole row therefore writes the byte's
   positions contiguously at the cursor, and its slots past the popcount are
   overwritten by the next store (or never read). */
static uint32_t xl_pos8[256][8] __attribute__((aligned(32)));
/* Set once, so a second initialisation is a load and a branch rather than a
   refill of 8 KiB. */
static int xl_pos8_ready;

static void xl_pos8_init(void) {
    if (xl_pos8_ready) return;
    for (unsigned m = 0; m < 256; m++) {
        unsigned o = 0;
        for (unsigned t = 0; t < 8; t++)
            if ((m >> t) & 1) xl_pos8[m][o++] = t;
        while (o < 8) xl_pos8[m][o++] = 0;
    }
    xl_pos8_ready = 1;
}

/* ---------------------------------------------------------------- kernels -- */
static inline uint64_t s1f_ke_pos8(uint64_t m, uint32_t base, uint32_t *o) {
    if (!m) return 0;
    for (int b = 0; b < 8; b++) {
        unsigned x = (unsigned)((m >> (8 * b)) & 0xFFu);
        __m256i v = _mm256_load_si256((const __m256i *)xl_pos8[x]);
        v = _mm256_add_epi32(v, _mm256_set1_epi32((int)(base + (uint32_t)(8 * b))));
        _mm256_storeu_si256((__m256i *)o, v);
        o += (uint64_t)__builtin_popcount(x);
    }
    return (uint64_t)__builtin_popcountll(m);
}

static inline uint64_t s1f_ke_b8(uint64_t m, uint32_t base, uint32_t *o) {
    uint64_t n = (uint64_t)__builtin_popcountll(m);
    if (!n) return 0;
    uint64_t c = m;
    o[0] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[1] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[2] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[3] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[4] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[5] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[6] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[7] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    if (n <= 8) return n;
    o += 8;
    uint64_t k = 8;
    while (c) { *o++ = base + (uint32_t)__builtin_ctzll(c); k++; c &= c - 1; }
    return k;
}

static inline uint64_t s1f_ke_b3(uint64_t m, uint32_t base, uint32_t *o) {
    uint64_t n = (uint64_t)__builtin_popcountll(m);
    if (!n) return 0;
    uint64_t c = m;
    o[0] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[1] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[2] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    if (n <= 3) return n;
    o[3] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[4] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[5] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    o[6] = base + (uint32_t)__builtin_ctzll(c); c &= c - 1;
    if (n <= 7) return n;
    o += 7;
    uint64_t k = 7;
    /* The tail carries one position per remaining lane.  Its eight-way
       unrolling is dead on the documents this emitter is selected for: on
       `syn-strings-64k` no block holds more than seven set lanes, so the loop
       is never entered, and on `syn-strings-4m` no block does either.  The
       pragma keeps the loop a counted scalar walk -- the shape the refinement
       proves -- instead of the measured build's partial unroll.

       The decision was measured, not assumed: a paired rdtscp run of the bench
       body `bc_emit3` against a character-identical twin carrying this pragma
       (200 alternating rounds, the four `syn-*` documents) read ratios of
       0.995 and 0.992 on the two selected documents -- within noise, as it must
       be, because the loop is not entered there -- and 1.149 and 1.109 on the
       dense pair, where the unrolled form is ahead and b3 is not selected.  So
       the pragma moves nothing the selected rows execute, and costs nothing
       where this emitter is not used. */
#pragma clang loop unroll(disable)
    while (c) { *o++ = base + (uint32_t)__builtin_ctzll(c); k++; c &= c - 1; }
    return k;
}

#define S1F_DEFINE_KERNEL(NAME, BLOCK)                                        \
static __attribute__((noinline)) uint64_t                                     \
NAME(uint64_t *ent, uint64_t blk0, uint64_t nblk, uint32_t *out, uint64_t k) {\
    for (uint64_t i = 0; i < nblk; i++) {                                     \
        uint64_t m = ent[i];                                                  \
        if (!m) continue;                                                     \
        k += BLOCK(m, (uint32_t)((blk0 + i) << 6), out + k);                   \
    }                                                                         \
    return k;                                                                 \
}
S1F_DEFINE_KERNEL(s1f_k_pos8, s1f_ke_pos8)
S1F_DEFINE_KERNEL(s1f_k_b8, s1f_ke_b8)
S1F_DEFINE_KERNEL(s1f_k_b3, s1f_ke_b3)
#undef S1F_DEFINE_KERNEL

/* ----------------------------------------------- one emitter per block -- */
/* A block is handed to the emitter whose measured cost is lowest at the
   number of positions it must write, which is the population of its mask
   word.  The kernels' cost against that count, ns per block on the EPYC 9B45
   with clang 21 -O3, over a whole stream so the stores are the real
   sequential ones -- and in the block loop below, because a kernel inlined
   next to another does not compile to the same body as one alone:

     positions   b3        b8        pos8      dispatched
       1-3      1.04-1.21 2.22-2.91 4.1-5.5   1.19-1.39
       4-7      2.13-2.15 2.23-2.25 4.09-4.11 2.19-2.20
       8        2.84      2.26      4.10      2.88
       9-12     3.23-4.21 2.99-3.97 4.07-4.15 3.26-4.23
       >= 13    >= 4.53   >= 4.37   4.07-4.08 4.35-4.36

   pos8's cost is its eight fixed table stores: 4.1 ns a block once the
   stream's cursor advances sixteen bytes a block, and 5.5 at two lanes,
   where its 256-byte window advances eight bytes and the same lines are
   rewritten.  b3's is three positions' serial chain below four lanes, seven
   lanes' above, and one per lane past seven.  So b3 is the cheaper of the
   two up to twelve lanes, where its chain meets pos8's constant, and pos8
   from thirteen.  b8 is not in the dispatch: at the emitter alone it is
   faster than b3 from eight to twelve lanes, but inlined here its counted
   tail is unrolled eight ways, which makes it the slower of the two in this
   loop from nine lanes up; at exactly eight lanes it is ahead by half a
   nanosecond, which a single-count exception would buy and a rule should
   not.  The split is read off that curve, not a document: a block is chosen
   for its own mask. */
#ifndef S1F_AUTO_POS8_MIN
#define S1F_AUTO_POS8_MIN 13
#endif

static __attribute__((noinline)) uint64_t
s1f_k_auto(uint64_t *ent, uint64_t blk0, uint64_t nblk, uint32_t *out,
           uint64_t k) {
    for (uint64_t i = 0; i < nblk; i++) {
        uint64_t m = ent[i];
        uint32_t base;
        if (!m) continue;
        base = (uint32_t)((blk0 + i) << 6);
        if ((unsigned)__builtin_popcountll(m) >= S1F_AUTO_POS8_MIN)
            k += s1f_ke_pos8(m, base, out + k);
        else
            k += s1f_ke_b3(m, base, out + k);
    }
    return k;
}

/* ------------------------------------------------------------------- ABI -- */
/* The block loop's parameters, hoisted.  `const` on `ent` is a qualifier and
   not an instruction: the kernel reads the mask word and never writes it, and
   the cast drops a `const` the body does not need to keep.

   POS8 reads the unit's static table, so its wrapper checks the word the
   initialiser sets before the kernel can read it: an unfilled table is all
   zeros, which is a well-formed stream of wrong positions and a plausible
   verdict.  The contract violation is therefore loud, as the stage-2 unit's
   capacity violations are.  B8 reads no table and needs no check. */
uint64_t leanllvm_json_entry_pos8(const uint64_t *ent, uint64_t blk0,
                                  uint64_t nblk, uint32_t *out, uint64_t k) {
    if (!xl_pos8_ready) __builtin_trap();
    return s1f_k_pos8((uint64_t *)ent, blk0, nblk, out, k);
}

uint64_t leanllvm_json_entry_b8(const uint64_t *ent, uint64_t blk0,
                                uint64_t nblk, uint32_t *out, uint64_t k) {
    return s1f_k_b8((uint64_t *)ent, blk0, nblk, out, k);
}

uint64_t leanllvm_json_entry_b3(const uint64_t *ent, uint64_t blk0,
                                uint64_t nblk, uint32_t *out, uint64_t k) {
    return s1f_k_b3((uint64_t *)ent, blk0, nblk, out, k);
}

/* The per-block choice.  Its stream is the other three's; its only state is
   the pos8 table, so it carries pos8's obligation: a call made before
   `leanllvm_json_entry_table` has run traps rather than reading a zeroed
   table. */
uint64_t leanllvm_json_entry_auto(const uint64_t *ent, uint64_t blk0,
                                  uint64_t nblk, uint32_t *out, uint64_t k) {
    if (!xl_pos8_ready) __builtin_trap();
    return s1f_k_auto((uint64_t *)ent, blk0, nblk, out, k);
}

void leanllvm_json_entry_table(uint32_t *dst) {
    xl_pos8_init();
    for (unsigned m = 0; m < 256; m++)
        for (unsigned t = 0; t < 8; t++) dst[m * 8 + t] = xl_pos8[m][t];
}
