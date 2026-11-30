/* tape_pos.h -- the fused producer's entry-position stream.

   `tape_native.c` stages the whole document's entry positions in `ep` and then
   walks them.  This stream produces the same positions, in the same order, from
   one 64-byte block at a time: it runs the proved classifier and the entry
   word's derivation on the next block only when the walk asks for a position
   the current block does not hold, and it appends that block's escape
   positions to the caller's `xp` list at the same moment.  A block's positions
   and its escape positions are therefore computed once, when the grammar first
   needs the block, instead of being written to two arrays over the whole
   document and read back later.

   Two deliveries of one block's positions are built from this text:

     - the default hands one position at a time out of the entry word, with
       `ctz`/`blsr` per position;
     - `TAPE_POS_BUFFER` runs the proved `entry_b8` emitter over the block into
       a 64-position buffer that stays in L1, and hands positions out of that.
       This is the block-at-a-time form: the classifier still runs block by
       block and nothing is staged for the document, but the entry word is
       decoded by the measured emitter rather than a scalar loop.

   The classification, the entry word, the final-block mask, the carry into the
   next block and the escape list are the same expressions and the same calls
   `tape_native.c` makes in its block loop; the only thing that moves is when
   they run.  Nothing here decides validity: a position is delivered to the
   walk, and the walk's grammar is the judge.

   The walk's scalar rule reads the next position without consuming it, so the
   stream exposes peek, skip and take over the one position it is holding (or
   over the block buffer's cursor).  A position is produced at most one block
   before it is consumed and at least in the block that holds it.

   The escape list is shared with the walk's expander through `*nxp`, exactly as
   in the staged producer.  A block is appended before any of its positions is
   delivered, so a string body whose closing quote has been delivered has its
   whole body's escape list already in `xp`: `s2_string_body` reads only entries
   below the body's end. */

#ifndef LEANLLVM_KERNEL_JSON_TAPE_POS_H
#define LEANLLVM_KERNEL_JSON_TAPE_POS_H

#include <stdint.h>

#include "entry.h"
#include "escape.h"
#include "s1_block.h"

/* The buffer's capacity: one block's entry word cannot set more than 64 lanes,
   and `entry_b8` writes up to six slots past its count. */
#define PS_BUF_WORDS 72

typedef struct {
    const uint8_t *win;   /* the padded window the classifier reads */
    uint64_t n;           /* document length, in bytes */
    uint64_t nblk;        /* ceil(n / 64) */
    uint64_t blk;         /* the next block the classifier has not run on */
    uint64_t base;        /* the block `ent` belongs to, as a byte offset */
    uint64_t ent;         /* the entry bits still to deliver (scalar form) */
    uint64_t prevS;       /* the previous block's last scalar-lane bit */
    s1_carry sc;          /* the classifier's carry */
    uint64_t xcarry[2];   /* the escape list's carry */
    uint32_t *xp;         /* the caller's escape list */
    uint64_t *nxp;        /* the escape list's count */
#ifdef TAPE_POS_BUFFER
    uint32_t buf[PS_BUF_WORDS]; /* the block's positions, in document order */
    uint64_t bufn;              /* positions in `buf` */
    uint64_t bufi;              /* the next one */
#else
    uint32_t pending;     /* the next position, valid when `have` is set */
    int have;
#endif
    uint32_t nextslot[2]; /* the next position, as a one-entry index */
    int eof;
} PosStream;

static inline void ps_init(PosStream *ps, const uint8_t *win, uint64_t n,
                           uint32_t *xp, uint64_t *nxp) {
    ps->win = win;
    ps->n = n;
    ps->nblk = (n + 63) >> 6;
    ps->blk = 0;
    ps->base = 0;
    ps->ent = 0;
    ps->prevS = 0;
    ps->sc.esc_open = 0;
    ps->sc.esc_ppar = 0;
    ps->sc.im_carry = 0;
    ps->xcarry[0] = 0;
    ps->xcarry[1] = 0;
    ps->xp = xp;
    ps->nxp = nxp;
    *nxp = 0;
#ifdef TAPE_POS_BUFFER
    ps->bufn = 0;
    ps->bufi = 0;
#else
    ps->pending = 0;
    ps->have = 0;
#endif
    ps->nextslot[0] = 0;
    ps->nextslot[1] = 0;
    ps->eof = 0;
}

/* Classify one more block: the classifier, the entry word, the final-block
   mask, the escape list, and the delivery of the block's positions. */
static inline void ps_block(PosStream *ps) {
    uint64_t i = ps->blk++;
    const uint8_t *p = ps->win + (i << 6);
    uint64_t S, ent, lim64;
    s1_masks m;

    leanllvm_json_s1_masks(p, &ps->sc, &m);
    S = ~(m.quote | m.delim | m.in_string | m.ws);
    ent = m.quote | (m.delim & ~m.in_string);
    ent |= S & ~((S << 1) | ps->prevS);
    ps->prevS = S >> 63;
    lim64 = ps->n - (i << 6);
    if (lim64 < 64) ent &= (1ULL << lim64) - 1ULL;
#ifndef TAPE_FUSED_ABLATE_ESC
    leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i, ps->xp,
                              ps->nxp, ps->xcarry);
#endif
    ps->base = i << 6;
#ifdef TAPE_POS_BUFFER
    ps->bufn = leanllvm_json_entry_b8(&ent, i, 1, ps->buf, 0);
    ps->bufi = 0;
#else
    ps->ent = ent;
#endif
}

#ifdef TAPE_POS_BUFFER
/* The cold half of the buffered delivery: classify blocks until one holds a
   position or the document is exhausted.  Kept out of line so the grammar's
   per-position path is a compare against `bufn` and one array read. */
static __attribute__((noinline)) int ps_refill(PosStream *ps) {
    while (ps->blk < ps->nblk) {
        ps_block(ps);
        if (ps->bufi < ps->bufn) return 1;
    }
    ps->eof = 1;
    return 0;
}
#endif

/* Produce the next position, or discover that the stream is exhausted.  One
   block is classified per pass at most; a block with no entry bits costs one
   classification and nothing else. */
static inline int ps_fill(PosStream *ps) {
#ifdef TAPE_POS_BUFFER
    if (ps->bufi < ps->bufn) return 1;
    return ps_refill(ps);
#else
    if (ps->have) return 1;
    if (ps->eof) return 0;
    for (;;) {
        if (ps->ent) {
            uint64_t t = (uint64_t)__builtin_ctzll(ps->ent);
            uint64_t pos = ps->base + t;
            ps->ent &= ps->ent - 1;
            if (pos < ps->n) {
                ps->pending = (uint32_t)pos;
                ps->have = 1;
                return 1;
            }
            continue;
        }
        if (ps->blk >= ps->nblk) {
            ps->eof = 1;
            return 0;
        }
        ps_block(ps);
    }
#endif
}

static inline int ps_left(PosStream *ps) { return ps_fill(ps); }

static inline uint32_t ps_peek(PosStream *ps) {
    (void)ps_fill(ps);
#ifdef TAPE_POS_BUFFER
    return ps->buf[ps->bufi];
#else
    return ps->pending;
#endif
}

static inline uint32_t ps_take(PosStream *ps) {
    uint32_t p;
    (void)ps_fill(ps);
#ifdef TAPE_POS_BUFFER
    p = ps->buf[ps->bufi++];
#else
    p = ps->pending;
    ps->have = 0;
#endif
    return p;
}

static inline void ps_skip(PosStream *ps) {
    (void)ps_fill(ps);
#ifdef TAPE_POS_BUFFER
    ps->bufi++;
#else
    ps->have = 0;
#endif
}

/* The next position as a one-entry index, for `od_gap_recover`'s lookahead on
   a refusal path.  `n` is the stream's end-of-document position, which is what
   the staged walk's `k >= nep` branch passes there. */
static inline const uint32_t *ps_nextslot(PosStream *ps) {
    ps->nextslot[0] = ps_left(ps) ? ps_peek(ps) : (uint32_t)ps->n;
    return ps->nextslot;
}

#endif /* LEANLLVM_KERNEL_JSON_TAPE_POS_H */
