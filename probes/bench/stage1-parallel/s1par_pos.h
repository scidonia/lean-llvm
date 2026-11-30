/* s1par_pos.h -- the entry-position source the stage-1-parallel probe walks.

   `kernel/json/tape_pos.h` produces a block's positions inside the walk's own
   call.  This source produces them ahead of the walk, on the same thread for
   the staged control or on a producer thread for the two-core arms, and hands
   a whole batch of blocks to the walk through a bounded queue.

   A batch holds `batch` blocks, or the document's remainder.  Its positions
   are absolute document offsets, produced by the measured `entry_b8` emitter
   with the block's index as the base, so the walk consumes them exactly as it
   consumes `tape_pos.h`'s.  The escape positions stay in one document-long
   list appended by the producer, and a batch publishes the list's count after
   its own appends; the walk reads a body's escapes only below that count,
   which is the count at the closing quote's block.

   Threaded form: one producer and one consumer, a fixed ring of `nslots`
   batches, and no lock.  The producer spins while the ring is full and the
   consumer spins only when it has no batch; `head`, `tail`, `eof` and `stop`
   are the only shared words, and every handoff is one release store and one
   acquire load.  The spinning is the synchronisation cost, not a hidden
   charge: it is inside the call's timed interval.

   Staged form: the producer runs to the end first, each batch into its own
   slot, and the walk then consumes the slots in order.  That is the measured
   schedule with the same position layout and the same escape appends, so the
   staged and threaded rows differ in the concurrency and its handoffs.

   The walk's scalar rule peeks at the next position, so a refill can occur
   while the grammar is still consuming the previous batch's last position.
   A batch is released only when the walk asks for the next one, which is why
   the producer cannot overwrite a slot the walk still holds. */

#ifndef S1PAR_POS_H
#define S1PAR_POS_H

#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "entry.h"
#include "escape.h"
#include "s1_block.h"

#if defined(__x86_64__)
#include <immintrin.h>
#define S1PAR_RELAX() _mm_pause()
#else
#define S1PAR_RELAX() ((void)0)
#endif

typedef struct S1ParSlot {
    uint32_t *pos;      /* this batch's entry positions, absolute offsets */
    uint64_t *ent;      /* or this batch's entry words, one per block */
    uint64_t npos;      /* positions in `pos` */
    uint64_t xp_end;    /* escape-list count after this batch's appends */
    uint64_t first_blk; /* the batch's first 64-byte block */
    uint64_t nblk;      /* blocks in the batch */
} S1ParSlot;

typedef struct S1ParQueue {
    S1ParSlot *slots;
    uint64_t nslots;
    uint64_t nbatches;     /* set before the producer starts */
    struct __attribute__((aligned(64))) {
        _Atomic uint64_t head; /* batches published; nbatches+1 is the end */
    };
    struct __attribute__((aligned(64))) {
        _Atomic uint64_t tail; /* batches released by the consumer */
    };
    struct __attribute__((aligned(64))) {
        _Atomic int eof;       /* the producer has finished publishing */
        _Atomic int stop;      /* the consumer wants the producer to stop */
    };
} S1ParQueue;

typedef struct __attribute__((aligned(64))) PosStream {
    /* Read-only after init, both threads read it. */
    const uint8_t *win;  /* the padded window the classifier reads */
    uint64_t n;          /* document length, in bytes */
    uint64_t nblk;       /* ceil(n / 64) */
    uint64_t batch;      /* blocks per batch */
    uint32_t *xp;        /* the escape list, appended by the producer */

    /* The producer's own state.  It writes these every block, so the group
       starts on a cache line of its own. */
    struct __attribute__((aligned(64))) {
        s1_carry sc;
        uint64_t prevS;
        uint64_t xcarry[2];
        uint64_t xp_count;   /* the producer's append cursor */
        uint64_t next_blk;   /* the next block a staged producer runs */
    };
    char prod_pad[64];

    /* The consumer's view.  `cur`/`bufi` are the walk's per-position fast
       path; `nxp` is what the walk reads for a body's escape count, and only
       the consumer advances it. */
    struct __attribute__((aligned(64))) {
        uint64_t xp_pub;
        uint64_t *nxp;
        S1ParQueue *q;       /* NULL for the staged form */
        S1ParSlot *cur;      /* the batch being consumed */
        uint64_t cur_idx;    /* batches adopted so far */
        uint64_t bufi;       /* positions consumed from `cur` */
        S1ParSlot *seq_slots;
        uint64_t seq_n;
        int eof;
        int ent_mode;        /* the batch carries entry words, not positions */
        uint32_t *expbuf;    /* the consumer's expansion of one batch */
    };
    char cons_pad[64];

    int utf8_bad;        /* the producer's UTF-8 verdict, read after join */
} PosStream;

/* The producer's per-batch work: classify `nb` blocks starting at `first`,
   derive the entry word, run the emitter into `slot->pos`, append the block's
   escape positions to `*xpc`, and record the published escape count.  This is
   `tape_pos.h`'s `ps_block` body, hoisted so the same text serves all arms. */
static inline void s1par_produce(PosStream *ps, S1ParSlot *slot,
                                 uint64_t first, uint64_t nb, uint64_t *xpc) {
    uint64_t i, k = 0;
    for (i = 0; i < nb; i++) {
        uint64_t blk = first + i;
        const uint8_t *p = ps->win + (blk << 6);
        s1_masks m;
        uint64_t S, ent, lim64;

        leanllvm_json_s1_masks(p, &ps->sc, &m);
        S = ~(m.quote | m.delim | m.in_string | m.ws);
        ent = m.quote | (m.delim & ~m.in_string);
        ent |= S & ~((S << 1) | ps->prevS);
        ps->prevS = S >> 63;
        lim64 = ps->n - (blk << 6);
        if (lim64 < 64) ent &= (1ULL << lim64) - 1ULL;
        k = leanllvm_json_entry_b8(&ent, blk, 1, slot->pos, k);
        leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, blk, ps->xp,
                                  xpc, ps->xcarry);
    }
    slot->first_blk = first;
    slot->nblk = nb;
    slot->npos = k;
    slot->xp_end = *xpc;
}

/* The compact form: the producer leaves the entry word for each block, and the
   consumer runs the measured emitter over a batch when it adopts it.  The
   cross-core handoff is one 64-bit word per block instead of one 32-bit
   position per token; the emitter's cost moves to the consumer's side of the
   queue, where it fills a batch-sized buffer the walk reads. */
static inline void s1par_produce_ent(PosStream *ps, S1ParSlot *slot,
                                     uint64_t first, uint64_t nb,
                                     uint64_t *xpc) {
    uint64_t i;
    for (i = 0; i < nb; i++) {
        uint64_t blk = first + i;
        const uint8_t *p = ps->win + (blk << 6);
        s1_masks m;
        uint64_t S, ent, lim64;

        leanllvm_json_s1_masks(p, &ps->sc, &m);
        S = ~(m.quote | m.delim | m.in_string | m.ws);
        ent = m.quote | (m.delim & ~m.in_string);
        ent |= S & ~((S << 1) | ps->prevS);
        ps->prevS = S >> 63;
        lim64 = ps->n - (blk << 6);
        if (lim64 < 64) ent &= (1ULL << lim64) - 1ULL;
        slot->ent[i] = ent;
        leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, blk, ps->xp,
                                  xpc, ps->xcarry);
    }
    slot->first_blk = first;
    slot->nblk = nb;
    slot->npos = 0;
    slot->xp_end = *xpc;
}


/* Adopt the next published batch, releasing the batch the walk held.  Bounded
   by `nslots`; the producer cannot touch a released slot until this store. */
static inline int s1par_thread_next(PosStream *ps) {
    S1ParQueue *q = ps->q;
    uint64_t spins = 0;
    if (ps->cur) {
        atomic_store_explicit(&q->tail, ps->cur_idx, memory_order_release);
        ps->cur = NULL;
    }
    for (;;) {
        uint64_t head = atomic_load_explicit(&q->head, memory_order_acquire);
        if (ps->cur_idx < q->nbatches && head > ps->cur_idx) {
            S1ParSlot *s = &q->slots[ps->cur_idx % q->nslots];
            ps->cur_idx++;
            ps->cur = s;
            ps->bufi = 0;
            ps->xp_pub = s->xp_end;
            *ps->nxp = ps->xp_pub;
            return 1;
        }
        if (ps->cur_idx >= q->nbatches && head > q->nbatches) {
            ps->eof = 1;
            return 0;
        }
        if (spins++ & 4095)
            S1PAR_RELAX();
        else
            sched_yield();
    }
}

/* The array walk's refill: hand it the adopted batch's positions as a
   contiguous array and its consumed count, advancing the batch when the walk
   has consumed all of the previous one.  `k` is the walk's own cursor, so the
   grammar keeps it in a register and only a batch boundary enters this
   function. */
static __attribute__((noinline)) int s1par_array_refill(PosStream *ps,
        const uint32_t **ep, uint64_t *nep, uint64_t *k) {
    if (ps->ent_mode) {
        if (ps->cur) {
            if (ps->q)
                atomic_store_explicit(&ps->q->tail, ps->cur_idx,
                                      memory_order_release);
            ps->cur = NULL;
        }
        for (;;) {
            uint64_t n;
            if (ps->eof) return 0;
            if (ps->q) {
                if (!s1par_thread_next(ps)) return 0;
            } else if (ps->seq_slots) {
                if (ps->cur_idx >= ps->seq_n) {
                    ps->eof = 1;
                    return 0;
                }
                ps->cur = &ps->seq_slots[ps->cur_idx++];
                ps->xp_pub = ps->cur->xp_end;
                *ps->nxp = ps->xp_pub;
            } else {
                ps->eof = 1;
                return 0;
            }
            n = leanllvm_json_entry_b8(ps->cur->ent, ps->cur->first_blk,
                                       ps->cur->nblk, ps->expbuf, 0);
            if (n) {
                *ep = ps->expbuf;
                *nep = n;
                *k = 0;
                return 1;
            }
            if (ps->q)
                atomic_store_explicit(&ps->q->tail, ps->cur_idx,
                                      memory_order_release);
            ps->cur = NULL;
        }
    }
    if (ps->cur) ps->bufi = *k;
    for (;;) {
        if (ps->cur && ps->bufi < ps->cur->npos) {
            *ep = ps->cur->pos;
            *nep = ps->cur->npos;
            *k = ps->bufi;
            return 1;
        }
        if (ps->eof) return 0;
        if (ps->q) {
            if (!s1par_thread_next(ps)) return 0;
            continue;
        }
        if (ps->seq_slots) {
            if (ps->cur_idx >= ps->seq_n) {
                ps->eof = 1;
                return 0;
            }
            ps->cur = &ps->seq_slots[ps->cur_idx++];
            ps->bufi = 0;
            ps->xp_pub = ps->cur->xp_end;
            *ps->nxp = ps->xp_pub;
            continue;
        }
        ps->eof = 1;
        return 0;
    }
}

#endif /* S1PAR_POS_H */
