/* tape_pipe.c -- the software-pipelined tape producer.

   The measured producer (tape_native.c) runs stage 1 over every 64-byte block
   first, staging the document's whole entry stream in `ep` and its escape
   positions in `xp`, and only then walks that stream.  This producer runs the
   same stage-1 text on block N+1 while the same walk text consumes block N's
   positions, so the classifier and the grammar are in the instruction window
   together without either tight loop being broken up or either stage's code
   being interleaved into the other's.

   The mechanism is a small circular position window.  Stage 1 writes into
   `epbuf`, which is rebased onto the walk's cursor whenever it fills; the walk
   reads positions from it through the same EP_PEEK/EP_TAKE/EP_SKIP interface
   the staged walk uses, and pauses at a block boundary.  Only the entry
   positions are re-used: the escape list is still staged whole, because the
   certified expander takes a flat list and consumes it monotonically.  UTF-8,
   the noncharacter prefilter, the sink and the walk's grammar are the
   measured text.

   `TAPE_PIPE_PROBE` adds rdtsc brackets and counters for a diagnostic build;
   the measured build defines nothing. */

#include "tape_native.h"

#include "entry.h"
#include "escape.h"
#include "s1_block.h"
#include "tape_bodyscan.h"
#include "tape_sink.h"
#include "utf8.h"

#include <stdlib.h>
#include <string.h>

/* `stage2.c`'s decoder slack: the expander's run copies write at most this far
   past the decoded extent (`stage2.h`). */
#define PP_US_SLACK 64

/* Three zero bytes before the document and the widest read past it, as
   `tape_native.c` stages them. */
#define PP_PAD_BEFORE 3
#define PP_PAD_AFTER  128

/* Positions kept ahead of the walk's pause point.  A refusal path's
   `od_gap_recover` looks one position past the cursor; a string body takes
   two positions in one state.  Eight is more than either needs and bounds the
   staging loop. */
#define PP_LOOKAHEAD 8

/* Blocks staged per walk call, i.e. the granularity of the alternation
   between the classifier and the walk.  One block is the tightest pipeline;
   a diagnostic build may raise it to measure the front-end cost of the
   alternation itself. */
#ifndef PP_CHUNK
#define PP_CHUNK 1
#endif

/* The walk's pause and resume through a chunk boundary costs one saved
   cursor; the chunk size is the knobs above, and `PP_SEQ` is a diagnostic
   that stages everything first (the measured schedule) so the walk's own
   rewrite can be priced apart from the alternation. */

/* The position window: entries held between the walk's cursor and the
   producer's.  A block contributes at most 64 entries; the producer is kept
   at most a chunk plus the lookahead ahead, and `entry_b8` writes six slots
   past its count.  One block's window is 1 KiB, which stays in L1; a larger
   diagnostic chunk grows it by just what that chunk can stage. */
#define PP_EP_CAP_MIN 1024
#define PP_EP_CAP                                                             \
    ((PP_CHUNK * 64 + 256) > PP_EP_CAP_MIN ? (PP_CHUNK * 64 + 256)            \
                                           : PP_EP_CAP_MIN)

/* Blocks staged before the first walk call. */
#define PP_AHEAD PP_CHUNK

#ifdef TAPE_PIPE_PROBE
#include <x86intrin.h>
/* 0 stage cycles, 1 walk cycles, 2 copy, 3 utf8, 4 prefilter, 5 malloc,
   6 free, 7 rebase; counters: 8 blocks, 9 pauses, 10 entries, 11 rebases,
   12 words moved, 13 walk calls. */
uint64_t leanllvm_json_tape_pipe_probe[16];
#define PP_OPEN(id) uint64_t pp_t##id = __rdtsc()
#define PP_CLOSE(id)                                                          \
    (leanllvm_json_tape_pipe_probe[id] += (uint64_t)__rdtsc() - pp_t##id)
#else
#define PP_OPEN(id) ((void)0)
#define PP_CLOSE(id) ((void)0)
#endif

/* ------------------------------------------------------------- the sink -- */

typedef struct {
    uint64_t *rec;
    uint64_t cap;
    uint64_t count;
    const uint8_t *doc;
    uint64_t n;
    uint64_t prev_stop;
    uint64_t refuse_reason;
    uint64_t refuse_offset;
    int any_hi;
} TapeWriter;

#define TW_REC(tag, start, stop)                                              \
    ((uint64_t)(tag) | ((uint64_t)(start) << 4) | ((uint64_t)(stop) << 34))

static loads_sink_status tw_push(TapeWriter *t, uint64_t w) {
    if (t->count >= t->cap) return LOADS_SINK_ABORT;
    t->rec[t->count++] = w;
    return LOADS_SINK_OK;
}

static loads_sink_status tw_gap(TapeWriter *t, uint64_t start) {
    uint64_t q = t->prev_stop;
    while (q < start) {
        uint8_t c = t->doc[q];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') { q++; continue; }
        if (c == ',') {
            if (tw_push(t, TW_REC(4, q, q + 1)) != LOADS_SINK_OK)
                return LOADS_SINK_ABORT;
        } else if (c == ':') {
            if (tw_push(t, TW_REC(5, q, q + 1)) != LOADS_SINK_OK)
                return LOADS_SINK_ABORT;
        } else {
            break;
        }
        q++;
    }
    return LOADS_SINK_OK;
}

static loads_sink_status tw_rec(TapeWriter *t, uint64_t tag, uint64_t start,
                                uint64_t stop) {
    loads_sink_status s = tw_gap(t, start);
    if (s != LOADS_SINK_OK) return s;
    s = tw_push(t, TW_REC(tag, start, stop));
    if (s != LOADS_SINK_OK) return s;
    t->prev_stop = stop;
    return LOADS_SINK_OK;
}

static loads_sink_status tw_open_object(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 2, o, o + 1);
}
static loads_sink_status tw_close_object(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 3, o, o + 1);
}
static loads_sink_status tw_open_array(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 0, o, o + 1);
}
static loads_sink_status tw_close_array(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 1, o, o + 1);
}

static loads_sink_status tw_policy(TapeWriter *t, uint64_t o, const uint8_t *p,
                                   size_t n) {
    size_t at, sur;
    if (!t->any_hi) return LOADS_SINK_OK;
    if (tw_body_scan(p, n, &at, &sur) & TW_BODY_NONCHARACTER) {
        t->refuse_reason = TAPE_REJECT_NONCHARACTER;
        t->refuse_offset = o + (uint64_t)at;
        return LOADS_SINK_ABORT;
    }
    return LOADS_SINK_OK;
}

static loads_sink_status tw_body(TapeWriter *t, uint64_t o, uint64_t close,
                                 const uint8_t *p, size_t n, loads_span span) {
    if (span == LOADS_SPAN_INPUT) {
        loads_sink_status s = tw_policy(t, o, p, n);
        if (s != LOADS_SINK_OK) return s;
    }
    return tw_rec(t, 10, o - 1, close + 1);
}

static loads_sink_status tw_key(void *ctx, uint64_t o, uint64_t close,
                                const uint8_t *p, size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, o, close, p, n, span);
}
static loads_sink_status tw_string(void *ctx, uint64_t o, uint64_t close,
                                   const uint8_t *p, size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, o, close, p, n, span);
}
static loads_sink_status tw_number(void *ctx, uint64_t o, const uint8_t *p,
                                   size_t n) {
    (void)p;
    return tw_rec((TapeWriter *)ctx, 9, o, o + (uint64_t)n);
}
static loads_sink_status tw_boolean(void *ctx, uint64_t o, int value) {
    return tw_rec((TapeWriter *)ctx, value ? 7 : 8, o, o + (value ? 4 : 5));
}
static loads_sink_status tw_null(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 6, o, o + 4);
}

static const loads_sink tape_writer_sink = {
    NULL,
    tw_open_object, tw_close_object, tw_open_array, tw_close_array,
    tw_key, tw_string, tw_number, tw_boolean, tw_null
};

/* --------------------------------------------------------------- the walk -- */

/* The walk is this file's text, as in `tape_native.c`: direct sink calls and
   the included stage-2 helpers.  Its entry is the resumable one in
   `tape_walk_pipe.c`; it is the only TU that defines these symbols. */
#define TAPE_WALK_DIRECT 1
#ifndef TAPE_WALK_STAGE2_NAME
#define TAPE_WALK_STAGE2_NAME leanllvm_json_stage2_pipe
#endif
#include "tape_walk_pipe.c"

/* ------------------------------------------------------------- staging -- */

/* The document's final character is complete; the same text `tape_native.c`
   runs after the block scan. */
static int pp_utf8_tail_complete(const uint8_t *b, uint64_t n) {
    uint64_t i, need, cont = 0;
    uint8_t c;
    if (n == 0) return 1;
    i = n - 1;
    while (i > 0 && (b[i] & 0xC0) == 0x80 && cont < 3) {
        i--;
        cont++;
    }
    c = b[i];
    if (c < 0x80) need = 1;
    else if (c >= 0xC2 && c <= 0xDF) need = 2;
    else if (c >= 0xE0 && c <= 0xEF) need = 3;
    else if (c >= 0xF0 && c <= 0xF4) need = 4;
    else return 0;
    return (n - i) == need;
}

/* The walk's reason, as `Reject`'s constructor number (`tape_native.h`). */
static uint64_t pp_reject_of(loads_reason r) {
    switch (r) {
    case LOADS_REASON_UNEXPECTED_END:        return TAPE_REJECT_UNEXPECTED_END;
    case LOADS_REASON_UNEXPECTED_BYTE:       return TAPE_REJECT_UNEXPECTED_BYTE;
    case LOADS_REASON_BAD_LITERAL:           return TAPE_REJECT_BAD_LITERAL;
    case LOADS_REASON_BAD_NUMBER:            return TAPE_REJECT_BAD_NUMBER;
    case LOADS_REASON_UNTERMINATED_STRING:   return TAPE_REJECT_UNTERMINATED_STRING;
    case LOADS_REASON_BAD_ESCAPE:            return TAPE_REJECT_BAD_ESCAPE;
    case LOADS_REASON_BAD_UTF8:              return TAPE_REJECT_BAD_UTF8;
    case LOADS_REASON_UNPAIRED_SURROGATE:    return TAPE_REJECT_UNPAIRED_SURROGATE;
    case LOADS_REASON_CONTROL_CHARACTER:     return TAPE_REJECT_CONTROL_CHARACTER;
    case LOADS_REASON_EXPECTED_COLON:        return TAPE_REJECT_EXPECTED_COLON;
    case LOADS_REASON_EXPECTED_COMMA:        return TAPE_REJECT_EXPECTED_COMMA;
    case LOADS_REASON_EXPECTED_CLOSE_BRACKET:return TAPE_REJECT_EXPECTED_CLOSE_BRACKET;
    case LOADS_REASON_EXPECTED_CLOSE_BRACE:  return TAPE_REJECT_EXPECTED_CLOSE_BRACE;
    case LOADS_REASON_TRAILING_DATA:         return TAPE_REJECT_TRAILING_DATA;
    case LOADS_REASON_BYTE_ORDER_MARK:       return TAPE_REJECT_BYTE_ORDER_MARK;
    case LOADS_REASON_NONCHARACTER:          return TAPE_REJECT_NONCHARACTER;
    default:                                 return TAPE_REJECT_NONE;
    }
}

static uint64_t pp_literal_of(const uint8_t *b, uint64_t n, uint64_t off) {
    uint64_t i = off;
    if (n == 0) return 0;
    if (i >= n) i = n - 1;
    while (i > 0) {
        uint8_t c = b[i - 1];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) i--;
        else break;
    }
    if (b[i] == 'n') return 0;
    if (b[i] == 't') return 1;
    if (b[i] == 'f') return 2;
    return 0;
}

/* The producer's side of the window.  `base` is the absolute entry index of
   `epbuf[0]`, `staged` the absolute count written, `b` the next block.  The
   carry records are stage 1's own, carried block to block exactly as the
   measured loop carries them. */
typedef struct {
    const uint8_t *win;
    uint64_t n, nblk;
    uint64_t b;
    uint64_t base, staged;
    uint32_t *epbuf;
    uint64_t cap;
    uint32_t *xp;
    uint64_t *nxp;
    uint64_t *kend;
    uint64_t prevS;
    s1_carry sc;
    uint64_t xcarry[2];
} PipeProd;

/* Move the unconsumed tail down so the window starts at the walk's cursor.
   Called only between walk calls and before a stage write; `k` is never
   beyond `staged`, so the tail is exactly what the walk has not read. */
static int pp_rebase(PipeProd *p, uint64_t k) {
    uint64_t rel, tail;
    if (k < p->base) return 0;
    rel = k - p->base;
    tail = p->staged - k;
    if (tail + 72 > p->cap) return 0;      /* the window is too small */
    if (rel) {
        PP_OPEN(7);
        memmove(p->epbuf, p->epbuf + rel, (size_t)tail * sizeof(uint32_t));
        PP_CLOSE(7);
#ifdef TAPE_PIPE_PROBE
        leanllvm_json_tape_pipe_probe[11]++;
        leanllvm_json_tape_pipe_probe[12] += tail;
#endif
        p->base = k;
        p->staged = k + tail;
    }
    return 1;
}

/* Stage one 64-byte block: `tape_native.c`'s block body, writing positions
   into the reusable window instead of a document-long array. */
static inline int pp_stage_one(PipeProd *p, uint64_t k) {
    const uint8_t *pp;
    s1_masks m;
    uint64_t S, ent, lim64;

    if ((p->staged - p->base) + 72 > p->cap && !pp_rebase(p, k))
        return 0;
    pp = p->win + (p->b << 6);
    leanllvm_json_s1_masks(pp, &p->sc, &m);
    S = ~(m.quote | m.delim | m.in_string | m.ws);
    ent = m.quote | (m.delim & ~m.in_string);
    ent |= S & ~((S << 1) | p->prevS);
    p->prevS = S >> 63;
    lim64 = p->n - (p->b << 6);
    if (lim64 < 64) ent &= (1ULL << lim64) - 1ULL;
    p->staged = p->base + leanllvm_json_entry_b8(&ent, p->b, 1, p->epbuf,
                                                  p->staged - p->base);
    leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, p->b, p->xp,
                              p->nxp, p->xcarry);
    p->kend[p->b] = p->staged;
    p->b++;
#ifdef TAPE_PIPE_PROBE
    leanllvm_json_tape_pipe_probe[8]++;
    leanllvm_json_tape_pipe_probe[10] = p->staged;
#endif
    return 1;
}

/* ------------------------------------------------------------- the entry -- */

uint64_t leanllvm_json_tape_pipe(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec, uint64_t cap,
                                 tape_outcome *out) {
    uint64_t nblk, xp_words, scratch_bytes, window_bytes, bytes, ep_cap;
    unsigned char *mem;
    uintptr_t at;
    uint32_t *xp, *epbuf;
    uint64_t *kend;
    uint8_t *scratch;
    uint8_t *window;
    const uint8_t *win;
    TapeWriter tw;
    loads_limits lim;
    loads_error err;
    uint64_t nxp = 0;
    int oom = 0;

    out->status = TAPE_STATUS_OK;
    out->reason = TAPE_REJECT_NONE;
    out->found = 0;
    out->lit = 0;
    out->offset = 0;
    out->count = 0;

    if (n > max_input || n > TAPE_INPUT_BOUND) {
        out->status = TAPE_STATUS_INPUT_TOO_LONG;
        out->offset = n;
        return out->status;
    }
    if (n >= 3 && data[0] == 0xEF && data[1] == 0xBB && data[2] == 0xBF) {
        out->status = TAPE_STATUS_INVALID;
        out->reason = TAPE_REJECT_BYTE_ORDER_MARK;
        return out->status;
    }

    nblk = (n + 63) >> 6;
    xp_words = nblk * 64 + 72;
    scratch_bytes = n + PP_US_SLACK;
    window_bytes = PP_PAD_BEFORE + n + PP_PAD_AFTER;
    /* `PP_SEQ` is a diagnostic build: stage the whole document before the
       walk, as the measured producer does, so the walk's own rewrite can be
       priced without any interleaving. */
#ifdef PP_SEQ
    ep_cap = xp_words;
#else
    ep_cap = PP_EP_CAP;
#endif
    bytes = xp_words * 4 + (nblk ? nblk : 1) * 8 + ep_cap * 4 +
            scratch_bytes + window_bytes + 64;
    if (bytes > (uint64_t)SIZE_MAX) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    PP_OPEN(5);
    mem = (unsigned char *)malloc((size_t)bytes);
    PP_CLOSE(5);
    if (!mem) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    at = ((uintptr_t)mem + 15) & ~(uintptr_t)15;
    xp = (uint32_t *)at;
    at += (uintptr_t)xp_words * sizeof(uint32_t);
    at = (at + 7) & ~(uintptr_t)7;
    kend = (uint64_t *)at;
    at += (uintptr_t)(nblk ? nblk : 1) * sizeof(uint64_t);
    at = (at + 15) & ~(uintptr_t)15;
    epbuf = (uint32_t *)at;
    at += ep_cap * sizeof(uint32_t);
    scratch = (uint8_t *)at;
    at += scratch_bytes;
    window = (uint8_t *)at;
    win = window + PP_PAD_BEFORE;

    PP_OPEN(2);
    memset(window, 0, PP_PAD_BEFORE);
    memset((uint8_t *)win + n, 0, PP_PAD_AFTER);
    memcpy(window + PP_PAD_BEFORE, data, (size_t)n);
    PP_CLOSE(2);

    PP_OPEN(3);
    if (leanllvm_json_utf8(win, n, 0) != 0 || !pp_utf8_tail_complete(win, n)) {
        PP_CLOSE(3);
        PP_OPEN(6);
        free(mem);
        PP_CLOSE(6);
        out->status = TAPE_STATUS_INVALID;
        out->reason = TAPE_REJECT_BAD_UTF8;
        out->offset = n;
        return out->status;
    }
    PP_CLOSE(3);

    lim.max_input_bytes = max_input;
    lim.max_depth = max_depth;
    lim.max_tokens = max_tokens;

    tw.rec = rec;
    tw.cap = cap;
    tw.count = 0;
    tw.doc = data;
    tw.n = n;
    tw.prev_stop = 0;
    tw.refuse_reason = 0;
    tw.refuse_offset = 0;
    PP_OPEN(4);
    /* The measured entry gates the prefilter on the document having a quote;
       a document without one delivers no body, so the weaker test is the
       same decision and can be made once, before the first stage write. */
    tw.any_hi = tw_has_nonchar_byte(data, n);
    PP_CLOSE(4);

    {
        PipeProd pp;
        PipeWalk pw;
        PipeEp eps;
        loads_sink sink = tape_writer_sink;
        loads_result r = LOADS_OK;
        uint64_t kabs = 0, ngroups, gcur = 0;
        int last = 0;

        memset(&pp, 0, sizeof pp);
        memset(&pw, 0, sizeof pw);
        memset(&pp.sc, 0, sizeof pp.sc);
        pw.state = PP_ST_VALUE;
        pp.win = win;
        pp.n = n;
        pp.nblk = nblk;
        pp.epbuf = epbuf;
        pp.cap = ep_cap;
        pp.xp = xp;
        pp.nxp = &nxp;
        pp.kend = kend;

        sink.ctx = &tw;

        PP_OPEN(0);
#ifdef PP_SEQ
        ngroups = 1;
        while (pp.b < nblk)
            if (!pp_stage_one(&pp, kabs)) { oom = 1; break; }
#else
        ngroups = nblk ? (nblk + PP_CHUNK - 1) / PP_CHUNK : 1;
        while (pp.b < nblk && pp.b < PP_AHEAD)
            if (!pp_stage_one(&pp, kabs)) { oom = 1; break; }
#endif
        PP_CLOSE(0);
        if (oom) goto walk_done;

        for (;;) {
            uint64_t glast = 0, gend = 0;

            if (!nblk) {
                eps.buf = epbuf;
                eps.staged = 0;
                eps.kend = UINT64_MAX;
                r = leanllvm_json_walk_pipe(&pw, &eps, data, win, n, xp, nxp,
                                            scratch, scratch_bytes, &lim,
                                            &sink, &err);
#ifdef TAPE_PIPE_PROBE
                leanllvm_json_tape_pipe_probe[13]++;
#endif
                break;
            }

            /* The walk's cursor is window-relative; the driver and the group
               boundaries are absolute.  Rebase only when the window's front
               is half consumed, and restart the cursor at its new slot 0. */
            kabs = pp.base + pw.k;
            if (pw.k > ep_cap / 2) {
                if (!pp_rebase(&pp, kabs)) { oom = 1; break; }
                pw.k = 0;
            }

            /* Staging is what runs between two walk calls; it never runs from
               inside the walk.  Stage the current group's end first (it
               defines the pause point), then keep `PP_LOOKAHEAD` positions
               past it for the walk's refusal paths. */
            PP_OPEN(0);
            for (;;) {
                glast = (gcur + 1) * PP_CHUNK;
                if (glast > nblk) glast = nblk;
                while (pp.b < glast)
                    if (!pp_stage_one(&pp, kabs)) { oom = 1; break; }
                if (oom) break;
                gend = kend[glast - 1];
                if (kabs < gend || gcur + 1 >= ngroups) break;
                gcur++;
            }
            if (!oom)
                while (pp.b < nblk && pp.staged < gend + PP_LOOKAHEAD)
                    if (!pp_stage_one(&pp, kabs)) { oom = 1; break; }
            PP_CLOSE(0);
            if (oom) break;

            /* A stage write may have rebased the window; the cursor is the
               same absolute position, so re-express it against the base. */
            pw.k = kabs - pp.base;
            last = (pp.b == nblk && gcur + 1 >= ngroups);
            eps.buf = epbuf;
            eps.staged = pp.staged - pp.base;
            eps.kend = last ? UINT64_MAX : (gend - pp.base);

            PP_OPEN(1);
            r = leanllvm_json_walk_pipe(&pw, &eps, data, win, n, xp, nxp,
                                        scratch, scratch_bytes, &lim, &sink,
                                        &err);
            PP_CLOSE(1);
#ifdef TAPE_PIPE_PROBE
            leanllvm_json_tape_pipe_probe[13]++;
            if (r == PP_PAUSED) leanllvm_json_tape_pipe_probe[9]++;
#endif
            if (r != PP_PAUSED) break;
        }

        if (r == LOADS_OK) {
            out->status = TAPE_STATUS_OK;
            out->count = tw.count;
        } else if (r == LOADS_INVALID) {
            out->status = TAPE_STATUS_INVALID;
            out->reason = pp_reject_of(err.reason);
            out->offset = err.offset;
            if (out->reason == TAPE_REJECT_UNEXPECTED_BYTE)
                out->found = err.offset < n ? data[err.offset] : 0;
            else if (out->reason == TAPE_REJECT_BAD_LITERAL)
                out->lit = pp_literal_of(data, n, err.offset);
        } else if (r == LOADS_LIMIT) {
            if (err.reason == LOADS_REASON_DEPTH_EXCEEDED) {
                out->status = TAPE_STATUS_DEPTH_EXCEEDED;
                out->offset = err.offset;
            } else {
                out->status = TAPE_STATUS_OUT_OF_CAPACITY;
                out->offset = err.offset;
            }
        } else if (r == LOADS_ABORTED) {
            if (tw.refuse_reason != 0) {
                out->status = TAPE_STATUS_INVALID;
                out->reason = tw.refuse_reason;
                out->offset = tw.refuse_offset;
            } else {
                out->status = TAPE_STATUS_OUT_OF_CAPACITY;
                out->offset = err.offset;
            }
        } else if (r == LOADS_NO_MEMORY || oom) {
            out->status = TAPE_STATUS_NO_MEMORY;
        }
    }

walk_done:
    if (oom) out->status = TAPE_STATUS_NO_MEMORY;

    PP_OPEN(6);
    free(mem);
    PP_CLOSE(6);
    return out->status;
}
