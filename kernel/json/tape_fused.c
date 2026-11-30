/* tape_fused.c -- the block-at-a-time fused producer.

   The staged producer (`tape_native.c`) runs stage 1 over every block, writes
   one entry position per token into `ep` and one escape position per special
   byte into `xp`, validates UTF-8, and then walks `ep` with `xp` beside it.
   This producer runs the same classifier and the same entry-word derivation
   for one block when the walk first needs a position from it (`tape_pos.h`),
   appends that block's escape positions at the same moment, and lets the walk
   consume positions as they appear.  The packed records, the refusal reason
   and the offset are the staged producer's: the grammar is the same walk text
   (`tape_walk.c`, compiled with `TAPE_WALK_STREAM`), the expander is the same
   certified `s2_string_body`, and the sink writes the same words.

   What is fused, and what is not:

     - entry positions are not staged at all; the block that holds a position
       is classified when the grammar asks for it, with one block of lookahead
       for the scalar rule;
     - escape positions are still staged, because the certified expander takes
       a list; they are appended block by block and consumed as the walk moves;
     - UTF-8 validation and the whole-document noncharacter prefilter still run
       before the walk, as they do in the staged producer;
     - the records are written as each token's kind and span become known.  A
       scalar's span is known at the next entry position; a string's at its
       closing quote.  No token is revisited.

   `TAPE_FUSED_ABLATE_REC`, `TAPE_FUSED_ABLATE_NC` and
   `TAPE_FUSED_STAGE1_ONLY` are diagnostic builds: the first writes no records
   and reads no separators, the second skips the noncharacter policy and its
   prefilter, and the third drains the classifier without walking.  They exist
   to attribute the measured call's time; the measured build defines none of
   them.  `TAPE_FUSED_PROBE` brackets the same phases with `rdtsc`. */

#include "tape_fused.h"

#include "escape.h"
#include "s1_block.h"
#include "tape_bodyscan.h"
#include "tape_pos.h"
#include "tape_sink.h"
#include "utf8.h"

#include <stdlib.h>
#include <string.h>

#ifdef TAPE_FUSED_PROBE
#include <x86intrin.h>
/* 0 block classification, 1 escape list, 2 expander, 3 policy, 4 copy,
   5 UTF-8, 6 prefilter, 7 walk, 8 malloc, 9 free. */
uint64_t leanllvm_json_tape_fused_probe[10];
#define TF_BRACKET_OPEN(id) uint64_t tf_t##id = __rdtsc()
#define TF_BRACKET_CLOSE(id)                                                  \
    (leanllvm_json_tape_fused_probe[id] += (uint64_t)__rdtsc() - tf_t##id)
#else
#define TF_BRACKET_OPEN(id) ((void)0)
#define TF_BRACKET_CLOSE(id) ((void)0)
#endif

/* `stage2.c`'s decoder slack, the same bound `tape_native.c` stages. */
#define TF_US_SLACK 64
#define TF_PAD_BEFORE 3
#define TF_PAD_AFTER  128

/* ------------------------------------------------------------- the sink -- */

#define TW_PRIME 1099511628211ULL
#define TW_SEED  0xcbf29ce484222325ULL

typedef struct {
    uint64_t *rec;
    uint64_t cap;
    uint64_t count;       /* records, or tags when `summary` */
    const uint8_t *doc;
    uint64_t n;
    uint64_t prev_stop;
    uint64_t refuse_reason;
    uint64_t refuse_offset;
    int any_hi;
    int summary;
    uint64_t digest;
} TapeWriter;

#define TW_REC(tag, start, stop)                                              \
    ((uint64_t)(tag) | ((uint64_t)(start) << 4) | ((uint64_t)(stop) << 34))

static loads_sink_status tw_push(TapeWriter *t, uint64_t w) {
    if (t->count >= t->cap) return LOADS_SINK_ABORT;
    t->rec[t->count++] = w;
    return LOADS_SINK_OK;
}

/* Separator recovery, `tape_native.c`'s: the walk's gaps contain only
   whitespace and the one `,` or `:`, so a skip to the next token's start
   recovers the separator's own span. */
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
#ifdef TAPE_FUSED_ABLATE_REC
    (void)t;
    (void)start;
    (void)stop;
    return LOADS_SINK_OK;
#else
    loads_sink_status s = tw_gap(t, start);
    if (s != LOADS_SINK_OK) return s;
    s = tw_push(t, TW_REC(tag, start, stop));
    if (s != LOADS_SINK_OK) return s;
    t->prev_stop = stop;
    return LOADS_SINK_OK;
#endif
}

/* One event: the record the staged sink writes, or the tag the consumer folds.
   A string is a key or a value by the callback that delivered it, so the
   checksum needs no lookahead. */
static loads_sink_status tw_event(TapeWriter *t, uint64_t kind, uint8_t tag,
                                  uint64_t start, uint64_t stop) {
    if (t->summary) {
        t->digest = (t->digest ^ (uint64_t)tag) * TW_PRIME;
        t->count++;
        return LOADS_SINK_OK;
    }
    return tw_rec(t, kind, start, stop);
}

static loads_sink_status tw_open_object(void *ctx, uint64_t o) {
    return tw_event((TapeWriter *)ctx, 2, '{', o, o + 1);
}
static loads_sink_status tw_close_object(void *ctx, uint64_t o) {
    return tw_event((TapeWriter *)ctx, 3, '}', o, o + 1);
}
static loads_sink_status tw_open_array(void *ctx, uint64_t o) {
    return tw_event((TapeWriter *)ctx, 0, '[', o, o + 1);
}
static loads_sink_status tw_close_array(void *ctx, uint64_t o) {
    return tw_event((TapeWriter *)ctx, 1, ']', o, o + 1);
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

static loads_sink_status tw_body(TapeWriter *t, uint8_t tag, uint64_t o,
                                 uint64_t close, const uint8_t *p, size_t n,
                                 loads_span span) {
    if (span == LOADS_SPAN_INPUT) {
        loads_sink_status s = tw_policy(t, o, p, n);
        if (s != LOADS_SINK_OK) return s;
    }
    return tw_event(t, 10, tag, o - 1, close + 1);
}

static loads_sink_status tw_key(void *ctx, uint64_t o, uint64_t close,
                                const uint8_t *p, size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, 'k', o, close, p, n, span);
}
static loads_sink_status tw_string(void *ctx, uint64_t o, uint64_t close,
                                   const uint8_t *p, size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, '"', o, close, p, n, span);
}
static loads_sink_status tw_number(void *ctx, uint64_t o, const uint8_t *p,
                                   size_t n) {
    (void)p;
    return tw_event((TapeWriter *)ctx, 9, '#', o, o + (uint64_t)n);
}
static loads_sink_status tw_boolean(void *ctx, uint64_t o, int value) {
    return tw_event((TapeWriter *)ctx, value ? 7 : 8, value ? 't' : 'f', o,
                    o + (value ? 4 : 5));
}
static loads_sink_status tw_null(void *ctx, uint64_t o) {
    return tw_event((TapeWriter *)ctx, 6, 'n', o, o + 4);
}

static const loads_sink tape_writer_sink = {
    NULL,
    tw_open_object, tw_close_object, tw_open_array, tw_close_array,
    tw_key, tw_string, tw_number, tw_boolean, tw_null
};

/* --------------------------------------------------------------- the walk -- */

#define TAPE_WALK_DIRECT 1
#define TAPE_WALK_STREAM 1
#ifndef TAPE_WALK_STAGE2_NAME
#define TAPE_WALK_STAGE2_NAME leanllvm_json_stage2_fused
#endif
#include "tape_walk.c"

/* ------------------------------------------------------------- staging -- */

static int tf_utf8_tail_complete(const uint8_t *b, uint64_t n) {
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

static uint64_t tf_reject_of(loads_reason r) {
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

static uint64_t tf_literal_of(const uint8_t *b, uint64_t n, uint64_t off) {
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

/* ------------------------------------------------------------- the entry -- */

#ifndef TAPE_FUSED_NAME
#define TAPE_FUSED_NAME leanllvm_json_tape_fused
#endif

static uint64_t tf_run(const uint8_t *data, uint64_t n, uint64_t max_input,
                       uint64_t max_depth, uint64_t max_tokens, uint64_t *rec,
                       uint64_t cap, tape_outcome *out, int summary,
                       uint64_t *digest_out) {
    uint64_t nblk, xp_words, scratch_bytes, window_bytes, bytes;
    unsigned char *mem;
    uintptr_t at;
    uint32_t *xp;
    uint8_t *scratch;
    uint8_t *window;
    const uint8_t *win;
    TapeWriter tw;
    PosStream ps;
    loads_limits lim;
    loads_error err;
    uint64_t nxp = 0;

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

    /* The escape list is the one array still staged.  Its bound is stage 1's:
       at most one position per byte, and the last call writes up to 72 slots
       past its own count (`escape.h`). */
    nblk = (n + 63) >> 6;
    xp_words = nblk * 64 + 72;
    scratch_bytes = n + TF_US_SLACK;
    window_bytes = TF_PAD_BEFORE + n + TF_PAD_AFTER;
    bytes = xp_words * 4 + scratch_bytes + window_bytes + 32;
    if (bytes > (uint64_t)SIZE_MAX) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    TF_BRACKET_OPEN(8);
    mem = (unsigned char *)malloc((size_t)bytes);
    TF_BRACKET_CLOSE(8);
    if (!mem) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    at = ((uintptr_t)mem + 15) & ~(uintptr_t)15;
    xp = (uint32_t *)at;
    at += (uintptr_t)xp_words * sizeof(uint32_t);
    at = (at + 15) & ~(uintptr_t)15;
    scratch = (uint8_t *)at;
    at += scratch_bytes;
    window = (uint8_t *)at;
    win = window + TF_PAD_BEFORE;

    TF_BRACKET_OPEN(4);
    memset(window, 0, TF_PAD_BEFORE);
    memset((uint8_t *)win + n, 0, TF_PAD_AFTER);
    memcpy(window + TF_PAD_BEFORE, data, (size_t)n);
    TF_BRACKET_CLOSE(4);

    TF_BRACKET_OPEN(5);
    if (leanllvm_json_utf8(win, n, 0) != 0 || !tf_utf8_tail_complete(win, n)) {
        TF_BRACKET_CLOSE(5);
        TF_BRACKET_OPEN(9);
        free(mem);
        TF_BRACKET_CLOSE(9);
        out->status = TAPE_STATUS_INVALID;
        out->reason = TAPE_REJECT_BAD_UTF8;
        out->offset = n;
        return out->status;
    }
    TF_BRACKET_CLOSE(5);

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
    tw.summary = summary;
    tw.digest = TW_SEED;
#ifdef TAPE_FUSED_ABLATE_NC
    tw.any_hi = 0;
#else
    TF_BRACKET_OPEN(6);
    tw.any_hi = tw_has_nonchar_byte(data, n);
    TF_BRACKET_CLOSE(6);
#endif

    ps_init(&ps, win, n, xp, &nxp);

#ifdef TAPE_FUSED_STAGE1_ONLY
    while (ps_left(&ps)) ps_skip(&ps);
    out->status = TAPE_STATUS_OK;
    out->count = 0;
#else
    {
        loads_sink sink = tape_writer_sink;
        loads_result r;
        sink.ctx = &tw;
        TF_BRACKET_OPEN(7);
        r = leanllvm_json_walk_stream(&ps, data, win, n, xp, nxp, scratch,
                                      scratch_bytes, &lim, &sink, &err);
        TF_BRACKET_CLOSE(7);
        if (r == LOADS_OK) {
            out->status = TAPE_STATUS_OK;
            out->count = tw.count;
        } else if (r == LOADS_INVALID) {
            out->status = TAPE_STATUS_INVALID;
            out->reason = tf_reject_of(err.reason);
            out->offset = err.offset;
            if (out->reason == TAPE_REJECT_UNEXPECTED_BYTE)
                out->found = err.offset < n ? data[err.offset] : 0;
            else if (out->reason == TAPE_REJECT_BAD_LITERAL)
                out->lit = tf_literal_of(data, n, err.offset);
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
        } else {
            out->status = TAPE_STATUS_NO_MEMORY;
        }
    }
#endif

    if (digest_out) *digest_out = tw.digest;

    TF_BRACKET_OPEN(9);
    free(mem);
    TF_BRACKET_CLOSE(9);
    return out->status;
}

uint64_t TAPE_FUSED_NAME(const uint8_t *data, uint64_t n, uint64_t max_input,
                         uint64_t max_depth, uint64_t max_tokens, uint64_t *rec,
                         uint64_t cap, tape_outcome *out) {
    return tf_run(data, n, max_input, max_depth, max_tokens, rec, cap, out, 0,
                  NULL);
}

#ifndef TAPE_FUSED_STREAM_NAME
#define TAPE_FUSED_STREAM_NAME leanllvm_json_stream
#endif

#ifndef TAPE_FUSED_DIAG
uint64_t TAPE_FUSED_STREAM_NAME(const uint8_t *data, uint64_t n,
                              uint64_t max_input, uint64_t max_depth,
                              uint64_t max_tokens, tape_stream_outcome *out) {
    tape_outcome o;
    uint64_t digest = 0;
    uint64_t st = tf_run(data, n, max_input, max_depth, max_tokens, NULL, 0, &o,
                         1, &digest);
    if (st == TAPE_STATUS_OK) {
        out->count = o.count;
        out->digest = digest;
    } else {
        out->count = 0;
        out->digest = 0;
    }
    return st;
}
#endif
