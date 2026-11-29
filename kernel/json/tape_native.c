/* tape_native.c -- the native tape producer: stage 1, the walk, and a sink that
   writes packed records.

   The call order is `experiments/python-loads/walk/loads_run.c`'s, which is the
   caller the walk was written for: the length checks first, then the byte-order
   mark, then the two windows and the stage-1 buffers, then the block loop
   (`s1_block`'s masks, the entry word, `entry`'s emitter, `escape`'s position
   list), then the UTF-8 stage, then the walk.  What changes is the sink: instead
   of building a value it appends one 64-bit record per event
   (`tape_native.h`).

   Nothing here is proved.  The stage-1 units are the proved ones; the walk in
   `tape_walk.c` is the experiment's derivative and carries its own stated
   limits; the sink, the staging arithmetic and the reason mapping are this
   file's, and they are exercised by the differential, not by a theorem. */
#include "tape_native.h"

#include "entry.h"
#include "escape.h"
#include "s1_block.h"
#include "tape_sink.h"
#include "utf8.h"

#include <stdlib.h>
#include <string.h>

/* `stage2.c`'s decoder slack: the expander's run copies write at most this far
   past the decoded extent, so the walk's scratch must cover it for every
   body (`stage2.h`). */
#define TAPE_US_SLACK 64

/* Three zero bytes before the document (the UTF-8 DFA and the escape list read
   `p - 1 .. p - 3`) and enough zero bytes after it for the widest read of any
   unit: the UTF-8 stage reads to the 64-byte block boundary (`n + 63` bytes)
   and the escape expander reads 32 bytes past a body (`n + 30`). */
#define TAPE_PAD_BEFORE 3
#define TAPE_PAD_AFTER  128

/* ------------------------------------------------------------- the sink -- */

typedef struct {
    uint64_t *rec;
    uint64_t cap;
    uint64_t count;
    const uint8_t *doc;
    uint64_t n;
    uint64_t prev_stop;   /* where the last written record ends */
    uint64_t refuse_reason; /* a policy refusal the sink itself makes, or 0 */
    uint64_t refuse_offset;
} TapeWriter;

/* One record, `TapePacked.enc tag start stop` as one word: the three fields are
   disjoint while both offsets are below 2^30, which the entry's input bound
   guarantees. */
#define TW_REC(tag, start, stop)                                              \
    ((uint64_t)(tag) | ((uint64_t)(start) << 4) | ((uint64_t)(stop) << 34))

static loads_sink_status tw_push(TapeWriter *t, uint64_t w) {
    if (t->count >= t->cap) return LOADS_SINK_ABORT;
    t->rec[t->count++] = w;
    return LOADS_SINK_OK;
}

/* The sink has no callback for `,` or `:`, because the builder it was written
   for reads both from the grammar.  The tape carries them as tokens, and they
   are the only non-whitespace bytes between the previous token's end and this
   token's start, so the gaps the walk leaves are enough to recover them: skip
   whitespace from where the last record stopped, and a `,` or `:` there is the
   separator's own span.  At most one separator separates two tokens, and a body
   never contains one of these gaps, so this neither invents nor duplicates a
   token. */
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

/* `Scan.lean`'s noncharacter policy: U+FDD0..U+FDEF and every U+nFFFE/U+nFFFF
   are refusals in the reference parser.  The measured walk does not apply the
   policy — it is a `Policy` refusal above the grammar — and the decoded body is
   where the code points are, so the check lives here.  The body is valid UTF-8
   with no surrogate (the walk refused those already), so a lead byte decides
   the sequence's width and only a three- or four-byte sequence can hold a
   noncharacter. */
static int tw_noncharacter(const uint8_t *p, size_t n, uint64_t *at) {
    size_t i = 0;
    while (i < n) {
        uint8_t c = p[i];
        if (c < 0xE0) { i += (c < 0x80) ? 1 : 2; continue; }
        if (c == 0xEF) {
            if (i + 2 < n) {
                uint32_t cp = ((uint32_t)(c & 0x0F) << 12) |
                              ((uint32_t)(p[i + 1] & 0x3F) << 6) |
                              ((uint32_t)(p[i + 2] & 0x3F));
                if ((cp >= 0xFDD0 && cp <= 0xFDEF) || (cp & 0xFFFE) == 0xFFFE) {
                    *at = i;
                    return 1;
                }
            }
            i += 3;
            continue;
        }
        if (i + 3 < n) {
            uint32_t cp = ((uint32_t)(c & 0x07) << 18) |
                          ((uint32_t)(p[i + 1] & 0x3F) << 12) |
                          ((uint32_t)(p[i + 2] & 0x3F) << 6) |
                          ((uint32_t)(p[i + 3] & 0x3F));
            if ((cp & 0xFFFE) == 0xFFFE) {
                *at = i;
                return 1;
            }
        }
        i += 4;
    }
    return 0;
}

/* The closing quote is not delivered with a body.  For a body with no escape
   the walk hands the source span, so the closing quote is one past it.  For an
   escaped body the handed span is the decoded copy, whose length is not the
   source's, and the closing quote is found by scanning: the walk has already
   validated every escape, so a quote reached at an even offset terminates the
   body. */
static uint64_t tw_string_stop(const TapeWriter *t, uint64_t body, size_t n,
                               loads_span span) {
    uint64_t i;
    if (span == LOADS_SPAN_INPUT) return body + (uint64_t)n + 1;
    i = body;
    while (i < t->n) {
        uint8_t c = t->doc[i];
        if (c == '"') return i + 1;
        i += (c == '\\') ? 2 : 1;
    }
    return t->n;
}

static loads_sink_status tw_body(TapeWriter *t, uint64_t o, const uint8_t *p,
                                 size_t n, loads_span span) {
    uint64_t at;
    if (tw_noncharacter(p, n, &at)) {
        t->refuse_reason = TAPE_REJECT_NONCHARACTER;
        /* Diagnostic, and the only offset available: a decoded body's byte
           index maps to a source index only for the no-escape form. */
        t->refuse_offset = (span == LOADS_SPAN_INPUT) ? o + at : o;
        return LOADS_SINK_ABORT;
    }
    return tw_rec(t, 10, o - 1, tw_string_stop(t, o, n, span));
}

static loads_sink_status tw_key(void *ctx, uint64_t o, const uint8_t *p,
                                size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, o, p, n, span);
}
static loads_sink_status tw_string(void *ctx, uint64_t o, const uint8_t *p,
                                   size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, o, p, n, span);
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

/* --------------------------------------------------------------- staging -- */

/* The document's final character is complete.  Called only after the block scan
   accepted, so the bytes before the final lead are valid; this checks the one
   sequence the `n % 64 == 0` boundary can hide (`utf8.h`, "One consequence"). */
static int tape_utf8_tail_complete(const uint8_t *b, uint64_t n) {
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
static uint64_t tape_reject_of(loads_reason r) {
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
    default:                                 return TAPE_REJECT_NONE;
    }
}

/* The keyword a `badLiteral` refusal was checking.  The walk refuses at the
   first differing byte (or at the keyword's length when the gap is shorter), so
   the keyword's first byte is the start of the contiguous letter run the
   refusal sits in — `true`, `false` and `null` are the only literals the
   grammar has. */
static uint64_t tape_literal_of(const uint8_t *b, uint64_t n, uint64_t off) {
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

uint64_t leanllvm_json_tape(const uint8_t *data, uint64_t n,
                            uint64_t max_input, uint64_t max_depth,
                            uint64_t max_tokens, uint64_t *rec, uint64_t cap,
                            tape_outcome *out) {
    uint64_t nblk, ep_words, xp_words, scratch_bytes, window_bytes, bytes, i;
    uint64_t k = 0, nxp = 0;
    uint64_t prevS = 0;
    unsigned char *mem;
    uintptr_t at;
    uint32_t *ep;
    uint32_t *xp;
    uint8_t *scratch;
    uint8_t *window;
    const uint8_t *win;
    TapeWriter tw;
    loads_limits lim;
    loads_error err;

    out->status = TAPE_STATUS_OK;
    out->reason = TAPE_REJECT_NONE;
    out->found = 0;
    out->lit = 0;
    out->offset = 0;
    out->count = 0;

    /* `parsePacked`'s outcome priority: the input length, then the
       byte-order mark.  The record's 30-bit offset fields make the second
       length test the entry's own bound, not the document's. */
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
    /* Stage-1 capacities, `loads_run.c`'s: the entry emitters write up to seven
       slots past their counted stream in the last block (`entry.h`), and the
       escape list requires `*xn + 64 + 8` writable entries at every block
       (`escape.h`).  One 64-byte block contributes at most 64 entries to
       either stream. */
    nblk = (n + 63) >> 6;
    ep_words = nblk * 64 + 8;
    xp_words = nblk * 64 + 72;
    scratch_bytes = n + TAPE_US_SLACK;
    window_bytes = TAPE_PAD_BEFORE + n + TAPE_PAD_AFTER;
    bytes = (ep_words + xp_words) * 4 + scratch_bytes + window_bytes + 32;
    if (bytes > (uint64_t)SIZE_MAX) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    mem = (unsigned char *)malloc((size_t)bytes);
    if (!mem) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    at = ((uintptr_t)mem + 15) & ~(uintptr_t)15;
    ep = (uint32_t *)at;
    at += (uintptr_t)ep_words * sizeof(uint32_t);
    at = (at + 15) & ~(uintptr_t)15;
    xp = (uint32_t *)at;
    at += (uintptr_t)xp_words * sizeof(uint32_t);
    scratch = (uint8_t *)at;
    at += (uintptr_t)scratch_bytes;
    window = (uint8_t *)at;
    win = window + TAPE_PAD_BEFORE;

    /* The padded window: zero before and after, the caller's bytes unchanged in
       the middle.  Only the padding is zeroed; the document is the copy. */
    memset(window, 0, TAPE_PAD_BEFORE);
    memset((uint8_t *)win + n, 0, TAPE_PAD_AFTER);
    memcpy(window + TAPE_PAD_BEFORE, data, (size_t)n);

    /* Stage 1: `pipeline.c`'s block loop at arm b8 with the escape list, and
       the gated UTF-8 path. */
    {
        s1_carry sc;
        s1_masks m;
        uint64_t xcarry[2] = {0, 0};

        memset(&sc, 0, sizeof sc);
        for (i = 0; i < nblk; i++) {
            const uint8_t *p = win + (i << 6);
            uint64_t S, ent, lim64;
            leanllvm_json_s1_masks(p, &sc, &m);
            S = ~(m.quote | m.delim | m.in_string | m.ws);
            ent = m.quote | (m.delim & ~m.in_string);
            ent |= S & ~((S << 1) | prevS);
            prevS = S >> 63;
            lim64 = n - (i << 6);
            if (lim64 < 64) ent &= (1ULL << lim64) - 1ULL;
            k = leanllvm_json_entry_b8(&ent, i, 1, ep, k);
            leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i, xp,
                                      &nxp, xcarry);
        }

        if (leanllvm_json_utf8(win, n, 0) != 0 ||
            !tape_utf8_tail_complete(win, n)) {
            free(mem);
            out->status = TAPE_STATUS_INVALID;
            out->reason = TAPE_REJECT_BAD_UTF8;
            out->offset = n;
            return out->status;
        }
    }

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

    {
        loads_sink sink = tape_writer_sink;
        loads_result r;
        sink.ctx = &tw;
        r = leanllvm_json_walk(data, win, n, ep, k, xp, nxp, scratch,
                               scratch_bytes, &lim, &sink, &err);
        if (r == LOADS_OK) {
            out->status = TAPE_STATUS_OK;
            out->count = tw.count;
        } else if (r == LOADS_INVALID) {
            out->status = TAPE_STATUS_INVALID;
            out->reason = tape_reject_of(err.reason);
            out->offset = err.offset;
            if (out->reason == TAPE_REJECT_UNEXPECTED_BYTE)
                out->found = err.offset < n ? data[err.offset] : 0;
            else if (out->reason == TAPE_REJECT_BAD_LITERAL)
                out->lit = tape_literal_of(data, n, err.offset);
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
                /* The writer's own policy refusal, made before the walk's
                   verdict could be reached; it refuses a document the
                   reference refuses too. */
                out->status = TAPE_STATUS_INVALID;
                out->reason = tw.refuse_reason;
                out->offset = tw.refuse_offset;
            } else {
                /* The sink aborted only because the caller under-staged `rec`. */
                out->status = TAPE_STATUS_OUT_OF_CAPACITY;
                out->offset = err.offset;
            }
        } else {
            out->status = TAPE_STATUS_NO_MEMORY;
        }
    }

    free(mem);
    return out->status;
}
