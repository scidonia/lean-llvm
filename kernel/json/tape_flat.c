/* tape_flat.c -- the whole-document flat tape producer.

   The staging is `tape_native.c`'s: the same block loop, the same entry word,
   the same escape list, the same UTF-8 gate, the same prefilter and the same
   padded window.  What changes is the tail.  The committed producer walks the
   staged entry stream with a per-event stream bound, a per-event token test, a
   per-record capacity test and a sink that recovers separators from the
   document; this producer hands the whole stream to `tape_flat_walk.c`, which
   writes every record at the grammar point that produces it.

   The fast path is exactly the caller the ABI already allows to stage the
   whole tape: `cap >= n` records (a token's span is non-empty and the spans do
   not overlap, so there are at most `n`) and `max_tokens >= n` (an event has a
   non-empty span, so there are at most `n`).  A call outside those bounds is
   the committed entry's, unchanged.

   Nothing here allocates beyond the staging allocation `tape_native.c` makes,
   and nothing here is proved: the stage-1 units are the proved ones, and the
   walk is the committed walk's grammar text under the changes its file states. */
#include "tape_flat.h"

#include "entry.h"
#include "escape.h"
#include "s1_block.h"
#include "tape_bodyscan.h"
#include "tape_sink.h"
#include "utf8.h"

#include <stdlib.h>
#include <string.h>

/* `stage2.c`'s decoder slack: the expander's run copies write at most this far
   past the decoded extent, so the walk's scratch covers it for every body. */
#define TAPE_US_SLACK 64

#define TAPE_PAD_BEFORE 3
#define TAPE_PAD_AFTER  128

/* Sentinels past the counted stream.  The walk reads at most two consecutive
   slots after its last real entry before refusing, and `entry_b8` reserves
   seven past its own count, so eight slots are inside the buffer below. */
#define TAPE_FLAT_SENTINELS 8

#ifndef FLAT_ENTRY_NAME
#define FLAT_ENTRY_NAME leanllvm_json_tape_flat
#endif
#ifndef FLAT_WALK_NOPOL
#define FLAT_WALK_NOPOL leanllvm_json_walk_flat_nopol
#endif
#ifndef FLAT_WALK_POL
#define FLAT_WALK_POL leanllvm_json_walk_flat_pol
#endif

/* The two walk variants.  The policy-free one is chosen only when the document
   has no 0xB7 or 0xBF byte, which is the condition under which the source-body
   noncharacter scan cannot fire. */
loads_result FLAT_WALK_NOPOL(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);
loads_result FLAT_WALK_POL(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);

/* The document's final character is complete; the block scan accepted, so the
   bytes before the final lead are valid.  `tape_native.c`'s check. */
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

/* The walk's reason, as `Reject`'s constructor number. */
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
    case LOADS_REASON_NONCHARACTER:          return TAPE_REJECT_NONCHARACTER;
    default:                                 return TAPE_REJECT_NONE;
    }
}

/* The keyword a `badLiteral` refusal was checking; `tape_native.c`'s
   derivation, unchanged. */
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

uint64_t FLAT_ENTRY_NAME(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, tape_outcome *out) {
    uint64_t nblk, ep_words, xp_words, scratch_bytes, window_bytes, bytes, i;
    uint64_t k = 0, nxp = 0;
    uint64_t nquote = 0;
    unsigned char *mem;
    uintptr_t at;
    uint32_t *ep;
    uint32_t *xp;
    uint8_t *scratch;
    uint8_t *window;
    const uint8_t *win;
    loads_limits lim;
    loads_error err;
    uint64_t count = 0, refuse_reason = 0, refuse_offset = 0;
    int any_hi;
    loads_result r;

    out->status = TAPE_STATUS_OK;
    out->reason = TAPE_REJECT_NONE;
    out->found = 0;
    out->lit = 0;
    out->offset = 0;
    out->count = 0;

    /* The general ABI stays the committed entry's. */
    if (cap < n || max_tokens < n)
        return leanllvm_json_tape(data, n, max_input, max_depth, max_tokens,
                                  rec, cap, out);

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

    memset(window, 0, TAPE_PAD_BEFORE);
    memset((uint8_t *)win + n, 0, TAPE_PAD_AFTER);
    memcpy(window + TAPE_PAD_BEFORE, data, (size_t)n);

    {
        s1_carry sc;
        s1_masks m;
        uint64_t xcarry[2] = {0, 0};
        uint64_t prevS = 0;

        memset(&sc, 0, sizeof sc);
        for (i = 0; i < nblk; i++) {
            const uint8_t *p = win + (i << 6);
            uint64_t S, ent, lim64;
            leanllvm_json_s1_masks(p, &sc, &m);
            nquote |= m.quote;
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

    /* The stream's end is a byte, not an empty array: every slot the walk can
       still read past the last entry names the document's zero padding. */
    for (i = 0; i < TAPE_FLAT_SENTINELS; i++)
        ep[k + i] = (uint32_t)n;

    lim.max_input_bytes = max_input;
    lim.max_depth = max_depth;
    lim.max_tokens = max_tokens;

    any_hi = nquote != 0 && tw_has_nonchar_byte(data, n);

#ifdef FLAT_STAGE1_ONLY
    /* Diagnostic: the call stops after staging, stage 1, UTF-8 and the
       prefilter, so the walk's share can be priced. */
    free(mem);
    out->status = TAPE_STATUS_OK;
    out->count = 0;
    return out->status;
#endif

    if (any_hi)
        r = FLAT_WALK_POL(data, win, n, ep, xp, nxp, any_hi, scratch,
                                        &lim, rec, &count, &refuse_reason,
                                        &refuse_offset, &err);
    else
        r = FLAT_WALK_NOPOL(data, win, n, ep, xp, nxp, any_hi, scratch,
                                          &lim, rec, &count, &refuse_reason,
                                          &refuse_offset, &err);

    if (r == LOADS_OK) {
        out->status = TAPE_STATUS_OK;
        out->count = count;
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
        if (refuse_reason != 0) {
            out->status = TAPE_STATUS_INVALID;
            out->reason = refuse_reason;
            out->offset = refuse_offset;
        } else {
            out->status = TAPE_STATUS_OUT_OF_CAPACITY;
            out->offset = err.offset;
        }
    } else {
        out->status = TAPE_STATUS_NO_MEMORY;
    }

    free(mem);
    return out->status;
}
