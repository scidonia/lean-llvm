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

/* Run the classifier's text in this translation unit, keep its masks in
   registers and stage the entry words in one array, so the block loop pays no
   mask or emitter call per block.  The classifier is the proved unit's text
   (`s1_block_impl.h`), not a second version of it. */
#ifndef FLAT_INLINE_S1
#define FLAT_INLINE_S1 0
#endif

/* The inline classifier's OR of every loaded lane answers whether the document
   is all ASCII; an all-ASCII document is a valid UTF-8 prefix by construction,
   so the whole-document validation call is skipped when the probe says so. */
#ifndef FLAT_ASCII_UTF8_SKIP
#define FLAT_ASCII_UTF8_SKIP 0
#endif
#if FLAT_ASCII_UTF8_SKIP && !FLAT_INLINE_S1
#error "FLAT_ASCII_UTF8_SKIP needs FLAT_INLINE_S1: the probe is its OR word"
#endif

#include "entry.h"
#include "escape.h"
#include "s1_block.h"
#if FLAT_INLINE_S1
#include "s1_block_impl.h"
#endif
#include "tape_bodyscan.h"
#include "tape_sink.h"
#include "utf8.h"

#include <immintrin.h>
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

/* A capture hook for the staging fixture: when the translation unit is built
   with `FLAT_DUMP_IR` the entry hands the staged stream to this function just
   before the walk.  The build without the macro has no reference to it. */
#ifdef FLAT_DUMP_IR
void leanllvm_json_tape_flat_dump_ir(const uint8_t *doc, uint64_t n,
                                     const uint32_t *ep, uint64_t nep,
                                     const uint32_t *xp, uint64_t nxp,
                                     int any_hi, int has_xp);
#endif

/* Diagnostic ablations of the staging pass.  `UTF8` skips the whole-document
   validation call; `ESCLIST` skips the escape-list build.  `ESCLIST_GATE`
   skips a block's escape-list call when the block holds neither a control nor
   a backslash byte, which is the only condition under which the list cannot
   gain an entry.  The measured build defines none of them. */
#ifndef FLAT_ABLATE_UTF8
#define FLAT_ABLATE_UTF8 0
#endif
#ifndef FLAT_ABLATE_ESCLIST
#define FLAT_ABLATE_ESCLIST 0
#endif
#ifndef FLAT_ESCLIST_GATE
#define FLAT_ESCLIST_GATE 0
#endif

/* Diagnostics of the staging tail.  `ABLATE_ENTRY` stops before the mask
   words become positions, so `S1` minus it prices the emitter; `EMIT_POS8`
   selects the entry unit's table emitter, whose stream is the b8 emitter's
   (entry.h's contract) and which writes eight lanes per mask byte;
   `EMIT_AUTO` selects the entry unit's per-block emitter, which reads each
   block's own mask count and applies the measured emitter choice there. */
#ifndef FLAT_ABLATE_ENTRY
#define FLAT_ABLATE_ENTRY 0
#endif
#ifndef FLAT_EMIT_POS8
#define FLAT_EMIT_POS8 0
#endif
#ifndef FLAT_EMIT_AUTO
#define FLAT_EMIT_AUTO 0
#endif
#if FLAT_ABLATE_ENTRY && (FLAT_EMIT_POS8 || FLAT_EMIT_AUTO)
#error "pick one emission diagnostic"
#endif
#if FLAT_EMIT_POS8 && FLAT_EMIT_AUTO
#error "pick one emitter"
#endif

/* The walk instance chosen when the call's escape list is empty.  No body can
   hold a byte the expander would treat specially, so the walk needs no list
   cursor and no body validation; the grammar, the records and the refusals are
   otherwise the other instances'.  It is its own translation unit and its own
   page-aligned section (`tape_flat_walk_empty.c`), so it stays where it was
   built no matter what else the link contains. */
#ifndef FLAT_EMPTY_WALK
#define FLAT_EMPTY_WALK 0
#endif
#ifndef FLAT_WALK_EMPTY
#define FLAT_WALK_EMPTY leanllvm_json_walk_flat_empty
#endif

#ifdef FLAT_PROBE_ANCHOR
/* A function the producer never calls, so it changes only where the link
   places the surrounding code.  It exists to ask whether the empty walk's
   timing survives an unrelated layout change. */
__attribute__((noinline)) uint64_t flat_probe_anchor(uint64_t x) {
    return x * 0x9E3779B97F4A7C15ULL + 1;
}
#endif

/* The two walk variants.  The policy-free one is chosen only when the document
   has no 0xB7 or 0xBF byte, which is the condition under which the source-body
   noncharacter scan cannot fire. */
#if FLAT_DELIVER
#define FLAT_WALK_EXTRA_PARAM , uint64_t *arena_used
#define FLAT_WALK_EXTRA_ARG , arena_used
#else
#define FLAT_WALK_EXTRA_PARAM
#define FLAT_WALK_EXTRA_ARG
#endif
loads_result FLAT_WALK_NOPOL(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err
    FLAT_WALK_EXTRA_PARAM);
loads_result FLAT_WALK_POL(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err
    FLAT_WALK_EXTRA_PARAM);
#if FLAT_EMPTY_WALK
loads_result FLAT_WALK_EMPTY(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err
    FLAT_WALK_EXTRA_PARAM);
#endif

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

#if FLAT_EMIT_POS8 || FLAT_EMIT_AUTO
/* pos8 reads the entry unit's static table, which only `entry_table` fills;
   fill a caller buffer once so the wrapper's ready check passes.  The
   per-block emitter reads the same table for the blocks it sends to pos8. */
static uint32_t flat_pos8_tab[256 * 8];
static int flat_pos8_ready;

static inline void flat_entry_ready(void) {
    if (!__atomic_load_n(&flat_pos8_ready, __ATOMIC_ACQUIRE)) {
        leanllvm_json_entry_table(flat_pos8_tab);
        __atomic_store_n(&flat_pos8_ready, 1, __ATOMIC_RELEASE);
    }
}
#endif

#if FLAT_EMIT_POS8
static inline uint64_t flat_emit_pos8(const uint64_t *ent, uint64_t blk0,
                                      uint64_t nblk, uint32_t *ep,
                                      uint64_t k) {
    flat_entry_ready();
    return leanllvm_json_entry_pos8(ent, blk0, nblk, ep, k);
}
#define FLAT_EMIT_BATCH(ent, nblk, ep, k)                                     \
    flat_emit_pos8((const uint64_t *)(ent), 0, (nblk), (ep), (k))
#define FLAT_EMIT_ONE(e, blk, ep, k)                                          \
    flat_emit_pos8((const uint64_t *)(e), (blk), 1, (ep), (k))
#elif FLAT_EMIT_AUTO
static inline uint64_t flat_emit_auto(const uint64_t *ent, uint64_t blk0,
                                      uint64_t nblk, uint32_t *ep,
                                      uint64_t k) {
    flat_entry_ready();
    return leanllvm_json_entry_auto(ent, blk0, nblk, ep, k);
}
#define FLAT_EMIT_BATCH(ent, nblk, ep, k)                                     \
    flat_emit_auto((const uint64_t *)(ent), 0, (nblk), (ep), (k))
#define FLAT_EMIT_ONE(e, blk, ep, k)                                          \
    flat_emit_auto((const uint64_t *)(e), (blk), 1, (ep), (k))
#elif FLAT_ABLATE_ENTRY
#define FLAT_EMIT_BATCH(ent, nblk, ep, k) (k)
#define FLAT_EMIT_ONE(e, blk, ep, k) (k)
#else
#define FLAT_EMIT_BATCH(ent, nblk, ep, k)                                     \
    leanllvm_json_entry_b8((const uint64_t *)(ent), 0, (nblk), (ep), (k))
#define FLAT_EMIT_ONE(e, blk, ep, k)                                          \
    leanllvm_json_entry_b8((const uint64_t *)(e), (blk), 1, (ep), (k))
#endif

#if FLAT_DELIVER
uint64_t FLAT_ENTRY_NAME(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, uint8_t *arena,
                                 uint64_t arena_cap, uint64_t *arena_used,
                                 tape_outcome *out) {
#else
uint64_t FLAT_ENTRY_NAME(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, tape_outcome *out) {
#endif
    uint64_t nblk, ep_words, xp_words, ent_words, scratch_bytes, window_bytes;
    uint64_t bytes, i;
    uint64_t k = 0, nxp = 0;
    uint64_t nquote = 0;
    int ascii_doc = 0;
    uint64_t *ent = NULL;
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

#ifdef FLAT_DELIVER
    /* The delivery entry has no committed fallback: its records are a
       different shape, so returning the committed entry's would silently
       deliver the wrong tape.  A caller that cannot stage the whole tape, or
       whose arena is too small, is a contract violation instead. */
    if (n > max_input || n > TAPE_INPUT_BOUND) {
        out->status = TAPE_STATUS_INPUT_TOO_LONG;
        out->offset = n;
        return out->status;
    }
    *arena_used = 0;
    if (cap / 2 < n || max_tokens < n || arena_cap < n + TAPE_US_SLACK) {
        out->status = TAPE_STATUS_OUT_OF_CAPACITY;
        out->offset = 0;
        return out->status;
    }
#else
    /* The general ABI stays the committed entry's. */
    if (cap < n || max_tokens < n)
        return leanllvm_json_tape(data, n, max_input, max_depth, max_tokens,
                                  rec, cap, out);

    if (n > max_input || n > TAPE_INPUT_BOUND) {
        out->status = TAPE_STATUS_INPUT_TOO_LONG;
        out->offset = n;
        return out->status;
    }
#endif
    if (n >= 3 && data[0] == 0xEF && data[1] == 0xBB && data[2] == 0xBF) {
        out->status = TAPE_STATUS_INVALID;
        out->reason = TAPE_REJECT_BYTE_ORDER_MARK;
        return out->status;
    }

    nblk = (n + 63) >> 6;
    ep_words = nblk * 64 + 8;
    xp_words = nblk * 64 + 72;
#if FLAT_INLINE_S1
    ent_words = nblk + 8;
#else
    ent_words = 0;
#endif
#ifdef FLAT_DELIVER
    /* The caller's arena holds every decoded body; this entry allocates no
       per-body scratch of its own. */
    scratch_bytes = 0;
#else
    scratch_bytes = n + TAPE_US_SLACK;
#endif
    window_bytes = TAPE_PAD_BEFORE + n + TAPE_PAD_AFTER;
    bytes = (ep_words + xp_words) * 4 + ent_words * 8 + scratch_bytes +
            window_bytes + 32;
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
    ent = (uint64_t *)at;
    at += (uintptr_t)ent_words * sizeof(uint64_t);
    at = (at + 15) & ~(uintptr_t)15;
    ep = (uint32_t *)at;
    at += (uintptr_t)ep_words * sizeof(uint32_t);
    at = (at + 15) & ~(uintptr_t)15;
    xp = (uint32_t *)at;
    at += (uintptr_t)xp_words * sizeof(uint32_t);
#ifdef FLAT_DELIVER
    scratch = arena;
#else
    scratch = (uint8_t *)at;
    at += (uintptr_t)scratch_bytes;
#endif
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
#if FLAT_ASCII_UTF8_SKIP
        __m256i ascii_acc = _mm256_setzero_si256();
#endif

        memset(&sc, 0, sizeof sc);
#if FLAT_INLINE_S1
        for (i = 0; i < nblk; i++) {
            const uint8_t *p = win + (i << 6);
            __m256i v0 = _mm256_loadu_si256((const __m256i *)(const void *)p);
            __m256i v1 =
                _mm256_loadu_si256((const __m256i *)(const void *)(p + 32));
            uint64_t qm, sm, im, ws, bm, ctl, S, e, lim64;
#if FLAT_ASCII_UTF8_SKIP
            ascii_acc = _mm256_or_si256(ascii_acc,
                                        _mm256_or_si256(v0, v1));
#endif
            s1f_masks(v0, v1, (S1F *)&sc, &qm, &sm, &im, &ws, &bm, &ctl);
            nquote |= qm;
            S = ~(qm | sm | im | ws);
            e = qm | (sm & ~im);
            e |= S & ~((S << 1) | prevS);
            prevS = S >> 63;
            lim64 = n - (i << 6);
            if (lim64 < 64) e &= (1ULL << lim64) - 1ULL;
            ent[i] = e;
#if !FLAT_ABLATE_ESCLIST
            if ((bm | ctl) != 0) {
                leanllvm_json_escape_list(bm, ctl, im, i, xp, &nxp, xcarry);
            } else {
                xcarry[0] = 0;
                xcarry[1] = 0;
            }
#endif
        }
        k = FLAT_EMIT_BATCH(ent, nblk, ep, 0);
#else
        for (i = 0; i < nblk; i++) {
            const uint8_t *p = win + (i << 6);
            uint64_t S, e, lim64;
            leanllvm_json_s1_masks(p, &sc, &m);
            nquote |= m.quote;
            S = ~(m.quote | m.delim | m.in_string | m.ws);
            e = m.quote | (m.delim & ~m.in_string);
            e |= S & ~((S << 1) | prevS);
            prevS = S >> 63;
            lim64 = n - (i << 6);
            if (lim64 < 64) e &= (1ULL << lim64) - 1ULL;
            k = FLAT_EMIT_ONE(&e, i, ep, k);
#if !FLAT_ABLATE_ESCLIST
#if FLAT_ESCLIST_GATE
            /* A block with neither a control byte nor a backslash cannot add
               a position, and the list's carries fall to zero on the same
               condition; the call is then pure overhead. */
            if ((m.backslash | m.ctl) != 0) {
                leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i,
                                          xp, &nxp, xcarry);
            } else {
                xcarry[0] = 0;
                xcarry[1] = 0;
            }
#else
            leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i, xp,
                                      &nxp, xcarry);
#endif
#endif
        }
        (void)ent;
#endif

#if FLAT_ASCII_UTF8_SKIP
        ascii_doc = _mm256_testz_si256(ascii_acc,
                                       _mm256_set1_epi8((char)0x80)) ? 1 : 0;
#endif
#if !FLAT_ABLATE_UTF8
#if FLAT_ASCII_UTF8_SKIP
        if (!ascii_doc) {
#endif
            if (leanllvm_json_utf8(win, n, 0) != 0 ||
                !tape_utf8_tail_complete(win, n)) {
                free(mem);
                out->status = TAPE_STATUS_INVALID;
                out->reason = TAPE_REJECT_BAD_UTF8;
                out->offset = n;
                return out->status;
            }
#if FLAT_ASCII_UTF8_SKIP
        }
#endif
#endif
    }

/* The stream's end is a byte, not an empty array: every slot the walk can
   still read past the last entry names the document's zero padding. */
    for (i = 0; i < TAPE_FLAT_SENTINELS; i++)
        ep[k + i] = (uint32_t)n;

    lim.max_input_bytes = max_input;
    lim.max_depth = max_depth;
    lim.max_tokens = max_tokens;

#if FLAT_ASCII_UTF8_SKIP && FLAT_INLINE_S1
    /* 0xB7 and 0xBF are high bytes, so an all-ASCII document cannot hold one
       and the document scan is not needed. */
    any_hi = !ascii_doc && tw_has_nonchar_byte(data, n);
#else
    any_hi = nquote != 0 && tw_has_nonchar_byte(data, n);
#endif
    if (any_hi) {
        size_t nc, sur;
        /* 0xB7/0xBF are the prefilter, not the answer: an ordinary character
           can hold one.  A document with no noncharacter needs no source-span
           policy, and one scan decides that for every body. */
        if (!(tw_body_scan(win, n, &nc, &sur) & TW_BODY_NONCHARACTER))
            any_hi = 0;
    }

#ifdef FLAT_DUMP_IR
    leanllvm_json_tape_flat_dump_ir(data, n, ep, k, xp, nxp, any_hi,
                                    !FLAT_ABLATE_ESCLIST);
#endif

#ifdef FLAT_STAGE1_ONLY
    /* Diagnostic: the call stops after staging, stage 1, UTF-8 and the
       prefilter, so the walk's share can be priced. */
    free(mem);
    out->status = TAPE_STATUS_OK;
    out->count = 0;
    return out->status;
#endif

#if FLAT_EMPTY_WALK
    /* The empty list is the whole condition for the body work: when stage 1
       added no position, no body holds a byte the expander treats specially,
       so the instance built for that case is the same grammar with that work
       folded out.  It is built policy-free, so a document that holds a byte
       the noncharacter scan must see (`any_hi`) takes the guarding walk. */
    if (nxp == 0 && !any_hi)
        r = FLAT_WALK_EMPTY(data, win, n, ep, xp, nxp, any_hi, scratch,
                            &lim, rec, &count, &refuse_reason,
                            &refuse_offset, &err FLAT_WALK_EXTRA_ARG);
    else
#endif
    if (any_hi)
        r = FLAT_WALK_POL(data, win, n, ep, xp, nxp, any_hi, scratch,
                                        &lim, rec, &count, &refuse_reason,
                                        &refuse_offset, &err
                                        FLAT_WALK_EXTRA_ARG);
    else
        r = FLAT_WALK_NOPOL(data, win, n, ep, xp, nxp, any_hi, scratch,
                                          &lim, rec, &count, &refuse_reason,
                                          &refuse_offset, &err
                                          FLAT_WALK_EXTRA_ARG);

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
