/* diag_tape.c -- the phase probe's copy of `kernel/json/tape_native.c`.

   The measured entry is this file with the brackets, the retained-arena option
   and the sink variant selection added; the sink bodies are generated from
   `diag_sink_template.h` so a treatment's per-event work is its own, not a
   branch on a global.  The walk is included exactly as the measured entry
   includes it (`TAPE_WALK_DIRECT`), so the probe's P treatment is the measured
   call's shape: one object, every sink call a direct call, the writer inlined.

   One translation unit is compiled per sink variant (`DIAG_VARIANT`), each
   with its own renamed walk and stage-2 entry, so the variants can coexist in
   one executable without a per-event switch.  Everything else -- the capacity
   arithmetic, the padded window, the block loop's mask/entry arithmetic, the
   UTF-8 gate, the policy prefilter, the walk call and the outcome mapping --
   is the measured file's text.

   `run-diag.sh` records `diff -u kernel/json/tape_native.c` against this file
   as one of the diagnostic modifications, and compiles the measured sources
   for the four proved units unmodified: their object hashes in the probe's
   build directory equal the measured archive's, which is how the probe's
   provenance is checked. */
#include "tape_native.h"

#include "entry.h"
#include "escape.h"
#include "s1_block.h"
#include "tape_bodyscan.h"
#include "tape_sink.h"
#include "utf8.h"

#include "diag_phases.h"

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

/* ---------------------------------------------------------- sink variants -- */

#define DV_REAL   0
#define DV_NOCHAR 1
#define DV_COUNT  2
#define DV_STATS  3
#ifndef DIAG_VARIANT
#define DIAG_VARIANT DV_REAL
#endif

#if DIAG_VARIANT == DV_REAL
#define SINK_SUFFIX   real
#define SINK_COUNT    0
#define SINK_CHECK    1
#define SINK_PREFILTER 1
#define SINK_STATS    0
#elif DIAG_VARIANT == DV_NOCHAR
#define SINK_SUFFIX   nochar
#define SINK_COUNT    0
#define SINK_CHECK    0
#define SINK_PREFILTER 0
#define SINK_STATS    0
#elif DIAG_VARIANT == DV_COUNT
#define SINK_SUFFIX   count
#define SINK_COUNT    1
#define SINK_CHECK    0
#define SINK_PREFILTER 0
#define SINK_STATS    0
#elif DIAG_VARIANT == DV_STATS
#define SINK_SUFFIX   stats
#define SINK_COUNT    0
#define SINK_CHECK    1
#define SINK_PREFILTER 1
#define SINK_STATS    1
#else
#error "unknown DIAG_VARIANT"
#endif

/* ------------------------------------------------------------- the sink -- */

typedef struct {
    uint64_t *rec;
    uint64_t cap;
    uint64_t count;
    const uint8_t *doc;
    uint64_t n;
    uint64_t prev_stop;     /* where the last written record ends */
    uint64_t refuse_reason; /* a policy refusal the sink itself makes, or 0 */
    uint64_t refuse_offset;
    int any_hi;             /* the document has a byte 0xB7 or 0xBF somewhere */
    /* The statistics sink's counters: string bodies delivered, their source
       body bytes, how many were decoded into the scratch, and the decoded
       bytes.  Written only by `sink_stats`. */
    uint64_t st_strings, st_body_bytes, st_expanded, st_expanded_bytes;
} TapeWriter;

/* One record, `TapePacked.enc tag start stop` as one word: the three fields
   are disjoint while both offsets are below 2^30, which the entry's input
   bound guarantees. */
#define TW_REC(tag, start, stop)                                              \
    ((uint64_t)(tag) | ((uint64_t)(start) << 4) | ((uint64_t)(stop) << 34))

/* `Scan.lean`'s noncharacter policy: U+FDD0..U+FDEF and every U+nFFFE/U+nFFFF
   are refusals in the reference parser.  A body delivered as source bytes is
   checked here; a decoded body is checked by the walk in the pass it already
   makes for the surrogate rule (`tape_bodyscan.h`).  A body without a byte
   0xB7 or 0xBF cannot hold one, and `any_hi` says the whole document lacks
   one, so a document without either reads no body twice. */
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

#include "diag_sink_template.h"

/* The walk's direct-call macros name the writer without a suffix; map them to
   this translation unit's variant.  The walk is included after the sink so the
   direct calls are visible to the inliner, exactly as `tape_native.c` orders
   its own writer and its include of `tape_walk.c`. */
#define tw_open_object  DIAG_TW(open_object)
#define tw_close_object DIAG_TW(close_object)
#define tw_open_array   DIAG_TW(open_array)
#define tw_close_array  DIAG_TW(close_array)
#define tw_key          DIAG_TW(key)
#define tw_string       DIAG_TW(string)
#define tw_number       DIAG_TW(number)
#define tw_boolean      DIAG_TW(boolean)
#define tw_null         DIAG_TW(null)

#define TAPE_WALK_DIRECT 1
#include "tape_walk.c"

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
    case LOADS_REASON_NONCHARACTER:          return TAPE_REJECT_NONCHARACTER;
    default:                                 return TAPE_REJECT_NONE;
    }
}

/* The keyword a `badLiteral` refusal was checking.  The walk refuses at the
   first differing byte (or at the keyword's length when the gap is shorter), so
   the keyword's first byte is the start of the contiguous letter run the
   refusal sits in -- `true`, `false` and `null` are the only literals the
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

/* The expander replayed over this call's own records, from
   `diag_expand.c`.  Run only for the untimed statistics call, after the walk
   bracket closes. */
uint64_t diag_expand_replay(const uint64_t *rec, uint64_t count,
                            const uint8_t *win, uint64_t n,
                            const uint32_t *xp, uint64_t nxp,
                            uint8_t *scratch, uint64_t scratch_cap,
                            uint64_t *out_bodies, uint64_t *out_bytes,
                            uint64_t *out_expanded,
                            uint64_t *out_expanded_bytes);

/* The phase probe's entry.  `leanllvm_json_tape`'s body with the brackets and
   ablations this lane measures: `retained` is the caller's staging arena, kept
   across calls when non-NULL (grown, never shrunk), and `ph` receives the
   readings.  With `ABL_STAGE1_ONLY` the call returns after the block loop. */
uint64_t diag_tape(const uint8_t *data, uint64_t n,
                   uint64_t max_input, uint64_t max_depth,
                   uint64_t max_tokens, uint64_t *rec, uint64_t cap,
                   tape_outcome *out, unsigned char **retained,
                   size_t *retained_bytes, unsigned ablation,
                   diag_phases *ph) {
    uint64_t nblk, ep_words, xp_words, scratch_bytes, window_bytes, bytes, i;
    uint64_t k = 0, nxp = 0;
    uint64_t prevS = 0;
    uint64_t nquote = 0;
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
    int keep = retained != NULL;

    ph->start = diag_tsc();
    ph->after_checks = ph->start;
    ph->after_alloc = ph->start;
    ph->after_copy = ph->start;
    ph->after_s1 = ph->start;
    ph->after_utf8 = ph->start;
    ph->after_prefilter = ph->start;
    ph->after_walk = ph->start;
    ph->after_free = ph->start;
    ph->end = ph->start;
    ph->st_strings = 0;
    ph->st_body_bytes = 0;
    ph->st_expanded = 0;
    ph->st_expanded_bytes = 0;
    ph->st_escapes = 0;
    ph->rp_cycles = 0;

    out->status = TAPE_STATUS_OK;
    out->reason = TAPE_REJECT_NONE;
    out->found = 0;
    out->lit = 0;
    out->offset = 0;
    out->count = 0;

    /* `parsePacked`'s outcome priority: the input length, then the
       byte-order mark. */
    if (n > max_input || n > TAPE_INPUT_BOUND) {
        out->status = TAPE_STATUS_INPUT_TOO_LONG;
        out->offset = n;
        ph->end = diag_tsc();
        return out->status;
    }
    if (n >= 3 && data[0] == 0xEF && data[1] == 0xBB && data[2] == 0xBF) {
        out->status = TAPE_STATUS_INVALID;
        out->reason = TAPE_REJECT_BYTE_ORDER_MARK;
        ph->end = diag_tsc();
        return out->status;
    }
    /* Stage-1 capacities, `loads_run.c`'s. */
    nblk = (n + 63) >> 6;
    ep_words = nblk * 64 + 8;
    xp_words = nblk * 64 + 72;
    scratch_bytes = n + TAPE_US_SLACK;
    window_bytes = TAPE_PAD_BEFORE + n + TAPE_PAD_AFTER;
    bytes = (ep_words + xp_words) * 4 + scratch_bytes + window_bytes + 32;
    if (bytes > (uint64_t)SIZE_MAX) {
        out->status = TAPE_STATUS_NO_MEMORY;
        ph->end = diag_tsc();
        return out->status;
    }
    ph->after_checks = diag_tsc();

    if (keep && *retained != NULL && *retained_bytes >= (size_t)bytes) {
        mem = *retained;
    } else {
        mem = (unsigned char *)malloc((size_t)bytes);
        if (!mem) {
            out->status = TAPE_STATUS_NO_MEMORY;
            ph->end = diag_tsc();
            return out->status;
        }
        if (keep) {
            free(*retained);
            *retained = mem;
            *retained_bytes = (size_t)bytes;
        }
    }
    ph->after_alloc = diag_tsc();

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
    ph->after_copy = diag_tsc();

    /* Stage 1: `pipeline.c`'s block loop at arm b8, with or without the escape
       list.  The selection is outside the loop so neither variant carries the
       other's branch. */
    {
        s1_carry sc;
        s1_masks m;
        uint64_t xcarry[2] = {0, 0};

        memset(&sc, 0, sizeof sc);
        if (ablation & ABL_NO_ESCAPE) {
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
            }
        } else {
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
                leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i,
                                          xp, &nxp, xcarry);
            }
        }

        ph->after_s1 = diag_tsc();
        ph->st_escapes = nxp;

        if (ablation & ABL_STAGE1_ONLY) {
            if (!keep) free(mem);
            ph->after_utf8 = ph->after_s1;
            ph->after_prefilter = ph->after_s1;
            ph->after_walk = ph->after_s1;
            ph->after_free = diag_tsc();
            ph->end = ph->after_free;
            out->status = TAPE_STATUS_OK;
            return out->status;
        }

        if (leanllvm_json_utf8(win, n, 0) != 0 ||
            !tape_utf8_tail_complete(win, n)) {
            if (!keep) free(mem);
            out->status = TAPE_STATUS_INVALID;
            out->reason = TAPE_REJECT_BAD_UTF8;
            out->offset = n;
            ph->after_utf8 = diag_tsc();
            ph->after_prefilter = ph->after_utf8;
            ph->after_walk = ph->after_utf8;
            ph->after_free = ph->after_utf8;
            ph->end = ph->after_free;
            return out->status;
        }
    }

    ph->after_utf8 = diag_tsc();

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
    tw.any_hi = 0;
    tw.st_strings = 0;
    tw.st_body_bytes = 0;
    tw.st_expanded = 0;
    tw.st_expanded_bytes = 0;

    /* The measured entry's whole-document prefilter for the noncharacter
       policy.  Its own bracket splits the policy from the document scan. */
    if (SINK_PREFILTER)
        tw.any_hi = nquote != 0 && tw_has_nonchar_byte(data, n);
    ph->after_prefilter = diag_tsc();

    {
        loads_sink sink = *(&DIAG_CAT(sink_, SINK_SUFFIX));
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

    ph->st_strings = tw.st_strings;
    ph->st_body_bytes = tw.st_body_bytes;
    ph->st_expanded = tw.st_expanded;
    ph->st_expanded_bytes = tw.st_expanded_bytes;

    ph->after_walk = diag_tsc();

    /* Outside the walk bracket, and only for the untimed statistics call: the
       expander replayed over the records this call just wrote, with this
       call's escape list. */
    if ((ablation & ABL_STATS) && out->status == TAPE_STATUS_OK && rec) {
        uint64_t b = 0, by = 0, ex = 0, exb = 0;
        ph->rp_cycles = diag_expand_replay(rec, out->count, win, n, xp, nxp,
                                           scratch, scratch_bytes, &b, &by,
                                           &ex, &exb);
    }

    if (!keep) free(mem);
    ph->after_free = diag_tsc();
    ph->end = ph->after_free;
    return out->status;
}
