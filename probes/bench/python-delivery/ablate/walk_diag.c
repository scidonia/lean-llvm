/* tape_flat_walk.c -- the flat producer's whole-document walk.

   The grammar, the refusals and the certified helpers are `tape_walk.c`'s
   text.  What changes is the position source and the output surface:

     - the entry stream is the staged `ep` array, read with no per-event bound
       test.  The producer writes `n` into the slots past the last entry (the
       document's zero padding follows at `b[n]`), so the stream's end is a
       byte no token can start with and the walk refuses it without first
       asking whether `k < nep`;
     - the token limit is not counted per event: the entry takes this path only
       when `max_tokens >= n`, and a document of `n` bytes has at most `n`
       events;
     - the record buffer is not checked per record: the entry takes this path
       only when `cap >= n`, and at most `n` records fit;
     - `,` and `:` are written where the grammar consumes them, so the sink's
       gap recovery and every store it shares are gone;
     - a body whose span holds no stage-1 escape-list entry is delivered as its
       source bytes without entering the expander at all.

   The remaining refusal paths (`od_gap_recover`, the closing-quote bound) are
   the committed walk's.  On an invalid document this walk can name a different
   `reason` or `offset` from `tape_walk.c` because the sentinel is a byte
   rather than an empty stream; acceptance is unchanged, which is the property
   the entry's reference replay depends on.

   Compile-time knobs, all defaulting to the flat producer:
     FLAT_SEP=0            keep the sink's separator gap recovery
     FLAT_SKIP_EXPANDER=0  enter the expander for every body
     FLAT_POLICY=0         no source-body policy guard (valid only when the
                           document has no 0xB7 or 0xBF byte)
   Each variant is a separate translation unit with its own FLAT_WALK_NAME. */
#include "tape_bodyscan.h"
#include "tape_native.h"
#include "tape_sink.h"
#if FLAT_DELIVER
#include "tape_deliver.h"
#endif

#include <immintrin.h>
#include <string.h>

#ifndef FLAT_WALK_NAME
#define FLAT_WALK_NAME leanllvm_json_walk_flat
#endif
#ifndef FLAT_SEP
#define FLAT_SEP 1
#endif
#ifndef FLAT_SKIP_EXPANDER
#define FLAT_SKIP_EXPANDER 1
#endif
#ifndef FLAT_POLICY
#define FLAT_POLICY 1
#endif
#ifndef FLAT_VALIDATE_ONLY
#define FLAT_VALIDATE_ONLY 0
#endif
#ifndef FLAT_OUTLINE_EXPAND
#define FLAT_OUTLINE_EXPAND 0
#endif
#ifndef FLAT_ABLATE_BODYVALID
#define FLAT_ABLATE_BODYVALID 0
#endif
/* Diagnostic: deliver every key and string as a fixed one-character source
   span, skipping the whole body path (classification, expansion, policy).
   The records differ, so only a labelled timing run may use it; it prices the
   per-body work the walk does for a document whose bodies need none. */
#ifndef FLAT_ABLATE_BODY
#define FLAT_ABLATE_BODY 0
#endif
/* Diagnostic: skip the arena expansion of an escaped body (deliver its source
   bytes instead) or the decoded-body policy scan.  Both change the delivered
   records or the policy verdicts, so only a labelled timing run may use
   them. */
#ifndef FLAT_ABLATE_DECODE
#define FLAT_ABLATE_DECODE 0
#endif
#ifndef FLAT_ABLATE_DECODEDSCAN
#define FLAT_ABLATE_DECODEDSCAN 0
#endif
#ifndef FLAT_BODYVAL_TABLE
#define FLAT_BODYVAL_TABLE 0
#endif
/* The delivery entry does not check number lexemes: the shared materialiser
   validates the span it reads, for both arms, so a producer-side check would
   be a second pass only our arm pays.  Default 0 leaves the certified walk's
   preprocessed body unchanged. */
#ifndef FLAT_ABLATE_NUMVAL
#define FLAT_ABLATE_NUMVAL 0
#endif

/* The call's escape list is empty.  Every body then holds no backslash or
   control byte, so the list cursor cannot move and the body needs no
   validation; the walk is the same grammar without that bookkeeping. */
#ifndef FLAT_NO_ESCLIST
#define FLAT_NO_ESCLIST 0
#endif

/* The same skip as FLAT_NO_ESCLIST, decided per call from `nxp` instead of by
   a separate instance: one branch per body, and the grammar remains one
   function. */
#ifndef FLAT_RUNTIME_NOESC
#define FLAT_RUNTIME_NOESC 0
#endif

/* Read the document through the padded window and compare a literal as one
   word.  The window is the caller's copy with `TAPE_PAD_AFTER` zero bytes past
   `n`, so an eight-byte load at any event position is inside the buffer; the
   byte loop below is still the refusal path, where the differing offset is
   reported. */
#ifndef FLAT_PADDED_BASE
#define FLAT_PADDED_BASE 0
#endif

/* An integer's digits are found as a run in one vector compare.  The padded
   window makes the sixteen-byte load safe and its zero bytes stop the run at
   `n`; anything the run does not cover (a fraction, an exponent, a leading
   zero) falls through to the grammar below, so acceptance and the refusal
   offset are that grammar's. */
#ifndef FLAT_FAST_NUM
#define FLAT_FAST_NUM 0
#endif
#if FLAT_FAST_NUM && !FLAT_PADDED_BASE
#error "FLAT_FAST_NUM reads sixteen bytes past the token"
#endif

/* Diagnostic: emit no separator record.  The tape then lacks the kind-4 and
   kind-5 records, so its checksum differs; the timing prices the separator
   events and their stores on a document that has many. */
#ifndef FLAT_ABLATE_SEP
#define FLAT_ABLATE_SEP 0
#endif

/* The empty-list walk is built in its own translation unit and its own
   section, aligned to a power of two, so its address is the same modulo that
   alignment in every link and its code is not moved by anything else the link
   contains.  The plain walk keeps the default section. */
#ifndef FLAT_WALK_SECTION
#define FLAT_WALK_SECTION 0
#endif
#ifndef FLAT_WALK_ALIGN
#define FLAT_WALK_ALIGN 4096
#endif
#if FLAT_WALK_SECTION
#define FLAT_WALK_ATTR                                                       \
    __attribute__((section(".text.flat_walk_empty"),                         \
                   aligned(FLAT_WALK_ALIGN), noinline))
#else
#define FLAT_WALK_ATTR
#endif

/* The delivery shape: the same grammar and the same verdicts, but separator
   records are withheld (the builder reads the grammar's structure from the
   container and member tags) and a number record carries its type in tag bit
   2, so the builder never re-reads the lexeme to decide int or float.  The
   default keeps the certified records byte for byte. */
#ifndef FLAT_DELIVER
#define FLAT_DELIVER 0
#endif

/* Diagnostic builds of the carried delivery entry: 0 carries values, 1 keeps
   the scalar allocation but not the conversion, 2 delivers every number as
   null (no conversion and no allocation).  Grammar and refusals are unchanged
   in both, so an ablated run still compares verdicts. */
#ifndef FLAT_ABLATE_CARRY
#define FLAT_ABLATE_CARRY 0
#endif

/* Diagnostic: the unescaped body is handled at the call site.  The escape
   list's step and the one-word record are the same expressions `walk_body`
   executes for a body it does not expand; only the call and its frame are
   removed.  When the body does carry an escape entry the call is made as
   before, so the arm's records are the product's byte for byte. */
#ifndef FLAT_INLINE_BODY_FAST
#define FLAT_INLINE_BODY_FAST 0
#endif

/* The stage-2 unit's entry is renamed so the inclusion does not collide with
   the standalone `stage2.o`, exactly as `tape_walk.c` does. */
#ifndef FLAT_STAGE2_NAME
#define FLAT_STAGE2_NAME leanllvm_json_stage2_flat
#endif
#define leanllvm_json_stage2 FLAT_STAGE2_NAME
#include "stage2.c"
#undef leanllvm_json_stage2

/* --------------------------------------------------------------- writer -- */

typedef struct {
    uint64_t *rec;
    uint64_t count;
    const uint8_t *doc;
    uint64_t n;
    uint64_t prev_stop;   /* only the gap-recovery variant reads this */
    int any_hi;
    uint64_t refuse_reason;
    uint64_t refuse_offset;
#if FLAT_DELIVER
    uint8_t *arena;       /* the caller's decoded-body arena */
    uint64_t arena_used;  /* bytes written so far */
#endif
} FlatWriter;

/* One record, `TapePacked.enc tag start stop` as one word. */
#define TW_REC(tag, start, stop)                                              \
    ((uint64_t)(tag) | ((uint64_t)(start) << 4) | ((uint64_t)(stop) << 34))

/* `cap >= n` on this path and records have disjoint non-empty spans, so no
   store can run past the caller's array. */
static inline void tw_push(FlatWriter *t, uint64_t w) {
#if FLAT_ABLATE_STORE
    (void)w;
#endif
#if !FLAT_ABLATE_STORE
    t->rec[t->count] = w;
#endif
    t->count++;
}

#if FLAT_DELIVER
/* A two-word record: `cap >= 2 * n` guarantees room. */
static inline void tw_push2(FlatWriter *t, uint64_t a, uint64_t b) {
#if !FLAT_ABLATE_STORE
    t->rec[t->count++] = a;
    t->rec[t->count++] = b;
#else
    /* Diagnostic: the carried-number record's two stores are priced with the
       same switch as the one-word records, so `nostore` removes every store
       the walk makes.  The macro is 0 in the identity build, which is why
       this text still produces the product walk object. */
    (void)a;
    (void)b;
    t->count += 2;
#endif
}
#endif

#if !FLAT_SEP && !FLAT_DELIVER
/* The committed sink's separator recovery, kept for the ablation that prices
   it.  The grammar also names every separator, but this arm withholds that and
   recovers them from the gaps as `tape_native.c` does. */
static inline void tw_gap(FlatWriter *t, uint64_t start) {
    uint64_t q = t->prev_stop;
    while (q < start) {
        uint8_t c = t->doc[q];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') { q++; continue; }
        if (c == ',')
            tw_push(t, TW_REC(4, q, q + 1));
        else if (c == ':')
            tw_push(t, TW_REC(5, q, q + 1));
        else
            break;
        q++;
    }
}
#endif

static inline loads_sink_status tw_rec(FlatWriter *t, uint64_t tag,
                                       uint64_t start, uint64_t stop) {
#if !FLAT_SEP && !FLAT_DELIVER
    tw_gap(t, start);
#endif
    tw_push(t, TW_REC(tag, start, stop));
#if !FLAT_SEP && !FLAT_DELIVER
    t->prev_stop = stop;
#endif
    return LOADS_SINK_OK;
}

/* A separator the grammar consumed.  It is emitted at the point of
   consumption, which is the document order the gap recovery reconstructs.
   The delivery shape writes no separator record at all. */
#if FLAT_SEP && !FLAT_DELIVER && !FLAT_ABLATE_SEP
static inline void tw_sep(FlatWriter *t, uint64_t tag, uint64_t p) {
    tw_push(t, TW_REC(tag, p, p + 1));
}
#else
#define tw_sep(t, tag, p) ((void)0)
#endif

static inline loads_sink_status tw_body(FlatWriter *t, uint64_t o,
                                        uint64_t close, const uint8_t *p,
                                        size_t n, loads_span span) {
#if FLAT_POLICY
    if (span == LOADS_SPAN_INPUT && t->any_hi) {
        size_t at, sur;
        if (tw_body_scan(p, n, &at, &sur) & TW_BODY_NONCHARACTER) {
            t->refuse_reason = TAPE_REJECT_NONCHARACTER;
            t->refuse_offset = o + (uint64_t)at;
            return LOADS_SINK_ABORT;
        }
    }
#else
    (void)p;
    (void)n;
    (void)span;
#endif
#if FLAT_DELIVER
    /* An unescaped body stays a source span; a decoded one names the arena
       bytes the walk wrote.  `p` is the arena cursor in the second case. */
    if (span == LOADS_SPAN_SCRATCH) {
        uint64_t off = (uint64_t)(p - t->arena);
        return tw_rec(t, TAPE_DELIVER_STRING_ARENA, off, off + (uint64_t)n);
    }
#endif
    return tw_rec(t, 10, o - 1, close + 1);
}

static inline loads_sink_status tw_open_object(void *ctx, uint64_t o) {
    return tw_rec((FlatWriter *)ctx, 2, o, o + 1);
}
static inline loads_sink_status tw_close_object(void *ctx, uint64_t o) {
    return tw_rec((FlatWriter *)ctx, 3, o, o + 1);
}
static inline loads_sink_status tw_open_array(void *ctx, uint64_t o) {
    return tw_rec((FlatWriter *)ctx, 0, o, o + 1);
}
static inline loads_sink_status tw_close_array(void *ctx, uint64_t o) {
    return tw_rec((FlatWriter *)ctx, 1, o, o + 1);
}
static inline loads_sink_status tw_key(void *ctx, uint64_t o, uint64_t close,
                                       const uint8_t *p, size_t n,
                                       loads_span span) {
    return tw_body((FlatWriter *)ctx, o, close, p, n, span);
}
static inline loads_sink_status tw_string(void *ctx, uint64_t o,
                                          uint64_t close, const uint8_t *p,
                                          size_t n, loads_span span) {
    return tw_body((FlatWriter *)ctx, o, close, p, n, span);
}
static inline loads_sink_status tw_number(void *ctx, uint64_t o,
                                          const uint8_t *p, size_t n) {
    (void)p;
    return tw_rec((FlatWriter *)ctx, 9, o, o + (uint64_t)n);
}
#if FLAT_DELIVER
/* The carried number record.  An integer that fits int64 or a decimal travels
   as two words: the 64-bit payload split across the tag word and the next
   word, whose remaining bits keep the source start for a builder refusal.
   An integer wider than int64 keeps its span and tag, so the builder's
   arbitrary-precision fallback preserves acceptance. */
static inline loads_sink_status tw_number_carried(FlatWriter *t, uint64_t o,
                                                  const uint8_t *p, size_t n,
                                                  int is_float, int bigint,
                                                  uint64_t payload) {
#if FLAT_ABLATE_CARRY == 2
    (void)p; (void)is_float; (void)bigint; (void)payload;
    return tw_rec(t, 6, o, o + 1);
#endif
    if (bigint) {
        (void)p;
        return tw_rec(t, TAPE_DELIVER_NUMBER_BIGINT, o, o + (uint64_t)n);
    }
    tw_push2(t, (is_float ? TAPE_DELIVER_NUMBER_FLOAT
                          : TAPE_DELIVER_NUMBER_INT) | (payload << 4),
             ((payload >> 60) & 0xFu) | (o << 4));
    return LOADS_SINK_OK;
}

/* The word-at-a-time carry, for the shapes that dominate documents: an
   integer of at most sixteen digits, or a decimal whose integer and fraction
   runs each end inside a single eight-byte load.  The digit runs come from a
   byte-wise range test and `ctz`, their values from the packed-digit multiply,
   and the mantissa is the same `ip * 10^fdig + fr` the scalar form builds.
   A decimal is converted either by the exact-power division or by one 128-bit
   multiply against the normalised power of ten (`num_el_el1`), which reports
   when its rounding-bound test cannot decide the last bit so the scalar
   form's exact tier answers; every variant returns the same binary64.  Every
   shape this form does not fully decide -- an exponent, a wider run, a leading
   zero, an integer past sixteen digits -- returns 0 and the scalar form below
   answers, with its grammar, its payload and its refusal index.  The caller's
   padded window makes the loads safe: `TAPE_PAD_AFTER` is 128 bytes. */
#ifndef FLAT_FAST_CARRY
#define FLAT_FAST_CARRY 1
#endif
/* The decimal tier's conversion.  0 keeps the exact-power division, one IEEE
   divide per lexeme.  1 uses the deferred Eisel-Lemire entry: one 128-bit
   multiply by the normalised significand of 10^-frac, with the low half
   recomputed only when the guard slice lands on the rounding bound, and a 0
   (undecidable tie, or a value outside the table) left to the scalar form's
   exact tier.  Both return the same binary64.  The division is the default
   because it measures faster here: on EPYC 9B45 the divide's throughput is
   below the multiply-and-pack sequence's uop count, and `num_bench` prices
   the Eisel-Lemire tier 2.7 ns above the division on the short decimals. */
#ifndef FLAT_NUM_EL
#define FLAT_NUM_EL 0
#endif
#ifndef FLAT_NUM_STATS
#define FLAT_NUM_STATS 0
#endif

#if FLAT_NUM_STATS
/* Diagnostic counters, defined weak in both walk instances so the link keeps
   one object and the entry's chosen instance adds to it.  The product build
   defines none of them. */
__attribute__((weak)) unsigned long long leanllvm_num_fast_total;
__attribute__((weak)) unsigned long long leanllvm_num_slow_total;
__attribute__((weak)) unsigned long long leanllvm_num_pow_total;
__attribute__((weak)) unsigned long long leanllvm_num_el1_total;
__attribute__((weak)) unsigned long long leanllvm_num_todouble_total;
__attribute__((weak)) unsigned long long leanllvm_num_bigint_total;
#endif

#if FLAT_FAST_CARRY
static inline uint64_t numf_load8(const uint8_t *p) {
    uint64_t w;
    __builtin_memcpy(&w, p, sizeof w);
    return w;
}

/* One high bit per byte holding an ASCII digit.  A byte at or above 0x80 is
   excluded before the range test so it cannot carry into a neighbour's
   test. */
static inline uint64_t numf_digit_high(uint64_t w) {
    uint64_t lo = w & 0x7F7F7F7F7F7F7F7FULL;
    return (lo + 0x5050505050505050ULL) &
           ~(lo + 0x4646464646464646ULL) & 0x8080808080808080ULL &
           ~(w & 0x8080808080808080ULL);
}

static inline unsigned numf_leading_digits(uint64_t w) {
    uint64_t dh = numf_digit_high(w);
    if (dh == 0x8080808080808080ULL) return 8;
    return (unsigned)(__builtin_ctzll(~dh & 0x8080808080808080ULL) >> 3);
}

/* The low `n` bytes of `w` read as decimal digits, byte 0 most significant,
   with every byte above the run zero.  maddubs/madd combine all eight lanes
   in two instructions; the '0' bias of exactly `n` digit lanes is subtracted
   afterwards, so a zero lane contributes nothing and no lane can saturate. */
static const uint32_t NUMF_DIGIT_BIAS[9] = {
    0u, 48u, 528u, 5328u, 53328u, 533328u, 5333328u, 53333328u, 533333328u
};

__attribute__((always_inline)) static inline uint64_t
numf_digits8(uint64_t w, unsigned n) {
    __m128i v = _mm_cvtsi64_si128((long long)w);
    __m128i t = _mm_maddubs_epi16(v, _mm_set1_epi16(0x010A));
    __m128i q = _mm_madd_epi16(t, _mm_set1_epi32(100 | (1 << 16)));
    uint64_t raw = (uint32_t)_mm_cvtsi128_si32(q) * 10000u +
                   (uint32_t)_mm_extract_epi32(q, 1);
    return raw - NUMF_DIGIT_BIAS[n];
}

/* 1 and a complete payload for a lexeme this form decides, 0 otherwise.  A 0
   leaves every output untouched; the scalar form resets them anyway. */
__attribute__((always_inline)) static inline int
num_carried_fast(const uint8_t *p, uint64_t n,
                 int *is_float, int *bigint, uint64_t *payload) {
    uint64_t i = 0, mant, idig;
    unsigned n1, n2, nf;
    uint64_t w1, w2;
    int neg = 0, neg_frac = 0;

    if (n == 0 || n > 18) return 0;
    if (p[0] == '-') {
        neg = 1;
        i = 1;
        if (i == n) return 0;
    }
    w1 = numf_load8(p + i);
    n1 = numf_leading_digits(w1);
    if (n1 == 0) return 0;
    /* `0` is the whole integer part, or the lexeme is not this form's. */
    if (p[i] == '0' && n1 != 1) return 0;
    if (n1 < 8) {
        mant = numf_digits8(w1 << (8u * (8u - n1)), n1);
        idig = n1;
        i += n1;
    } else {
        w2 = numf_load8(p + i + 8);
        n2 = numf_leading_digits(w2);
        if (n2 == 8) {
            /* Exactly sixteen digits; only an integer takes them all. */
            if (i + 16 != n) return 0;
            mant = numf_digits8(w1, 8) * 100000000ULL + numf_digits8(w2, 8);
            idig = 16;
            i += 16;
            goto have_digits;
        }
        mant = numf_digits8(w1, 8) * NUMF_EL1_P10[n2];
        if (n2) mant += numf_digits8(w2 << (8u * (8u - n2)), n2);
        idig = 8 + n2;
        i += 8 + (uint64_t)n2;
    }

have_digits:
    if (i < n && p[i] == '.') {
        i++;
        nf = 0;
        if (i >= n) return 0;
        {
            uint64_t wf = numf_load8(p + i);
            nf = numf_leading_digits(wf);
            if (nf == 0 || nf == 8) return 0;
            if (mant > UINT64_MAX / NUMF_EL1_P10[nf]) return 0;
            mant = mant * NUMF_EL1_P10[nf] +
                   numf_digits8(wf << (8u * (8u - nf)), nf);
            neg_frac = (int)nf;
            i += (uint64_t)nf;
        }
    } else if (i != n) {
        return 0;
    }
    if (i != n) return 0;

    if (neg_frac == 0) {
        /* At most sixteen digits, so no `u64` overflow and no integer past
           int64: the scalar form's two sign branches only. */
        if (!neg) {
            *payload = mant;
        } else {
            *payload = (uint64_t)(-(int64_t)mant);
        }
        *is_float = 0;
        *bigint = 0;
#if FLAT_ABLATE_CARRY == 1
        /* Diagnostic: the scan and the record are kept, the conversion is
           skipped, so this arm prices the conversion alone. */
        *payload = 0;
#endif
#if FLAT_NUM_STATS
        leanllvm_num_fast_total++;
#endif
        return 1;
    }
    /* Only the tier both conversions decide exactly: at most fifteen digits,
       so the mantissa is below 2^53, and a decimal exponent of at most 22. */
    if (idig + (uint64_t)neg_frac > 15 || neg_frac > 22) return 0;
#if FLAT_FAST_CARRY == 2 || FLAT_ABLATE_CARRY == 1
    /* Diagnostic: the word path's scan without the conversion, so a run prices
       the conversion separately from the digit extraction.  The carry
       ablation reuses the same shape for a decimal. */
    *payload = 0;
#elif FLAT_NUM_EL
    {
        /* The top slice of the 128-bit product is the correctly rounded
           significand unless it lands within the rounding-bound window, where
           `num_el_el1` re-multiplies with the low half.  A 0 there is a tie
           this form cannot prove, and the scalar form's exact tier answers;
           no output has been written yet. */
        double d;
        if (!num_el_el1(mant, -(int64_t)neg_frac, &d)) return 0;
        if (neg) d = -d;
        __builtin_memcpy(payload, &d, sizeof d);
    }
#else
    {
        double d = (double)mant / NUMF_EL1_POW10[neg_frac];
        if (neg) d = -d;
        __builtin_memcpy(payload, &d, sizeof d);
    }
#endif
    *is_float = 1;
    *bigint = 0;
#if FLAT_NUM_STATS
    leanllvm_num_fast_total++;
    leanllvm_num_pow_total++;
#endif
    return 1;
}
#endif

/* The general form: validate the grammar, then convert.  It is out of line
   because the word path above decides the shapes documents carry, and its
   registers should not be spilled on this frame's account.  The grammar, the
   type rule and the refusal index are `num_grammar`'s.  An integer that does
   not fit int64 sets `*bigint`; a decimal uses the certified tier-1
   exact-power conversion when at most 19 digits and an in-range exponent make
   it applicable, and the exact general conversion otherwise. */
__attribute__((noinline)) static int
num_carried_slow(const uint8_t *p, uint64_t n, size_t *err,
                 int *is_float, int *bigint, uint64_t *payload) {
    uint64_t i = 0, ip = 0, idig = 0, fr = 0, fdig = 0;
    int neg = 0, isf = 0, iover = 0, fover = 0, eover = 0;
    int64_t exp10 = 0;

    *is_float = 0;
    *bigint = 0;
    *payload = 0;
#if FLAT_NUM_STATS
    leanllvm_num_slow_total++;
#endif
    if (i < n && p[i] == '-') { neg = 1; i++; }
    if (i >= n) { *err = (size_t)i; return 0; }
    if (p[i] == '0') {
        idig = 1;
        i++;
    } else if (p[i] >= '1' && p[i] <= '9') {
        ip = (uint64_t)(p[i] - '0');
        idig = 1;
        i++;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            unsigned d = (unsigned)(p[i] - '0');
            if (!iover) {
                if (ip > (UINT64_MAX - d) / 10) iover = 1;
                else ip = ip * 10 + d;
            }
            idig++;
            i++;
        }
    } else {
        *err = (size_t)i;
        return 0;
    }
    if (i < n && p[i] == '.') {
        isf = 1;
        i++;
        if (i >= n || p[i] < '0' || p[i] > '9') { *err = (size_t)i; return 0; }
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            unsigned d = (unsigned)(p[i] - '0');
            if (fover || fdig >= 19) fover = 1;
            else fr = fr * 10 + d;
            fdig++;
            i++;
        }
    }
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        int eneg = 0;
        isf = 1;
        i++;
        if (i < n && (p[i] == '+' || p[i] == '-')) { eneg = p[i] == '-'; i++; }
        if (i >= n || p[i] < '0' || p[i] > '9') { *err = (size_t)i; return 0; }
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            if (exp10 < 100000) exp10 = exp10 * 10 + (int64_t)(p[i] - '0');
            else eover = 1;
            i++;
        }
        if (eneg) exp10 = -exp10;
    }
    if (i != n) { *err = (size_t)i; return 0; }
    *is_float = isf;

#if FLAT_ABLATE_CARRY
    /* The diagnostic skips the conversion only; the grammar above is the
       certified walk's and its refusals are unchanged. */
    *bigint = 0;
    *payload = 0;
    return 1;
#else
    if (!isf) {
        if (iover || idig > 19) {
            *bigint = 1;
#if FLAT_NUM_STATS
            leanllvm_num_bigint_total++;
#endif
        } else if (!neg && ip <= (uint64_t)INT64_MAX) {
            *payload = ip;
        } else if (neg && ip <= (uint64_t)INT64_MAX + 1) {
            *payload = (ip == (uint64_t)INT64_MAX + 1)
                           ? (uint64_t)INT64_MIN
                           : (uint64_t)(-(int64_t)ip);
        } else {
            *bigint = 1;
#if FLAT_NUM_STATS
            leanllvm_num_bigint_total++;
#endif
        }
        return 1;
    }

    {
        int64_t eff = exp10 - (int64_t)fdig;
        uint64_t mant = 0;
        double d;
        if (!iover && !fover && !eover && idig + fdig <= 19 &&
            eff >= EPOW_MIN && eff <= EPOW_MAX) {
            mant = ip * NUMF_EL1_P10[fdig] + fr;
            if (idig + fdig <= 15 && eff >= -22 && eff <= 22) {
                d = (eff >= 0) ? (double)mant * NUMF_EL1_POW10[eff]
                               : (double)mant / NUMF_EL1_POW10[-eff];
                d = neg ? -d : d;
                memcpy(payload, &d, sizeof d);
#if FLAT_NUM_STATS
                leanllvm_num_pow_total++;
#endif
                return 1;
            }
            if (num_el_el1(mant, eff, &d)) {
                d = neg ? -d : d;
                memcpy(payload, &d, sizeof d);
#if FLAT_NUM_STATS
                leanllvm_num_el1_total++;
#endif
                return 1;
            }
        }
        /* `to_double` reads the sign itself. */
        d = to_double(p, n);
        memcpy(payload, &d, sizeof d);
#if FLAT_NUM_STATS
        leanllvm_num_todouble_total++;
#endif
    }
    return 1;
#endif
}

/* Validate one number lexeme and carry its value in one pass.  The word path
   decides the shapes documents carry; every other shape -- an exponent, a
   wider run, a leading zero, a decimal it cannot prove -- is the out-of-line
   general form's, with its grammar, payload and refusal index. */
static int num_carried(const uint8_t *p, uint64_t n, size_t *err,
                       int *is_float, int *bigint, uint64_t *payload) {
    *is_float = 0;
    *bigint = 0;
    *payload = 0;
#if FLAT_FAST_CARRY
    if (num_carried_fast(p, n, is_float, bigint, payload)) return 1;
#endif
    return num_carried_slow(p, n, err, is_float, bigint, payload);
}

/* A diagnostic callable for the isolated number benchmark: the same function
   the walk calls, with the same arguments. */
#ifdef FLAT_NUM_EXPORT
int FLAT_NUM_EXPORT(const uint8_t *p, uint64_t n, size_t *err, int *is_float,
                    int *bigint, uint64_t *payload) {
    return num_carried(p, n, err, is_float, bigint, payload);
}
#endif
#if FLAT_FAST_CARRY && defined(FLAT_NUM_TRY_EXPORT)
int FLAT_NUM_TRY_EXPORT(const uint8_t *p, uint64_t n, int *is_float,
                        int *bigint, uint64_t *payload) {
    return num_carried_fast(p, n, is_float, bigint, payload);
}
#endif
#ifdef FLAT_NUM_ELSTAT_EXPORT
/* Diagnostic: how often the deferred entry entered its rounding-bound window
   and how often the exact re-multiply could not decide. */
unsigned long long FLAT_NUM_ELSTAT_EXPORT(unsigned long long *undec,
                                          unsigned long long *range) {
    *undec = g_el_undec;
    *range = g_el_range;
    return g_el_window;
}
#endif
#endif
static inline loads_sink_status tw_boolean(void *ctx, uint64_t o, int value) {
    return tw_rec((FlatWriter *)ctx, value ? 7 : 8, o,
                  o + (value ? 4 : 5));
}
static inline loads_sink_status tw_null(void *ctx, uint64_t o) {
    return tw_rec((FlatWriter *)ctx, 6, o, o + 4);
}

/* ---------------------------------------------------------- walk helpers -- */

#define NE_LIT_TRUE  0x65757274ULL            /* "true"  */
#define NE_LIT_FALSE 0x65736C6166ULL          /* "false" */
#define NE_LIT_NULL  0x6C6C756EULL            /* "null"  */

static inline int ne_lit(const uint8_t *q, uint64_t n, uint64_t lit,
                         uint32_t ln, size_t *ei) {
#if FLAT_PADDED_BASE
    if (n == ln) {
        uint64_t w, mask;
        __builtin_memcpy(&w, q, sizeof w);
        mask = (1ULL << (8 * ln)) - 1ULL;
        if ((w & mask) == lit) return 1;
    }
#endif
    for (uint32_t i = 0; i < ln; i++) {
        if (i >= n) { *ei = (size_t)i; return 0; }
        if (q[i] != (uint8_t)(lit >> (8 * i))) { *ei = (size_t)i; return 0; }
    }
    if (n != ln) { *ei = (size_t)ln; return 0; }
    return 1;
}

static int num_grammar(const uint8_t *p, uint64_t n, size_t *err) {
    uint64_t i = 0;
#if FLAT_FAST_NUM
    if (n > 0 && p[0] == '-') i = 1;
    if (i < n && p[i] == '0' && i + 1 == n) return 1;
    if (i < n && p[i] >= '1' && p[i] <= '9') {
        __m128i v = _mm_loadu_si128((const __m128i *)(const void *)(p + i));
        __m128i ge = _mm_cmpgt_epi8(v, _mm_set1_epi8((char)('0' - 1)));
        __m128i le = _mm_cmplt_epi8(v, _mm_set1_epi8((char)('9' + 1)));
        unsigned m = (unsigned)_mm_movemask_epi8(_mm_and_si128(ge, le));
        uint64_t run = (m == 0xFFFFu)
                           ? 16u
                           : (uint64_t)__builtin_ctz((~m) & 0xFFFFu);
        if (i + run == n) return 1;
    }
    i = 0;
#endif
    if (i < n && p[i] == '-') i++;
    if (i >= n) { *err = (size_t)i; return 0; }
    if (p[i] == '0') {
        i++;
    } else if (p[i] >= '1' && p[i] <= '9') {
        while (i < n && p[i] >= '0' && p[i] <= '9') i++;
    } else {
        *err = (size_t)i;
        return 0;
    }
    if (i < n && p[i] == '.') {
        i++;
        if (i >= n || p[i] < '0' || p[i] > '9') { *err = (size_t)i; return 0; }
        while (i < n && p[i] >= '0' && p[i] <= '9') i++;
    }
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        i++;
        if (i < n && (p[i] == '+' || p[i] == '-')) i++;
        if (i >= n || p[i] < '0' || p[i] > '9') { *err = (size_t)i; return 0; }
        while (i < n && p[i] >= '0' && p[i] <= '9') i++;
    }
    if (i != n) { *err = (size_t)i; return 0; }
    return 1;
}


/* The sink call sites.  The writer above is this translation unit's, so every
   event is a direct call the compiler inlines and folds. */
#define WALK_OPEN_OBJECT(w, o)         tw_open_object((w)->tw, (o))
#define WALK_CLOSE_OBJECT(w, o)        tw_close_object((w)->tw, (o))
#define WALK_OPEN_ARRAY(w, o)          tw_open_array((w)->tw, (o))
#define WALK_CLOSE_ARRAY(w, o)         tw_close_array((w)->tw, (o))
#define WALK_KEY(w, o, c, p, n, s)     tw_key((w)->tw, (o), (c), (p), (n), (s))
#define WALK_STRING(w, o, c, p, n, s)  tw_string((w)->tw, (o), (c), (p), (n), (s))
#define WALK_NUMBER(w, o, p, n)        tw_number((w)->tw, (o), (p), (n))
#define WALK_BOOLEAN(w, o, v)          tw_boolean((w)->tw, (o), (v))
#define WALK_NULL(w, o)                tw_null((w)->tw, (o))

typedef struct {
    loads_error *err;
    FlatWriter *tw;
    uint64_t *refuse_reason;
    uint64_t *refuse_offset;
} Walk;

static loads_result walk_invalid(Walk *w, loads_reason reason, uint64_t offset) {
    w->err->result = LOADS_INVALID;
    w->err->reason = reason;
    w->err->offset = offset;
    return LOADS_INVALID;
}

static loads_result walk_limit(Walk *w, loads_reason reason, uint64_t offset) {
    w->err->result = LOADS_LIMIT;
    w->err->reason = reason;
    w->err->offset = offset;
    return LOADS_LIMIT;
}

static inline loads_result walk_sink(Walk *w, loads_sink_status st,
                                     uint64_t offset) {
    if (st == LOADS_SINK_OK) return LOADS_OK;
    w->err->result =
        (st == LOADS_SINK_NO_MEMORY) ? LOADS_NO_MEMORY : LOADS_ABORTED;
    w->err->reason = (st == LOADS_SINK_NO_MEMORY) ? LOADS_REASON_NO_MEMORY
                                                  : LOADS_REASON_SINK_ABORT;
    w->err->offset = offset;
    *w->refuse_reason = w->tw->refuse_reason;
    *w->refuse_offset = w->tw->refuse_offset;
    return w->err->result;
}

#if FLAT_VALIDATE_ONLY
/* Validate one body from its sorted escape list without materialising the
   decoded bytes.  The tape's records carry the source span, not a decoded
   body, so the producer needs the expander's *verdict* only: a control byte, a
   malformed escape, a lone surrogate, or a noncharacter.  The list already
   names every byte that is not an ordinary body byte, so the walk visits those
   and skips the rest without copying.  This mirrors `us_dec_x` followed by the
   decoded-body scan of the same bytes. */
#if FLAT_BODYVAL_TABLE
/* One load per digit instead of three range tests: an invalid digit is 0xFF,
   and the OR of four valid nibbles is at most 0x0F. */
static const uint8_t flat_hexv[256] = {
    [0 ... 255] = 0xFF,
    ['0'] = 0, ['1'] = 1, ['2'] = 2, ['3'] = 3, ['4'] = 4,
    ['5'] = 5, ['6'] = 6, ['7'] = 7, ['8'] = 8, ['9'] = 9,
    ['a'] = 10, ['b'] = 11, ['c'] = 12, ['d'] = 13, ['e'] = 14, ['f'] = 15,
    ['A'] = 10, ['B'] = 11, ['C'] = 12, ['D'] = 13, ['E'] = 14, ['F'] = 15,
};
/* The eight one-character escapes, by the escaped byte. */
static const uint8_t flat_simplev[256] = {
    [0 ... 255] = 0,
    ['"'] = 1, ['\\'] = 1, ['/'] = 1, ['b'] = 1,
    ['f'] = 1, ['n'] = 1, ['r'] = 1, ['t'] = 1,
};
#endif

static int flat_hex4(const uint8_t *q, uint32_t *out) {
#if FLAT_BODYVAL_TABLE
    uint32_t a = flat_hexv[q[0]], b = flat_hexv[q[1]];
    uint32_t c = flat_hexv[q[2]], d = flat_hexv[q[3]];
    if ((a | b | c | d) > 15) return 0;
    *out = (a << 12) | (b << 8) | (c << 4) | d;
    return 1;
#else
    uint32_t v = 0;
    for (int t = 0; t < 4; t++) {
        uint8_t ch = q[t];
        uint32_t d;
        if (ch >= '0' && ch <= '9') d = (uint32_t)(ch - '0');
        else if (ch >= 'a' && ch <= 'f') d = (uint32_t)(ch - 'a' + 10);
        else if (ch >= 'A' && ch <= 'F') d = (uint32_t)(ch - 'A' + 10);
        else return 0;
        v = (v << 4) | d;
    }
    *out = v;
    return 1;
#endif
}

__attribute__((noinline)) static int
flat_validate_body(const uint8_t *p, uint64_t len,
                              const uint32_t *xp, uint64_t *xj, uint64_t nxp,
                              uint64_t pos0, loads_reason *reason,
                              uint64_t *off) {
    uint64_t k = *xj;
    uint64_t endp = pos0 + len;
    while (k < nxp) {
        uint64_t q = (uint64_t)xp[k];
        if (q >= endp) break;
        k++;
        {
            uint64_t b = q - pos0;
            if (p[b] < 0x20) {
                *reason = LOADS_REASON_CONTROL_CHARACTER;
                *off = q;
                *xj = k;
                return 0;
            }
            if (p[b] != '\\' || b + 1 >= len) {
                *reason = LOADS_REASON_BAD_ESCAPE;
                *off = q;
                *xj = k;
                return 0;
            }
            {
                unsigned c1 = p[b + 1];
#if FLAT_BODYVAL_TABLE
                int simple = flat_simplev[c1] != 0;
#else
                int simple = (c1 == '"' || c1 == '\\' || c1 == '/' ||
                              c1 == 'b' || c1 == 'f' || c1 == 'n' ||
                              c1 == 'r' || c1 == 't');
#endif
                if (simple) continue;
                if (c1 != 'u' || b + 6 > len) {
                    *reason = LOADS_REASON_BAD_ESCAPE;
                    *off = q;
                    *xj = k;
                    return 0;
                }
                {
                    uint32_t cp;
                    if (!flat_hex4(p + b + 2, &cp)) {
                        *reason = LOADS_REASON_BAD_ESCAPE;
                        *off = q;
                        *xj = k;
                        return 0;
                    }
                    if (cp >= 0xD800u && cp <= 0xDBFFu) {
                        int joined = 0;
                        if (b + 12 <= len && p[b + 6] == '\\' &&
                            p[b + 7] == 'u') {
                            uint32_t lo;
                            if (flat_hex4(p + b + 8, &lo) &&
                                lo >= 0xDC00u && lo <= 0xDFFFu) {
                                cp = 0x10000u + ((cp - 0xD800u) << 10) +
                                     (lo - 0xDC00u);
                                joined = 1;
                                k += 1;   /* the pair's second list entry */
                            }
                        }
                        if (!joined) {
                            *reason = LOADS_REASON_UNPAIRED_SURROGATE;
                            *off = q;
                            *xj = k;
                            return 0;
                        }
                    } else if (cp >= 0xDC00u && cp <= 0xDFFFu) {
                        *reason = LOADS_REASON_UNPAIRED_SURROGATE;
                        *off = q;
                        *xj = k;
                        return 0;
                    }
                    if ((cp >= 0xFDD0u && cp <= 0xFDEFu) ||
                        (cp & 0xFFFFu) == 0xFFFEu ||
                        (cp & 0xFFFFu) == 0xFFFFu) {
                        *reason = LOADS_REASON_NONCHARACTER;
                        *off = q;
                        *xj = k;
                        return 0;
                    }
                }
            }
        }
    }
    *xj = k;
    return 1;
}
#endif

#if FLAT_OUTLINE_EXPAND
/* The escaped-body path out of line: the same certified expander, called
   rather than inlined into the walk.  The diagnostic separates the walk's code
   layout from the materialisation the validate-only arm removes. */
__attribute__((noinline)) static int
flat_expand_body(OdCur *c, const uint8_t *body, uint64_t len, uint8_t *scratch,
                 size_t *outn, const uint32_t *xp, uint64_t *xj,
                 uint64_t nxp) {
    return s2_string_body(c, body, len, scratch, outn, xp, xj, nxp, NULL,
                          NULL);
}
#endif

/* Deliver one key or string body.  `quote` is the opening quote's document
   offset and `close` the closing quote's; the body's source length follows.
   The escape list classifies the body: an entry inside `[quote+1, close)` is a
   backslash or a control byte, and only then is the certified expander
   entered.  A decoded body is scanned once for the surrogate the expander may
   encode and for the noncharacter policy. */
static loads_result walk_body(Walk *w, OdCur *c, const uint8_t *win,
                              uint8_t *scratch,
                              const uint32_t *xp, uint64_t *xj, uint64_t nxp,
                              uint32_t quote, uint32_t close, int is_key) {
    const uint8_t *body = win + quote + 1;
    const uint8_t *saved;
    uint64_t len = (uint64_t)close - quote - 1;
    size_t outn = 0;
    const uint8_t *p;
    size_t pn;
    loads_span span;
    int form;
    int nonchar = 0;
    size_t nonchar_at = 0;

    saved = c->b;
    c->b = win;
#if FLAT_VALIDATE_ONLY
    /* The tape carries the source span, so the body needs the expander's
       verdict, not its bytes: visit the list's positions and skip the rest. */
#if FLAT_NO_ESCLIST
    (void)xp; (void)xj; (void)nxp;
    form = 1;
    outn = (size_t)len;
#else
#if FLAT_RUNTIME_NOESC
    if (nxp == 0) {
        form = 1;
        outn = (size_t)len;
    } else
#endif
    {
        uint64_t pos0 = (uint64_t)quote + 1;
        while (*xj < nxp && (uint64_t)xp[*xj] < pos0) (*xj)++;
#if FLAT_ABLATE_BODYVALID
        /* Diagnostic: price the escape-list body validation against a walk
           that only advances the list cursor. */
        while (*xj < nxp && (uint64_t)xp[*xj] < pos0 + len) (*xj)++;
#else
        if (*xj < nxp && (uint64_t)xp[*xj] < pos0 + len) {
            loads_reason reason;
            uint64_t off;
            if (!flat_validate_body(win + quote + 1, len, xp, xj, nxp, pos0,
                                    &reason, &off)) {
                c->b = saved;
                return walk_invalid(w, reason, off);
            }
        }
#endif
        form = 1;
        outn = (size_t)len;
    }
#endif
#elif FLAT_DELIVER
    /* Carried strings: an escaped body is decoded once into the caller's
       arena at the current cursor; an unescaped body stays a source span. */
    {
        uint64_t pos0 = (uint64_t)quote + 1;
        while (*xj < nxp && (uint64_t)xp[*xj] < pos0) (*xj)++;
#if FLAT_ABLATE_DECODE
        if (0) {
#else
        if (*xj < nxp && (uint64_t)xp[*xj] < pos0 + len) {
#endif
            uint64_t off = w->tw->arena_used;
            uint8_t *dst = w->tw->arena + off;
            form = s2_string_body(c, body, len, dst, &outn, xp, xj, nxp,
                                  NULL, NULL);
            if (form == 2) w->tw->arena_used = off + outn;
            scratch = dst;
        } else {
#if !FLAT_POLICY
            /* No policy instance is compiled for a document the prefilter
               did not flag, and an unescaped body writes exactly the record
               the general path would: the source span, tag 10.  Return it
               here instead of walking the form/span/sink bookkeeping. */
            c->b = saved;
            tw_rec(w->tw, 10, quote, (uint64_t)close + 1);
            return LOADS_OK;
#endif
            form = 1;
            outn = (size_t)len;
        }
    }
#elif FLAT_ABLATE_EXPAND
    /* Diagnostic: every body is delivered as source bytes and decoded none. */
    form = 1;
    outn = (size_t)len;
#elif FLAT_SKIP_EXPANDER
    {
        uint64_t pos0 = (uint64_t)quote + 1;
        while (*xj < nxp && (uint64_t)xp[*xj] < pos0) (*xj)++;
        if (*xj < nxp && (uint64_t)xp[*xj] < pos0 + len) {
#if FLAT_OUTLINE_EXPAND
            form = flat_expand_body(c, body, len, scratch, &outn, xp, xj, nxp);
#else
            form = s2_string_body(c, body, len, scratch, &outn, xp, xj, nxp,
                                  NULL, NULL);
#endif
        } else {
            form = 1;
            outn = (size_t)len;
        }
    }
#else
    form = s2_string_body(c, body, len, scratch, &outn, xp, xj, nxp, NULL,
                          NULL);
#endif
    c->b = saved;
    if (!form) {
        uint64_t off = c->e->off;
        loads_reason reason = (off < c->n && c->b[off] < 0x20)
                                  ? LOADS_REASON_CONTROL_CHARACTER
                                  : LOADS_REASON_BAD_ESCAPE;
        return walk_invalid(w, reason, off);
    }
    if (form == 1) {
        p = c->b + quote + 1;
        pn = (size_t)len;
        span = LOADS_SPAN_INPUT;
    } else {
        size_t nc = 0, sur = 0;
        unsigned pol = 0;
#if !FLAT_ABLATE_DECODEDSCAN
        pol = tw_body_scan(scratch, outn, &nc, &sur);
#endif
        if (pol & TW_BODY_SURROGATE)
            return walk_invalid(w, LOADS_REASON_UNPAIRED_SURROGATE,
                                (uint64_t)quote + 1 + (uint64_t)sur);
        p = scratch;
        pn = outn;
        span = LOADS_SPAN_SCRATCH;
        nonchar = (pol & TW_BODY_NONCHARACTER) != 0;
        nonchar_at = nc;
    }
    if (nonchar)
        return walk_invalid(w, LOADS_REASON_NONCHARACTER,
                            tw_source_offset(win, quote, close, nonchar_at));
    if (is_key)
        return walk_sink(
            w, WALK_KEY(w, (uint64_t)quote + 1, (uint64_t)close, p, pn, span),
            (uint64_t)quote + 1);
    return walk_sink(
        w, WALK_STRING(w, (uint64_t)quote + 1, (uint64_t)close, p, pn, span),
        (uint64_t)quote + 1);
}

/* The document walk.  `ep` carries the entry positions with at least two `n`
   sentinels past its counted stream; `rec` holds `n` words. */
FLAT_WALK_ATTR
loads_result FLAT_WALK_NAME(const uint8_t *doc, const uint8_t *win, uint64_t n,
                            const uint32_t *ep, const uint32_t *xp,
                            uint64_t nxp, int any_hi, uint8_t *scratch,
                            const loads_limits *lim, uint64_t *rec,
                            uint64_t *count, uint64_t *refuse_reason,
                            uint64_t *refuse_offset, loads_error *err
#if FLAT_DELIVER
                            , uint64_t *arena_used
#endif
                            ) {
    uint64_t k = 0, xj = 0;
    uint8_t stk[MAXD];
    uint32_t sp = 0;
    uint8_t frame = 0;
    uint32_t p = 0;
    OdCur c;
    Err e;
    Walk w;
    FlatWriter tw;
    uint64_t depth_lim;
    const uint8_t *b = FLAT_PADDED_BASE ? win : doc;

    err->result = LOADS_OK;
    err->reason = LOADS_REASON_NONE;
    err->offset = 0;

    tw.rec = rec;
    tw.count = 0;
    tw.doc = doc;
    tw.n = n;
    tw.prev_stop = 0;
    tw.any_hi = any_hi;
    tw.refuse_reason = 0;
    tw.refuse_offset = 0;
#if FLAT_DELIVER
    tw.arena = scratch;
    tw.arena_used = 0;
#endif

    w.err = err;
    w.tw = &tw;
    w.refuse_reason = refuse_reason;
    w.refuse_offset = refuse_offset;
    depth_lim = lim->max_depth < (uint64_t)MAXD ? lim->max_depth : (uint64_t)MAXD;

    e.ok = 1;
    e.off = 0;
    e.msg = "ok";
    memset(&c, 0, sizeof c);
    c.b = b;
    c.n = n;
    c.ix = ep;
    c.nix = UINT64_MAX;   /* every read lands on the sentinel past the stream */
    c.e = &e;

value:
    p = ep[k++];
    if (b[p] == '{') {
        if ((uint64_t)sp >= depth_lim)
            return walk_limit(&w, LOADS_REASON_DEPTH_EXCEEDED, p);
        if (sp) stk[sp - 1] = frame;
        frame = 0;
        sp++;
        {
            loads_result r = walk_sink(&w, WALK_OPEN_OBJECT(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto obj_first;
    }
    if (b[p] == '[') {
        if ((uint64_t)sp >= depth_lim)
            return walk_limit(&w, LOADS_REASON_DEPTH_EXCEEDED, p);
        if (sp) stk[sp - 1] = frame;
        frame = 1;
        sp++;
        {
            loads_result r = walk_sink(&w, WALK_OPEN_ARRAY(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto arr_first;
    }
    if (b[p] == '"') goto string_value;
    goto scalar;

obj_first:
    p = ep[k];
    if (b[p] == '}') {
        k++;
        {
            loads_result r = walk_sink(&w, WALK_CLOSE_OBJECT(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto close_obj;
    }
    if (b[p] != '"') return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, p);
    k++;
    goto key_body;

obj_key:
    p = ep[k];
    if (b[p] != '"') return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, p);
    k++;
key_body:
    {
        uint32_t close;
        loads_result r;
        close = ep[k++];
        if (close >= n)
            return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, p);
#if FLAT_ABLATE_BODY
        r = tw_rec(&tw, 10, p, (uint64_t)close + 1);
        (void)walk_body;
#else
#if FLAT_INLINE_BODY_FAST && !FLAT_POLICY
        {
            uint64_t pos0 = (uint64_t)p + 1;
            uint64_t blen = (uint64_t)close - (uint64_t)p - 1;
            while (xj < nxp && (uint64_t)xp[xj] < pos0) xj++;
            if (!(xj < nxp && (uint64_t)xp[xj] < pos0 + blen))
                r = walk_sink(&w,
                              tw_rec(&tw, 10, p, (uint64_t)close + 1),
                              (uint64_t)p);
            else
                r = walk_body(&w, &c, win, scratch, xp, &xj, nxp, p, close,
                              1);
        }
#else
        r = walk_body(&w, &c, win, scratch, xp, &xj, nxp, p, close, 1);
#endif
#endif
        if (r != LOADS_OK) return r;
    }
    goto expect_colon;

string_value:
    {
        uint32_t close;
        loads_result r;
        close = ep[k++];
        if (close >= n)
            return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, p);
#if FLAT_ABLATE_BODY
        r = tw_rec(&tw, 10, p, (uint64_t)close + 1);
        (void)walk_body;
#else
#if FLAT_INLINE_BODY_FAST && !FLAT_POLICY
        {
            uint64_t pos0 = (uint64_t)p + 1;
            uint64_t blen = (uint64_t)close - (uint64_t)p - 1;
            while (xj < nxp && (uint64_t)xp[xj] < pos0) xj++;
            if (!(xj < nxp && (uint64_t)xp[xj] < pos0 + blen))
                r = walk_sink(&w,
                              tw_rec(&tw, 10, p, (uint64_t)close + 1),
                              (uint64_t)p);
            else
                r = walk_body(&w, &c, win, scratch, xp, &xj, nxp, p, close,
                              0);
        }
#else
        r = walk_body(&w, &c, win, scratch, xp, &xj, nxp, p, close, 0);
#endif
#endif
        if (r != LOADS_OK) return r;
    }
    goto after_value;

expect_colon:
    p = ep[k++];
    if (b[p] != ':') return walk_invalid(&w, LOADS_REASON_EXPECTED_COLON, p);
    tw_sep(&tw, 5, p);
    goto value;

arr_first:
    p = ep[k];
    if (b[p] == ']') {
        k++;
        {
            loads_result r = walk_sink(&w, WALK_CLOSE_ARRAY(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto close_arr;
    }
    goto value;

close_obj:
    sp--;
    if (sp) frame = stk[sp - 1];
    goto after_value;
close_arr:
    sp--;
    if (sp) frame = stk[sp - 1];
    goto after_value;

after_value:
    if (sp == 0) {
        /* The sentinel is `n`; any entry below it is trailing data. */
        if (ep[k] < n)
            return walk_invalid(&w, LOADS_REASON_TRAILING_DATA, ep[k]);
        goto accept;
    }
    p = ep[k++];
    if (frame == 0) {
        if (b[p] == '}') {
            loads_result r = walk_sink(&w, WALK_CLOSE_OBJECT(&w, p), p);
            if (r != LOADS_OK) return r;
            goto close_obj;
        }
        if (b[p] != ',')
            return walk_invalid(&w, LOADS_REASON_EXPECTED_COMMA, p);
        tw_sep(&tw, 4, p);
        goto obj_key;
    }
    if (b[p] == ']') {
        loads_result r = walk_sink(&w, WALK_CLOSE_ARRAY(&w, p), p);
        if (r != LOADS_OK) return r;
        goto close_arr;
    }
    if (b[p] != ',')
        return walk_invalid(&w, LOADS_REASON_EXPECTED_COMMA, p);
    tw_sep(&tw, 4, p);
    goto value;

scalar:
    {
        uint64_t ip = ep[k];
        uint64_t ee = p;
        OdTok tok;
        tok.pos = p;
        tok.gap = 1;
        if (ip > p && !is_ws(b[ip - 1])) ee = ip;
        else while (ee < ip && !is_ws(b[ee])) ee++;
        tok.end = ee;
        c.k = k;
        {
            uint8_t c0 = b[p];
            if (c0 == '-' || (c0 >= '0' && c0 <= '9')) {
                size_t ei = 0;
#if FLAT_DELIVER
                /* Declared outside the ablation so a diagnostic build that
                   skips the number work still emits a well-formed record. */
                int is_float = 0, bigint = 0;
                uint64_t payload = 0;
#endif
#if !FLAT_ABLATE_NUMVAL
#if FLAT_DELIVER
                if (!num_carried(b + p, ee - p, &ei, &is_float, &bigint,
                                 &payload)) {
#else
                if (!num_grammar(b + p, ee - p, &ei)) {
#endif
                    e.off = p + ei;
                    od_gap_recover(&c, &tok);
                    return walk_invalid(&w, LOADS_REASON_BAD_NUMBER, e.off);
                }
#else
                (void)ei;
#endif
                {
#if FLAT_DELIVER
                    loads_result r = walk_sink(
                        &w, tw_number_carried(&tw, p, b + p,
                                              (size_t)(ee - p), is_float,
                                              bigint, payload), p);
#else
                    loads_result r = walk_sink(
                        &w, WALK_NUMBER(&w, p, b + p, (size_t)(ee - p)), p);
#endif
                    if (r != LOADS_OK) return r;
                }
            } else {
                uint64_t lit;
                uint32_t ln;
                int is_bool;
                int val = 0;
                size_t ei = 0;
                if (c0 == 't')      { lit = NE_LIT_TRUE;  ln = 4; is_bool = 1; val = 1; }
                else if (c0 == 'f') { lit = NE_LIT_FALSE; ln = 5; is_bool = 1; val = 0; }
                else if (c0 == 'n') { lit = NE_LIT_NULL;  ln = 4; is_bool = 0; }
                else {
                    e.off = p;
                    od_gap_recover(&c, &tok);
                    return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, e.off);
                }
                if (!ne_lit(b + p, ee - p, lit, ln, &ei)) {
                    e.off = p + ei;
                    od_gap_recover(&c, &tok);
                    return walk_invalid(&w, LOADS_REASON_BAD_LITERAL, e.off);
                }
                {
                    loads_result r =
                        is_bool
                            ? walk_sink(&w, WALK_BOOLEAN(&w, p, val), p)
                            : walk_sink(&w, WALK_NULL(&w, p), p);
                    if (r != LOADS_OK) return r;
                }
            }
        }
        /* Anything between the scalar's first-whitespace end and the next
           entry is a second token in the same gap; the certified walk reaches
           it as another scalar and refuses it at that byte. */
        if (ee < ip) {
            uint64_t q = ee;
            while (q < ip && is_ws(b[q])) q++;
            if (q < ip)
                return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, q);
        }
    }
    goto after_value;

accept:
#if FLAT_DELIVER
    *arena_used = tw.arena_used;
#endif
    *count = tw.count;
    *refuse_reason = tw.refuse_reason;
    *refuse_offset = tw.refuse_offset;
    err->result = LOADS_OK;
    err->reason = LOADS_REASON_NONE;
    err->offset = 0;
    return LOADS_OK;
}
