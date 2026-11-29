/* diag_sink_template.h -- one record-sink implementation, included once.

   `diag_tape.c` includes this file once per translation unit and `run-diag.sh`
   compiles one translation unit per sink variant, so each variant's hot path
   is the measured sink's text and carries no other variant's branch.  The
   entry picks the variant by which object it is compiled into, not by a
   runtime switch.

   The flags
     SINK_COUNT     1: count events, store no record, scan no gap or span
     SINK_CHECK     1: apply the noncharacter policy to a body delivered as
                        source bytes (the decoded body is the walk's own pass)
     SINK_PREFILTER 1: the entry computed `any_hi` for this call
     SINK_STATS     1: count string bodies and their sizes (same records written)

   The template needs `TapeWriter`, `TW_REC`, `tw_policy`, the `LOADS_*`
   constants and the `TAPE_REJECT_*` words from the includer. */
#ifndef DIAG_CAT_
#define DIAG_CAT_(a, b) a##b
#define DIAG_CAT(a, b) DIAG_CAT_(a, b)
#endif
#ifndef DIAG_TW3
#define DIAG_TW3(n, s) tw_##n##_##s
#define DIAG_TW2(n, s) DIAG_TW3(n, s)
#define DIAG_TW(n) DIAG_TW2(n, SINK_SUFFIX)
#endif

static loads_sink_status DIAG_TW(push)(TapeWriter *t, uint64_t w) {
    if (t->count >= t->cap) return LOADS_SINK_ABORT;
#if SINK_COUNT
    (void)w;
#else
    t->rec[t->count] = w;
#endif
    t->count++;
    return LOADS_SINK_OK;
}

/* Comments from `tape_native.c`: the sink has no callback for `,` or `:`, and
   the gaps between tokens are where they are recovered. */
static loads_sink_status DIAG_TW(gap)(TapeWriter *t, uint64_t start) {
#if SINK_COUNT
    (void)t;
    (void)start;
    return LOADS_SINK_OK;
#else
    uint64_t q = t->prev_stop;
    while (q < start) {
        uint8_t c = t->doc[q];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') { q++; continue; }
        if (c == ',') {
            if (DIAG_TW(push)(t, TW_REC(4, q, q + 1)) != LOADS_SINK_OK)
                return LOADS_SINK_ABORT;
        } else if (c == ':') {
            if (DIAG_TW(push)(t, TW_REC(5, q, q + 1)) != LOADS_SINK_OK)
                return LOADS_SINK_ABORT;
        } else {
            break;
        }
        q++;
    }
    return LOADS_SINK_OK;
#endif
}

static loads_sink_status DIAG_TW(rec)(TapeWriter *t, uint64_t tag,
                                      uint64_t start, uint64_t stop) {
    loads_sink_status s = DIAG_TW(gap)(t, start);
    if (s != LOADS_SINK_OK) return s;
    s = DIAG_TW(push)(t, TW_REC(tag, start, stop));
    if (s != LOADS_SINK_OK) return s;
    t->prev_stop = stop;
    return LOADS_SINK_OK;
}

/* A body delivered as source bytes is where the sink applies the policy; the
   walk checks a decoded body in the pass it already makes for the surrogate
   rule.  The closing quote travels with the body, so no span scan is needed. */
static loads_sink_status DIAG_TW(body)(TapeWriter *t, uint64_t o,
                                       uint64_t close, const uint8_t *p,
                                       size_t n, loads_span span) {
#if SINK_CHECK
    if (span == LOADS_SPAN_INPUT) {
        loads_sink_status s = tw_policy(t, o, p, n);
        if (s != LOADS_SINK_OK) return s;
    }
#else
    (void)p;
    (void)n;
    (void)span;
#endif
#if SINK_STATS
    t->st_strings++;
    t->st_body_bytes += (uint64_t)n;
    if (span == LOADS_SPAN_SCRATCH) {
        t->st_expanded++;
        t->st_expanded_bytes += (uint64_t)n;
    }
#endif
    return DIAG_TW(rec)(t, 10, o - 1, close + 1);
}

static loads_sink_status DIAG_TW(open_object)(void *ctx, uint64_t o) {
    return DIAG_TW(rec)((TapeWriter *)ctx, 2, o, o + 1);
}
static loads_sink_status DIAG_TW(close_object)(void *ctx, uint64_t o) {
    return DIAG_TW(rec)((TapeWriter *)ctx, 3, o, o + 1);
}
static loads_sink_status DIAG_TW(open_array)(void *ctx, uint64_t o) {
    return DIAG_TW(rec)((TapeWriter *)ctx, 0, o, o + 1);
}
static loads_sink_status DIAG_TW(close_array)(void *ctx, uint64_t o) {
    return DIAG_TW(rec)((TapeWriter *)ctx, 1, o, o + 1);
}
static loads_sink_status DIAG_TW(key)(void *ctx, uint64_t o, uint64_t close,
                                      const uint8_t *p, size_t n,
                                      loads_span span) {
    return DIAG_TW(body)((TapeWriter *)ctx, o, close, p, n, span);
}
static loads_sink_status DIAG_TW(string)(void *ctx, uint64_t o, uint64_t close,
                                         const uint8_t *p, size_t n,
                                         loads_span span) {
    return DIAG_TW(body)((TapeWriter *)ctx, o, close, p, n, span);
}
static loads_sink_status DIAG_TW(number)(void *ctx, uint64_t o,
                                         const uint8_t *p, size_t n) {
    (void)p;
    return DIAG_TW(rec)((TapeWriter *)ctx, 9, o, o + (uint64_t)n);
}
static loads_sink_status DIAG_TW(boolean)(void *ctx, uint64_t o, int value) {
    return DIAG_TW(rec)((TapeWriter *)ctx, value ? 7 : 8, o,
                        o + (value ? 4 : 5));
}
static loads_sink_status DIAG_TW(null)(void *ctx, uint64_t o) {
    return DIAG_TW(rec)((TapeWriter *)ctx, 6, o, o + 4);
}

static const loads_sink DIAG_CAT(sink_, SINK_SUFFIX) = {
    NULL,
    DIAG_TW(open_object), DIAG_TW(close_object),
    DIAG_TW(open_array), DIAG_TW(close_array),
    DIAG_TW(key), DIAG_TW(string), DIAG_TW(number),
    DIAG_TW(boolean), DIAG_TW(null)
};
