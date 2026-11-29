/* diag_sink_template.h -- one record-sink implementation, included four times.

   `diag_tape.c` includes this file with SINK_SUFFIX and three flags, producing
   the measured sink and the three ablations.  Generating them separately is
   what keeps every treatment's hot path free of another treatment's branch:
   the entry picks a `loads_sink` once per call, and the per-event callbacks
   are the only thing that varies.

   The flags
     SINK_COUNT  1: count events, store no record, scan no gap or span
     SINK_CHECK  1: apply the noncharacter policy to a decoded body
     SINK_STATS  1: count string bodies and their sizes (same records written)

   The template needs `TapeWriter`, `TW_REC`, `tw_noncharacter`, the
   `LOADS_*` constants and the `TAPE_REJECT_*` words from the includer. */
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

/* The closing quote is not delivered with a body (see `tape_native.c`).  A
   counting sink reads no spans at all, so it does not scan for it. */
static uint64_t DIAG_TW(string_stop)(const TapeWriter *t, uint64_t body,
                                     size_t n, loads_span span) {
#if SINK_COUNT
    (void)t; (void)body; (void)n; (void)span;
    return 0;
#else
    uint64_t i;
    if (span == LOADS_SPAN_INPUT) return body + (uint64_t)n + 1;
    i = body;
    while (i < t->n) {
        uint8_t c = t->doc[i];
        if (c == '"') return i + 1;
        i += (c == '\\') ? 2 : 1;
    }
    return t->n;
#endif
}

static loads_sink_status DIAG_TW(body)(TapeWriter *t, uint64_t o,
                                       const uint8_t *p, size_t n,
                                       loads_span span) {
    uint64_t at = 0;
#if SINK_CHECK
    if (tw_noncharacter(p, n, &at)) {
        t->refuse_reason = TAPE_REJECT_NONCHARACTER;
        t->refuse_offset = (span == LOADS_SPAN_INPUT) ? o + at : o;
        return LOADS_SINK_ABORT;
    }
#else
    (void)at;
#endif
#if SINK_STATS
    t->st_strings++;
    t->st_body_bytes += (uint64_t)n;
    if (span == LOADS_SPAN_SCRATCH) {
        t->st_expanded++;
        t->st_expanded_bytes += (uint64_t)n;
    }
#endif
    return DIAG_TW(rec)(t, 10, o - 1, DIAG_TW(string_stop)(t, o, n, span));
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
static loads_sink_status DIAG_TW(key)(void *ctx, uint64_t o, const uint8_t *p,
                                      size_t n, loads_span span) {
    return DIAG_TW(body)((TapeWriter *)ctx, o, p, n, span);
}
static loads_sink_status DIAG_TW(string)(void *ctx, uint64_t o,
                                         const uint8_t *p, size_t n,
                                         loads_span span) {
    return DIAG_TW(body)((TapeWriter *)ctx, o, p, n, span);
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
