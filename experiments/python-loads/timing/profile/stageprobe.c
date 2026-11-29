/* stageprobe.c -- phase timings and event counts for one loads_run call.
 *
 * The body below is walk/loads_run.c's own, with rdtscp brackets around the
 * five phases it contains and a counting sink in place of the builder.  It is
 * diagnostic only: nothing here ships, and no source under the experiment is
 * modified.
 *
 * Phases:
 *   setup  size computation, one malloc, zero-padded window, document copy
 *   s1     stage-1 block loop: masks, entry stream, escape list
 *   utf8   the document-level UTF-8 verdict plus the tail rule
 *   walk   leanllvm_json_walk with the sink
 *   free   free() of the staging allocation
 *
 * Two walks are measured per document: one with a counting sink (the event
 * counts and the walk's own cost) and one with an empty sink that only returns
 * OK (the walk without any per-event store), so the counter's own cost is
 * separable.
 */
#include "loads.h"

#include "entry.h"
#include "escape.h"
#include "s1_block.h"
#include "stage2_noevent.h"
#include "utf8.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <x86intrin.h>

#define LOADS_US_SLACK 64
#define LOADS_PAD_BEFORE 3
#define LOADS_PAD_AFTER 128

static inline uint64_t ptick(void) {
    unsigned aux;
    return __rdtscp(&aux);
}

typedef struct {
    uint64_t open_object, close_object, open_array, close_array;
    uint64_t key_input, key_scratch, string_input, string_scratch;
    uint64_t number_int, number_float, boolean, null;
} Counts;

static Counts counts;

static loads_sink_status c_open_object(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; counts.open_object++; return LOADS_SINK_OK;
}
static loads_sink_status c_close_object(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; counts.close_object++; return LOADS_SINK_OK;
}
static loads_sink_status c_open_array(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; counts.open_array++; return LOADS_SINK_OK;
}
static loads_sink_status c_close_array(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; counts.close_array++; return LOADS_SINK_OK;
}
static loads_sink_status c_key(void *ctx, uint64_t offset, const uint8_t *p,
                               size_t n, loads_span span) {
    (void)ctx; (void)offset; (void)p; (void)n;
    if (span == LOADS_SPAN_INPUT) counts.key_input++;
    else counts.key_scratch++;
    return LOADS_SINK_OK;
}
static loads_sink_status c_string(void *ctx, uint64_t offset, const uint8_t *p,
                                  size_t n, loads_span span) {
    (void)ctx; (void)offset; (void)p; (void)n;
    if (span == LOADS_SPAN_INPUT) counts.string_input++;
    else counts.string_scratch++;
    return LOADS_SINK_OK;
}
static loads_sink_status c_number(void *ctx, uint64_t offset, const uint8_t *p,
                                  size_t n) {
    size_t i;
    int is_int = 1;
    (void)ctx; (void)offset;
    for (i = 0; i < n; i++)
        if (p[i] == '.' || p[i] == 'e' || p[i] == 'E') { is_int = 0; break; }
    if (is_int) counts.number_int++;
    else counts.number_float++;
    return LOADS_SINK_OK;
}
static loads_sink_status c_boolean(void *ctx, uint64_t offset, int value) {
    (void)ctx; (void)offset; (void)value; counts.boolean++; return LOADS_SINK_OK;
}
static loads_sink_status c_null(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; counts.null++; return LOADS_SINK_OK;
}

static loads_sink_status n_open_object(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; return LOADS_SINK_OK;
}
static loads_sink_status n_close_object(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; return LOADS_SINK_OK;
}
static loads_sink_status n_open_array(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; return LOADS_SINK_OK;
}
static loads_sink_status n_close_array(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; return LOADS_SINK_OK;
}
static loads_sink_status n_key(void *ctx, uint64_t offset, const uint8_t *p,
                               size_t n, loads_span span) {
    (void)ctx; (void)offset; (void)p; (void)n; (void)span;
    return LOADS_SINK_OK;
}
static loads_sink_status n_string(void *ctx, uint64_t offset, const uint8_t *p,
                                  size_t n, loads_span span) {
    (void)ctx; (void)offset; (void)p; (void)n; (void)span;
    return LOADS_SINK_OK;
}
static loads_sink_status n_number(void *ctx, uint64_t offset, const uint8_t *p,
                                  size_t n) {
    (void)ctx; (void)offset; (void)p; (void)n;
    return LOADS_SINK_OK;
}
static loads_sink_status n_boolean(void *ctx, uint64_t offset, int value) {
    (void)ctx; (void)offset; (void)value; return LOADS_SINK_OK;
}
static loads_sink_status n_null(void *ctx, uint64_t offset) {
    (void)ctx; (void)offset; return LOADS_SINK_OK;
}

static void counts_reset(void) { memset(&counts, 0, sizeof counts); }

typedef struct {
    uint64_t setup, s1, utf8, walk, freet;
    uint64_t entries, escape_positions;
} PhaseAcc;

static int utf8_tail_complete(const uint8_t *b, uint64_t n) {
    uint64_t i, need, cont = 0;
    uint8_t c;
    if (n == 0) return 1;
    i = n - 1;
    while (i > 0 && (b[i] & 0xC0) == 0x80 && cont < 3) { i--; cont++; }
    c = b[i];
    if (c < 0x80) need = 1;
    else if (c >= 0xC2 && c <= 0xDF) need = 2;
    else if (c >= 0xE0 && c <= 0xEF) need = 3;
    else if (c >= 0xF0 && c <= 0xF4) need = 4;
    else return 0;
    return (n - i) == need;
}

/* loads_run's body, bracket for bracket, with the phase clock. */
static loads_result one_call(const uint8_t *data, size_t length,
                             const loads_limits *limits, const loads_sink *sink,
                             loads_error *err, PhaseAcc *acc) {
    loads_limits lim = limits ? *limits : loads_limits_default;
    uint64_t n = (uint64_t)length;
    uint64_t nblk, ep_words, xp_words, scratch_bytes, window_bytes;
    uint64_t bytes;
    unsigned char *mem;
    uintptr_t at;
    uint32_t *ep;
    uint32_t *xp;
    uint8_t *scratch;
    uint8_t *window;
    const uint8_t *win;
    loads_result result;
    uint64_t t0, t1, t2, t3, t4;

    t0 = ptick();
    err->result = LOADS_OK;
    err->reason = LOADS_REASON_NONE;
    err->offset = 0;

    if (n >= (1ULL << 32) || n > lim.max_input_bytes) {
        err->result = LOADS_LIMIT;
        err->reason = LOADS_REASON_INPUT_TOO_LONG;
        err->offset = n;
        return LOADS_LIMIT;
    }
    if (n && data == NULL) {
        err->result = LOADS_INVALID;
        err->reason = LOADS_REASON_UNEXPECTED_BYTE;
        return LOADS_INVALID;
    }
    if (n >= 3 && data[0] == 0xEF && data[1] == 0xBB && data[2] == 0xBF) {
        err->result = LOADS_INVALID;
        err->reason = LOADS_REASON_BYTE_ORDER_MARK;
        return LOADS_INVALID;
    }

    nblk = (n + 63) >> 6;
    ep_words = nblk * 64 + 8;
    xp_words = nblk * 64 + 72;
    scratch_bytes = n + LOADS_US_SLACK;
    window_bytes = LOADS_PAD_BEFORE + n + LOADS_PAD_AFTER;
    bytes = (ep_words + xp_words) * 4 + scratch_bytes + window_bytes + 32;

    mem = (unsigned char *)malloc((size_t)bytes);
    if (!mem) {
        err->result = LOADS_NO_MEMORY;
        err->reason = LOADS_REASON_NO_MEMORY;
        return LOADS_NO_MEMORY;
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
    win = window + LOADS_PAD_BEFORE;

    memset(window, 0, (size_t)window_bytes);
    if (n) memcpy(window + LOADS_PAD_BEFORE, data, (size_t)n);
    t1 = ptick();

    {
        s1_carry sc;
        s1_masks m;
        uint64_t prevS = 0, k = 0, nxp = 0, entw;
        uint64_t xcarry[2] = {0, 0}, i;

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
            entw = ent;
            k = leanllvm_json_entry_b8(&entw, i, 1, ep, k);
            leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i, xp,
                                      &nxp, xcarry);
        }
        acc->entries += k;
        acc->escape_positions += nxp;
        t2 = ptick();
        acc->setup += t1 - t0;
        acc->s1 += t2 - t1;

        if (leanllvm_json_utf8(win, n, 0) != 0 || !utf8_tail_complete(win, n)) {
            acc->utf8 += ptick() - t2;
            free(mem);
            err->result = LOADS_INVALID;
            err->reason = LOADS_REASON_BAD_UTF8;
            err->offset = n;
            return LOADS_INVALID;
        }
        t3 = ptick();
        acc->utf8 += t3 - t2;

        result = leanllvm_json_walk(data, win, n, ep, k, xp, nxp, scratch,
                                    scratch_bytes, &lim, sink, err);
        t4 = ptick();
        acc->walk += t4 - t3;
    }

    free(mem);
    acc->freet += ptick() - t4;
    return result;
}

static double tsc_hz(void) {
    struct timespec a, b;
    uint64_t t0, t1;
    long ns;
    clock_gettime(CLOCK_MONOTONIC, &a);
    t0 = ptick();
    {
        struct timespec r = {0, 120000000};
        while (nanosleep(&r, &r) != 0) { }
    }
    t1 = ptick();
    clock_gettime(CLOCK_MONOTONIC, &b);
    ns = (b.tv_sec - a.tv_sec) * 1000000000L + (b.tv_nsec - a.tv_nsec);
    return (double)(t1 - t0) * 1e9 / (double)ns;
}

static unsigned char *read_file(const char *path, size_t *out_n) {
    FILE *f = fopen(path, "rb");
    unsigned char *buf;
    long sz;
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    sz = ftell(f);
    if (sz < 0) { perror("ftell"); exit(2); }
    rewind(f);
    buf = (unsigned char *)malloc((size_t)sz);
    if (!buf) { perror("malloc"); exit(2); }
    if (sz && fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        perror("fread"); exit(2);
    }
    fclose(f);
    *out_n = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    static const char *docs[] = {
        "api-64k.json", "config-16k.json", "escaped-32k.json",
        "geo-64k.json", "log-64k.json",  "unicode-32k.json",
    };
    const char *dir;
    int reps = 800;
    int noop_reps = 400;
    double hz;
    char path[4096];
    int d;

    if (argc < 2) {
        fprintf(stderr, "usage: %s <corpus/heldout> [reps] [noop_reps]\n", argv[0]);
        return 2;
    }
    dir = argv[1];
    if (argc > 2) reps = atoi(argv[2]);
    if (argc > 3) noop_reps = atoi(argv[3]);

    hz = tsc_hz();
    printf("{\"tsc_hz\": %.0f}\n", hz);

    for (d = 0; d < 6; d++) {
        loads_sink csink, nsink;
        PhaseAcc ca, na;
        size_t n;
        unsigned char *buf;
        int r;

        snprintf(path, sizeof path, "%s/%s", dir, docs[d]);
        buf = read_file(path, &n);

        csink.ctx = NULL;
        csink.open_object = c_open_object;
        csink.close_object = c_close_object;
        csink.open_array = c_open_array;
        csink.close_array = c_close_array;
        csink.key = c_key;
        csink.string = c_string;
        csink.number = c_number;
        csink.boolean = c_boolean;
        csink.null = c_null;

        nsink.ctx = NULL;
        nsink.open_object = n_open_object;
        nsink.close_object = n_close_object;
        nsink.open_array = n_open_array;
        nsink.close_array = n_close_array;
        nsink.key = n_key;
        nsink.string = n_string;
        nsink.number = n_number;
        nsink.boolean = n_boolean;
        nsink.null = n_null;

        /* counting pass */
        counts_reset();
        memset(&ca, 0, sizeof ca);
        for (r = 0; r < 60; r++) {
            loads_error e;
            if (one_call(buf, n, NULL, &csink, &e, &ca) != LOADS_OK) {
                fprintf(stderr, "%s warm failed: %d/%d at %llu\n", docs[d],
                        (int)e.result, (int)e.reason,
                        (unsigned long long)e.offset);
                return 3;
            }
        }
        counts_reset();
        memset(&ca, 0, sizeof ca);
        for (r = 0; r < reps; r++) {
            loads_error e;
            if (one_call(buf, n, NULL, &csink, &e, &ca) != LOADS_OK) {
                fprintf(stderr, "%s timed failed\n", docs[d]);
                return 3;
            }
        }

        /* empty-sink pass: the walk with no per-event store */
        memset(&na, 0, sizeof na);
        for (r = 0; r < 20; r++) {
            loads_error e;
            one_call(buf, n, NULL, &nsink, &e, &na);
        }
        memset(&na, 0, sizeof na);
        for (r = 0; r < noop_reps; r++) {
            loads_error e;
            one_call(buf, n, NULL, &nsink, &e, &na);
        }

        printf(
            "{\"doc\": \"%s\", \"bytes\": %zu, \"reps\": %d, "
            "\"setup_ns\": %.1f, \"s1_ns\": %.1f, \"utf8_ns\": %.1f, "
            "\"walk_count_ns\": %.1f, \"walk_noop_ns\": %.1f, "
            "\"free_ns\": %.1f, "
            "\"entries\": %.2f, \"escape_positions\": %.2f, "
            "\"counts\": {\"open_object\": %llu, \"close_object\": %llu, "
            "\"open_array\": %llu, \"close_array\": %llu, "
            "\"key_input\": %llu, \"key_scratch\": %llu, "
            "\"string_input\": %llu, \"string_scratch\": %llu, "
            "\"int\": %llu, \"float\": %llu, \"boolean\": %llu, "
            "\"null\": %llu}}\n",
            docs[d], n, reps,
            (double)ca.setup * 1e9 / ((double)reps * hz),
            (double)ca.s1 * 1e9 / ((double)reps * hz),
            (double)ca.utf8 * 1e9 / ((double)reps * hz),
            (double)ca.walk * 1e9 / ((double)reps * hz),
            (double)na.walk * 1e9 / ((double)noop_reps * hz),
            (double)ca.freet * 1e9 / ((double)reps * hz),
            (double)ca.entries / (double)reps,
            (double)ca.escape_positions / (double)reps,
            (unsigned long long)counts.open_object,
            (unsigned long long)counts.close_object,
            (unsigned long long)counts.open_array,
            (unsigned long long)counts.close_array,
            (unsigned long long)counts.key_input,
            (unsigned long long)counts.key_scratch,
            (unsigned long long)counts.string_input,
            (unsigned long long)counts.string_scratch,
            (unsigned long long)counts.number_int,
            (unsigned long long)counts.number_float,
            (unsigned long long)counts.boolean,
            (unsigned long long)counts.null);
        fflush(stdout);
        free(buf);
    }
    return 0;
}
