/* tape_bracket.c -- the delivery producer's parts, priced in one process.

   Four entries from the same staging text, called on the same bytes, rotated
   so each takes each position equally often:

     staged       masks + escape list + UTF-8 + emitter + walk
     fused        the same without the emitter, the walk reading the masks
     s1           masks + escape list + UTF-8 + emitter, stopped before the walk
     s1m          the same without the emitter, stopped before the walk

   So `s1 - s1m` is the position emitter (and the position stream it writes),
   `staged - s1` is the walk reading that stream, and `fused - s1m` is the walk
   reading the masks.  The four differences are the bracket any fusion of the
   classifier and the walk has to live inside.

   The staging buffers are allocated once per document and reused, so the
   numbers are the producer's own work; the Python harness allocates inside its
   clock and reads a little higher.  Reps are timed individually and the round
   figure is their median; a document's figure is the median of its rounds.

   Build:
     clang -O3 -march=x86-64-v3 -mpclmul -std=gnu11 -I <src>/kernel/json \
       tape_bracket.c <build>/libdeliver_tape.a <build>/libnative_tape.a \
       -o tape_bracket
   Usage: tape_bracket <rounds> <reps> corpus-dir [document...] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "tape_deliver.h"
#include "tape_native.h"

extern uint64_t leanllvm_json_tape_deliver_fused(
    const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
    uint64_t, uint8_t *, uint64_t, uint64_t *, tape_outcome *);
extern uint64_t leanllvm_json_tape_deliver_stage1(
    const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
    uint64_t, uint8_t *, uint64_t, uint64_t *, tape_outcome *);
extern uint64_t leanllvm_json_tape_deliver_fused_stage1(
    const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
    uint64_t, uint8_t *, uint64_t, uint64_t *, tape_outcome *);

#define MAX_INPUT  (1ULL << 20)
#define MAX_DEPTH  128ULL
#define MAX_TOKENS (1ULL << 20)

typedef struct {
    const char *name;
    int fused;
    int stage1;
} Arm;

static const Arm arms[4] = {
    {"staged", 0, 0},
    {"fused", 1, 0},
    {"s1", 0, 1},
    {"s1m", 1, 1},
};

static uint64_t *rec;
static uint8_t *arena;
static uint64_t rec_cap, arena_cap;

static uint64_t call_arm(const Arm *a, const uint8_t *d, uint64_t n,
                         tape_outcome *o) {
    uint64_t used = 0;
    o->status = 99;
    if (a->stage1 && a->fused)
        return leanllvm_json_tape_deliver_fused_stage1(
            d, n, MAX_INPUT, MAX_DEPTH, MAX_TOKENS, rec, rec_cap, arena,
            arena_cap, &used, o);
    if (a->stage1)
        return leanllvm_json_tape_deliver_stage1(
            d, n, MAX_INPUT, MAX_DEPTH, MAX_TOKENS, rec, rec_cap, arena,
            arena_cap, &used, o);
    if (a->fused)
        return leanllvm_json_tape_deliver_fused(
            d, n, MAX_INPUT, MAX_DEPTH, MAX_TOKENS, rec, rec_cap, arena,
            arena_cap, &used, o);
    return leanllvm_json_tape_deliver(d, n, MAX_INPUT, MAX_DEPTH, MAX_TOKENS,
                                      rec, rec_cap, arena, arena_cap, &used,
                                      o);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint8_t *read_file(const char *path, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    uint8_t *b;
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    b = (uint8_t *)malloc((size_t)sz + 16);
    if (!b || fread(b, 1, (size_t)sz, f) != (size_t)sz) {
        fclose(f);
        free(b);
        return NULL;
    }
    fclose(f);
    memset(b + sz, 0, 16);
    *n = (uint64_t)sz;
    return b;
}

int main(int argc, char **argv) {
    int rounds, reps, ndocs, r, i, d, a;
    char **names;
    if (argc < 4) {
        fprintf(stderr, "usage: %s rounds reps corpus-dir [doc...]\n", argv[0]);
        return 2;
    }
    rounds = atoi(argv[1]);
    reps = atoi(argv[2]);
    if (argc > 4) {
        names = argv + 4;
        ndocs = argc - 4;
    } else {
        static char *all[] = {
            "api-64k.json", "config-16k.json", "escaped-32k.json",
            "geo-64k.json", "log-64k.json", "unicode-32k.json",
            "dense-1m.json", "escaped-1m.json", "nested-1m.json",
            "numeric-1m.json",
        };
        names = all;
        ndocs = 10;
    }
    {
        uint64_t capmax = 0, amax = 0;
        for (i = 0; i < ndocs; i++) {
            char path[512];
            uint64_t n;
            snprintf(path, sizeof path, "%s/%s", argv[3], names[i]);
            {
                uint8_t *b = read_file(path, &n);
                if (!b) {
                    fprintf(stderr, "cannot read %s\n", path);
                    return 2;
                }
                free(b);
            }
            if (2 * n > capmax) capmax = 2 * n;
            if (n + 64 > amax) amax = n + 64;
        }
        rec_cap = capmax;
        arena_cap = amax;
        rec = (uint64_t *)malloc((size_t)(rec_cap ? rec_cap : 1) * 8);
        arena = (uint8_t *)malloc((size_t)(arena_cap ? arena_cap : 1));
        if (!rec || !arena) return 2;
    }
    printf("%-18s %8s %8s %8s %8s %8s %7s %7s %7s\n",
           "doc", "bytes", "staged", "fused", "s1", "s1m",
           "emit", "walk", "fwalk");
    for (d = 0; d < ndocs; d++) {
        char path[512];
        uint64_t n, res[4][64], med[4];
        uint8_t *b;
        snprintf(path, sizeof path, "%s/%s", argv[3], names[d]);
        b = read_file(path, &n);
        if (!b) return 2;
        /* Verify before timing: the fused arm must deliver the staged arm's
           records, and the stage-1-only arms must accept and stop. */
        {
            tape_outcome o0, o1;
            uint64_t c0, c1;
            call_arm(&arms[0], b, n, &o0);
            c0 = o0.count;
            call_arm(&arms[1], b, n, &o1);
            c1 = o1.count;
            if (o0.status != TAPE_STATUS_OK || o1.status != TAPE_STATUS_OK ||
                c0 != c1) {
                printf("BRACKET GATE FAILED %s status %llu/%llu count %llu/%llu\n",
                       names[d], (unsigned long long)o0.status,
                       (unsigned long long)o1.status, (unsigned long long)c0,
                       (unsigned long long)c1);
                return 3;
            }
            /* The two calls above shared one record buffer, so each tape is
               re-run into its own copy and compared word for word. */
            {
                uint64_t *ra = (uint64_t *)malloc((size_t)rec_cap * 8);
                uint64_t *rb = (uint64_t *)malloc((size_t)rec_cap * 8);
                uint64_t sa, sb;
                if (!ra || !rb) return 2;
                call_arm(&arms[0], b, n, &o0);
                sa = o0.count;
                memcpy(ra, rec, (size_t)sa * 8);
                call_arm(&arms[1], b, n, &o1);
                sb = o1.count;
                memcpy(rb, rec, (size_t)sb * 8);
                if (sa != sb || memcmp(ra, rb, (size_t)sa * 8)) {
                    printf("BRACKET TAPE DIFFERS %s\n", names[d]);
                    return 3;
                }
                free(ra);
                free(rb);
            }
            call_arm(&arms[2], b, n, &o0);
            call_arm(&arms[3], b, n, &o1);
            if (o0.status != TAPE_STATUS_OK || o1.status != TAPE_STATUS_OK ||
                o0.count != 0 || o1.count != 0) {
                printf("BRACKET STAGE1 FAILED %s\n", names[d]);
                return 3;
            }
        }
        for (a = 0; a < 4; a++) res[a][0] = 0;
        for (r = 0; r < rounds; r++) {
            for (i = 0; i < 4; i++) {
                int arm = (i + r) & 3;
                uint64_t samples[64];
                int rr = reps > 64 ? 64 : reps, t;
                tape_outcome o;
                for (t = 0; t < rr; t++) {
                    uint64_t t0 = now_ns();
                    call_arm(&arms[arm], b, n, &o);
                    samples[t] = now_ns() - t0;
                }
                qsort(samples, (size_t)rr, sizeof samples[0], cmp_u64);
                res[arm][r] = samples[rr / 2];
            }
        }
        for (a = 0; a < 4; a++) {
            uint64_t v[64];
            for (r = 0; r < rounds; r++) v[r] = res[a][r];
            qsort(v, (size_t)rounds, sizeof v[0], cmp_u64);
            med[a] = v[rounds / 2];
        }
        printf("%-18s %8llu"
               " %8llu %8llu %8llu %8llu"
               " %7lld %7lld %7lld\n",
               names[d], (unsigned long long)n,
               (unsigned long long)med[0], (unsigned long long)med[1],
               (unsigned long long)med[2], (unsigned long long)med[3],
               (long long)med[2] - (long long)med[3],
               (long long)med[0] - (long long)med[2],
               (long long)med[1] - (long long)med[3]);
        free(b);
    }
    return 0;
}
