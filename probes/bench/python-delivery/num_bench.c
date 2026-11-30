/* num_bench.c -- the carried-number function measured on its own.
 *
 * The lexemes are one per line, extracted from the corpus.  Three builds of
 * `kernel/json/tape_flat_walk.c` are linked into this one binary, so the arms
 * differ only in that translation unit's compile-time choice:
 *
 *   scalar   the shipped scalar scan and exact-power conversion
 *   fast     the word-at-a-time carry, scalar form for what it does not take
 *   noconv   the scalar grammar and accumulator with the conversion dropped
 *
 * The payload of every lexeme must agree bit for bit between scalar and fast,
 * and the fast form's handled/fallback counts are printed, so a fast path that
 * stops covering a shape cannot hide behind a timing.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern int probe_num_scalar(const uint8_t *p, uint64_t n, size_t *err,
                            int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_fast(const uint8_t *p, uint64_t n, size_t *err,
                          int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_noconv(const uint8_t *p, uint64_t n, size_t *err,
                            int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_try(const uint8_t *p, uint64_t n, int *is_float,
                         int *bigint, uint64_t *payload);

typedef struct {
    const uint8_t *p;
    uint32_t n;
} Lex;

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

typedef int (*carry_fn)(const uint8_t *, uint64_t, size_t *, int *, int *,
                        uint64_t *);

static uint64_t run_arm(carry_fn fn, const Lex *lx, size_t count, int reps,
                        uint64_t *sink) {
    uint64_t acc = 0;
    for (int r = 0; r < reps; r++) {
        for (size_t i = 0; i < count; i++) {
            int f = 0, b = 0;
            uint64_t v = 0;
            size_t err = 0;
            int ok = fn(lx[i].p, lx[i].n, &err, &f, &b, &v);
            acc += (uint64_t)ok + (uint64_t)f + (uint64_t)b + v;
        }
    }
    *sink = acc;
    return acc;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s LEXEMES [REPS]\n", argv[0]);
        return 2;
    }
    int reps = argc > 2 ? atoi(argv[2]) : 200;
    FILE *f = fopen(argv[1], "rb");
    if (!f) {
        perror(argv[1]);
        return 2;
    }
    if (fseek(f, 0, SEEK_END) != 0) return 2;
    long sz = ftell(f);
    rewind(f);
    uint8_t *buf = malloc((size_t)sz + 64);
    if (!buf || fread(buf, 1, (size_t)sz, f) != (size_t)sz) return 2;
    fclose(f);
    memset(buf + sz, 0, 64);

    size_t cap = (size_t)sz / 2 + 16, count = 0;
    Lex *lx = malloc(cap * sizeof *lx);
    uint64_t start = 0;
    for (long i = 0; i <= sz; i++) {
        if (i == sz || buf[i] == '\n') {
            if (i > (long)start) {
                lx[count].p = buf + start;
                lx[count].n = (uint32_t)(i - start);
                count++;
            }
            start = (uint64_t)i + 1;
        }
    }
    if (count == 0) {
        fprintf(stderr, "no lexemes\n");
        return 2;
    }

    /* Correctness over every lexeme: acceptance, type, bigint flag and the
       payload word must be identical between the scalar and fast forms. */
    uint64_t mismatch = 0, handled = 0, floats = 0;
    for (size_t i = 0; i < count; i++) {
        int fs = 0, bs = 0, ff = 0, bf = 0, ftry = 0, bt = 0;
        size_t es = 0;
        uint64_t vs = 0, vf = 0, vt = 0;
        int oks = probe_num_scalar(lx[i].p, lx[i].n, &es, &fs, &bs, &vs);
        int okf = probe_num_fast(lx[i].p, lx[i].n, &es, &ff, &bf, &vf);
        int tried = probe_num_try(lx[i].p, lx[i].n, &ftry, &bt, &vt);
        handled += (uint64_t)tried;
        floats += (uint64_t)fs;
        if (oks != okf || fs != ff || bs != bf || vs != vf) mismatch++;
        if (tried && (ftry != fs || bt != bs || vt != vs)) mismatch++;
    }
    printf("lexemes=%zu floats=%llu fast_handled=%llu fallback=%llu "
           "mismatch=%llu\n",
           count, (unsigned long long)floats,
           (unsigned long long)handled,
           (unsigned long long)(count - handled),
           (unsigned long long)mismatch);
    if (mismatch) return 1;

    enum { ROUNDS = 5 };
    uint64_t times[3][ROUNDS];
    const char *names[3] = {"scalar", "fast", "noconv"};
    carry_fn fns[3] = {probe_num_scalar, probe_num_fast, probe_num_noconv};
    for (int r = 0; r < ROUNDS; r++) {
        /* Rotate the order so no arm always runs first. */
        for (int a = 0; a < 3; a++) {
            int which = (a + r) % 3;
            uint64_t sink = 0, t0, t1;
            t0 = now_ns();
            run_arm(fns[which], lx, count, reps, &sink);
            t1 = now_ns();
            times[which][r] = t1 - t0;
        }
    }
    for (int a = 0; a < 3; a++) {
        qsort(times[a], ROUNDS, sizeof times[a][0], cmp_u64);
        uint64_t med = times[a][ROUNDS / 2];
        printf("%s\t%.4f\tns/lexeme\tmedian_ns=%llu\treps=%d\n", names[a],
               (double)med / (double)(count * (size_t)reps),
               (unsigned long long)med, reps);
    }
    return 0;
}
