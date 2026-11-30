/* num_bench.c -- the carried-number function measured on its own.
 *
 * The lexemes are one per line, extracted from the corpus (or generated).
 * Five builds of `kernel/json/tape_flat_walk.c` are linked into this one
 * binary, so the arms differ only in that translation unit's compile-time
 * choice:
 *
 *   scalar   the shipped scalar scan and exact-power conversion
 *   div      the word-at-a-time carry, decimal tier by exact-power division
 *   el       the word-at-a-time carry, decimal tier by Eisel-Lemire
 *   nodiv    the word path's scan with the decimal conversion dropped
 *   noconv   the scalar grammar with the conversion dropped
 *
 * Every converting arm must agree with `scalar` bit for bit on acceptance,
 * type, bigint flag and payload; the timing-only arms must agree on
 * acceptance and type.  The fast form's handled/fallback counts and the
 * Eisel-Lemire guard-window hits are printed, so a fast path that stops
 * covering a shape cannot hide behind a timing.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern int probe_num_scalar(const uint8_t *p, uint64_t n, size_t *err,
                            int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_div(const uint8_t *p, uint64_t n, size_t *err,
                         int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_el(const uint8_t *p, uint64_t n, size_t *err,
                        int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_nodiv(const uint8_t *p, uint64_t n, size_t *err,
                           int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_noconv(const uint8_t *p, uint64_t n, size_t *err,
                            int *is_float, int *bigint, uint64_t *payload);
extern int probe_num_try_div(const uint8_t *p, uint64_t n, int *is_float,
                             int *bigint, uint64_t *payload);
extern int probe_num_try_el(const uint8_t *p, uint64_t n, int *is_float,
                            int *bigint, uint64_t *payload);
extern int probe_num_try_nodiv(const uint8_t *p, uint64_t n, int *is_float,
                               int *bigint, uint64_t *payload);
extern unsigned long long probe_num_el_elstat(unsigned long long *undec,
                                              unsigned long long *range);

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
typedef int (*try_fn)(const uint8_t *, uint64_t, int *, int *, uint64_t *);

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
       payload word must be identical between each arm and the scalar form.
       `nodiv` and `noconv` drop the payload by construction, so only their
       acceptance and type are compared. */
    uint64_t mismatch_div = 0, mismatch_el = 0, mismatch_timing = 0;
    uint64_t handled_div = 0, handled_el = 0, handled_nodiv = 0;
    uint64_t floats = 0;
    for (size_t i = 0; i < count; i++) {
        int fs = 0, bs = 0, fd = 0, bd = 0, fe = 0, be = 0;
        int fn = 0, bn = 0, fc = 0, bc = 0;
        size_t es = 0;
        uint64_t vs = 0, vd = 0, ve = 0, vn = 0, vc = 0;
        int oks = probe_num_scalar(lx[i].p, lx[i].n, &es, &fs, &bs, &vs);
        int okd = probe_num_div(lx[i].p, lx[i].n, &es, &fd, &bd, &vd);
        int oke = probe_num_el(lx[i].p, lx[i].n, &es, &fe, &be, &ve);
        int okn = probe_num_nodiv(lx[i].p, lx[i].n, &es, &fn, &bn, &vn);
        int okc = probe_num_noconv(lx[i].p, lx[i].n, &es, &fc, &bc, &vc);
        int td = 0, te = 0, tn = 0;
        int bdt = 0, bet = 0, bnt = 0;
        uint64_t vdt = 0, vet = 0, vnt = 0;
        probe_num_try_div(lx[i].p, lx[i].n, &td, &bdt, &vdt);
        probe_num_try_el(lx[i].p, lx[i].n, &te, &bet, &vet);
        probe_num_try_nodiv(lx[i].p, lx[i].n, &tn, &bnt, &vnt);
        handled_div += (uint64_t)td;
        handled_el += (uint64_t)te;
        handled_nodiv += (uint64_t)tn;
        floats += (uint64_t)fs;
        if (oks != okd || fs != fd || bs != bd || vs != vd) mismatch_div++;
        if (oks != oke || fs != fe || bs != be || vs != ve) mismatch_el++;
        if (oks != okn || fs != fn || oks != okc || fs != fc) mismatch_timing++;
    }
    printf("lexemes=%zu floats=%llu ints=%zu\n", count,
           (unsigned long long)floats, count - (size_t)floats);
    printf("div\tmismatch=%llu\thandled=%llu\tfallback=%llu\n",
           (unsigned long long)mismatch_div, (unsigned long long)handled_div,
           (unsigned long long)(count - handled_div));
    printf("el\tmismatch=%llu\thandled=%llu\tfallback=%llu\n",
           (unsigned long long)mismatch_el, (unsigned long long)handled_el,
           (unsigned long long)(count - handled_el));
    printf("nodiv\tmismatch=%llu\thandled=%llu\n",
           (unsigned long long)mismatch_timing,
           (unsigned long long)handled_nodiv);
    {
        unsigned long long undec = 0, range = 0;
        unsigned long long window = probe_num_el_elstat(&undec, &range);
        printf("el_window=%llu\tundec=%llu\trange=%llu\n", window, undec,
               range);
    }
    if (mismatch_div || mismatch_el || mismatch_timing) return 1;

    enum { ARMS = 5, ROUNDS = 7 };
    uint64_t times[ARMS][ROUNDS];
    const char *names[ARMS] = {"scalar", "div", "el", "nodiv", "noconv"};
    carry_fn fns[ARMS] = {probe_num_scalar, probe_num_div, probe_num_el,
                          probe_num_nodiv, probe_num_noconv};
    for (int r = 0; r < ROUNDS; r++) {
        /* Rotate the order so no arm always runs first. */
        for (int a = 0; a < ARMS; a++) {
            int which = (a + r) % ARMS;
            uint64_t sink = 0, t0, t1;
            t0 = now_ns();
            run_arm(fns[which], lx, count, reps, &sink);
            t1 = now_ns();
            times[which][r] = t1 - t0;
        }
    }
    for (int a = 0; a < ARMS; a++) {
        qsort(times[a], ROUNDS, sizeof times[a][0], cmp_u64);
        uint64_t med = times[a][ROUNDS / 2];
        printf("%s\t%.4f\tns/lexeme\tmedian_ns=%llu\treps=%d\n", names[a],
               (double)med / (double)(count * (size_t)reps),
               (unsigned long long)med, reps);
    }
    return 0;
}
