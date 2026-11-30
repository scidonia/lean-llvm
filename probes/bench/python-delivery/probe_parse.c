/* probe_parse.c -- isolate the tape producer's cost from binding overhead and
   from the staging allocation.

   Modes, all timed with CLOCK_MONOTONIC around one call:
     flat-pre     leanllvm_json_tape_flat, records staged once outside the loop
     flat-malloc  malloc(n*8) + flat + free, inside the loop
     tape-pre     leanllvm_json_tape (committed entry), staged outside
   */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "tape_flat.h"

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static void stats(const char *label, uint64_t *v, int n) {
    qsort(v, (size_t)n, sizeof *v, cmp_u64);
    printf("%-12s n=%d median=%llu min=%llu p25=%llu p75=%llu\n", label, n,
           (unsigned long long)v[n / 2], (unsigned long long)v[0],
           (unsigned long long)v[n / 4], (unsigned long long)v[(3 * n) / 4]);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const char *path = argv[1];
    int reps = atoi(argv[2]);
    FILE *f = fopen(path, "rb");
    if (!f) return 2;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *doc = malloc((size_t)n + 64);
    if (!doc || fread(doc, 1, (size_t)n, f) != (size_t)n) return 2;
    fclose(f);
    memset(doc + n, 0, 64);

    uint64_t *rec = malloc((size_t)n * 8);
    if (!rec) return 2;
    uint64_t *samples = malloc(sizeof *samples * (size_t)reps);
    tape_outcome o;
    int i;

#define CHECK()                                                              \
    do {                                                                     \
        if (o.status != TAPE_STATUS_OK) {                                     \
            printf("status %llu reason %llu at %llu\n",                       \
                   (unsigned long long)o.status,                              \
                   (unsigned long long)o.reason, (unsigned long long)o.offset);\
            return 3;                                                        \
        }                                                                    \
    } while (0)

    for (i = 0; i < 5; i++)
        leanllvm_json_tape_flat(doc, (uint64_t)n, 1048576, 128, 1048576, rec,
                                (uint64_t)n, &o);
    CHECK();
    printf("doc=%s bytes=%ld count=%llu\n", path, n,
           (unsigned long long)o.count);
    for (i = 0; i < reps; i++) {
        uint64_t t0 = now_ns();
        leanllvm_json_tape_flat(doc, (uint64_t)n, 1048576, 128, 1048576, rec,
                                (uint64_t)n, &o);
        samples[i] = now_ns() - t0;
    }
    CHECK();
    stats("flat-pre", samples, reps);

    for (i = 0; i < reps; i++) {
        uint64_t t0 = now_ns();
        uint64_t *r2 = malloc((size_t)n * 8);
        leanllvm_json_tape_flat(doc, (uint64_t)n, 1048576, 128, 1048576, r2,
                                (uint64_t)n, &o);
        free(r2);
        samples[i] = now_ns() - t0;
    }
    CHECK();
    stats("flat-malloc", samples, reps);

    for (i = 0; i < 5; i++)
        leanllvm_json_tape(doc, (uint64_t)n, 1048576, 128, 1048576, rec,
                           (uint64_t)n, &o);
    CHECK();
    for (i = 0; i < reps; i++) {
        uint64_t t0 = now_ns();
        leanllvm_json_tape(doc, (uint64_t)n, 1048576, 128, 1048576, rec,
                           (uint64_t)n, &o);
        samples[i] = now_ns() - t0;
    }
    CHECK();
    stats("tape-pre", samples, reps);
    return 0;
}
