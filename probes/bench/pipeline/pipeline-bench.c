/* pipeline-bench.c -- paired producer-only measurement.

   Links the committed measured producer (`leanllvm_json_tape`, built from the
   pristine sources at the measured commit) and the experimental pipelined
   producer (`leanllvm_json_tape_pipe`) into one process, so both run the same
   ABI on the same host in the same round.  Every round alternates which arm
   runs first, checks that both arms wrote identical records and outcomes
   before timing anything, and records /proc/loadavg and the steal ticks at
   the round's boundaries.

   Usage:
     pipeline-bench [--reps N] [--rounds N] [--probe] doc1 [doc2 ...]

   The timing unit is one complete call over the document, ns, with the
   caller's `rec` array of `n` words.  Nothing here folds the tape; this is
   the producer term alone. */

#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "tape_native.h"

uint64_t leanllvm_json_tape(const uint8_t *data, uint64_t n,
                            uint64_t max_input, uint64_t max_depth,
                            uint64_t max_tokens, uint64_t *rec, uint64_t cap,
                            tape_outcome *out);

uint64_t leanllvm_json_tape_pipe(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, tape_outcome *out);

#ifdef TAPE_PIPE_PROBE
extern uint64_t leanllvm_json_tape_pipe_probe[16];
#endif

#define MAX_DOCS 8

typedef struct {
    char name[64];
    uint8_t *data;
    uint64_t n;
    uint64_t *rec_a;
    uint64_t *rec_b;
    tape_outcome oa, ob;
} Doc;

typedef enum { ARM_A = 0, ARM_B = 1 } Arm;

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        perror("clock_gettime");
        exit(2);
    }
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static uint64_t fnv(uint64_t h, const void *p, size_t n) {
    const uint8_t *b = (const uint8_t *)p;
    for (size_t i = 0; i < n; i++) {
        h ^= b[i];
        h *= 1099511628211ull;
    }
    return h;
}

static uint64_t digest_of(const Doc *d, const tape_outcome *o, Arm arm) {
    const uint64_t *rec = (arm == ARM_A) ? d->rec_a : d->rec_b;
    uint64_t h = 0xcbf29ce484222325ull;
    h = fnv(h, &o->status, sizeof o->status);
    h = fnv(h, &o->reason, sizeof o->reason);
    h = fnv(h, &o->found, sizeof o->found);
    h = fnv(h, &o->lit, sizeof o->lit);
    h = fnv(h, &o->offset, sizeof o->offset);
    h = fnv(h, &o->count, sizeof o->count);
    if (o->status == TAPE_STATUS_OK && o->count)
        h = fnv(h, rec, (size_t)o->count * sizeof *rec);
    return h;
}

static uint64_t run_arm(Doc *d, Arm arm) {
    uint64_t *rec = (arm == ARM_A) ? d->rec_a : d->rec_b;
    tape_outcome *o = (arm == ARM_A) ? &d->oa : &d->ob;
    if (arm == ARM_A)
        return leanllvm_json_tape(d->data, d->n, 1048576u, 128u, 1048576u,
                                  rec, d->n, o);
    return leanllvm_json_tape_pipe(d->data, d->n, 1048576u, 128u, 1048576u,
                                   rec, d->n, o);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x < y) ? -1 : (x > y) ? 1 : 0;
}

static uint64_t read_steal(int cpu0) {
    FILE *f = fopen("/proc/stat", "r");
    char line[512];
    uint64_t v = 0;
    if (!f) return 0;
    while (fgets(line, sizeof line, f)) {
        if (cpu0 ? strncmp(line, "cpu0 ", 5) == 0
                 : strncmp(line, "cpu  ", 5) == 0) {
            unsigned long long u, ni, s, id, io, irq, sirq, st;
            if (sscanf(line + 5, "%llu %llu %llu %llu %llu %llu %llu %llu",
                       &u, &ni, &s, &id, &io, &irq, &sirq, &st) == 8)
                v = st;
            break;
        }
    }
    fclose(f);
    return v;
}

static double read_load(void) {
    double d = -1;
    FILE *f = fopen("/proc/loadavg", "r");
    if (f) {
        if (fscanf(f, "%lf", &d) != 1) d = -1;
        fclose(f);
    }
    return d;
}

static void read_mhz(char *dst, size_t cap) {
    FILE *f = fopen("/proc/cpuinfo", "r");
    char line[256];
    dst[0] = 0;
    if (!f) return;
    while (fgets(line, sizeof line, f)) {
        if (strncmp(line, "cpu MHz", 7) == 0) {
            char *c = strchr(line, ':');
            if (c) {
                size_t i = 0;
                c++;
                while (*c == ' ' || *c == '\t') c++;
                while (*c && *c != '\n' && i + 1 < cap) dst[i++] = *c++;
                dst[i] = 0;
            }
            break;
        }
    }
    fclose(f);
}

static int load_doc(const char *path, Doc *d) {
    FILE *f = fopen(path, "rb");
    long sz;
    const char *base;
    if (!f) { perror(path); return 0; }
    if (fseek(f, 0, SEEK_END) != 0) { perror(path); fclose(f); return 0; }
    sz = ftell(f);
    if (sz < 0) { perror(path); fclose(f); return 0; }
    rewind(f);
    d->n = (uint64_t)sz;
    d->data = malloc(d->n ? (size_t)d->n : 1);
    d->rec_a = malloc((size_t)(d->n ? d->n : 1) * sizeof(uint64_t));
    d->rec_b = malloc((size_t)(d->n ? d->n : 1) * sizeof(uint64_t));
    if (!d->data || !d->rec_a || !d->rec_b) {
        fprintf(stderr, "out of memory\n");
        fclose(f);
        return 0;
    }
    if (d->n && fread(d->data, 1, (size_t)d->n, f) != (size_t)d->n) {
        fprintf(stderr, "%s: short read\n", path);
        fclose(f);
        return 0;
    }
    fclose(f);
    base = strrchr(path, '/');
    base = base ? base + 1 : path;
    snprintf(d->name, sizeof d->name, "%s", base);
    return 1;
}

int main(int argc, char **argv) {
    Doc docs[MAX_DOCS];
    int nd = 0, reps = 21, rounds = 6;
    int probe = 0;
    int reps_ok;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
            reps = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--rounds") == 0 && i + 1 < argc) {
            rounds = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--probe") == 0) {
            probe = 1;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "unknown option %s\n", argv[i]);
            return 2;
        } else {
            if (nd >= MAX_DOCS) { fprintf(stderr, "too many docs\n"); return 2; }
            if (!load_doc(argv[i], &docs[nd])) return 2;
            nd++;
        }
    }
    if (nd == 0) {
        fprintf(stderr, "usage: %s [--reps N] [--rounds N] [--probe] doc...\n",
                argv[0]);
        return 2;
    }

    reps_ok = reps > 0 && reps <= 64;
    if (!reps_ok) { fprintf(stderr, "reps must be 1..64\n"); return 2; }
    printf("META nproc=%ld reps=%d rounds=%d probe=%d\n",
           (long)sysconf(_SC_NPROCESSORS_ONLN), reps, rounds, probe);

    /* Digests first: the two arms must agree before a timing row is scored. */
    for (int i = 0; i < nd; i++) {
        run_arm(&docs[i], ARM_A);
        run_arm(&docs[i], ARM_B);
        printf("DIGEST doc=%s arm=A status=%" PRIu64 " count=%" PRIu64
               " digest=%016" PRIx64 "\n",
               docs[i].name, docs[i].oa.status, docs[i].oa.count,
               digest_of(&docs[i], &docs[i].oa, ARM_A));
        printf("DIGEST doc=%s arm=B status=%" PRIu64 " count=%" PRIu64
               " digest=%016" PRIx64 "\n",
               docs[i].name, docs[i].ob.status, docs[i].ob.count,
               digest_of(&docs[i], &docs[i].ob, ARM_B));
        if (docs[i].oa.status != docs[i].ob.status ||
            docs[i].oa.count != docs[i].ob.count) {
            printf("AGREE doc=%s no status\n", docs[i].name);
            return 3;
        }
        if (docs[i].oa.status == TAPE_STATUS_OK &&
            memcmp(docs[i].rec_a, docs[i].rec_b,
                   (size_t)docs[i].oa.count * sizeof(uint64_t)) != 0) {
            printf("AGREE doc=%s no records\n", docs[i].name);
            return 3;
        }
    }

    /* Warm-up: three calls per arm per document, untimed. */
    for (int w = 0; w < 3; w++)
        for (int i = 0; i < nd; i++) {
            run_arm(&docs[i], ARM_A);
            run_arm(&docs[i], ARM_B);
        }

    if (probe) {
#ifdef TAPE_PIPE_PROBE
        for (int i = 0; i < nd; i++) {
            uint64_t t0, t1;
            memset(leanllvm_json_tape_pipe_probe, 0,
                   sizeof leanllvm_json_tape_pipe_probe);
            t0 = now_ns();
            for (int r = 0; r < reps; r++) run_arm(&docs[i], ARM_B);
            t1 = now_ns();
            printf("PROBE doc=%s ns_per_call=%" PRIu64
                   " stage=%" PRIu64 " walk=%" PRIu64 " copy=%" PRIu64
                   " utf8=%" PRIu64 " prefilter=%" PRIu64
                   " malloc=%" PRIu64 " free=%" PRIu64 " rebase=%" PRIu64
                   " blocks=%" PRIu64 " pauses=%" PRIu64 " entries=%" PRIu64
                   " rebases=%" PRIu64 " moved=%" PRIu64
                   " walks=%" PRIu64 "\n",
                   docs[i].name, (t1 - t0) / (uint64_t)reps,
                   leanllvm_json_tape_pipe_probe[0],
                   leanllvm_json_tape_pipe_probe[1],
                   leanllvm_json_tape_pipe_probe[2],
                   leanllvm_json_tape_pipe_probe[3],
                   leanllvm_json_tape_pipe_probe[4],
                   leanllvm_json_tape_pipe_probe[5],
                   leanllvm_json_tape_pipe_probe[6],
                   leanllvm_json_tape_pipe_probe[7],
                   leanllvm_json_tape_pipe_probe[8],
                   leanllvm_json_tape_pipe_probe[9],
                   leanllvm_json_tape_pipe_probe[10],
                   leanllvm_json_tape_pipe_probe[11],
                   leanllvm_json_tape_pipe_probe[12],
                   leanllvm_json_tape_pipe_probe[13]);
        }
#else
        fprintf(stderr, "probe requested but this build has no TAPE_PIPE_PROBE\n");
        return 2;
#endif
        return 0;
    }

    for (int r = 1; r <= rounds; r++) {
        char mhz0[32], mhz1[32];
        uint64_t s0 = read_steal(0), s00 = read_steal(1);
        double load0 = read_load();
        read_mhz(mhz0, sizeof mhz0);
        (void)s0; (void)s00;
        printf("ROUND r=%d order=%s load0=%.2f mhz0=%s\n",
               r, (r % 2 == 1) ? "ab" : "ba", load0, mhz0);

        for (int i = 0; i < nd; i++) {
            uint64_t t[2][64];
            uint64_t dg[2];
            int assigned[2] = {0, 0};
            int order[2];
            if (r % 2 == 1) { order[0] = ARM_A; order[1] = ARM_B; }
            else            { order[0] = ARM_B; order[1] = ARM_A; }

            /* Untimed digest call for each arm this round. */
            run_arm(&docs[i], ARM_A);
            run_arm(&docs[i], ARM_B);
            dg[ARM_A] = digest_of(&docs[i], &docs[i].oa, ARM_A);
            dg[ARM_B] = digest_of(&docs[i], &docs[i].ob, ARM_B);
            int agree = (dg[ARM_A] == dg[ARM_B]) ? 1 : 0;
            if (!agree) printf("AGREE doc=%s round=%d no\n", docs[i].name, r);

            for (int oi = 0; oi < 2; oi++) {
                Arm arm = (Arm)order[oi];
                int slot = (arm == ARM_A) ? 0 : 1;
                for (int j = 0; j < reps; j++) {
                    uint64_t a, b;
                    a = now_ns();
                    run_arm(&docs[i], arm);
                    b = now_ns();
                    t[slot][j] = b - a;
                }
                assigned[slot] = 1;
                qsort(t[slot], (size_t)reps, sizeof(uint64_t), cmp_u64);
                printf("ROW r=%d doc=%s arm=%s median_ns=%" PRIu64
                       " min_ns=%" PRIu64 " reps=%d agree=%d\n",
                       r, docs[i].name, (arm == ARM_A) ? "measured" : "pipeline",
                       t[slot][reps / 2], t[slot][0], reps, agree);
            }
            (void)assigned;
        }

        {
            uint64_t s1 = read_steal(0), s01 = read_steal(1);
            double load1 = read_load();
            read_mhz(mhz1, sizeof mhz1);
            printf("ROUND_END r=%d load1=%.2f steal_all=%" PRIu64
                   " steal_cpu0=%" PRIu64 " mhz1=%s\n",
                   r, load1, s1 - s0, s01 - s00, mhz1);
        }
    }
    printf("DONE\n");
    return 0;
}
