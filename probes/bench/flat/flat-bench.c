/* flat-bench.c -- paired measurement of the committed tape producer and the
   flat producer, with the flat producer's change arms.

   The committed producer (`leanllvm_json_tape`, built from the pristine
   sources at the measured revision) and every flat variant run the same ABI in
   one process, on the same document, alternating by round.  Every checked arm
   must write the same outcome and the same records before a timing row is
   scored.

   Arms, in the order the change was made:
     A   the committed producer
     H   flat, with the walk's stream, token and capacity tests hoisted
     R   H, with `,` and `:` written where the grammar consumes them
     E   R, with a body whose escape-list span is empty delivered without the
         expander
     F   E, with the source-body policy guard chosen once per call (the flat
         producer)
     NE  F with no body decoded (diagnostic: prices the expander)
     NS  F with no record stored (diagnostic: prices record emission)
     S1  the call stopped after staging, stage 1, UTF-8 and the prefilter
         (diagnostic: prices everything before the walk)

   `NE` and `S1` are diagnostics: NE writes the same records and is checked;
   S1 writes none.  `NS` keeps the count but stores no record.

   Usage: flat-bench [--reps N] [--rounds N] doc1 [doc2 ...]

   The timing unit is one complete producer call, ns.  Nothing folds the tape. */

#define _GNU_SOURCE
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
uint64_t leanllvm_json_tape_flat(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_h(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_r(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_e(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_ne(const uint8_t *data, uint64_t n,
                                    uint64_t max_input, uint64_t max_depth,
                                    uint64_t max_tokens, uint64_t *rec,
                                    uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_ns(const uint8_t *data, uint64_t n,
                                    uint64_t max_input, uint64_t max_depth,
                                    uint64_t max_tokens, uint64_t *rec,
                                    uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_s1(const uint8_t *data, uint64_t n,
                                    uint64_t max_input, uint64_t max_depth,
                                    uint64_t max_tokens, uint64_t *rec,
                                    uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_v(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_o(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vu(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vb(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_ve(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vns(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vg(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vi(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_viu(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vib(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vie(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vins(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_vt(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_va(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);

typedef uint64_t (*producer_fn)(const uint8_t *, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t *, uint64_t,
                                tape_outcome *);

#define MAX_ARMS 36
#define MAX_DOCS 8

typedef struct {
    const char *name;
    producer_fn fn;
    int check;   /* its digest must equal A's before timing */
} Arm;

static const Arm arms[] = {
    {"A",  leanllvm_json_tape,       1},
    {"H",  leanllvm_json_tape_flat_h, 1},
    {"R",  leanllvm_json_tape_flat_r, 1},
    {"E",  leanllvm_json_tape_flat_e, 1},
    {"F",  leanllvm_json_tape_flat,   1},
    {"NE", leanllvm_json_tape_flat_ne, 1},
    {"NS", leanllvm_json_tape_flat_ns, 0},
    {"S1", leanllvm_json_tape_flat_s1, 0},
    {"V",  leanllvm_json_tape_flat_v,  1},
    {"O",  leanllvm_json_tape_flat_o,  1},
    {"VU", leanllvm_json_tape_flat_vu, 1},
    {"VB", leanllvm_json_tape_flat_vb, 1},
    {"VE", leanllvm_json_tape_flat_ve, 1},
    {"VNS",leanllvm_json_tape_flat_vns,0},
    {"VG", leanllvm_json_tape_flat_vg, 1},
    {"VI", leanllvm_json_tape_flat_vi, 1},
    {"VIU",leanllvm_json_tape_flat_viu,1},
    {"VIB",leanllvm_json_tape_flat_vib,1},
    {"VIE",leanllvm_json_tape_flat_vie,1},
    {"VINS",leanllvm_json_tape_flat_vins,0},
    {"VT", leanllvm_json_tape_flat_vt, 1},
    {"VA", leanllvm_json_tape_flat_va, 1},
};
#define NARMS ((int)(sizeof arms / sizeof arms[0]))
_Static_assert(NARMS <= MAX_ARMS, "arm table overflows the per-document arrays");

typedef struct {
    char name[64];
    uint8_t *data;
    uint64_t n;
    uint64_t *rec[MAX_ARMS];
    tape_outcome out[MAX_ARMS];
} Doc;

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

static uint64_t digest_of(const Doc *d, int arm) {
    const tape_outcome *o = &d->out[arm];
    uint64_t h = 0xcbf29ce484222325ull;
    h = fnv(h, &o->status, sizeof o->status);
    h = fnv(h, &o->reason, sizeof o->reason);
    h = fnv(h, &o->found, sizeof o->found);
    h = fnv(h, &o->lit, sizeof o->lit);
    h = fnv(h, &o->offset, sizeof o->offset);
    h = fnv(h, &o->count, sizeof o->count);
    if (o->status == TAPE_STATUS_OK && o->count)
        h = fnv(h, d->rec[arm], (size_t)o->count * sizeof(uint64_t));
    return h;
}

static void run_arm(Doc *d, int arm) {
    arms[arm].fn(d->data, d->n, 1048576u, 128u, 1048576u, d->rec[arm], d->n,
                 &d->out[arm]);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x < y) ? -1 : (x > y) ? 1 : 0;
}

static uint64_t read_steal(int which) {
    FILE *f = fopen("/proc/stat", "r");
    char line[512];
    uint64_t v = 0;
    if (!f) return 0;
    while (fgets(line, sizeof line, f)) {
        if (which == 0 ? strncmp(line, "cpu0 ", 5) == 0
                       : strncmp(line, "cpu  ", 5) == 0) {
            unsigned long long u, ni, s, id, io, irq, sirq, st;
            if (sscanf(line + (which == 0 ? 5 : 5),
                       "%llu %llu %llu %llu %llu %llu %llu %llu",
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
    for (int a = 0; a < NARMS; a++)
        d->rec[a] = malloc((size_t)(d->n ? d->n : 1) * sizeof(uint64_t));
    if (!d->data) {
        fprintf(stderr, "out of memory\n");
        fclose(f);
        return 0;
    }
    for (int a = 0; a < NARMS; a++) {
        if (!d->rec[a]) {
            fprintf(stderr, "out of memory\n");
            fclose(f);
            return 0;
        }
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

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
            reps = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--rounds") == 0 && i + 1 < argc) {
            rounds = atoi(argv[++i]);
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
        fprintf(stderr, "usage: %s [--reps N] [--rounds N] doc...\n", argv[0]);
        return 2;
    }
    if (reps < 1 || reps > 64) { fprintf(stderr, "reps must be 1..64\n"); return 2; }

    printf("META nproc=%ld reps=%d rounds=%d arms=%d\n",
           (long)sysconf(_SC_NPROCESSORS_ONLN), reps, rounds, NARMS);

    /* Digests first: every checked arm must agree with the committed producer
       before a timing row is scored. */
    for (int i = 0; i < nd; i++) {
        for (int a = 0; a < NARMS; a++) run_arm(&docs[i], a);
        for (int a = 0; a < NARMS; a++) {
            uint64_t dg = digest_of(&docs[i], a);
            printf("DIGEST doc=%s arm=%s status=%" PRIu64 " count=%" PRIu64
                   " digest=%016" PRIx64 "\n",
                   docs[i].name, arms[a].name, docs[i].out[a].status,
                   docs[i].out[a].count, dg);
        }
        uint64_t ref = digest_of(&docs[i], 0);
        for (int a = 1; a < NARMS; a++) {
            if (!arms[a].check) continue;
            if (digest_of(&docs[i], a) != ref ||
                docs[i].out[a].status != docs[i].out[0].status) {
                printf("AGREE doc=%s arm=%s no\n", docs[i].name, arms[a].name);
                return 3;
            }
        }
        int nchecked = 0;
        for (int a = 0; a < NARMS; a++) nchecked += arms[a].check;
        printf("AGREE doc=%s checked=%d\n", docs[i].name, nchecked);
    }

    /* Three untimed warm-up calls per arm per document. */
    for (int w = 0; w < 3; w++)
        for (int i = 0; i < nd; i++)
            for (int a = 0; a < NARMS; a++) run_arm(&docs[i], a);

    for (int r = 1; r <= rounds; r++) {
        char mhz0[32], mhz1[32];
        uint64_t s00 = read_steal(0), s0 = read_steal(1);
        double load0 = read_load();
        read_mhz(mhz0, sizeof mhz0);
        printf("ROUND r=%d order=%s load0=%.2f mhz0=%s\n",
               r, (r % 2 == 1) ? "forward" : "reverse", load0, mhz0);

        for (int i = 0; i < nd; i++) {
            uint64_t t[MAX_ARMS][64];
            /* An untimed digest call per arm, so the timed region is the
               producer and not the comparison. */
            for (int a = 0; a < NARMS; a++) run_arm(&docs[i], a);
            for (int oi = 0; oi < NARMS; oi++) {
                int a = (r % 2 == 1) ? oi : (NARMS - 1 - oi);
                for (int j = 0; j < reps; j++) {
                    uint64_t b0 = now_ns();
                    run_arm(&docs[i], a);
                    uint64_t b1 = now_ns();
                    t[a][j] = b1 - b0;
                }
                qsort(t[a], (size_t)reps, sizeof(uint64_t), cmp_u64);
                printf("ROW r=%d doc=%s arm=%s median_ns=%" PRIu64
                       " min_ns=%" PRIu64 " reps=%d\n",
                       r, docs[i].name, arms[a].name, t[a][reps / 2],
                       t[a][0], reps);
            }
        }

        {
            uint64_t s01 = read_steal(0), s1 = read_steal(1);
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
