/* baseline.c -- the same-host timing driver for the packed-tape lane.

   Usage: baseline DOC_NAME DOC_PATH ROUNDS REPS

   One process per document (see `baseline.sh`), so `getrusage(RUSAGE_SELF)`'s
   peak RSS belongs to this document.  All rounds and repetitions run inside
   this process; the arms interleave within each repetition in a rotated order.

   ## Arms

     walk-committed  `leanllvm_json_tape`, cap = n, the committed sink walk
     walk-flat       `leanllvm_json_tape_flat`, the same call; the walk a port
                     replaces
     native-entry    `leanllvm_json_tape_native` (the real adapter), one owned
                     input ByteArray per document allocated and filled outside
                     every timed region; the timed region is
                     `t0; lean_inc(in); out = entry(in, ...); force_out(out); t1;`
                     (the in-region `force_out(out)` reads the output's
                     header), and `lean_dec(out)` follows the timed region
     walk-zig        the weak `leanllvm_json_tape_flat_zig`, present only when
                     the caller's EXTRA_OBJS supplies the symbol; gated on exact
                     equality with walk-flat before any timing

   ## Rows (tab separated, every row a `TYPE<TAB>key=value...` line)

     ARM   name=<arm> present=<0|1>
     ROUND round=<k> load1=<f> steal_ticks=<n> cpu_ticks=<n> loadavg=<text>
     SAMPLE doc=<d> arm=<a> round=<k> rep=<i> ns=<n>
     ROW   doc=<d> arm=<a> n=<n> median_ns= p25_ns= p75_ns= mad_ns= min_ns=
           max_ns= bytes=<n> status=<u> count=<u> peak_rss_kib=<n>
           alloc_bound_bytes=<n|na>
           `alloc_bound_bytes` is the flat lane's staging plus the adapter's
           object, so it is printed for `walk-flat` and `native-entry` only;
           `walk-committed` and `walk-zig` print `na`.  The timed
           `native-entry` region is the exported adapter plus its producer:
           `lean_inc`, the producer call, the output ByteArray allocation and
           the header packing.  The Lean caller's reference replay
           (`decodeNativeOut` in LeanLLVM/JSON/ParseNative.lean) on a refusal
           happens after that measurement and is not included in it.
     PAIR  doc=<d> a=<arm> b=<arm> ratio=<f> rounds=<k>

   `p25_ns`/`p75_ns` are nearest-rank quantiles on the sorted samples, and
   `mad_ns` is the median absolute deviation from the median.  `PAIR.ratio` is
   the median over rounds of (median of a in that round) / (median of b in that
   round).

   Exit: 0 success; 2 setup (arguments, document read); 3 native-entry
   initialisation, probe or weak-arm gate fault.
*/
#define _GNU_SOURCE
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/resource.h>

#include "tape_flat.h"
#include "tape_native.h"

/* The adapter entry (`kernel/json/tape_abi.c`). */
extern lean_obj_res leanllvm_json_tape_native(lean_obj_arg input,
                                              uint64_t max_input,
                                              uint64_t max_depth,
                                              uint64_t max_tokens);

/* The runtime entry is declared by the generated C, not by lean/lean.h. */
extern void lean_initialize_runtime_module(void);

/* The J2 plug-in point: present only when EXTRA_OBJS supplies it. */
extern uint64_t leanllvm_json_tape_flat_zig(const uint8_t *, uint64_t,
                                            uint64_t, uint64_t, uint64_t,
                                            uint64_t *, uint64_t,
                                            tape_outcome *)
    __attribute__((weak));

/* `Limits.default` (LeanLLVM/JSON/Parse.lean) as the C literals both entries
   take. */
#define LIM_MAX_INPUT 1048576u
#define LIM_MAX_DEPTH 128u
#define LIM_MAX_TOKENS 1048576u

#define ARM_COUNT 4

enum { ARM_COMMITTED = 0, ARM_FLAT = 1, ARM_NATIVE = 2, ARM_ZIG = 3 };

static const char *const arm_names[ARM_COUNT] = {
    "walk-committed", "walk-flat", "native-entry", "walk-zig",
};

/* One document's per-arm observations, kept for the gate and the ROW line. */
typedef struct {
    uint64_t status;
    uint64_t reason;
    uint64_t found;
    uint64_t lit;
    uint64_t offset;
    uint64_t count;
} observation;

static void die_setup(const char *what, const char *detail) {
    fprintf(stderr, "SETUP: %s%s%s\n", what, detail ? ": " : "",
            detail ? detail : "");
    exit(2);
}

static void die_native(const char *what, const char *detail) {
    fprintf(stderr, "NATIVE: %s%s%s\n", what, detail ? ": " : "",
            detail ? detail : "");
    exit(3);
}

static uint8_t *load_file(const char *path, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    uint8_t *data;

    if (!f) die_setup("cannot open document", path);
    if (fseek(f, 0, SEEK_END) != 0) die_setup("cannot seek document", path);
    sz = ftell(f);
    if (sz < 0) die_setup("cannot size document", path);
    rewind(f);
    *n = (uint64_t)sz;
    data = (uint8_t *)malloc(*n ? (size_t)*n : 1);
    if (!data) die_setup("out of memory reading document", path);
    if (*n && fread(data, 1, (size_t)*n, f) != (size_t)*n)
        die_setup("short read", path);
    fclose(f);
    return data;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

/* Touch the returned object so the call cannot be treated as dead, and read
   the header word the adapter wrote.  One volatile load; nothing proportional
   to the document. */
static uint64_t force_out(lean_object *out) {
    const uint8_t *p = lean_sarray_cptr(out);
    size_t sz = lean_sarray_size(out);
    volatile uint64_t w;
    if (sz >= 8)
        w = ((const uint64_t *)(const void *)p)[0];
    else
        w = sz;
    return w;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static uint64_t median_of(uint64_t *v, size_t n) {
    /* v is sorted. */
    if (n == 0) return 0;
    if (n & 1) return v[n / 2];
    return (v[n / 2 - 1] + v[n / 2]) / 2;
}

/* Nearest-rank quantile `pct` (1..99) on a sorted array. */
static uint64_t quantile_of(const uint64_t *v, size_t n, unsigned pct) {
    size_t rank;
    if (n == 0) return 0;
    rank = (size_t)(((unsigned long long)pct * n + 99) / 100);
    if (rank < 1) rank = 1;
    if (rank > n) rank = n;
    return v[rank - 1];
}

static uint64_t read_stat_steal(void) {
    FILE *f = fopen("/proc/stat", "r");
    char line[512];
    uint64_t steal = 0;
    if (!f) return 0;
    if (fgets(line, sizeof line, f)) {
        unsigned long long u, ni, sy, id, io, ir, si, st, gu, gn;
        if (sscanf(line, "cpu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu",
                   &u, &ni, &sy, &id, &io, &ir, &si, &st, &gu, &gn) >= 8)
            steal = st;
    }
    fclose(f);
    return steal;
}

static uint64_t read_stat_total(void) {
    FILE *f = fopen("/proc/stat", "r");
    char line[512];
    uint64_t total = 0;
    if (!f) return 0;
    if (fgets(line, sizeof line, f)) {
        unsigned long long v[10] = {0};
        int got = sscanf(line,
                         "cpu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu",
                         &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6],
                         &v[7], &v[8], &v[9]);
        for (int i = 0; i < got; i++) total += v[i];
    }
    fclose(f);
    return total;
}

static void read_loadavg(char *buf, size_t n) {
    FILE *f = fopen("/proc/loadavg", "r");
    if (!f) { snprintf(buf, n, "unknown"); return; }
    if (!fgets(buf, (int)n, f)) snprintf(buf, n, "unknown");
    fclose(f);
    for (char *p = buf; *p; p++)
        if (*p == '\n' || *p == '\t') *p = ' ';
}

/* Run one walk arm once.  The record buffer is the caller's and is sized to
   the document, outside the timed region. */
static uint64_t call_walk(int arm, const uint8_t *data, uint64_t n,
                          uint64_t *rec, tape_outcome *o) {
    switch (arm) {
    case ARM_COMMITTED:
        return leanllvm_json_tape(data, n, LIM_MAX_INPUT, LIM_MAX_DEPTH, LIM_MAX_TOKENS,
                                  rec, n, o);
    case ARM_FLAT:
        return leanllvm_json_tape_flat(data, n, LIM_MAX_INPUT, LIM_MAX_DEPTH,
                                       LIM_MAX_TOKENS, rec, n, o);
    case ARM_ZIG:
        return leanllvm_json_tape_flat_zig(data, n, LIM_MAX_INPUT, LIM_MAX_DEPTH,
                                           LIM_MAX_TOKENS, rec, n, o);
    default:
        return 0;
    }
}

static void obs_of(const tape_outcome *o, observation *obs) {
    obs->status = o->status;
    obs->reason = o->reason;
    obs->found = o->found;
    obs->lit = o->lit;
    obs->offset = o->offset;
    obs->count = o->count;
}

static int same_outcome(const tape_outcome *a, const tape_outcome *b,
                        const uint64_t *ra, const uint64_t *rb) {
    if (a->status != b->status || a->reason != b->reason ||
        a->found != b->found || a->lit != b->lit || a->offset != b->offset ||
        a->count != b->count)
        return 0;
    if (a->status == TAPE_STATUS_OK && a->count &&
        memcmp(ra, rb, (size_t)a->count * sizeof(uint64_t)) != 0)
        return 0;
    return 1;
}

/* The adapter's output extent plus the flat lane's staging allocation
   (`tape_flat.c`): the block masks, the entry words, the decoded-body scratch
   and the padded window. */
static uint64_t alloc_bound(uint64_t n) {
    uint64_t nblk = (n + 63) >> 6;
    uint64_t ep_words = nblk * 64 + 8;
    uint64_t xp_words = nblk * 64 + 72;
    uint64_t ent_words = nblk + 8;
    uint64_t staging = (ep_words + xp_words) * 4 + ent_words * 8 + (n + 64) +
                       (3 + n + 128) + 32;
    return 16 + 8 * n + staging;
}

int main(int argc, char **argv) {
    const char *doc_name, *doc_path;
    uint64_t rounds, reps;
    uint64_t n = 0;
    uint8_t *data;
    uint64_t *rec[ARM_COUNT] = {0};
    observation obs[ARM_COUNT];
    uint64_t *samples[ARM_COUNT] = {0};   /* rounds*reps per arm */
    size_t nsamples = 0;
    size_t cap_samples;
    int present[ARM_COUNT] = {0};
    lean_object *in = NULL;
    int narms = 0;
    int arms[ARM_COUNT];

    if (argc != 5) {
        fprintf(stderr, "usage: %s DOC_NAME DOC_PATH ROUNDS REPS\n", argv[0]);
        return 2;
    }
    doc_name = argv[1];
    doc_path = argv[2];
    rounds = strtoull(argv[3], NULL, 10);
    reps = strtoull(argv[4], NULL, 10);
    if (rounds == 0 || reps == 0) die_setup("rounds and reps must be > 0", NULL);
    if (reps > 64) die_setup("REPS must be at most 64", NULL);

    data = load_file(doc_path, &n);
    for (int a = 0; a < ARM_COUNT; a++) {
        rec[a] = (uint64_t *)malloc((n ? (size_t)n : 1) * sizeof(uint64_t));
        if (!rec[a]) die_setup("out of memory for records", doc_name);
    }

    present[ARM_COMMITTED] = 1;
    present[ARM_FLAT] = 1;
    present[ARM_NATIVE] = 1;
    present[ARM_ZIG] = leanllvm_json_tape_flat_zig != NULL;

    printf("ARM\tname=%s\tpresent=%d\n", arm_names[ARM_COMMITTED], 1);
    printf("ARM\tname=%s\tpresent=%d\n", arm_names[ARM_FLAT], 1);
    printf("ARM\tname=%s\tpresent=%d\n", arm_names[ARM_NATIVE], 1);
    printf("ARM\tname=%s\tpresent=%d\n", arm_names[ARM_ZIG],
           present[ARM_ZIG]);

    /* The Lean runtime is entered once, outside every timed region, and the
       adapter is probed on the two-byte document `{}`: acceptance, two
       records, a 32-byte object.  An empty input is a syntax refusal, so it
       cannot serve as the acceptance probe. */
    lean_initialize_runtime_module();
    {
        lean_object *tiny = lean_alloc_sarray(1, 2, 2);
        lean_object *probe;
        size_t psz;
        uint64_t pstatus = 0, pcount = 0;
        uint8_t *tdst = lean_sarray_cptr(tiny);
        char detail[160];
        tdst[0] = '{';
        tdst[1] = '}';
        probe = leanllvm_json_tape_native(tiny, LIM_MAX_INPUT, LIM_MAX_DEPTH,
                                          LIM_MAX_TOKENS);
        psz = lean_sarray_size(probe);
        if (psz >= 16) {
            pstatus = ((const uint64_t *)(const void *)lean_sarray_cptr(probe))[0] & 0xFF;
            pcount = (psz - 16) / 8;
        }
        lean_dec(probe);
        if (psz != 32 || pstatus != TAPE_STATUS_OK || pcount != 2) {
            snprintf(detail, sizeof detail,
                     "probe {} gave size=%zu status=%llu count=%llu",
                     psz, (unsigned long long)pstatus,
                     (unsigned long long)pcount);
            die_native("native-entry probe failed", detail);
        }
    }

    /* One input ByteArray per document, filled outside every timed region.
       The adapter consumes the reference it is passed, so each repetition
       increments before the call inside the region and the caller's reference
       is what remains alive. */
    in = lean_alloc_sarray(1, (size_t)n, (size_t)n);
    if (n) memcpy(lean_sarray_cptr(in), data, (size_t)n);

    /* Warmups, one per arm, outside every timed region. */
    {
        tape_outcome o;
        lean_object *out;
        for (int a = 0; a < ARM_COUNT; a++) {
            if (!present[a]) continue;
            if (a == ARM_NATIVE) {
                lean_inc(in);
                out = leanllvm_json_tape_native(in, LIM_MAX_INPUT, LIM_MAX_DEPTH,
                                                LIM_MAX_TOKENS);
                (void)force_out(out);
                lean_dec(out);
            } else {
                call_walk(a, data, n, rec[a], &o);
            }
        }
        obs[ARM_COMMITTED] = (observation){0};
        call_walk(ARM_COMMITTED, data, n, rec[ARM_COMMITTED], &o);
        obs_of(&o, &obs[ARM_COMMITTED]);
        obs[ARM_FLAT] = (observation){0};
        call_walk(ARM_FLAT, data, n, rec[ARM_FLAT], &o);
        obs_of(&o, &obs[ARM_FLAT]);
        lean_inc(in);
        out = leanllvm_json_tape_native(in, LIM_MAX_INPUT, LIM_MAX_DEPTH, LIM_MAX_TOKENS);
        (void)force_out(out);
        {
            const uint8_t *p = lean_sarray_cptr(out);
            uint64_t h = ((const uint64_t *)(const void *)p)[0];
            obs[ARM_NATIVE].status = h & 0xFF;
            obs[ARM_NATIVE].reason = (h >> 8) & 0xFF;
            obs[ARM_NATIVE].found = (h >> 16) & 0xFF;
            obs[ARM_NATIVE].lit = (h >> 24) & 0xFF;
            obs[ARM_NATIVE].offset = ((const uint64_t *)(const void *)p)[1];
            obs[ARM_NATIVE].count = (lean_sarray_size(out) - 16) / 8;
        }
        lean_dec(out);
        if (present[ARM_ZIG]) {
            obs[ARM_ZIG] = (observation){0};
            call_walk(ARM_ZIG, data, n, rec[ARM_ZIG], &o);
            obs_of(&o, &obs[ARM_ZIG]);
            if (!same_outcome(&o, &(tape_outcome){
                                  .status = obs[ARM_FLAT].status,
                                  .reason = obs[ARM_FLAT].reason,
                                  .found = obs[ARM_FLAT].found,
                                  .lit = obs[ARM_FLAT].lit,
                                  .offset = obs[ARM_FLAT].offset,
                                  .count = obs[ARM_FLAT].count,
                              },
                              rec[ARM_ZIG], rec[ARM_FLAT]))
                die_native("the weak zig arm does not match walk-flat",
                           doc_name);
        }
    }

    /* The timed region's samples: rounds outer, repetitions inner, the arms
       rotated so no arm is always first. */
    cap_samples = (size_t)rounds * (size_t)reps;
    for (int a = 0; a < ARM_COUNT; a++) {
        if (!present[a]) continue;
        arms[narms++] = a;
        samples[a] = (uint64_t *)malloc(cap_samples * sizeof(uint64_t));
        if (!samples[a]) die_setup("out of memory for samples", doc_name);
    }

    for (uint64_t r = 0; r < rounds; r++) {
        char load_before[256], load_after[256];
        uint64_t steal_before = read_stat_steal();
        uint64_t total_before = read_stat_total();
        read_loadavg(load_before, sizeof load_before);

        for (uint64_t i = 0; i < reps; i++) {
            for (int s = 0; s < narms; s++) {
                int a = arms[(int)(((r * reps + i) + (uint64_t)s) %
                                   (uint64_t)narms)];
                tape_outcome o;
                lean_object *out;
                uint64_t t0, t1, dt;
                if (a == ARM_NATIVE) {
                    t0 = now_ns();
                    lean_inc(in);
                    out = leanllvm_json_tape_native(in, LIM_MAX_INPUT, LIM_MAX_DEPTH,
                                                    LIM_MAX_TOKENS);
                    (void)force_out(out);
                    t1 = now_ns();
                    lean_dec(out);
                } else {
                    t0 = now_ns();
                    call_walk(a, data, n, rec[a], &o);
                    t1 = now_ns();
                }
                dt = t1 - t0;
                samples[a][nsamples] = dt;
                printf("SAMPLE\tdoc=%s\tarm=%s\tround=%llu\trep=%llu\tns=%llu\n",
                       doc_name, arm_names[a], (unsigned long long)r,
                       (unsigned long long)i, (unsigned long long)dt);
            }
            nsamples++;
        }

        read_loadavg(load_after, sizeof load_after);
        printf("ROUND\tround=%llu\tload1=%.3f\tsteal_ticks=%llu\t"
               "cpu_ticks=%llu\tloadavg=%s\n",
               (unsigned long long)r, strtod(load_before, NULL),
               (unsigned long long)(read_stat_steal() - steal_before),
               (unsigned long long)(read_stat_total() - total_before),
               load_after);
    }

    /* Per-arm statistics. */
    for (int k = 0; k < narms; k++) {
        int a = arms[k];
        uint64_t *sorted = (uint64_t *)malloc(nsamples * sizeof(uint64_t));
        uint64_t *dev = (uint64_t *)malloc(nsamples * sizeof(uint64_t));
        struct rusage ru;
        uint64_t med, mad;
        if (!sorted || !dev) die_setup("out of memory for statistics", doc_name);
        memcpy(sorted, samples[a], nsamples * sizeof(uint64_t));
        qsort(sorted, nsamples, sizeof(uint64_t), cmp_u64);
        med = median_of(sorted, nsamples);
        for (size_t i = 0; i < nsamples; i++) {
            uint64_t x = samples[a][i];
            dev[i] = x > med ? x - med : med - x;
        }
        qsort(dev, nsamples, sizeof(uint64_t), cmp_u64);
        mad = median_of(dev, nsamples);
        getrusage(RUSAGE_SELF, &ru);
        printf("ROW\tdoc=%s\tarm=%s\tn=%llu\tmedian_ns=%llu\tp25_ns=%llu\t"
               "p75_ns=%llu\tmad_ns=%llu\tmin_ns=%llu\tmax_ns=%llu\t"
               "bytes=%llu\tstatus=%llu\tcount=%llu\tpeak_rss_kib=%llu\t",
               doc_name, arm_names[a], (unsigned long long)nsamples,
               (unsigned long long)med,
               (unsigned long long)quantile_of(sorted, nsamples, 25),
               (unsigned long long)quantile_of(sorted, nsamples, 75),
               (unsigned long long)mad,
               (unsigned long long)sorted[0],
               (unsigned long long)sorted[nsamples - 1],
               (unsigned long long)n,
               (unsigned long long)obs[a].status,
               (unsigned long long)obs[a].count,
               (unsigned long long)ru.ru_maxrss);
        if (a == ARM_ZIG || a == ARM_COMMITTED)
            printf("alloc_bound_bytes=na");
        else
            printf("alloc_bound_bytes=%llu",
                   (unsigned long long)alloc_bound(n));
        printf("\n");
        free(sorted);
        free(dev);
    }

    /* Pair ratios: median over rounds of the round's median ratio. */
    {
        int pairs[3][2] = {
            {ARM_FLAT, ARM_COMMITTED},
            {ARM_NATIVE, ARM_FLAT},
            {ARM_ZIG, ARM_FLAT},
        };
        for (int p = 0; p < 3; p++) {
            int a = pairs[p][0], b = pairs[p][1];
            uint64_t *ratios;
            size_t nr = 0;
            if (!present[a] || !present[b]) continue;
            ratios = (uint64_t *)malloc((size_t)rounds * sizeof(uint64_t));
            if (!ratios) die_setup("out of memory for ratios", doc_name);
            for (uint64_t r = 0; r < rounds; r++) {
                uint64_t ra[64], rb[64];
                uint64_t ma, mb;
                for (uint64_t i = 0; i < reps; i++) {
                    ra[i] = samples[a][(size_t)(r * reps + i)];
                    rb[i] = samples[b][(size_t)(r * reps + i)];
                }
                qsort(ra, reps, sizeof(uint64_t), cmp_u64);
                qsort(rb, reps, sizeof(uint64_t), cmp_u64);
                ma = median_of(ra, reps);
                mb = median_of(rb, reps);
                /* Parts per million keeps the row integral; the printed
                   decimal is the ratio. */
                ratios[nr++] = mb ? (ma * 1000000ull) / mb : 0;
            }
            if (ratios) {
                qsort(ratios, nr, sizeof(uint64_t), cmp_u64);
                printf("PAIR\tdoc=%s\ta=%s\tb=%s\tratio=%.6f\trounds=%llu\n",
                       doc_name, arm_names[a], arm_names[b],
                       (double)median_of(ratios, nr) / 1000000.0,
                       (unsigned long long)rounds);
                free(ratios);
            }
        }
    }

    for (int a = 0; a < ARM_COUNT; a++) free(rec[a]);
    free(data);
    lean_dec(in);
    return 0;
}
