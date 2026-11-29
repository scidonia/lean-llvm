/* diag_native_main.c -- the phase probe's arm-A driver.

   Loads each document once, then calls `diag_tape` (the bracketed copy of
   `kernel/json/tape_native.c`) in a rotating order of treatments, so every
   treatment sees the same document within a few hundred microseconds of every
   other.  `BARE` is `leanllvm_json_tape_bare`: the measured entry's own source,
   compiled unmodified under a renamed symbol, with no brackets and no
   ablations.  It is the probe's link to the measured build.

   Treatments
     P     the measured call: fresh staging arena and fresh tape buffer
     NC    P without the noncharacter policy (document prefilter included)
     REC   P without record emission: no store, no separator or span scan
     RS    P with the staging arena retained across calls
     RO    P with the tape buffer retained across calls
     RB    both retained
     S1    the call returns after stage 1 (masks, entry stream, escape list)
     S1NE  S1 with the escape list removed
     BARE  the measured entry, no instrumentation

   The measured phases are TSC brackets inside the entry; the tape-buffer
   allocation and the 16-byte header the adapter writes are bracketed here.
   ns are TSC cycles divided by a calibrated TSC rate, printed at the top. */
#include "tape_native.h"

#include "diag_phases.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

/* The probe's entries: `diag_tape.c` compiled once per sink variant, each with
   its own renamed walk and stage-2 entry. */
uint64_t diag_tape_real(const uint8_t *data, uint64_t n, uint64_t max_input,
                        uint64_t max_depth, uint64_t max_tokens, uint64_t *rec,
                        uint64_t cap, tape_outcome *out, unsigned char **retained,
                        size_t *retained_bytes, unsigned ablation, diag_phases *ph);
uint64_t diag_tape_nochar(const uint8_t *data, uint64_t n, uint64_t max_input,
                          uint64_t max_depth, uint64_t max_tokens, uint64_t *rec,
                          uint64_t cap, tape_outcome *out, unsigned char **retained,
                          size_t *retained_bytes, unsigned ablation, diag_phases *ph);
uint64_t diag_tape_count(const uint8_t *data, uint64_t n, uint64_t max_input,
                         uint64_t max_depth, uint64_t max_tokens, uint64_t *rec,
                         uint64_t cap, tape_outcome *out, unsigned char **retained,
                         size_t *retained_bytes, unsigned ablation, diag_phases *ph);
uint64_t diag_tape_stats(const uint8_t *data, uint64_t n, uint64_t max_input,
                         uint64_t max_depth, uint64_t max_tokens, uint64_t *rec,
                         uint64_t cap, tape_outcome *out, unsigned char **retained,
                         size_t *retained_bytes, unsigned ablation, diag_phases *ph);

typedef uint64_t (*diag_entry)(const uint8_t *, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t *, uint64_t, tape_outcome *,
                               unsigned char **, size_t *, unsigned,
                               diag_phases *);

static const diag_entry diag_entries[4] = {
    diag_tape_real, diag_tape_nochar, diag_tape_count, diag_tape_stats
};
enum { SINK_REAL = 0, SINK_NOCHAR, SINK_COUNT, SINK_STATS };

/* `kernel/json/tape_native.c` compiled with `-Dleanllvm_json_tape=
   leanllvm_json_tape_bare`: the measured entry, unmodified. */
uint64_t leanllvm_json_tape_bare(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, tape_outcome *out);

/* ------------------------------------------------------------------ time -- */

static double now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static double tsc_ghz(void) {
    double t0 = now_ns();
    uint64_t c0 = diag_tsc();
    double el = 0.0;
    while (el < 40e6) el = now_ns() - t0;
    uint64_t c1 = diag_tsc();
    return ((double)(c1 - c0)) / el;
}

static int cmpu64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static uint64_t median(uint64_t *v, int n) {
    qsort(v, (size_t)n, sizeof *v, cmpu64);
    return v[n / 2];
}

/* ------------------------------------------------------------- documents -- */

typedef struct {
    char name[128];
    uint8_t *bytes;
    size_t n;
    int have_expect;
    uint64_t expect_count;
    uint64_t expect_digest;
} Doc;

static int read_file(const char *path, uint8_t **out, size_t *outn) {
    FILE *f = fopen(path, "rb");
    long sz;
    if (!f) return 0;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    sz = ftell(f);
    if (sz < 0) { fclose(f); return 0; }
    rewind(f);
    uint8_t *b = (uint8_t *)malloc((size_t)sz + 1);
    if (!b) { fclose(f); return 0; }
    if (sz > 0 && fread(b, 1, (size_t)sz, f) != (size_t)sz) {
        free(b);
        fclose(f);
        return 0;
    }
    fclose(f);
    b[sz] = 0;
    *out = b;
    *outn = (size_t)sz;
    return 1;
}

/* The gate's expect.tsv: path, bytes, count, digest.  A key matches when it is
   a prefix of the document's name, so `shape/dense-1m` matches
   `dense-1m.json`. */
static void load_expect(const char *path, Doc *docs, int nd) {
    FILE *f = fopen(path, "r");
    char line[1024];
    if (!f) {
        fprintf(stderr, "diag: no expect file %s\n", path);
        return;
    }
    while (fgets(line, sizeof line, f)) {
        char p[512];
        unsigned long long bytes, count, digest;
        const char *base;
        size_t bl;
        if (sscanf(line, "%511s %llu %llu %llx", p, &bytes, &count, &digest) !=
            4)
            continue;
        base = strrchr(p, '/');
        base = base ? base + 1 : p;
        bl = strlen(base);
        for (int i = 0; i < nd; i++) {
            if (strncmp(docs[i].name, base, bl) == 0) {
                docs[i].have_expect = 1;
                docs[i].expect_count = (uint64_t)count;
                docs[i].expect_digest = (uint64_t)digest;
            }
        }
    }
    fclose(f);
}

/* The structural summary over packed records, `StructuralSummary.push`. */
static uint64_t fnv_step(uint64_t h, uint64_t tag) {
    return (h ^ tag) * 1099511628211ULL;
}

static void summary_of_records(const uint64_t *rec, uint64_t count,
                               uint64_t *out_count, uint64_t *out_digest) {
    uint64_t h = 0xcbf29ce484222325ULL, c = 0;
    for (uint64_t i = 0; i < count; i++) {
        uint64_t kind = rec[i] & 0xF;
        uint64_t tag = 0;
        int emit = 1;
        switch (kind) {
        case 0: tag = '['; break;
        case 1: tag = ']'; break;
        case 2: tag = '{'; break;
        case 3: tag = '}'; break;
        case 4:
        case 5: emit = 0; break;
        case 6: tag = 'n'; break;
        case 7: tag = 't'; break;
        case 8: tag = 'f'; break;
        case 9: tag = '#'; break;
        case 10:
            tag = (i + 1 < count && (rec[i + 1] & 0xF) == 5) ? 'k' : '"';
            break;
        default: emit = 0; break;
        }
        if (emit) {
            h = fnv_step(h, tag);
            c++;
        }
    }
    *out_count = c;
    *out_digest = h;
}

/* ------------------------------------------------------------ treatments -- */

enum { T_P = 0, T_NC, T_REC, T_RS, T_RO, T_RB, T_S1, T_S1NE, T_BARE, T_COUNT };

typedef struct {
    const char *name;
    unsigned abl;
    int retain_stage, retain_out, bare;
    int sink;
} Treat;

static const Treat treats[T_COUNT] = {
    {"P",     0u,                                 0, 0, 0, SINK_REAL},
    {"NC",    0u,                                 0, 0, 0, SINK_NOCHAR},
    {"REC",   0u,                                 0, 0, 0, SINK_COUNT},
    {"RS",    0u,                                 1, 0, 0, SINK_REAL},
    {"RO",    0u,                                 0, 1, 0, SINK_REAL},
    {"RB",    0u,                                 1, 1, 0, SINK_REAL},
    {"S1",    ABL_STAGE1_ONLY,                    0, 0, 0, SINK_REAL},
    {"S1NE",  ABL_STAGE1_ONLY | ABL_NO_ESCAPE,    0, 0, 0, SINK_REAL},
    {"BARE",  0u,                                 0, 0, 1, SINK_REAL},
};

typedef struct {
    uint64_t total, checks, alloc, copy, s1, utf8, prefilter, walk, fre,
        out_alloc, header, out_free;
} Phases;

static int64_t faults(void) {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    return (int64_t)ru.ru_minflt;
}

/* One call of one treatment.  `stage_ret`/`out_ret` persist across calls. */
static void one_call(const Doc *d, const Treat *t, unsigned char **stage_ret,
                     size_t *stage_cap, unsigned char **out_ret,
                     size_t *out_cap, Phases *out, tape_outcome *o,
                     diag_phases *ph) {
    size_t need = 16 + 8 * d->n;
    unsigned char *buf = NULL;
    uint64_t *rec = NULL;
    uint64_t cap = 0;

    memset(ph, 0, sizeof *ph);

    uint64_t ta = diag_tsc();

    if (!(t->abl & ABL_STAGE1_ONLY)) {
        if (t->retain_out && *out_ret && *out_cap >= need) {
            buf = *out_ret;
        } else {
            buf = (unsigned char *)malloc(need);
            if (t->retain_out) {
                free(*out_ret);
                *out_ret = buf;
                *out_cap = need;
            }
        }
        if (!buf) {
            fprintf(stderr, "diag: tape buffer allocation failed\n");
            exit(3);
        }
        rec = (uint64_t *)(void *)(buf + 16);
        cap = d->n;
    }
    uint64_t tb = diag_tsc();

    if (t->bare) {
        leanllvm_json_tape_bare(d->bytes, (uint64_t)d->n, 1048576ULL, 128ULL,
                                1048576ULL, rec, cap, o);
    } else {
        diag_entries[t->sink](d->bytes, (uint64_t)d->n, 1048576ULL, 128ULL,
                              1048576ULL, rec, cap, o,
                              t->retain_stage ? stage_ret : NULL,
                              t->retain_stage ? stage_cap : NULL, t->abl, ph);
    }
    uint64_t tc = diag_tsc();

    if (buf) {
        /* The adapter's 16-byte header: word 0 is the packed outcome, word 1
           the offset; `lean_sarray_set_size` then records the tail's length. */
        uint64_t *h = (uint64_t *)(void *)buf;
        h[0] = o->status | (o->reason << 8) | (o->found << 16) | (o->lit << 24);
        h[1] = o->offset;
    }
    uint64_t td = diag_tsc();

    if (buf && !t->retain_out) free(buf);
    uint64_t te = diag_tsc();

    out->checks = ph->after_checks - ph->start;
    out->alloc = ph->after_alloc - ph->after_checks;
    out->copy = ph->after_copy - ph->after_alloc;
    out->s1 = ph->after_s1 - ph->after_copy;
    out->utf8 = ph->after_utf8 - ph->after_s1;
    out->prefilter = ph->after_prefilter - ph->after_utf8;
    out->walk = ph->after_walk - ph->after_prefilter;
    out->fre = ph->after_free - ph->after_walk;
    out->out_alloc = tb - ta;
    out->header = td - tc;
    out->out_free = te - td;
    out->total = te - ta;
}

/* ------------------------------------------------------------------ main -- */

int main(int argc, char **argv) {
    const char *list = NULL, *expect = NULL;
    int reps = 15, warm = 4;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--list") && i + 1 < argc) list = argv[++i];
        else if (!strcmp(argv[i], "--expect") && i + 1 < argc) expect = argv[++i];
        else if (!strcmp(argv[i], "--reps") && i + 1 < argc) reps = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--warmup") && i + 1 < argc) warm = atoi(argv[++i]);
        else {
            fprintf(stderr,
                    "usage: %s --list FILE --expect FILE [--reps N] [--warmup N]\n",
                    argv[0]);
            return 2;
        }
    }
    if (!list || !expect) {
        fprintf(stderr, "diag: --list and --expect are required\n");
        return 2;
    }

    Doc docs[64];
    int nd = 0;
    FILE *lf = fopen(list, "r");
    char line[1024];
    if (!lf) {
        fprintf(stderr, "diag: cannot open %s\n", list);
        return 2;
    }
    while (fgets(line, sizeof line, lf) && nd < 64) {
        char name[128], path[768];
        if (sscanf(line, "%127s %767s", name, path) != 2) continue;
        memset(&docs[nd], 0, sizeof docs[nd]);
        snprintf(docs[nd].name, sizeof docs[nd].name, "%s", name);
        if (!read_file(path, &docs[nd].bytes, &docs[nd].n)) {
            fprintf(stderr, "diag: cannot read %s\n", path);
            return 2;
        }
        nd++;
    }
    fclose(lf);
    if (nd == 0) {
        fprintf(stderr, "diag: empty document list\n");
        return 2;
    }
    load_expect(expect, docs, nd);

    double ghz = tsc_ghz();
    printf("TSC_GHZ %.6f\n", ghz);
    printf("doc\tbytes\tcount\ttreatment\treps\ttotal_ns\tchecks\talloc\tcopy"
           "\ts1\tutf8\tprefilter\twalk\tfree\tout_alloc\theader\tout_free"
           "\tminflt_per_call\tdigest_count\tdigest\tagree"
           "\tescapes\tstrings\tbody_bytes\texpanded\texpanded_bytes"
           "\texpand_ns\n");

    unsigned char *stage_ret = NULL, *out_ret = NULL;
    size_t stage_cap = 0, out_cap = 0;

    for (int di = 0; di < nd; di++) {
        Doc *d = &docs[di];
        diag_phases stats;
        uint64_t count = 0, digest = 0;

        for (int w = 0; w < warm; w++) {
            for (int ti = 0; ti < T_COUNT; ti++) {
                tape_outcome o;
                Phases p;
                diag_phases ph;
                one_call(d, &treats[ti], &stage_ret, &stage_cap, &out_ret,
                         &out_cap, &p, &o, &ph);
            }
        }

        /* Paired timing: every treatment once per rep, in a rotation so no
           treatment is always first. */
        static Phases rows[T_COUNT][64];
        for (int r = 0; r < reps; r++) {
            for (int k = 0; k < T_COUNT; k++) {
                int ti = (k + r) % T_COUNT;
                tape_outcome o;
                diag_phases ph;
                one_call(d, &treats[ti], &stage_ret, &stage_cap, &out_ret,
                         &out_cap, &rows[ti][r], &o, &ph);
            }
        }

        /* Two untimed calls into one private buffer: the summary check, and
           the string statistics from the counters sink. */
        {
            unsigned char *sbuf = (unsigned char *)malloc(16 + 8 * d->n);
            tape_outcome o;
            memset(&stats, 0, sizeof stats);
            if (sbuf) {
                diag_tape_real(d->bytes, (uint64_t)d->n, 1048576ULL, 128ULL,
                               1048576ULL, (uint64_t *)(void *)(sbuf + 16),
                               (uint64_t)d->n, &o, NULL, NULL, 0u, &stats);
                if (o.status == TAPE_STATUS_OK)
                    summary_of_records((const uint64_t *)(const void *)(sbuf + 16),
                                       o.count, &count, &digest);
                diag_tape_stats(d->bytes, (uint64_t)d->n, 1048576ULL, 128ULL,
                                1048576ULL, (uint64_t *)(void *)(sbuf + 16),
                                (uint64_t)d->n, &o, NULL, NULL, ABL_STATS, &stats);
                free(sbuf);
            }
        }

        for (int ti = 0; ti < T_COUNT; ti++) {
            Phases med;
            uint64_t *v = (uint64_t *)malloc(sizeof(uint64_t) * (size_t)reps);
#define MED(field)                                                        \
    do {                                                                  \
        for (int r = 0; r < reps; r++) v[r] = rows[ti][r].field;           \
        med.field = median(v, reps);                                      \
    } while (0)
            MED(total);
            MED(checks);
            MED(alloc);
            MED(copy);
            MED(s1);
            MED(utf8);
            MED(prefilter);
            MED(walk);
            MED(fre);
            MED(out_alloc);
            MED(header);
            MED(out_free);
#undef MED
            free(v);

            /* Faults, measured in a block of the same treatment: the paired
               loop interleaves, so it cannot attribute faults per call. */
            int64_t f0 = faults();
            for (int r = 0; r < reps; r++) {
                tape_outcome o;
                Phases p;
                diag_phases ph;
                one_call(d, &treats[ti], &stage_ret, &stage_cap, &out_ret,
                         &out_cap, &p, &o, &ph);
            }
            int64_t f1 = faults();

            int is_p = ti == T_P;
            int no_records = (treats[ti].abl & ABL_STAGE1_ONLY) ||
                             treats[ti].sink == SINK_COUNT;
            const char *agree =
                no_records ? "abl"
                : !d->have_expect ? "absent"
                : (count == d->expect_count && digest == d->expect_digest)
                      ? "yes"
                      : "NO";
#define N(f) ((double)med.f / ghz)
            printf("%s\t%zu\t%" PRIu64 "\t%s\t%d\t%.1f\t%.1f\t%.1f\t%.1f"
                   "\t%.1f\t%.1f\t%.1f\t%.1f\t%.1f\t%.1f\t%.1f\t%.1f\t%.4f"
                   "\t%" PRIu64 "\t0x%016" PRIx64 "\t%s"
                   "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
                   "\t%" PRIu64 "\t%.1f\n",
                   d->name, d->n, count, treats[ti].name, reps,
                   N(total), N(checks), N(alloc), N(copy), N(s1), N(utf8),
                   N(prefilter), N(walk), N(fre), N(out_alloc), N(header),
                   N(out_free),
                   (double)(f1 - f0) / reps, count, digest, agree,
                   stats.st_escapes,
                   is_p ? stats.st_strings : 0,
                   is_p ? stats.st_body_bytes : 0,
                   is_p ? stats.st_expanded : 0,
                   is_p ? stats.st_expanded_bytes : 0,
                   is_p ? (double)stats.rp_cycles / ghz : 0.0);
#undef N
        }
        fflush(stdout);
    }

    free(stage_ret);
    free(out_ret);
    for (int i = 0; i < nd; i++) free(docs[i].bytes);
    return 0;
}
