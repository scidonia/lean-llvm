/* s1par_main.c -- the stage-1-parallel probe's driver.

   One process loads a document list, warms every arm on every document, then
   times the arms in a round's order.  `check` compares each probe arm's
   records and outcome with the measured arm's before any timed row is
   printed; `time` emits one row per arm per repetition and leaves the ratios
   to `analyze.py`.

   The measured arm is `leanllvm_json_tape` from the committed
   `kernel/json/tape_native.c`; the probe arms are `s1par.c`'s.  Both are in
   one process, on one pinned CPU for the single-thread arms; the producer
   thread of `T` and `W` is pinned to a different physical core. */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE 1
#endif

#include "s1par.h"
#include "tape_native.h"

#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static double now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static void pin_cpu(int cpu) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    if (pthread_setaffinity_np(pthread_self(), sizeof set, &set) != 0) {
        fprintf(stderr, "s1par: cannot pin to cpu %d: %s\n", cpu,
                strerror(errno));
        exit(2);
    }
}

/* ------------------------------------------------------------- documents -- */

typedef struct {
    char *name;
    char *path;
    uint8_t *bytes;
    uint64_t n;
} Doc;

static uint8_t *read_file(const char *path, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    uint8_t *p;
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    rewind(f);
    p = (uint8_t *)malloc((size_t)sz + 1);
    if (!p) { fclose(f); return NULL; }
    if (sz && fread(p, 1, (size_t)sz, f) != (size_t)sz) {
        free(p);
        fclose(f);
        return NULL;
    }
    fclose(f);
    p[sz] = 0;
    *n = (uint64_t)sz;
    return p;
}

static int load_docs(const char *path, Doc **docs_out, int *ndocs_out) {
    FILE *f = fopen(path, "r");
    char line[4096];
    Doc *docs = NULL;
    int n = 0, cap = 0;

    if (!f) {
        fprintf(stderr, "s1par: cannot open document list %s: %s\n", path,
                strerror(errno));
        return -1;
    }
    while (fgets(line, sizeof line, f)) {
        char *tab = strchr(line, '\t');
        char *nl;
        Doc *d;
        if (!tab) continue;
        *tab = 0;
        nl = strchr(tab + 1, '\n');
        if (nl) *nl = 0;
        if (!line[0] || !tab[1]) continue;
        if (n == cap) {
            cap = cap ? cap * 2 : 32;
            docs = (Doc *)realloc(docs, (size_t)cap * sizeof *docs);
            if (!docs) { fclose(f); return -1; }
        }
        d = &docs[n];
        memset(d, 0, sizeof *d);
        d->name = strdup(line);
        d->path = strdup(tab + 1);
        d->bytes = read_file(d->path, &d->n);
        if (!d->bytes) {
            fprintf(stderr, "s1par: cannot read %s: %s\n", d->path,
                    strerror(errno));
            fclose(f);
            return -1;
        }
        n++;
    }
    fclose(f);
    *docs_out = docs;
    *ndocs_out = n;
    return 0;
}

/* ---------------------------------------------------------------- digest -- */

static uint64_t digest_mix(uint64_t h, uint64_t v) {
    int i;
    for (i = 0; i < 8; i++) {
        h ^= (uint8_t)(v >> (8 * i));
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t outcome_digest(const tape_outcome *o, const uint64_t *rec) {
    uint64_t h = 0xcbf29ce484222325ULL;
    uint64_t i;
    h = digest_mix(h, o->status);
    h = digest_mix(h, o->reason);
    h = digest_mix(h, o->found);
    h = digest_mix(h, o->lit);
    h = digest_mix(h, o->offset);
    h = digest_mix(h, o->count);
    if (o->status == TAPE_STATUS_OK)
        for (i = 0; i < o->count; i++) h = digest_mix(h, rec[i]);
    return h;
}

/* ------------------------------------------------------------------ arms -- */

static const char *arm_name(int arm) {
    switch (arm) {
    case 0: return "A";
    case S1PAR_S: return "S";
    case S1PAR_T: return "T";
    case S1PAR_W: return "W";
    case S1PAR_S1: return "S1";
    case S1PAR_E: return "E";
    case S1PAR_ES: return "D";
    default: return "?";
    }
}

static int arm_of(char c, int *arm) {
    switch (c) {
    case 'A': *arm = 0; return 1;
    case 'S': *arm = S1PAR_S; return 1;
    case 'T': *arm = S1PAR_T; return 1;
    case 'W': *arm = S1PAR_W; return 1;
    case '1': *arm = S1PAR_S1; return 1;
    case 'E': *arm = S1PAR_E; return 1;
    case 'D': *arm = S1PAR_ES; return 1;
    default: return 0;
    }
}

static uint64_t run_arm(int arm, const s1par_cfg *cfg, const Doc *d,
                        uint64_t *rec, uint64_t cap, tape_outcome *out) {
    if (arm == 0)
        return leanllvm_json_tape(d->bytes, d->n, 1048576, 128, 1048576, rec,
                                  cap, out);
    return s1par_run(arm, d->bytes, d->n, 1048576, 128, 1048576, rec, cap, out,
                     cfg);
}

/* ------------------------------------------------------------------ main -- */

int main(int argc, char **argv) {
    const char *docs_path = NULL;
    const char *mode = "time";
    const char *arms_s = "ASTW";
    const char *order = "ab";
    int reps = 21, round = 1;
    s1par_cfg cfg;
    Doc *docs = NULL;
    int ndocs = 0, i, a;
    int arms[8], narms = 0;
    uint64_t *rec[5];
    uint64_t cap = 0;

    memset(&cfg, 0, sizeof cfg);
    cfg.batch = 64;
    cfg.slots = 8;
    cfg.pcpu = 1;

    for (i = 1; i < argc; i++) {
        const char *s = argv[i];
        if (!strcmp(s, "--docs") && i + 1 < argc) docs_path = argv[++i];
        else if (!strcmp(s, "--mode") && i + 1 < argc) mode = argv[++i];
        else if (!strcmp(s, "--arms") && i + 1 < argc) arms_s = argv[++i];
        else if (!strcmp(s, "--order") && i + 1 < argc) order = argv[++i];
        else if (!strcmp(s, "--reps") && i + 1 < argc) reps = atoi(argv[++i]);
        else if (!strcmp(s, "--round") && i + 1 < argc) round = atoi(argv[++i]);
        else if (!strcmp(s, "--batch") && i + 1 < argc)
            cfg.batch = (uint64_t)strtoull(argv[++i], NULL, 10);
        else if (!strcmp(s, "--slots") && i + 1 < argc)
            cfg.slots = (uint64_t)strtoull(argv[++i], NULL, 10);
        else if (!strcmp(s, "--cpu") && i + 1 < argc)
            cfg.pcpu = -1, pin_cpu(atoi(argv[++i]));
        else if (!strcmp(s, "--pcpu") && i + 1 < argc) cfg.pcpu = atoi(argv[++i]);
        else {
            fprintf(stderr, "s1par: bad argument %s\n", s);
            return 2;
        }
    }

    if (!docs_path) {
        fprintf(stderr, "s1par: --docs is required\n");
        return 2;
    }
    if (cfg.batch == 0) cfg.batch = 64;
    if (load_docs(docs_path, &docs, &ndocs) != 0 || ndocs == 0) return 2;

    for (i = 0; arms_s[i]; i++) {
        int arm;
        if (!arm_of(arms_s[i], &arm)) {
            fprintf(stderr, "s1par: unknown arm %c\n", arms_s[i]);
            return 2;
        }
        arms[narms++] = arm;
    }

    for (i = 0; i < ndocs; i++)
        if (docs[i].n > cap) cap = docs[i].n;
    if (cap == 0) cap = 1;
    for (a = 0; a < 5; a++) {
        rec[a] = (uint64_t *)malloc((size_t)cap * sizeof(uint64_t));
        if (!rec[a]) {
            fprintf(stderr, "s1par: cannot allocate a record buffer\n");
            return 2;
        }
    }

    {
        char host[256] = "unknown";
        (void)gethostname(host, sizeof host - 1);
        printf("META host=%s mode=%s round=%d reps=%d batch=%" PRIu64
               " slots=%" PRIu64 " pcpu=%d order=%s docs=%d\n",
               host, mode, round, reps, cfg.batch, cfg.slots, cfg.pcpu, order,
               ndocs);
    }

    if (strchr(arms_s, 'W')) {
        if (s1par_warm_start(cfg.pcpu) != 0) {
            fprintf(stderr, "s1par: warm producer did not start\n");
            return 2;
        }
    }

    if (!strcmp(mode, "check")) {
        int bad = 0;
        for (i = 0; i < ndocs; i++) {
            const Doc *d = &docs[i];
            tape_outcome base, o;
            uint64_t hbase;
            run_arm(0, &cfg, d, rec[0], cap, &base);
            hbase = outcome_digest(&base, rec[0]);
            printf("CHECK doc=%s arm=A status=%" PRIu64 " reason=%" PRIu64
                   " offset=%" PRIu64 " count=%" PRIu64 " digest=%016" PRIx64
                   " agree=1\n",
                   d->name, base.status, base.reason, base.offset, base.count,
                   hbase);
            for (a = 0; a < narms; a++) {
                uint64_t h;
                int same;
                run_arm(arms[a], &cfg, d, rec[1], cap, &o);
                h = outcome_digest(&o, rec[1]);
                same = base.status == o.status && base.reason == o.reason &&
                       base.found == o.found && base.lit == o.lit &&
                       base.offset == o.offset && base.count == o.count &&
                       hbase == h &&
                       (base.status != TAPE_STATUS_OK ||
                        memcmp(rec[0], rec[1],
                               (size_t)base.count * sizeof(uint64_t)) == 0);
                if (!same) bad = 1;
                printf("CHECK doc=%s arm=%s status=%" PRIu64 " reason=%" PRIu64
                       " offset=%" PRIu64 " count=%" PRIu64
                       " digest=%016" PRIx64 " agree=%d\n",
                       d->name, arm_name(arms[a]), o.status, o.reason,
                       o.offset, o.count, h, same);
            }
        }
        s1par_warm_stop();
        return bad ? 1 : 0;
    }

    /* Warm every arm on every document before the timed rows. */
    for (i = 0; i < ndocs; i++) {
        for (a = 0; a < narms; a++) {
            tape_outcome o;
            run_arm(arms[a], &cfg, &docs[i], rec[a], cap, &o);
            run_arm(arms[a], &cfg, &docs[i], rec[a], cap, &o);
        }
    }

    for (i = 0; i < ndocs; i++) {
        const Doc *d = &docs[i];
        int rep;
        for (rep = 0; rep < reps; rep++) {
            int k, rev = !strcmp(order, "ba");
            for (k = 0; k < narms; k++) {
                int idx = rev ? narms - 1 - k : k;
                tape_outcome o;
                double t0, t1;
                uint64_t h;
                t0 = now_ns();
                run_arm(arms[idx], &cfg, d, rec[idx], cap, &o);
                t1 = now_ns();
                h = outcome_digest(&o, rec[idx]);
                printf("ROW round=%d doc=%s arm=%s ns=%.0f bytes=%" PRIu64
                       " status=%" PRIu64 " count=%" PRIu64
                       " digest=%016" PRIx64 "\n",
                       round, d->name, arm_name(arms[idx]), t1 - t0, d->n,
                       o.status, o.count, h);
            }
        }
    }

    s1par_warm_stop();
    for (a = 0; a < 5; a++) free(rec[a]);
    for (i = 0; i < ndocs; i++) {
        free(docs[i].name);
        free(docs[i].path);
        free(docs[i].bytes);
    }
    free(docs);
    return 0;
}
