/* deliver_check.c -- is today's delivery tape yesterday's delivery tape?

   The delivery walk was changed in two places (a direct record for a body the
   escape list does not name, and a vector tail for the decoded-body policy
   scan).  Neither may change anything a caller can observe, so this checker
   runs the delivery entry built from the base walk text and the entry built
   from the changed text on the same bytes and compares the outcome words, the
   record count, every record word, the arena length and the arena bytes.

   Modes:
     deliver_check file...          compare each file
     deliver_check -fuzz N SEED F   compare N mutations of F

   Build beside the delivery archive (see deliver_check.sh). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tape_deliver.h"

extern uint64_t leanllvm_json_tape_deliver_base(
    const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
    uint64_t, uint8_t *, uint64_t, uint64_t *, tape_outcome *);

#define MAX_INPUT  (1ULL << 20)
#define MAX_DEPTH  128ULL
#define MAX_TOKENS (1ULL << 20)

typedef struct {
    uint64_t *rec;
    uint8_t *arena;
    uint64_t arena_used;
    tape_outcome o;
} Run;

static int which;   /* 0 both, 1 base only, 2 new only */

static int run(Run *r, const uint8_t *d, uint64_t n, int base) {
    uint64_t cap = (n ? 4 * n : 8) + 64;
    uint64_t acap = n + 128;
    r->rec = (uint64_t *)calloc((size_t)cap, sizeof(uint64_t));
    r->arena = (uint8_t *)calloc((size_t)(acap ? acap : 1), 1);
    r->arena_used = 0;
    if (!r->rec || !r->arena) {
        fprintf(stderr, "deliver_check: out of memory\n");
        exit(2);
    }
    memset(&r->o, 0, sizeof r->o);
    if (base)
        leanllvm_json_tape_deliver_base(d, n, MAX_INPUT, MAX_DEPTH, MAX_TOKENS,
                                        r->rec, cap, r->arena, acap,
                                        &r->arena_used, &r->o);
    else
        leanllvm_json_tape_deliver(d, n, MAX_INPUT, MAX_DEPTH, MAX_TOKENS,
                                   r->rec, cap, r->arena, acap,
                                   &r->arena_used, &r->o);
    return 0;
}

static void free_run(Run *r) {
    free(r->rec);
    free(r->arena);
}

static int compare(const uint8_t *d, uint64_t n, const char *what) {
    Run a, b;
    uint8_t *copy_a = (uint8_t *)malloc((size_t)n + 32);
    uint8_t *copy_b = (uint8_t *)malloc((size_t)n + 32);
    int bad = 0;
    if (!copy_a || !copy_b) {
        fprintf(stderr, "deliver_check: out of memory\n");
        exit(2);
    }
    memcpy(copy_a, d, (size_t)n);
    memset(copy_a + n, 0, 32);
    memcpy(copy_b, d, (size_t)n);
    memset(copy_b + n, 0, 32);
    run(&a, copy_a, n, 1);
    run(&b, copy_b, n, 0);
    if (a.o.status != b.o.status || a.o.reason != b.o.reason ||
        a.o.found != b.o.found || a.o.lit != b.o.lit ||
        a.o.offset != b.o.offset) {
        printf("DIFF %s n=%llu outcome base=%llu/%llu/%llu/%llu/%llu "
               "new=%llu/%llu/%llu/%llu/%llu\n",
               what, (unsigned long long)n,
               (unsigned long long)a.o.status, (unsigned long long)a.o.reason,
               (unsigned long long)a.o.found, (unsigned long long)a.o.lit,
               (unsigned long long)a.o.offset,
               (unsigned long long)b.o.status, (unsigned long long)b.o.reason,
               (unsigned long long)b.o.found, (unsigned long long)b.o.lit,
               (unsigned long long)b.o.offset);
        bad = 1;
        goto out;
    }
    if (a.o.count != b.o.count) {
        printf("DIFF %s count base=%llu new=%llu\n", what,
               (unsigned long long)a.o.count, (unsigned long long)b.o.count);
        bad = 1;
        goto out;
    }
    if (a.o.status == TAPE_STATUS_OK) {
        uint64_t i;
        for (i = 0; i < a.o.count; i++) {
            if (a.rec[i] != b.rec[i]) {
                printf("DIFF %s record %llu base=%016llx new=%016llx\n",
                       what, (unsigned long long)i,
                       (unsigned long long)a.rec[i],
                       (unsigned long long)b.rec[i]);
                bad = 1;
                goto out;
            }
        }
    }
    if (a.arena_used != b.arena_used) {
        printf("DIFF %s arena_used base=%llu new=%llu\n", what,
               (unsigned long long)a.arena_used,
               (unsigned long long)b.arena_used);
        bad = 1;
        goto out;
    }
    if (a.arena_used && memcmp(a.arena, b.arena, (size_t)a.arena_used)) {
        printf("DIFF %s arena bytes differ (n=%llu)\n", what,
               (unsigned long long)n);
        bad = 1;
    }
out:
    free_run(&a);
    free_run(&b);
    free(copy_a);
    free(copy_b);
    return bad;
}

static uint64_t rng_state;

static uint64_t rng(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}

static const uint8_t alphabet[] =
    "{}[],:\"\\ \t\n\r0123456789.-+eEtrufalsn\x00\x01\x1f\x7f\x80\xc3\xa9\xf0\xed\xef\xb7\xbf";

static int fuzz(uint64_t count, uint64_t seed, const uint8_t *base,
                uint64_t n, const char *name) {
    uint8_t *buf = (uint8_t *)malloc((size_t)n + 16);
    uint64_t i;
    int bad = 0;
    if (!buf) return 2;
    rng_state = seed ? seed : 1;
    for (i = 0; i < count; i++) {
        uint64_t m = n, ops, j;
        memcpy(buf, base, (size_t)n);
        ops = 1 + rng() % 4;
        for (j = 0; j < ops; j++) {
            uint64_t pick = rng() % 5;
            uint64_t at = m ? rng() % m : 0;
            uint8_t ch = alphabet[rng() % (sizeof alphabet - 1)];
            if (pick == 0 && m) {
                buf[at] = ch;
            } else if (pick == 1 && m) {
                memmove(buf + at, buf + at + 1, (size_t)(m - at - 1));
                m--;
            } else if (pick == 2 && m < n + 1) {
                memmove(buf + at + 1, buf + at, (size_t)(m - at));
                buf[at] = ch;
                m++;
            } else if (pick == 3 && m) {
                uint64_t len = 1 + rng() % (m - at);
                memset(buf + at, alphabet[rng() % (sizeof alphabet - 1)],
                       (size_t)len);
            } else if (pick == 4) {
                m = m ? rng() % (m + 1) : 0;
            }
        }
        if (which == 1) {
            Run r; run(&r, buf, m, 1); free_run(&r); continue;
        }
        if (which == 2) {
            Run r; run(&r, buf, m, 0); free_run(&r); continue;
        }
        if (compare(buf, m, name)) {
            FILE *df = fopen("deliver_check_diff.bin", "wb");
            if (df) {
                fwrite(buf, 1, (size_t)m, df);
                fclose(df);
            }
            printf("  (mutation %llu of %s, seed %llu, %llu bytes)\n",
                   (unsigned long long)i, name, (unsigned long long)seed,
                   (unsigned long long)m);
            bad = 1;
            break;
        }
    }
    free(buf);
    return bad;
}

static uint8_t *slurp(const char *path, uint64_t *n) {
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
    *n = (uint64_t)sz;
    return b;
}

int main(int argc, char **argv) {
    int bad = 0;
    if (argc >= 5 && strcmp(argv[1], "-fuzz") == 0) {
        if (argc >= 6 && strcmp(argv[5], "base") == 0) which = 1;
        if (argc >= 6 && strcmp(argv[5], "new") == 0) which = 2;
        uint64_t count = strtoull(argv[2], NULL, 10);
        uint64_t seed = strtoull(argv[3], NULL, 10);
        uint64_t n;
        uint8_t *b = slurp(argv[4], &n);
        if (!b) {
            fprintf(stderr, "deliver_check: cannot read %s\n", argv[4]);
            return 2;
        }
        bad = fuzz(count, seed, b, n, argv[4]);
        free(b);
        printf("fuzz %llu mutations of %s seed %llu: %s\n",
               (unsigned long long)count, argv[4],
               (unsigned long long)seed, bad ? "DIFF" : "equal");
        return bad;
    }
    if (argc < 2) {
        fprintf(stderr, "usage: deliver_check file... | -fuzz N SEED file\n");
        return 2;
    }
    for (int i = 1; i < argc; i++) {
        uint64_t n;
        uint8_t *b = slurp(argv[i], &n);
        if (!b) {
            fprintf(stderr, "deliver_check: cannot read %s\n", argv[i]);
            return 2;
        }
        if (compare(b, n, argv[i])) bad = 1;
        free(b);
    }
    printf("compared %d files: %s\n", argc - 1, bad ? "DIFF" : "equal");
    return bad;
}
