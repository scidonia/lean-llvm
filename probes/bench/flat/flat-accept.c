/* flat-accept.c -- the flat producer's accept/refuse differential.

   The fast path replaces the walk's per-event end-of-stream test with a byte
   sentinel, so an invalid document can be refused with a different reason and
   offset than the committed walk.  Acceptance must not change: the Lean entry
   replays the reference parser on any refusal, so a refusal's constructor is
   the reference's; a document the committed producer accepts must be accepted
   here with the same records, and one it refuses must be refused.

   Usage: flat-accept FILE...
   Prints one ACCEPT_OK line per document, or DIFF lines and a summary. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tape_native.h"

uint64_t leanllvm_json_tape(const uint8_t *data, uint64_t n,
                            uint64_t max_input, uint64_t max_depth,
                            uint64_t max_tokens, uint64_t *rec, uint64_t cap,
                            tape_outcome *out);
uint64_t leanllvm_json_tape_flat(const uint8_t *data, uint64_t n,
                                 uint64_t max_input, uint64_t max_depth,
                                 uint64_t max_tokens, uint64_t *rec,
                                 uint64_t cap, tape_outcome *out);
uint64_t leanllvm_json_tape_flat_v(const uint8_t *data, uint64_t n,
                                   uint64_t max_input, uint64_t max_depth,
                                   uint64_t max_tokens, uint64_t *rec,
                                   uint64_t cap, tape_outcome *out);

static int load(const char *path, uint8_t **data, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    if (!f) { perror(path); return 0; }
    if (fseek(f, 0, SEEK_END) != 0) { perror(path); fclose(f); return 0; }
    sz = ftell(f);
    if (sz < 0) { perror(path); fclose(f); return 0; }
    rewind(f);
    *n = (uint64_t)sz;
    *data = malloc(*n ? (size_t)*n : 1);
    if (!*data) { fclose(f); return 0; }
    if (*n && fread(*data, 1, (size_t)*n, f) != (size_t)*n) {
        fprintf(stderr, "%s: short read\n", path);
        fclose(f);
        return 0;
    }
    fclose(f);
    return 1;
}

/* The delegation path: the flat entry must hand a call outside its fast-path
   preconditions to the committed entry and return that call's outcome and
   records unchanged. */
static int same_outcome(const tape_outcome *x, const tape_outcome *y,
                        const uint64_t *rx, const uint64_t *ry) {
    if (x->status != y->status || x->reason != y->reason ||
        x->found != y->found || x->lit != y->lit || x->offset != y->offset ||
        x->count != y->count)
        return 0;
    if (x->status == TAPE_STATUS_OK && x->count &&
        memcmp(rx, ry, (size_t)x->count * sizeof(uint64_t)) != 0)
        return 0;
    return 1;
}

int main(int argc, char **argv) {
    int total = 0, bad = 0, word_diff = 0, limit_diff = 0, status_diff = 0;
    int accept_diff = 0, use_v = 0, del_checks = 0, del_diff = 0;
    if (argc > 1 && strcmp(argv[1], "--v") == 0) { use_v = 1; argv++; argc--; }
    for (int i = 1; i < argc; i++) {
        uint8_t *data;
        uint64_t n;
        uint64_t *ra, *rf;
        tape_outcome oa, of;
        if (!load(argv[i], &data, &n)) { bad++; continue; }
        ra = malloc((size_t)(n ? n : 1) * sizeof(uint64_t));
        rf = malloc((size_t)(n ? n : 1) * sizeof(uint64_t));
        if (!ra || !rf) { free(data); free(ra); free(rf); return 2; }
        leanllvm_json_tape(data, n, 1048576u, 128u, 1048576u, ra, n, &oa);
        if (use_v)
            leanllvm_json_tape_flat_v(data, n, 1048576u, 128u, 1048576u, rf, n,
                                      &of);
        else
            leanllvm_json_tape_flat(data, n, 1048576u, 128u, 1048576u, rf, n,
                                    &of);
        total++;
        if (oa.status != of.status) {
            printf("DIFF %s status a=%llu f=%llu aoff=%llu foff=%llu\n",
                   argv[i], (unsigned long long)oa.status,
                   (unsigned long long)of.status,
                   (unsigned long long)oa.offset, (unsigned long long)of.offset);
            status_diff++;
            bad++;
            if ((oa.status == TAPE_STATUS_OK) !=
                (of.status == TAPE_STATUS_OK))
                accept_diff++;
        } else if (oa.status == TAPE_STATUS_OK) {
            if (oa.count != of.count ||
                memcmp(ra, rf, (size_t)oa.count * sizeof(uint64_t)) != 0) {
                printf("DIFF %s records a=%llu f=%llu\n", argv[i],
                       (unsigned long long)oa.count,
                       (unsigned long long)of.count);
                bad++;
            } else {
                printf("ACCEPT_OK %s count=%llu\n", argv[i],
                       (unsigned long long)oa.count);
            }
        } else {
            printf("REFUSE_OK %s a=%llu/%llu f=%llu/%llu\n", argv[i],
                   (unsigned long long)oa.status,
                   (unsigned long long)oa.reason,
                   (unsigned long long)of.status,
                   (unsigned long long)of.reason);
            if (oa.reason != of.reason || oa.offset != of.offset) word_diff++;
            if ((oa.status == TAPE_STATUS_DEPTH_EXCEEDED) !=
                (of.status == TAPE_STATUS_DEPTH_EXCEEDED)) limit_diff++;
        }
        /* Outside the fast path: cap < n, then max_tokens < n.  Both calls
           must be the committed entry's, word for word. */
        if (n > 0) {
            uint64_t *rd = malloc((size_t)n * sizeof(uint64_t));
            uint64_t *re = malloc((size_t)n * sizeof(uint64_t));
            tape_outcome od, oe;
            if (!rd || !re) { free(data); free(ra); free(rf); free(rd); free(re); return 2; }

            leanllvm_json_tape(data, n, 1048576u, 128u, 1048576u, ra, n - 1, &oa);
            if (use_v)
                leanllvm_json_tape_flat_v(data, n, 1048576u, 128u, 1048576u, rd,
                                          n - 1, &od);
            else
                leanllvm_json_tape_flat(data, n, 1048576u, 128u, 1048576u, rd,
                                        n - 1, &od);
            del_checks++;
            if (!same_outcome(&oa, &od, ra, rd)) {
                printf("DIFF %s delegate-cap a=%llu/%llu f=%llu/%llu\n", argv[i],
                       (unsigned long long)oa.status,
                       (unsigned long long)oa.count,
                       (unsigned long long)od.status,
                       (unsigned long long)od.count);
                del_diff++;
            }

            leanllvm_json_tape(data, n, 1048576u, 128u, n - 1, ra, n, &oa);
            if (use_v)
                leanllvm_json_tape_flat_v(data, n, 1048576u, 128u, n - 1, re, n,
                                          &oe);
            else
                leanllvm_json_tape_flat(data, n, 1048576u, 128u, n - 1, re, n,
                                        &oe);
            del_checks++;
            if (!same_outcome(&oa, &oe, ra, re)) {
                printf("DIFF %s delegate-tokens a=%llu/%llu f=%llu/%llu\n",
                       argv[i], (unsigned long long)oa.status,
                       (unsigned long long)oa.count,
                       (unsigned long long)oe.status,
                       (unsigned long long)oe.count);
                del_diff++;
            }
            free(rd);
            free(re);
        }
        free(data);
        free(ra);
        free(rf);
    }
    printf("ACCEPT entry=%s total=%d diff=%d accept_diff=%d status_diff=%d "
           "refusal_word_diff=%d limit_diff=%d delegate_checks=%d "
           "delegate_diff=%d\n",
           use_v ? "V" : "F", total, bad, accept_diff, status_diff, word_diff,
           limit_diff, del_checks, del_diff);
    if (del_diff) return 1;
    return bad ? 1 : 0;
}
