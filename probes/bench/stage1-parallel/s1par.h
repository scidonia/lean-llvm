/* s1par.h -- the stage-1-parallel probe's arms.  The measured arm is
   `leanllvm_json_tape`; these are the probe's own producers. */

#ifndef S1PAR_H
#define S1PAR_H

#include <stdint.h>

#include "tape_native.h"

enum {
    S1PAR_S  = 1, /* staged, one thread: batched producer then walk */
    S1PAR_T  = 2, /* producer thread per call, bounded batch ring */
    S1PAR_W  = 3, /* one producer thread for the process, per-call handoff */
    S1PAR_S1 = 4, /* stage 1 alone, UTF-8 included, no walk */
    S1PAR_E  = 5, /* producer thread per call, entry-word batches */
    S1PAR_ES = 6  /* staged entry-word batches, one thread */
};

typedef struct {
    uint64_t batch; /* 64-byte blocks per batch */
    uint64_t slots; /* ring capacity, in batches */
    int pcpu;       /* the producer's CPU, or -1 to leave affinity alone */
} s1par_cfg;

uint64_t s1par_run(int arm, const uint8_t *data, uint64_t n,
                   uint64_t max_input, uint64_t max_depth, uint64_t max_tokens,
                   uint64_t *rec, uint64_t cap, tape_outcome *out,
                   const s1par_cfg *cfg);

int s1par_warm_start(int pcpu);
void s1par_warm_stop(void);

#endif /* S1PAR_H */
