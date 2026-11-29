/* diag_phases.h -- TSC brackets and the ablation switches for the phase probe.

   This header belongs to `probes/bench/phase-diag/`, not to the kernel: the
   measured units are untouched, and the probe compiles the measured entry's
   `kernel/json/` sources unmodified beside an instrumented copy of the entry.

   `diag_tsc` is a serialising read: `lfence; rdtscp; lfence` bounds the
   timestamp so a bracket cannot be reordered across the phase it marks.  A
   call carries eleven of them; the bare treatment (`leanllvm_json_tape_bare`,
   the unmodified entry under a renamed symbol) measures the same call with
   none, so the brackets' cost is reported as the difference. */
#ifndef DIAG_PHASES_H
#define DIAG_PHASES_H

#include <stddef.h>
#include <stdint.h>

#if defined(__x86_64__)
#include <x86intrin.h>
static inline uint64_t diag_tsc(void) {
    unsigned aux;
    _mm_lfence();
    uint64_t t = __rdtscp(&aux);
    _mm_lfence();
    return t;
}
#else
#error "the phase probe reads rdtscp and is x86-64 only"
#endif

/* Ablations.  Each removes one phase's work from the call; the phase's cost is
   the difference against the treatment that keeps it.  The sink is selected
   once per call (a vtable, not a per-token branch), so no treatment pays for
   another's check. */
#define ABL_COUNT_SINK  1u /* emit no records, scan no gaps or spans */
#define ABL_NO_NONCHAR  2u /* skip the decoded-body noncharacter policy */
#define ABL_NO_ESCAPE   8u /* build no escape list in stage 1 */
#define ABL_STAGE1_ONLY 16u /* return after stage 1 (no UTF-8, no walk) */
#define ABL_STATS       32u /* count string work and replay the expander */

typedef struct {
    uint64_t start;         /* entry */
    uint64_t after_checks;  /* length, byte-order mark, capacity arithmetic */
    uint64_t after_alloc;   /* the staging arena: malloc, or the retained one */
    uint64_t after_copy;    /* zero the padding, copy the document */
    uint64_t after_s1;      /* the block loop: masks, entry stream, escape list */
    uint64_t after_utf8;    /* the UTF-8 block scan and the tail check */
    uint64_t after_walk;    /* the walk, string expansion, and the record sink */
    uint64_t after_free;    /* free of the staging arena, or the no-op */
    uint64_t end;
    /* ABL_STATS only, from the sink: string bodies delivered, their body
       bytes in the source, how many were decoded into the scratch, and how
       many bytes that produced. */
    uint64_t st_strings, st_body_bytes, st_expanded, st_expanded_bytes;
    uint64_t st_escapes; /* the escape list's entry count */
    /* ABL_STATS only: the expander replayed over this call's own records. */
    uint64_t rp_cycles;
} diag_phases;

#endif /* DIAG_PHASES_H */
