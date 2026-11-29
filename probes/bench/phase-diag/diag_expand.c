/* diag_expand.c -- the string expander replayed over one document's bodies.

   `walk_body` calls `s2_string_body` (from `stage2.c`, which `tape_walk.c`
   includes) once per key and per string value, in document order, advancing
   one escape-list cursor.  This unit replays exactly that sequence over the
   records a call already wrote: same window, same escape list, same scratch,
   same order, one fresh cursor.  The result is the expander's own cost on the
   document, measured without a second copy of the walk and without a branch
   per body inside the measured walk.

   It is not a subtraction from the walk.  The replay lacks the walk's
   per-body bookkeeping (the span save/restore, the token count, the sink
   call), so `REC.walk - replay` attributes those bookkeeping costs to the
   walk's remaining core, and the report labels that inference. */
#include "tape_sink.h"

#include "diag_phases.h"

#define leanllvm_json_stage2 leanllvm_json_stage2_replay
#include "stage2.c"
#undef leanllvm_json_stage2

/* `rec[0..count)` are the packed records, `win[0..n)` the padded window the
   walk read, `xp[0..nxp)` the stage-1 escape list, and `scratch` at least the
   walk's scratch size.  Returns the replay's TSC cycles; the counters are the
   bodies visited, their source bytes, those decoded, and the decoded bytes. */
uint64_t diag_expand_replay(const uint64_t *rec, uint64_t count,
                            const uint8_t *win, uint64_t n,
                            const uint32_t *xp, uint64_t nxp,
                            uint8_t *scratch, uint64_t scratch_cap,
                            uint64_t *out_bodies, uint64_t *out_bytes,
                            uint64_t *out_expanded,
                            uint64_t *out_expanded_bytes) {
    OdCur c;
    Err e;
    uint64_t xj = 0, bodies = 0, bytes = 0, expanded = 0, expbytes = 0;
    uint64_t t0, t1;

    memset(&c, 0, sizeof c);
    memset(&e, 0, sizeof e);
    c.b = win;
    c.n = n;
    c.e = &e;
    e.ok = 1;

    t0 = diag_tsc();
    for (uint64_t i = 0; i < count; i++) {
        uint64_t kind = rec[i] & 0xF;
        uint64_t start, stop, body, len;
        size_t outn = 0;
        int form;
        if (kind != 10) continue;
        start = (rec[i] >> 4) & 0x3FFFFFFFULL;
        stop = (rec[i] >> 34) & 0x3FFFFFFFULL;
        if (stop < start + 2) continue;
        body = start + 1;
        len = stop - start - 2;
        if (len + 64 > scratch_cap) continue;
        form = s2_string_body(&c, win + body, len, scratch, &outn, xp, &xj,
                              nxp, NULL, NULL);
        bodies++;
        bytes += len;
        if (form == 2) {
            expanded++;
            expbytes += outn;
        }
    }
    t1 = diag_tsc();

    *out_bodies = bodies;
    *out_bytes = bytes;
    *out_expanded = expanded;
    *out_expanded_bytes = expbytes;
    return t1 - t0;
}
