/* c_helpers.c -- the C primitives the Zig walk calls.
 *
 * The Zig walk is a transcription of `tape_flat_walk.c`'s walk, not of the
 * helpers it borrows.  This translation unit includes `stage2.c` with its entry
 * renamed, exactly as `tape_flat_walk.c` does, so the certified expander
 * (`s2_string_body` -> `leanllvm_json_escape_expand`), the gap recovery that
 * reuses `num_fast_el1` and `lit_check`, and the body/source scans are the
 * shipped text rather than a second copy.
 *
 * Only primitive arguments cross the boundary: no `OdCur`, `Err` or `OdTok`
 * object is visible to Zig, and each wrapper builds and destroys its own.
 * `llzig_string_body` is called by the Zig walk with `base = win` and `p` the
 * body's first source byte, matching `walk_body`'s `c.b = win` call base, so the
 * expander's `pos0 = p - c.b` is the body's document offset.
 */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "../tape_bodyscan.h"

/* The stage-2 entry is renamed so the inclusion does not collide with the
   standalone `stage2.o`; the shipped walk translation units use the same
   mechanism. */
#define leanllvm_json_stage2 leanllvm_json_stage2_zigshim
#include "../stage2.c"
#undef leanllvm_json_stage2

/* The Zig walk's stack bound. */
_Static_assert(MAXD == 520, "Zig stack bound");

/* The escape list's cursor advanced to this body.  Returns the form
   `s2_string_body` returns: 0 refused (with `*err_off` the refusal offset), 1
   the body is its own source span, 2 the body was decoded into `dst`, whose
   decoded length is `*outn`. */
int llzig_string_body(const uint8_t *base, uint64_t n, const uint8_t *p,
                      uint64_t len, uint8_t *dst, uint64_t *outn,
                      const uint32_t *xp, uint64_t *xj, uint64_t nxp,
                      uint64_t *err_off) {
    OdCur c;
    Err e;
    size_t on = 0;
    int form;

    memset(&c, 0, sizeof c);
    memset(&e, 0, sizeof e);
    e.ok = 1;
    e.msg = "ok";
    c.b = base;
    c.n = n;
    c.e = &e;

    form = s2_string_body(&c, p, len, dst, &on, xp, xj, nxp, NULL, NULL);
    *outn = (uint64_t)on;
    *err_off = e.off;
    return form;
}

/* The committed walk's gap recovery over a scalar that ended at `pos`: it
   re-checks the scalar's first-whitespace extent with the number and literal
   grammars and reports the first byte of a second token in the gap.  `*has_err`
   says whether it set an offset; when it did not, the caller keeps the offset
   it had already chosen. */
void llzig_gap_recover(const uint8_t *b, uint64_t n, const uint32_t *ix,
                       uint64_t nix, uint64_t k, uint64_t pos, int *has_err,
                       uint64_t *err_off) {
    OdCur c;
    OdTok t;
    Err e;

    memset(&c, 0, sizeof c);
    memset(&t, 0, sizeof t);
    memset(&e, 0, sizeof e);
    e.ok = 1;
    e.msg = "ok";
    c.b = b;
    c.n = n;
    c.ix = ix;
    c.nix = nix;
    c.k = k;
    c.e = &e;
    t.pos = pos;
    t.end = pos;
    t.gap = 1;

    od_gap_recover(&c, &t);
    *has_err = e.ok ? 0 : 1;
    *err_off = e.off;
}

/* `tw_body_scan` with its two `size_t` outputs as words. */
unsigned llzig_body_scan(const uint8_t *p, uint64_t n, uint64_t *nc,
                         uint64_t *sur) {
    size_t c = 0, s = 0;
    unsigned r = tw_body_scan(p, (size_t)n, &c, &s);
    *nc = (uint64_t)c;
    *sur = (uint64_t)s;
    return r;
}

/* `tw_source_offset`: the source byte that produced decoded byte `d`. */
uint64_t llzig_source_offset(const uint8_t *b, uint64_t quote, uint64_t close,
                             uint64_t d) {
    return tw_source_offset(b, quote, close, (size_t)d);
}
