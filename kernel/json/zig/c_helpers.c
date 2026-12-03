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
#include "../tape_sink.h"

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

/* The validate-only body validator: a transcription of `tape_flat_walk.c`'s
   `flat_validate_body` at `FLAT_BODYVAL_TABLE=1`, which is the scored lane's
   configuration.  The tape carries the source span, not a decoded body, so a
   body needs the expander's verdict only: the escape list names every byte
   that is not an ordinary body byte, and those entries are visited while the
   rest are skipped without copying.  The reason, the refusal offset and the
   list cursor's advance are the C walk's. */

/* One load per digit instead of three range tests: an invalid digit is 0xFF,
   and the OR of four valid nibbles is at most 0x0F. */
static const uint8_t llzig_hexv[256] = {
    [0 ... 255] = 0xFF,
    ['0'] = 0, ['1'] = 1, ['2'] = 2, ['3'] = 3, ['4'] = 4,
    ['5'] = 5, ['6'] = 6, ['7'] = 7, ['8'] = 8, ['9'] = 9,
    ['a'] = 10, ['b'] = 11, ['c'] = 12, ['d'] = 13, ['e'] = 14, ['f'] = 15,
    ['A'] = 10, ['B'] = 11, ['C'] = 12, ['D'] = 13, ['E'] = 14, ['F'] = 15,
};
/* The eight one-character escapes, by the escaped byte. */
static const uint8_t llzig_simplev[256] = {
    [0 ... 255] = 0,
    ['"'] = 1, ['\\'] = 1, ['/'] = 1, ['b'] = 1,
    ['f'] = 1, ['n'] = 1, ['r'] = 1, ['t'] = 1,
};

static int llzig_hex4(const uint8_t *q, uint32_t *out) {
    uint32_t a = llzig_hexv[q[0]], b = llzig_hexv[q[1]];
    uint32_t c = llzig_hexv[q[2]], d = llzig_hexv[q[3]];
    if ((a | b | c | d) > 15) return 0;
    *out = (a << 12) | (b << 8) | (c << 4) | d;
    return 1;
}

/* Returns 1 valid, 0 invalid.  `*xj` advances exactly as `flat_validate_body`
   advances it, including the extra increment that skips a joined surrogate
   pair's second list entry. */
int llzig_validate_body(const uint8_t *win, uint32_t quote, uint32_t close,
                        const uint32_t *xp, uint64_t *xj, uint64_t nxp,
                        int *reason, uint64_t *off) {
    const uint8_t *p = win + (uint64_t)quote + 1;
    const uint64_t len = (uint64_t)close - (uint64_t)quote - 1;
    uint64_t k = *xj;
    const uint64_t pos0 = (uint64_t)quote + 1;
    const uint64_t endp = pos0 + len;

    while (k < nxp) {
        uint64_t q = (uint64_t)xp[k];
        if (q >= endp) break;
        k++;
        {
            uint64_t b = q - pos0;
            if (p[b] < 0x20) {
                *reason = LOADS_REASON_CONTROL_CHARACTER;
                *off = q;
                *xj = k;
                return 0;
            }
            if (p[b] != '\\' || b + 1 >= len) {
                *reason = LOADS_REASON_BAD_ESCAPE;
                *off = q;
                *xj = k;
                return 0;
            }
            {
                unsigned c1 = p[b + 1];
                int simple = llzig_simplev[c1] != 0;
                if (simple) continue;
                if (c1 != 'u' || b + 6 > len) {
                    *reason = LOADS_REASON_BAD_ESCAPE;
                    *off = q;
                    *xj = k;
                    return 0;
                }
                {
                    uint32_t cp;
                    if (!llzig_hex4(p + b + 2, &cp)) {
                        *reason = LOADS_REASON_BAD_ESCAPE;
                        *off = q;
                        *xj = k;
                        return 0;
                    }
                    if (cp >= 0xD800u && cp <= 0xDBFFu) {
                        int joined = 0;
                        if (b + 12 <= len && p[b + 6] == '\\' &&
                            p[b + 7] == 'u') {
                            uint32_t lo;
                            if (llzig_hex4(p + b + 8, &lo) &&
                                lo >= 0xDC00u && lo <= 0xDFFFu) {
                                cp = 0x10000u + ((cp - 0xD800u) << 10) +
                                     (lo - 0xDC00u);
                                joined = 1;
                                k += 1;   /* the pair's second list entry */
                            }
                        }
                        if (!joined) {
                            *reason = LOADS_REASON_UNPAIRED_SURROGATE;
                            *off = q;
                            *xj = k;
                            return 0;
                        }
                    } else if (cp >= 0xDC00u && cp <= 0xDFFFu) {
                        *reason = LOADS_REASON_UNPAIRED_SURROGATE;
                        *off = q;
                        *xj = k;
                        return 0;
                    }
                    if ((cp >= 0xFDD0u && cp <= 0xFDEFu) ||
                        (cp & 0xFFFFu) == 0xFFFEu ||
                        (cp & 0xFFFFu) == 0xFFFFu) {
                        *reason = LOADS_REASON_NONCHARACTER;
                        *off = q;
                        *xj = k;
                        return 0;
                    }
                }
            }
        }
    }
    *xj = k;
    return 1;
}

