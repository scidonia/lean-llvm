/* tape_bodyscan.h -- the string-body policy scans, shared by the walk and the
   sink.

   `Scan.lean` refuses a document whose keys or string values contain a
   noncharacter: U+FDD0..U+FDEF and every U+nFFFE/U+nFFFF.  A noncharacter's
   UTF-8 encoding starts with a byte at or above 0xEF, and a lone surrogate's
   with 0xED; no continuation byte is that large, so one unsigned compare per
   byte finds every candidate and a body without one is skipped in 32-byte
   steps.  The check therefore costs a comparison per 32 bytes rather than a
   decode per byte, on the bytes the caller already hands over.

   `tw_body_scan` reports both policies in one pass because the walk applies
   the surrogate check to every decoded body already; the noncharacter check
   reads the same bytes, so it is folded into that pass instead of run again.
   Offsets are body-relative byte indices; a returned `TW_BODY_*` bit says what
   was found.  A decoded body is valid UTF-8 apart from the surrogate the
   expander may encode, so a byte at or above 0xED is always a lead byte.

   RFC 3629's lead ranges are `C2..DF` (two bytes), `E0..EF` (three, with `ED`
   restricted to `80..9F` in its second byte for a scalar) and `F0..F4` (four).
   The candidate filter admits `ED..FF`, so the switch below names only the
   ranges that can reach it: `ED` is the surrogate check, `EE..EF` the
   three-byte noncharacter check, `F0..F4` the four-byte one, and `F5..FF` — not
   a lead — steps one byte to stay total.

   Both candidate finders are the same predicate.  The 32-byte loop and the
   `TW_BODY_VECTOR_TAIL` partial block find the first byte at or above `0xED`;
   the scalar tail advances one byte at a time until it does.  A three-byte lead
   `E0..EC` is below the filter, so it is stepped over (its lead and its
   continuation bytes are all below `0xED`), and a lead `ED..EF` is found and
   advanced by exactly three bytes; `F0..F4` by four.  With
   `TW_BODY_VECTOR_TAIL=1` a partial block with no candidate breaks the scan,
   which is sound for the same reason: no byte below `0xED` starts a
   noncharacter or a surrogate encoding.

   The four-byte arm also tests its value for a surrogate.  A UTF-8-gated body
   cannot reach that test: RFC 3629's four-byte forms encode only U+10000 and
   above.  The body's code-point reading also admits overlong forms, where a
   four-byte lead can spell `U+D800..DFFF`, so the test is reachable in the
   reading the refinement is stated over and is kept rather than dropped.

   Reading `EE` as the four-byte branch's lead is the defect this switch fixes:
   it consumed the next character's first byte, so a clean `U+E3FF` body was
   refused and a `U+FFFE` body was accepted. */

#ifndef LEANLLVM_KERNEL_JSON_TAPE_BODYSCAN_H
#define LEANLLVM_KERNEL_JSON_TAPE_BODYSCAN_H

#include <stddef.h>
#include <stdint.h>

#include <immintrin.h>

/* The candidate filter: bytes >= 0xED.  `min(v, 0xED) == 0xED` exactly for
   those, and a signed byte comparison cannot express it. */
static inline uint32_t tw_ge_ed_mask(__m256i v) {
    __m256i k = _mm256_set1_epi8((char)0xED);
    return (uint32_t)_mm256_movemask_epi8(
        _mm256_cmpeq_epi8(_mm256_min_epu8(v, k), k));
}

/* True if any byte of `p[0..n)` is 0xB7 or 0xBF.  Every noncharacter's UTF-8
   encoding holds one of the two (U+FDD0..FDEF the first, U+nFFFE/U+nFFFF the
   second), so a document that fails this test has no noncharacter in any body
   it delivers as source and the sink can skip the policy for every body of
   that document.  The test is deliberately weaker than the lead-byte test:
   ordinary text is full of lead bytes from 0xEF up, but a byte 0xB7 or 0xBF
   that is not part of a noncharacter is rare. */
static inline int tw_has_nonchar_byte(const uint8_t *p, uint64_t n) {
    uint64_t i = 0;
    __m256i kb7 = _mm256_set1_epi8((char)0xB7);
    __m256i kbf = _mm256_set1_epi8((char)0xBF);
    while (i + 32 <= n) {
        __m256i v = _mm256_loadu_si256((const __m256i *)(p + i));
        uint32_t m = (uint32_t)_mm256_movemask_epi8(
            _mm256_or_si256(_mm256_cmpeq_epi8(v, kb7),
                            _mm256_cmpeq_epi8(v, kbf)));
        if (m) return 1;
        i += 32;
    }
    while (i < n) {
        if (p[i] == 0xB7 || p[i] == 0xBF) return 1;
        i++;
    }
    return 0;
}

#define TW_BODY_NONCHARACTER 1u
#define TW_BODY_SURROGATE    2u

/* Diagnostic/optimisation switch for the arm that scans decoded bodies: a
   body shorter than 32 bytes is the common case, and the scalar tail below
   costs a branch per byte.  With this set, the last partial block is one
   masked vector load instead.  The caller guarantees 31 readable bytes past
   the body (the padded window for a source span, the arena's slack for a
   decoded one), and the default keeps the certified text unchanged. */
#ifndef TW_BODY_VECTOR_TAIL
#define TW_BODY_VECTOR_TAIL 0
#endif

/* One pass over a body for both policies.  `*nc` is the first noncharacter's
   lead byte and `*sur` the first surrogate's, when the corresponding bit is
   set.  A surrogate ends the scan because it is the decisive refusal wherever
   it sits; a noncharacter before it is still reported with it. */
static inline unsigned tw_body_scan(const uint8_t *p, size_t n, size_t *nc,
                                    size_t *sur) {
    unsigned found = 0;
    size_t i = 0;
    *sur = (size_t)-1;
    *nc = 0;
    while (i < n) {
        while (i + 32 <= n) {
            __m256i v = _mm256_loadu_si256((const __m256i *)(p + i));
            uint32_t m = tw_ge_ed_mask(v);
            if (m) { i += (size_t)__builtin_ctz(m); goto candidate; }
            i += 32;
        }
#if TW_BODY_VECTOR_TAIL
        if (i < n) {
            __m256i v = _mm256_loadu_si256((const __m256i *)(p + i));
            uint32_t m = tw_ge_ed_mask(v);
            unsigned rem = (unsigned)(n - i);
            if (rem < 32) m &= (1u << rem) - 1u;
            if (m) {
                i += (size_t)__builtin_ctz(m);
                goto candidate;
            }
        }
        break;
#else
        while (i < n && p[i] < 0xED) i++;
        if (i >= n) break;
#endif
candidate:
        {
            uint8_t c = p[i];
            if (c == 0xED) {
                if (i + 1 < n && p[i + 1] >= 0xA0 && p[i + 1] <= 0xBF) {
                    *sur = i;
                    return found | TW_BODY_SURROGATE;
                }
                i += 3;
            } else if (c < 0xF0) {
                /* 0xEE..0xEF: a three-byte lead. */
                if (i + 2 < n) {
                    uint32_t cp = ((uint32_t)(c & 0x0F) << 12) |
                                  ((uint32_t)(p[i + 1] & 0x3F) << 6) |
                                  (uint32_t)(p[i + 2] & 0x3F);
                    if ((cp >= 0xFDD0 && cp <= 0xFDEF) ||
                        (cp & 0xFFFE) == 0xFFFE) {
                        if (!(found & TW_BODY_NONCHARACTER)) {
                            *nc = i;
                            found |= TW_BODY_NONCHARACTER;
                        }
                    }
                }
                i += 3;
            } else if (c < 0xF5) {
                /* 0xF0..0xF4: a four-byte lead. */
                if (i + 3 < n) {
                    uint32_t cp = ((uint32_t)(c & 0x07) << 18) |
                                  ((uint32_t)(p[i + 1] & 0x3F) << 12) |
                                  ((uint32_t)(p[i + 2] & 0x3F) << 6) |
                                  (uint32_t)(p[i + 3] & 0x3F);
                    if (cp >= 0xD800 && cp <= 0xDFFF) {
                        *sur = i;
                        return found | TW_BODY_SURROGATE;
                    }
                    if ((cp >= 0xFDD0 && cp <= 0xFDEF) ||
                        (cp & 0xFFFE) == 0xFFFE) {
                        if (!(found & TW_BODY_NONCHARACTER)) {
                            *nc = i;
                            found |= TW_BODY_NONCHARACTER;
                        }
                    }
                }
                i += 4;
            } else {
                /* 0xF5..0xFF is not a UTF-8 lead; a validated body never holds
                   one, and a one-byte step keeps the loop total. */
                i += 1;
            }
        }
    }
    return found;
}

/* The four hex digits of a `\uXXXX` escape, which the expander has already
   validated. */
static inline uint32_t tw_hex4(const uint8_t *q) {
    uint32_t v = 0;
    int i;
    for (i = 0; i < 4; i++) {
        uint8_t c = q[i];
        v <<= 4;
        if (c >= '0' && c <= '9') v |= (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f') v |= (uint32_t)(c - 'a' + 10);
        else v |= (uint32_t)(c - 'A' + 10);
    }
    return v;
}

/* The source byte that produced the decoded byte `d` of the body
   `b[quote+1, close)`.  A decoded body is the source's raw bytes and one to
   four bytes per escape, so the source walk keeps the decoded cursor in step
   and stops on the sequence holding `d`.  A refusal is the only caller, so the
   second pass over the body costs a parse that already failed. */
static inline uint64_t tw_source_offset(const uint8_t *b, uint64_t quote,
                                        uint64_t close, size_t d) {
    uint64_t s = quote + 1;
    size_t dec = 0;
    while (s < close) {
        if (b[s] != '\\') {
            if (dec == d) return s;
            dec++;
            s++;
            continue;
        }
        if (s + 5 < close && b[s + 1] == 'u') {
            uint32_t cp = tw_hex4(b + s + 2);
            unsigned width;
            if (cp >= 0xD800 && cp <= 0xDBFF && s + 11 < close &&
                b[s + 6] == '\\' && b[s + 7] == 'u')
                width = 4;
            else if (cp < 0x80) width = 1;
            else if (cp < 0x800) width = 2;
            else width = 3;
            if (dec <= d && d < (size_t)(dec + width)) return s;
            dec += width;
            s += (width == 4) ? 12 : 6;
            continue;
        }
        if (dec == d) return s;
        dec++;
        s += 2;
    }
    return quote + 1;
}

#endif /* LEANLLVM_KERNEL_JSON_TAPE_BODYSCAN_H */
