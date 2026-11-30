/* tape_delivery.h -- the delivery producer's number-lexeme check.

   The delivery walk emits a number's source span and validates its grammar in
   the same pass that finds the span, so the lexeme is checked once in the
   whole delivery call.  The grammar is `numLexB`'s (`Scan.lean`):
   `[ minus ] int [ frac ] [ exp ]` over the whole span, where `int` is `0` or a
   non-zero digit followed by digits, `frac` is `.` and one or more digits, and
   `exp` is `e`/`E`, an optional sign, one or more digits.

   The lexeme's first sixteen bytes are classified in one SSE2 step: the digit
   set becomes a 16-bit bitmap, and the integer and fraction runs are counted
   from it with `ctz`, so a run costs no branch per byte.  A lexeme longer than
   sixteen bytes, or one the caller cannot promise sixteen readable bytes for,
   takes the scalar form.  The walk calls this on its padded window, so the
   load is always inside the caller's allocation. */
#ifndef LEANLLVM_KERNEL_JSON_TAPE_DELIVERY_H
#define LEANLLVM_KERNEL_JSON_TAPE_DELIVERY_H

#include <stdint.h>
#if defined(__SSE2__)
#include <emmintrin.h>
#endif

static inline int tape_is_digit(uint8_t c) {
    return (uint8_t)(c - '0') < 10;
}

/* The scalar grammar, used for a lexeme longer than the bitmap covers. */
static inline int tape_num_ok_scalar(const uint8_t *p, uint64_t n) {
    uint64_t i = 0, j;
    if (n == 0) return 0;
    if (p[0] == '-') {
        if (++i == n) return 0;
    }
    if (!tape_is_digit(p[i])) return 0;
    j = i;
    do {
        j++;
    } while (j < n && tape_is_digit(p[j]));
    if (p[i] == '0' && j > i + 1) return 0;
    i = j;
    if (i < n && p[i] == '.') {
        i++;
        if (i == n || !tape_is_digit(p[i])) return 0;
        do {
            i++;
        } while (i < n && tape_is_digit(p[i]));
    }
    if (i < n && (p[i] | 0x20) == 'e') {
        i++;
        if (i < n && (p[i] == '+' || p[i] == '-')) i++;
        if (i == n || !tape_is_digit(p[i])) return 0;
        do {
            i++;
        } while (i < n && tape_is_digit(p[i]));
    }
    return i == n;
}

#if defined(__SSE2__)
/* The end of the digit run at `i`, bounded by `n`: the count of consecutive
   digit bytes in the bitmap `d` from `i`. */
static inline uint32_t tape_digit_run(uint32_t d, uint32_t n, uint32_t i) {
    uint32_t low = (i == 0) ? 0xFFFFFFFFu : ~((1u << i) - 1u);
    uint32_t m = (n >= 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);
    uint32_t z = (~d) & m & low;
    return z ? (uint32_t)__builtin_ctz(z) - i : n - i;
}

/* The grammar over `p[0 .. n)`, with at least sixteen readable bytes at `p`
   and `n <= 16`. */
static inline int tape_num_ok16(const uint8_t *p, uint64_t n) {
    __m128i v = _mm_loadu_si128((const __m128i *)(const void *)p);
    __m128i d = _mm_and_si128(_mm_cmpgt_epi8(v, _mm_set1_epi8(0x2F)),
                              _mm_cmplt_epi8(v, _mm_set1_epi8(0x3A)));
    uint32_t nb = (uint32_t)n;
    uint32_t dm = (uint32_t)_mm_movemask_epi8(d) &
                  ((n >= 16) ? 0xFFFFu : ((1u << nb) - 1u));
    uint32_t i = 0;
    uint32_t k;
    if (n == 0) return 0;
    if (p[0] == '-') {
        i = 1;
        if (nb == 1) return 0;
    }
    if (!((dm >> i) & 1u)) return 0;
    k = tape_digit_run(dm, nb, i);
    if (p[i] == '0' && k != 1) return 0;
    i += k;
    if (i < nb && p[i] == '.') {
        i++;
        if (!((dm >> i) & 1u)) return 0;
        i += tape_digit_run(dm, nb, i);
    }
    if (i < nb && (p[i] | 0x20) == 'e') {
        i++;
        if (i < nb && (p[i] == '+' || p[i] == '-')) i++;
        if (i >= nb || !((dm >> i) & 1u)) return 0;
        i += tape_digit_run(dm, nb, i);
    }
    return i == nb;
}

static inline int tape_num_ok(const uint8_t *p, uint64_t n) {
    if (n == 0 || n > 16) return tape_num_ok_scalar(p, n);
    return tape_num_ok16(p, n);
}
#else
/* A target without SSE2 takes the scalar grammar for every lexeme. */
static inline int tape_num_ok(const uint8_t *p, uint64_t n) {
    return tape_num_ok_scalar(p, n);
}
#endif

#endif /* LEANLLVM_KERNEL_JSON_TAPE_DELIVERY_H */
