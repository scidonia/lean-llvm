/* mask_skip.c -- the C body of `leanllvm_json_mask_skip`, the release's
 * whitespace skip over the parser's carrier.
 *
 * The Lean declaration is `LeanLLVM.JSON.maskSkipNative`; its pure body is the
 * proved mask kernel's `maskSkip`, and the `@[extern]` attribute makes the
 * compiled build call this function instead.  The operation is therefore the
 * parser's own skip at every call site, with the reference semantics
 * `skipFrom` as the Lean-side law.
 *
 * ## What it computes
 *
 * `skipFrom bs i` is the index of the first non-whitespace byte at or after
 * `i`, or the input's length.  This adapter computes the same function with the
 * stage-1 mask unit: while a full sixty-four-byte block is readable, the unit
 * classifies it and `out.ws` names the block's whitespace lanes; the first
 * clear lane `z` is the run's end (`i + z`), an all-set word advances one
 * block, and the sub-block tail takes the same four-byte rule as `IsSpaceB`.
 * A cursor at the end or on a non-whitespace byte returns immediately, so no
 * block is classified for a run of zero length.
 *
 * ## The ABI assumptions
 *
 * * `bs` is the Lean runtime's byte array: a `lean_sarray_object` with
 *   element size one.  The adapter reads it through the runtime's own C API
 *   (`lean_sarray_size`, `lean_sarray_cptr`) and never writes it.
 * * The input is immutable for the duration of the call: the parser holds the
 *   caller's `Bytes` and the kernel only loads from it.
 * * A block is only read when `i + 64 <= size`, and the unit uses
 *   `_mm256_loadu_si256`, so no alignment is assumed beyond the type's.
 * * The carrier's size is below `2^63 - 1` (Lean's small-`Nat` boundary); a
 *   boxed index is larger than any carrier, so it is past the end and is
 *   returned unchanged, which is `skipFrom`'s past-end result.
 * * The stage-1 unit's tables are compile-time constants; the whitespace word
 *   is carry-free, so the three carry words are zero.
 *
 * ## The counters: certification build only
 *
 * The release object defines no counter state and no increment.  Two Lean tasks
 * may call the parser concurrently (the runtime's task pool), and a plain store
 * to a process-global word is a data race; making it atomic would put a locked
 * instruction on every skip, which is the operation a shipping build is meant to
 * make cheaper.  The counters are an instrument, not part of the operation, so
 * the release object compiles them out entirely: `leanllvm_json_mask_skip` is a
 * pure scan and the linked unit holds no mutable C state.
 *
 * `LEANLLVM_MASK_SKIP_COUNTERS` compiles them in, and only the certification
 * executable (`leanllvm-json-public-native-bench`) links that object; the
 * timing executable links the release one.  In the counted build the three
 * words are `_Thread_local`, so even it cannot race if it is ever linked into
 * concurrent code.  The collection protocol is therefore: a read observes the
 * calling thread's counts, and the certification instrument parses and reads on
 * one thread.  A count taken on another thread is zero by construction, not
 * evidence about the skip.  `kernel_blocks` counts calls to
 * `leanllvm_json_s1_masks`, which is the evidence that an eligible input's skip
 * ran the native kernel rather than the scalar fallback.
 *
 * `leanllvm_json_mask_stats` and `leanllvm_json_mask_counters` are defined in
 * both objects, so the symbol set a linked executable carries does not depend on
 * the flag.  In the release object the reader answers zero and the presence word
 * answers zero; `leanllvm_json_mask_counters` is how a caller distinguishes "no
 * counts because none were compiled in" from "the skip ran zero times".
 *
 * ## The object it is linked with
 *
 * `kernel/json/s1_block.c` at the measured line
 * (`-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
 * -falign-functions=64`).  Its `leanllvm_json_s1_masks` body is the unit
 * `JsonS1MasksIR` pins and `s1_masks_refines` relates to `specSpace64` at
 * `%o + 24`, the slot this adapter reads as `out.ws`.
 */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

/* The stage-1 unit's ABI, restated here rather than included, so a changed
 * header cannot make this adapter agree with itself. */
typedef struct { uint64_t esc_open, esc_ppar, im_carry; } s1_carry;
typedef struct {
  uint64_t quote, delim, in_string, ws, backslash, ctl;
} s1_masks;

extern void leanllvm_json_s1_masks(const uint8_t *p, s1_carry *carry,
                                   s1_masks *out);

#ifdef LEANLLVM_MASK_SKIP_COUNTERS
/* Per-thread, so the counted build is race-free as well; see the file comment
 * for the collection protocol. */
static _Thread_local uint64_t skip_entries;
static _Thread_local uint64_t kernel_blocks;
static _Thread_local uint64_t scalar_entries;

static inline void count_entry(void) { skip_entries++; }
static inline void count_block(void) { kernel_blocks++; }
static inline void count_scalar(void) { scalar_entries++; }
#else
static inline void count_entry(void) {}
static inline void count_block(void) {}
static inline void count_scalar(void) {}
#endif

/* `LeanLLVM.JSON.IsSpaceB`: space, tab, line feed, carriage return. */
static inline int is_space(uint8_t b) {
  return b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D;
}

/* The reference tail: the same rule `skipFrom`'s index scan applies. */
static size_t scalar_tail(const uint8_t *p, size_t n, size_t i) {
  while (i < n && is_space(p[i])) i++;
  return i;
}

LEAN_EXPORT lean_obj_res leanllvm_json_mask_skip(lean_obj_arg bs,
                                                 lean_obj_arg i) {
  count_entry();
  size_t n = lean_sarray_size(bs);

  /* A boxed `Nat` is beyond the small-`Nat` boundary, hence beyond any
   * carrier's size; `skipFrom` returns such an index unchanged. */
  if (!lean_is_scalar(i)) {
    count_scalar();
    lean_dec(bs);
    return i;
  }

  size_t idx = lean_unbox(i);
  if (idx >= n || !is_space(lean_sarray_cptr(bs)[idx])) {
    /* At the end or on a non-whitespace byte: the run is empty. */
    count_scalar();
    lean_dec(bs);
    lean_dec(i);
    return lean_uint64_to_nat((uint64_t)idx);
  }

  const uint8_t *p = lean_sarray_cptr(bs);
  while (idx + 64 <= n) {
    s1_carry carry = {0, 0, 0};
    s1_masks out;
    memset(&out, 0, sizeof out);
    leanllvm_json_s1_masks(p + idx, &carry, &out);
    count_block();
    /* The word's set lanes are the block's whitespace bytes; the first clear
     * lane is the run's end.  An all-set word has none. */
    uint64_t w = out.ws;
    size_t z = (w == UINT64_MAX) ? 64 : (size_t)__builtin_ctzll(~w);
    if (z < 64) {
      idx += z;
      goto done;
    }
    idx += 64;
    if (idx >= n || !is_space(p[idx])) goto done;
  }
  idx = scalar_tail(p, n, idx);

done:
  lean_dec(bs);
  lean_dec(i);
  return lean_uint64_to_nat((uint64_t)idx);
}

/* The counter words: 0 entries, 1 executed 64-byte blocks, 2 entries that
 * returned without a kernel block.  An `IO` result rather than a pure value,
 * so the compiler cannot fold a later read into the first.  Defined in both
 * builds; the release object answers zero. */
LEAN_EXPORT lean_obj_res leanllvm_json_mask_stats(uint64_t which) {
  uint64_t v = 0;
#ifdef LEANLLVM_MASK_SKIP_COUNTERS
  switch (which) {
  case 0: v = skip_entries; break;
  case 1: v = kernel_blocks; break;
  case 2: v = scalar_entries; break;
  default: break;
  }
#else
  (void)which;
#endif
  return lean_io_result_mk_ok(lean_uint64_to_nat(v));
}

/* 1 when this object carries the counters, 0 when it is the release adapter.
 * The reader above cannot make that distinction: zero is both "counters
 * compiled out" and "the skip never ran".  This word is the difference, and it
 * is what the certification gate asserts on each linked executable. */
LEAN_EXPORT lean_obj_res leanllvm_json_mask_counters(void) {
#ifdef LEANLLVM_MASK_SKIP_COUNTERS
  uint64_t present = 1;
#else
  uint64_t present = 0;
#endif
  return lean_io_result_mk_ok(lean_uint64_to_nat(present));
}
