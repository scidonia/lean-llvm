/* structural_ptr.c -- the no-reuse observable for the structural benchmark.

   `leanllvm_bench_bytearray_addr` returns the data address of a `ByteArray`.
   The native entry allocates a fresh packed tape per call; simdjson's adapter
   must return a fresh 32-byte result object per call.  Two consecutive calls on
   identical bytes that returned the same address would have reused a previous
   parse result, which the harness treats as a failure rather than a fast row.

   This file is bench-only: it is compiled into the two instrument executables,
   not into the parser, and it adds nothing to either timed body. */
#include <lean/lean.h>

LEAN_EXPORT size_t leanllvm_bench_bytearray_addr(b_lean_obj_arg b) {
    return (size_t)lean_sarray_cptr(b);
}
