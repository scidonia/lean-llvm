/* ll_simdjson_lean.cc -- the single Lean-facing call.

   One borrowed input `ByteArray` in, one fresh 32-byte `ByteArray` out, the
   shape `StructuralArmB.lean` decodes:

     bytes  0..7    status | error << 8
     bytes  8..15   offset (0 on success; UINT64_MAX on a refusal, no offset)
     bytes 16..23   event count (summary) or tape bytes (parse-only)
     bytes 24..31   digest (summary) or 0 (parse-only)

   The input is borrowed (`@& ByteArray`), so it is never released here; the
   caller keeps it.  The returned object is fresh and owned by the caller.  The
   parser and padded buffer are the adapter's, in `ll_simdjson_summary.cc`.

   Build (with the adapter already compiled, on a host that has Lean):

     leanc -c ll_simdjson_lean.cc -I "$SIMDJSON_DEV/include" \
           -o ll_simdjson_lean.o

   The pair executable links this object, the adapter object, and libsimdjson.
*/
#include <lean/lean.h>

#include "ll_simdjson_summary.h"

namespace {

lean_obj_res result_object(uint32_t status, uint32_t error, uint64_t offset,
                           uint64_t count_or_bytes, uint64_t digest) {
  lean_object *out = lean_alloc_sarray(1, 32, 32);
  uint64_t *w = reinterpret_cast<uint64_t *>(lean_sarray_cptr(out));
  w[0] = (uint64_t)status | ((uint64_t)error << 8);
  w[1] = offset;
  w[2] = count_or_bytes;
  w[3] = digest;
  return out;
}

} // namespace

extern "C" LEAN_EXPORT lean_obj_res
leanllvm_json_simdjson_summary(b_lean_obj_arg input) {
  const size_t n = lean_sarray_size(input);
  const uint8_t *data = lean_sarray_cptr(input);

  uint64_t count = 0, digest = 0, offset = 0;
  uint32_t error = 0;
  const uint32_t status =
      ll_simdjson_summary(data, n, &count, &digest, &error, &offset);
  return result_object(status, error, offset, count, digest);
}

extern "C" LEAN_EXPORT lean_obj_res
leanllvm_json_simdjson_parse_only(b_lean_obj_arg input) {
  const size_t n = lean_sarray_size(input);
  const uint8_t *data = lean_sarray_cptr(input);

  uint64_t tape_bytes = 0, offset = 0;
  uint32_t error = 0;
  const uint32_t status =
      ll_simdjson_parse_only(data, n, &tape_bytes, &error, &offset);
  return result_object(status, error, offset, tape_bytes, 0);
}
