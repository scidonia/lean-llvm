/* ll_simdjson_value.cc -- simdjson's delivery into the packed stream the Lean
   materialiser consumes.

   Both benchmark arms deliver one `LeanLLVM.JSON.Value`.  Our arm's producer
   already emits packed records (bits 0..3 kind, 4..33 start, 34..63 stop, the
   encoding `LeanLLVM.JSON.ParseNative` decodes).  This file emits the same
   records from simdjson's output, so the Lean side runs one materialiser for
   both arms and the difference between them is the parser and this walk.

   ## Why the ondemand API

   `Value.number` keeps the document's exact lexeme, and a `dom::element`
   number is an int64/uint64/double: the DOM has decoded it and the source text
   is gone (`{"a":1e3}` and `{"a":1000}` are the same element).  The ondemand API
   retains the token in the input, and `raw_json_token()` / `key_raw_json_token()`
   return it (with quotes and escapes for a string/key, and trailing spaces,
   which are trimmed here).  A span into the padded copy is the same span into
   the caller's bytes, because the padded copy's first `len` bytes are a copy of
   them.  So no payload is copied into a side buffer: the Lean materialiser
   reads string bodies and number lexemes out of the caller's input, applying
   the same decoder (`scanCharsEnd`) on both arms.

   ## The stream

   Records are emitted in document order in the native tape's token
   vocabulary: `[` 0, `]` 1, `{` 2, `}` 3, `,` 4, `:` 5, null 6, true 7,
   false 8, number 9, string 10.  A key is a string record followed by a colon
   record, exactly as the native tape classes it.

   The returned object is

       [0..8)    status | err << 8
       [8..16)   offset (0 on success; UINT64_MAX on a refusal)
       [16..24)  record count N
       [24..32)  0 (no side arena: spans index the caller's input)
       [32..)    N little-endian records

   and its size is `32 + 8*N`.  The header is the same shape
   `StructuralArmB` decodes for the summary adapter.

   ## Reuse

   One retained ondemand parser, one retained padded input buffer and one
   retained record vector, all grown to the process high-water mark.  Every
   call copies the caller's bytes into the padded buffer and parses them; no
   document's result is carried across calls.  A fresh result `ByteArray` is
   allocated per call and owned by the caller.
*/
#include "ll_simdjson_summary.h"

#include "simdjson.h"

#include <lean/lean.h>

#include <cstring>
#include <memory>
#include <optional>
#include <string_view>
#include <vector>

namespace {

using namespace simdjson;

struct State {
  std::optional<ondemand::parser> parser;
  std::unique_ptr<char[]> padded;
  size_t capacity = 0;
  std::vector<uint64_t> records;
};

State &state() {
  static State s;
  return s;
}

uint32_t status_of(error_code e) {
  return (e == DEPTH_ERROR)                       ? LL_SIMDJSON_DEPTH_EXCEEDED
         : (e == CAPACITY || e == MEMALLOC || e == OUT_OF_CAPACITY)
             ? LL_SIMDJSON_OUT_OF_CAPACITY
             : LL_SIMDJSON_INVALID;
}

struct Emit {
  const char *base = nullptr;
  size_t len = 0;
  std::vector<uint64_t> &records;
  uint32_t status = LL_SIMDJSON_OK;
  uint32_t error = 0;

  explicit Emit(std::vector<uint64_t> &r) : records(r) {}

  void fail(error_code e) {
    status = status_of(e);
    error = (uint32_t)e;
  }

  /* Pack one record the way `ParseNative` reads it. */
  void rec(uint32_t kind, uint64_t start, uint64_t stop) {
    records.push_back((uint64_t)kind | (start << 4) | (stop << 34));
  }

  /* The span of a raw token, after the trailing spaces `raw_json_token`
     includes.  A pointer outside the caller's bytes is an adapter fault. */
  bool span(std::string_view sv, uint64_t &start, uint64_t &stop) {
    const char *p = sv.data();
    if (p < base || p > base + len) return false;
    size_t off = (size_t)(p - base);
    size_t n = sv.size();
    if (off + n > len) n = len - off;
    while (n > 0) {
      const char c = sv[n - 1];
      if (c == ' ' || c == '\t' || c == '\n' || c == '\r')
        --n;
      else
        break;
    }
    if (n == 0) return false;
    start = (uint64_t)off;
    stop = start + n;
    return true;
  }

  bool walk(ondemand::value &v, uint32_t depth);
};

bool Emit::walk(ondemand::value &v, uint32_t depth) {
  if (depth == 0) {
    status = LL_SIMDJSON_DEPTH_EXCEEDED;
    return false;
  }
  auto t = v.type();
  if (t.error()) {
    fail(t.error());
    return false;
  }
  switch (t.value()) {
  case ondemand::json_type::number: {
    const std::string_view raw = v.raw_json_token();
    uint64_t s = 0, z = 0;
    if (!span(raw, s, z)) {
      status = LL_SIMDJSON_INVALID;
      return false;
    }
    rec(9, s, z);
    return true;
  }
  case ondemand::json_type::string: {
    const std::string_view raw = v.raw_json_token();
    uint64_t s = 0, z = 0;
    if (!span(raw, s, z)) {
      status = LL_SIMDJSON_INVALID;
      return false;
    }
    rec(10, s, z);
    return true;
  }
  case ondemand::json_type::boolean: {
    const std::string_view raw = v.raw_json_token();
    rec(!raw.empty() && raw[0] == 't' ? 7 : 8, 0, 0);
    return true;
  }
  case ondemand::json_type::null: {
    rec(6, 0, 0);
    return true;
  }
  case ondemand::json_type::array: {
    auto a = v.get_array();
    if (a.error()) {
      fail(a.error());
      return false;
    }
    rec(0, 0, 0);
    bool first = true;
    for (auto child_result : a.value()) {
      if (child_result.error()) {
        fail(child_result.error());
        return false;
      }
      ondemand::value child = child_result.value();
      if (!first) rec(4, 0, 0);
      first = false;
      if (!walk(child, depth - 1)) return false;
    }
    rec(1, 0, 0);
    return true;
  }
  case ondemand::json_type::object: {
    auto o = v.get_object();
    if (o.error()) {
      fail(o.error());
      return false;
    }
    rec(2, 0, 0);
    bool first = true;
    for (auto f : o.value()) {
      if (f.error()) {
        fail(f.error());
        return false;
      }
      if (!first) rec(4, 0, 0);
      first = false;
      const std::string_view key = f.key_raw_json_token();
      uint64_t ks = 0, kz = 0;
      if (!span(key, ks, kz)) {
        status = LL_SIMDJSON_INVALID;
        return false;
      }
      rec(10, ks, kz);
      rec(5, 0, 0);
      ondemand::value child = f.value();
      if (!walk(child, depth - 1)) return false;
    }
    rec(3, 0, 0);
    return true;
  }
  default:
    break;
  }
  status = LL_SIMDJSON_INVALID;
  return false;
}

/* Stage the caller's bytes in the retained padded buffer and create the
   ondemand document. */
uint32_t prepare(const uint8_t *bytes, size_t len, uint32_t *error) {
  *error = 0;
  if (len > LL_SIMDJSON_MAX_INPUT) return LL_SIMDJSON_INPUT_TOO_LONG;
  if (len >= 3 && bytes[0] == 0xEF && bytes[1] == 0xBB && bytes[2] == 0xBF) {
    *error = (uint32_t)TAPE_ERROR;
    return LL_SIMDJSON_INVALID;
  }

  State &s = state();
  if (!s.parser) {
    s.parser.emplace(LL_SIMDJSON_MAX_INPUT + SIMDJSON_PADDING);
  }
  const size_t needed = len + SIMDJSON_PADDING;
  if (s.capacity < needed) {
    std::unique_ptr<char[]> fresh(new (std::nothrow) char[needed]);
    if (!fresh) return LL_SIMDJSON_OUT_OF_CAPACITY;
    s.padded = std::move(fresh);
    s.capacity = needed;
  }
  if (len) std::memcpy(s.padded.get(), bytes, len);
  std::memset(s.padded.get() + len, 0, SIMDJSON_PADDING);
  return LL_SIMDJSON_OK;
}

lean_obj_res result_object(uint32_t status, uint32_t error, uint64_t offset,
                           uint64_t count) {
  lean_object *out = lean_alloc_sarray(1, 32, 32);
  uint64_t *w = reinterpret_cast<uint64_t *>(lean_sarray_cptr(out));
  w[0] = (uint64_t)status | ((uint64_t)error << 8);
  w[1] = offset;
  w[2] = count;
  w[3] = 0;
  return out;
}

} // namespace

extern "C" LEAN_EXPORT lean_obj_res
leanllvm_json_simdjson_stream(b_lean_obj_arg input) {
  const size_t n = lean_sarray_size(input);
  const uint8_t *data = lean_sarray_cptr(input);

  uint32_t error = 0;
  uint32_t status = prepare(data, n, &error);
  if (status != LL_SIMDJSON_OK) return result_object(status, error, UINT64_MAX, 0);

  State &s = state();
  const size_t needed = n + SIMDJSON_PADDING;
  const padded_string_view view(s.padded.get(), n, needed);
  auto doc = s.parser->iterate(view);
  if (auto e = doc.error()) {
    return result_object(status_of(e), (uint32_t)e, UINT64_MAX, 0);
  }

  s.records.clear();
  Emit emit(s.records);
  emit.base = s.padded.get();
  emit.len = n;
  auto root = doc.value().get_value();
  if (root.error()) {
    return result_object(status_of(root.error()), (uint32_t)root.error(),
                         UINT64_MAX, 0);
  }
  if (!emit.walk(root.value(), LL_SIMDJSON_MAX_DEPTH)) {
    return result_object(emit.status, emit.error, UINT64_MAX, 0);
  }

  const size_t count = s.records.size();
  const size_t total = 32 + 8 * count;
  lean_object *out = lean_alloc_sarray(1, total, total);
  uint64_t *w = reinterpret_cast<uint64_t *>(lean_sarray_cptr(out));
  w[0] = (uint64_t)LL_SIMDJSON_OK;
  w[1] = 0;
  w[2] = (uint64_t)count;
  w[3] = 0;
  if (count) std::memcpy(w + 4, s.records.data(), 8 * count);
  return out;
}

/* The iterator alone: stage 1, no traversal.  Word 2 is the input length, a
   value the timed loop consumes; the row is labelled `iterate` and is not a
   parse comparison. */
extern "C" LEAN_EXPORT lean_obj_res
leanllvm_json_simdjson_iterate(b_lean_obj_arg input) {
  const size_t n = lean_sarray_size(input);
  const uint8_t *data = lean_sarray_cptr(input);

  uint32_t error = 0;
  uint32_t status = prepare(data, n, &error);
  if (status != LL_SIMDJSON_OK) return result_object(status, error, UINT64_MAX, 0);

  State &s = state();
  const size_t needed = n + SIMDJSON_PADDING;
  const padded_string_view view(s.padded.get(), n, needed);
  auto doc = s.parser->iterate(view);
  if (auto e = doc.error()) {
    return result_object(status_of(e), (uint32_t)e, UINT64_MAX, 0);
  }
  return result_object(LL_SIMDJSON_OK, 0, 0, (uint64_t)n);
}

extern "C" void ll_simdjson_value_release(void) {
  State &s = state();
  s.parser.reset();
  s.padded.reset();
  s.capacity = 0;
  s.records.clear();
}
