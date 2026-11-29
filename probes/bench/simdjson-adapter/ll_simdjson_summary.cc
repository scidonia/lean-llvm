/* ll_simdjson_summary.cc -- simdjson 5.0.5's structural summary.

   The contract, tag table and reuse policy are in `ll_simdjson_summary.h`.
   This file is the whole adapter: one retained parser and one retained padded
   input buffer, the copy into it, `dom::parser::parse`, and a full walk of the
   resulting DOM that emits the agreed tags.

   The walk fetches every string value (and reads every member key) so that the
   DOM's string handling is paid inside the call rather than left to a later
   consumer; the fetched bytes are not folded into the digest, only counted into
   a sink that the compiler may not drop.  Numbers are validated by `parse`;
   `number_as_string` keeps a big integer a number tag instead of a
   `BIGINT_ERROR`.  Threads are off: the gate pins one core. */

#include "ll_simdjson_summary.h"

#include "simdjson.h"

#include <cstring>
#include <memory>
#include <optional>
#include <string_view>

namespace {

static_assert(simdjson::SIMDJSON_VERSION_MAJOR == 5 &&
                  simdjson::SIMDJSON_VERSION_MINOR == 0 &&
                  simdjson::SIMDJSON_VERSION_REVISION == 5,
              "the adapter is written against simdjson 5.0.5");

struct State {
  std::optional<simdjson::dom::parser> parser;
  std::unique_ptr<char[]> padded;
  size_t capacity = 0;
  uint64_t sink = 0;
};

State &state() {
  static State s;
  return s;
}

void release_state(State &s) {
  s.parser.reset();
  s.padded.reset();
  s.capacity = 0;
  s.sink = 0;
}

struct Summary {
  uint64_t digest = LL_SIMDJSON_FNV_SEED;
  uint64_t count = 0;
  uint32_t status = LL_SIMDJSON_OK;
  uint32_t error = 0;
  uint64_t sink = 0;

  void tag(uint8_t t) {
    digest = (digest ^ (uint64_t)t) * LL_SIMDJSON_FNV_PRIME;
    ++count;
  }

  uint32_t fail(simdjson::error_code e) {
    status = (e == simdjson::DEPTH_ERROR)             ? LL_SIMDJSON_DEPTH_EXCEEDED
             : (e == simdjson::CAPACITY ||
                e == simdjson::MEMALLOC ||
                e == simdjson::OUT_OF_CAPACITY)       ? LL_SIMDJSON_OUT_OF_CAPACITY
                                                      : LL_SIMDJSON_INVALID;
    error = (uint32_t)e;
    return status;
  }
};

bool walk(simdjson::dom::element value, uint32_t remaining, Summary &out) {
  using simdjson::dom::element_type;
  using simdjson::dom::array;
  using simdjson::dom::object;

  if (remaining == 0) {
    out.status = LL_SIMDJSON_DEPTH_EXCEEDED;
    return false;
  }

  switch (value.type()) {
  case element_type::NULL_VALUE:
    out.tag(LL_SIMDJSON_TAG_NULL);
    return true;
  case element_type::BOOL: {
    bool b;
    if (auto e = value.get_bool().get(b)) {
      out.fail(e);
      return false;
    }
    out.tag(b ? LL_SIMDJSON_TAG_TRUE : LL_SIMDJSON_TAG_FALSE);
    return true;
  }
  case element_type::INT64:
  case element_type::UINT64:
  case element_type::DOUBLE:
  case element_type::BIGINT:
    out.tag(LL_SIMDJSON_TAG_NUMBER);
    return true;
  case element_type::STRING: {
    std::string_view s;
    if (auto e = value.get_string().get(s)) {
      out.fail(e);
      return false;
    }
    out.sink += (uint64_t)s.size() + (unsigned char)s.empty();
    out.tag(LL_SIMDJSON_TAG_STRING);
    return true;
  }
  case element_type::ARRAY: {
    array a;
    if (auto e = value.get_array().get(a)) {
      out.fail(e);
      return false;
    }
    out.tag(LL_SIMDJSON_TAG_ARRAY_OPEN);
    for (auto child : a) {
      if (!walk(child, remaining - 1, out)) return false;
    }
    out.tag(LL_SIMDJSON_TAG_ARRAY_CLOSE);
    return true;
  }
  case element_type::OBJECT: {
    object o;
    if (auto e = value.get_object().get(o)) {
      out.fail(e);
      return false;
    }
    out.tag(LL_SIMDJSON_TAG_OBJECT_OPEN);
    for (auto field : o) {
      std::string_view key = field.key;
      out.sink += (uint64_t)key.size() + (unsigned char)key.empty();
      out.tag(LL_SIMDJSON_TAG_KEY);
      if (!walk(field.value, remaining - 1, out)) return false;
    }
    out.tag(LL_SIMDJSON_TAG_OBJECT_CLOSE);
    return true;
  }
  }
  out.status = LL_SIMDJSON_INVALID;
  out.error = (uint32_t)simdjson::UNEXPECTED_ERROR;
  return false;
}

} // namespace

/* Set up the retained parser and the padded copy, then parse.  The root is
   written only on success; the returned status is the ABI status and `err` the
   raw simdjson code. */
static uint32_t prepare_and_parse(const uint8_t *bytes, size_t len,
                                  simdjson::dom::element *root, uint32_t *err) {
  *err = 0;
  if (len > LL_SIMDJSON_MAX_INPUT) {
    return LL_SIMDJSON_INPUT_TOO_LONG;
  }
  /* Lean refuses a leading UTF-8 BOM (`Parse.lean`: length, BOM, syntax);
     simdjson skips it, so the policy is applied here or the two arms disagree
     on which documents are accepted. */
  if (len >= 3 && bytes[0] == 0xEF && bytes[1] == 0xBB && bytes[2] == 0xBF) {
    *err = (uint32_t)simdjson::TAPE_ERROR;
    return LL_SIMDJSON_INVALID;
  }

  State &s = state();
  if (!s.parser) {
    s.parser.emplace();
    s.parser->threaded = false;
    s.parser->number_as_string(true);
    s.parser->set_max_capacity(LL_SIMDJSON_MAX_INPUT + simdjson::SIMDJSON_PADDING);
  }

  const size_t needed = len + simdjson::SIMDJSON_PADDING;
  if (s.capacity < needed) {
    std::unique_ptr<char[]> fresh(new (std::nothrow) char[needed]);
    if (!fresh) {
      return LL_SIMDJSON_OUT_OF_CAPACITY;
    }
    s.padded = std::move(fresh);
    s.capacity = needed;
  }

  if (len) {
    std::memcpy(s.padded.get(), bytes, len);
  }
  std::memset(s.padded.get() + len, 0, simdjson::SIMDJSON_PADDING);

  const simdjson::padded_string_view input(s.padded.get(), len, needed);

  if (auto e = s.parser->parse(input).get(*root)) {
    *err = (uint32_t)e;
    return (e == simdjson::DEPTH_ERROR) ? LL_SIMDJSON_DEPTH_EXCEEDED
           : (e == simdjson::CAPACITY || e == simdjson::MEMALLOC ||
              e == simdjson::OUT_OF_CAPACITY)
               ? LL_SIMDJSON_OUT_OF_CAPACITY
               : LL_SIMDJSON_INVALID;
  }
  return LL_SIMDJSON_OK;
}

extern "C" uint32_t ll_simdjson_summary(const uint8_t *bytes, size_t len,
                                        uint64_t *count, uint64_t *digest,
                                        uint32_t *error, uint64_t *offset) {
  *count = 0;
  *digest = 0;
  *error = 0;
  *offset = UINT64_MAX;

  simdjson::dom::element root;
  const uint32_t status = prepare_and_parse(bytes, len, &root, error);
  if (status != LL_SIMDJSON_OK) {
    return status;
  }

  Summary out;
  if (!walk(root, LL_SIMDJSON_MAX_DEPTH, out)) {
    *error = out.error;
    return out.status;
  }

  *count = out.count;
  *digest = out.digest;
  *offset = 0;
  state().sink += out.sink;
  return LL_SIMDJSON_OK;
}

/* Parse-only: the same copy and parse, ending when the DOM tape is ready.
   Word 2 is the tape's size in bytes; no walk runs.  The 128-level policy is a
   property of the summary traversal and of Lean's own entry, not of this row;
   the priority documents (depth at most 65) are inside it, and simdjson's own
   depth check still reports DEPTH_ERROR as status 3. */
extern "C" uint32_t ll_simdjson_parse_only(const uint8_t *bytes, size_t len,
                                           uint64_t *tape_bytes, uint32_t *error,
                                           uint64_t *offset) {
  *tape_bytes = 0;
  *error = 0;
  *offset = UINT64_MAX;

  simdjson::dom::element root;
  const uint32_t status = prepare_and_parse(bytes, len, &root, error);
  if (status != LL_SIMDJSON_OK) {
    return status;
  }
  const uint64_t words =
      state().parser->doc.tape[0] & 0x00FFFFFFFFFFFFFFull;
  *tape_bytes = words * 8;
  *offset = 0;
  return LL_SIMDJSON_OK;
}

extern "C" void ll_simdjson_summary_release(void) { release_state(state()); }
