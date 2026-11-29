/* simdjson_matrix.cc -- run the behaviour-matrix cases through the simdjson
   5.0.5 DOM and emit one JSON Lines row per case.

   Input is a JSON array of {"id":..., "data_hex":..., "query":...} where
   `data_hex` is the document bytes in hex (documents may contain bytes that
   are not valid UTF-8, so hex is the transport).  `query` is one of:

     status   report only whether the document parsed
     value    report the type of the root value, and the exact integer or the
              binary64 bit pattern where it is a number
     object   report the root object's members in tape order (duplicate keys
              appear once per tape entry) and what at_key("a")/at_key("b")
              return

   Defaults: dom::parser with library defaults (max_depth 1024) and no
   options; values are read with get_int64/get_uint64/get_double. */
#include "simdjson.h"

#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <string_view>

using namespace simdjson;

static uint64_t bits_of(double d) {
  uint64_t u;
  std::memcpy(&u, &d, sizeof u);
  return u;
}

static const char *type_name(dom::element el) {
  if (el.is_null()) return "null";
  if (el.is_bool()) return "bool";
  if (el.is_int64()) return "int64";
  if (el.is_uint64()) return "uint64";
  if (el.is_double()) return "double";
  if (el.is_string()) return "string";
  if (el.is_array()) return "array";
  if (el.is_object()) return "object";
  return "unknown";
}

static std::string hex_decode(const std::string &hex) {
  std::string out;
  out.reserve(hex.size() / 2);
  auto nibble = [](char c) -> int {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
  };
  for (size_t i = 0; i + 1 < hex.size(); i += 2) {
    int hi = nibble(hex[i]), lo = nibble(hex[i + 1]);
    if (hi < 0 || lo < 0) break;
    out.push_back(static_cast<char>((hi << 4) | lo));
  }
  return out;
}

static void emit_prefix(const std::string &id) {
  std::printf("{\"id\":\"%s\"", id.c_str());
}

static void emit_error(const std::string &id, error_code err) {
  std::string full = error_message(err);
  // The token before ':' is the stable simdjson error code; what follows is
  // prose.  The table's cell uses the code and the details line the prose.
  size_t colon = full.find(':');
  std::string code = colon == std::string::npos ? full : full.substr(0, colon);
  std::string prose = colon == std::string::npos ? "" : full.substr(colon + 1);
  if (!prose.empty() && prose.front() == ' ') prose.erase(0, 1);
  emit_prefix(id);
  std::printf(",\"status\":\"error\",\"error\":\"%s\",\"message\":\"%s\"}\n",
              code.c_str(), prose.c_str());
}

static void describe(const std::string &id, dom::element el) {
  emit_prefix(id);
  std::printf(",\"status\":\"ok\",\"type\":\"%s\"", type_name(el));
  if (el.is_int64()) {
    std::printf(",\"value\":\"%lld\"", static_cast<long long>(el.get_int64()));
  } else if (el.is_uint64()) {
    std::printf(",\"value\":\"%llu\"", static_cast<unsigned long long>(el.get_uint64()));
  } else if (el.is_double()) {
    double d = el.get_double();
    std::printf(",\"bits\":\"%016llx\",\"value\":\"%.17g\"",
                static_cast<unsigned long long>(bits_of(d)), d);
  } else if (el.is_bool()) {
    std::printf(",\"value\":\"%s\"", el.get_bool() ? "true" : "false");
  } else if (el.is_string()) {
    std::string_view sv = el.get_string();
    std::printf(",\"value\":\"str[%zu]\"", sv.size());
  } else if (el.is_array()) {
    std::printf(",\"value\":\"array[%zu]\"", el.get_array().size());
  } else if (el.is_object()) {
    std::printf(",\"value\":\"object[%zu]\"", el.get_object().size());
  }
  std::printf("}\n");
}

static void describe_object(const std::string &id, dom::element el) {
  dom::object obj;
  auto oerr = el.get_object().get(obj);
  if (oerr) {
    emit_prefix(id);
    std::printf(",\"status\":\"not-object\",\"type\":\"%s\"}\n", type_name(el));
    return;
  }
  std::string keys;
  for (auto field : obj) {
    std::string_view k = field.key;
    if (!keys.empty()) keys += ",";
    keys.append(k.data(), k.size());
  }
  auto probe = [](dom::object &o, std::string_view name) -> std::string {
    dom::element v;
    auto err = o.at_key(name).get(v);
    if (err) return "<missing>";
    if (v.is_int64()) return std::to_string(v.get_int64());
    if (v.is_uint64()) return std::to_string(v.get_uint64());
    if (v.is_double()) {
      char buf[64];
      std::snprintf(buf, sizeof buf, "%.17g", v.get_double());
      return buf;
    }
    return type_name(v);
  };
  emit_prefix(id);
  std::printf(",\"status\":\"ok\",\"type\":\"object\",\"keys\":\"%s\","
              "\"lookup_a\":\"%s\",\"lookup_b\":\"%s\"}\n",
              keys.c_str(), probe(obj, "a").c_str(), probe(obj, "b").c_str());
}

int main(int argc, char **argv) {
  if (argc != 2) {
    std::fprintf(stderr, "usage: %s <cases.json>\n", argv[0]);
    return 2;
  }
  std::fprintf(stderr, "simdjson_matrix: simdjson %s, active implementation %s, "
                       "default max_depth %zu\n",
               SIMDJSON_VERSION, get_active_implementation()->name().c_str(),
               static_cast<size_t>(DEFAULT_MAX_DEPTH));
  dom::parser parser;
  auto loaded = padded_string::load(argv[1]);
  if (loaded.error()) {
    std::fprintf(stderr, "cannot read cases file: %s\n", error_message(loaded.error()));
    return 2;
  }
  padded_string json = std::move(loaded.value());
  dom::element root;
  auto err = parser.parse(json.data(), json.size()).get(root);
  if (err) {
    std::fprintf(stderr, "cannot read cases: %s\n", error_message(err));
    return 2;
  }
  dom::array cases;
  auto aerr = root.get_array().get(cases);
  if (aerr) {
    std::fprintf(stderr, "cases file is not an array\n");
    return 2;
  }
  for (dom::element item : cases) {
    std::string_view id_sv, hex_sv, query_sv;
    if (item.at_key("id").get_string().get(id_sv) ||
        item.at_key("data_hex").get_string().get(hex_sv) ||
        item.at_key("query").get_string().get(query_sv)) {
      std::fprintf(stderr, "malformed case entry\n");
      return 2;
    }
    std::string id(id_sv), hex(hex_sv), query(query_sv);
    std::string data = hex_decode(hex);

    dom::parser case_parser;
    dom::element value;
    auto perr = case_parser.parse(padded_string(data)).get(value);
    if (perr) {
      emit_error(id, perr);
      continue;
    }
    if (query == "value") {
      describe(id, value);
    } else if (query == "object") {
      describe_object(id, value);
    } else {
      emit_prefix(id);
      std::printf(",\"status\":\"ok\",\"type\":\"%s\"}\n", type_name(value));
    }
  }
  return 0;
}
