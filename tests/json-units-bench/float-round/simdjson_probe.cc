/* simdjson_probe.cc -- one JSON lexeme per input line, decoded through the
   simdjson 5.0.5 DOM, emitted as JSON Lines with the binary64 bit pattern.

   Every lexeme is wrapped as a one-element array (`[<lexeme>]`) so the number
   is actually constructed, then read with dom::element::get_double().  A
   parse or conversion error is reported with simdjson's own error message
   instead of a value.

     simdjson_probe <section> <lexeme-file>

   Output, one line per input line:

     {"section":"named","lexeme":"0.1","status":"ok","kind":"float","bits":"3fb999999999999a","value":"0.1"}
     {"section":"named","lexeme":"1e400","status":"error","message":"NUMBER_ERROR"}

   `kind` is "float" for a double-typed tape entry and "int" when the tape
   entry was an int64/uint64 that get_double() converted.  Exit status is 0
   when every line produced a row, 2 on an unreadable input file. */
#include "simdjson.h"

#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>

using namespace simdjson;

static uint64_t bits_of(double d) {
  uint64_t u;
  std::memcpy(&u, &d, sizeof u);
  return u;
}

/* JSON-escape the few bytes that can appear in a number lexeme.  The corpus
   only ever contains [0-9eE+-.], so this is belt and braces. */
static std::string escape(const std::string &s) {
  std::string out;
  for (char c : s) {
    if (c == '"' || c == '\\') {
      out += '\\';
      out += c;
    } else {
      out += c;
    }
  }
  return out;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    std::fprintf(stderr, "usage: %s <section> <lexeme-file>\n", argv[0]);
    return 2;
  }
  const char *section = argv[1];
  std::FILE *f = std::fopen(argv[2], "rb");
  if (!f) {
    std::fprintf(stderr, "cannot open %s\n", argv[2]);
    return 2;
  }

  std::fprintf(stderr, "simdjson_probe: simdjson %s, active implementation %s\n",
               SIMDJSON_VERSION, get_active_implementation()->name().c_str());

  char *line = nullptr;
  size_t cap = 0;
  ssize_t n;
  while ((n = getline(&line, &cap, f)) >= 0) {
    std::string lex(line, static_cast<size_t>(n));
    while (!lex.empty() && (lex.back() == '\n' || lex.back() == '\r')) {
      lex.pop_back();
    }
    if (lex.empty()) {
      continue;
    }
    std::string doc = "[" + lex + "]";
    dom::parser parser;
    dom::element root;
    auto perr = parser.parse(padded_string(doc)).get(root);
    if (perr) {
      std::printf("{\"section\":\"%s\",\"lexeme\":\"%s\",\"status\":\"error\","
                  "\"message\":\"%s\"}\n",
                  section, escape(lex).c_str(), error_message(perr));
      continue;
    }
    dom::element el;
    auto aerr = root.get_array().at(0).get(el);
    if (aerr) {
      std::printf("{\"section\":\"%s\",\"lexeme\":\"%s\",\"status\":\"error\","
                  "\"message\":\"%s\"}\n",
                  section, escape(lex).c_str(), error_message(aerr));
      continue;
    }
    double d = 0.0;
    auto derr = el.get_double().get(d);
    if (derr) {
      std::printf("{\"section\":\"%s\",\"lexeme\":\"%s\",\"status\":\"error\","
                  "\"message\":\"%s\"}\n",
                  section, escape(lex).c_str(), error_message(derr));
      continue;
    }
    const char *kind = (el.is_int64() || el.is_uint64()) ? "int" : "float";
    char buf[64];
    std::snprintf(buf, sizeof buf, "%016llx",
                  static_cast<unsigned long long>(bits_of(d)));
    char vbuf[64];
    std::snprintf(vbuf, sizeof vbuf, "%.17g", d);
    std::printf("{\"section\":\"%s\",\"lexeme\":\"%s\",\"status\":\"ok\","
                "\"kind\":\"%s\",\"bits\":\"%s\",\"value\":\"%s\"}\n",
                section, escape(lex).c_str(), kind, buf, vbuf);
  }
  std::free(line);
  std::fclose(f);
  return 0;
}
