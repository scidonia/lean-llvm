/* simdjson-dom-bench.cc -- simdjson 5.0.5's materialised DOM, spoken over the
   same line protocol as `FileBench.lean` so one driver can interleave the two
   on one core.

   The timed arms:

     dom     `dom::parser::parse` over a `padded_string` staged at load, then a
             traversal of every node of the resulting DOM.  The parse
             materialises simdjson's tape; the traversal visits it.  Strings
             stay `string_view`s into the input or the parser's scratch buffer,
             so this arm never owns a tree.
     tree    `dom::parser::parse`, then an owned tree built from the DOM - a
             `std::string` for every string and every member key (copied and
             unescaped), an exact 64-bit integer where the value is integral,
             a `double` otherwise, and `std::vector`s of children - then a fold
             over every node.  This is the like-for-like arm against Lean's
             `decodeTape` value: both materialise the same object graph.
     stage1  one `dom_parser_implementation::stage1` call over the same staged
             bytes.  It is not a decoded value, and no ratio to the DOM arm or
             to a Lean arm is reported from it.

   Construction of the `padded_string` happens at `load`, before any clock: the
   row prices the parse and the walk, not simdjson's input staging.  Each arm
   warms once per command, then times `n` calls between two clock reads.  A
   timed pass whose result differs from its warm-up is a failure, not a row.

   `render` emits the decoded value's canonical bytes (`bench/canonical.py`'s
   encoding, in hex) outside every timed region, so the driver can check the
   decoded value against the corpus manifest's pinned digest.

   Protocol (one reply line per command):

     load <idx> <path>        -> OK <idx> <bytes> <fnv64>
     rep <idx> dom <n>        -> NS <idx> dom <t...> <force>
     rep <idx> tree <n>       -> NS <idx> tree <t...> <force>
     rep <idx> stage1 <n>     -> NS <idx> stage1 <t...> <force>
     render <idx> [dom|tree]  -> VAL <hex canonical bytes>
     quit                     -> OK bye

   Exit status: 2 on a bad command or unreadable document; the process also
   exits 2 if the header is not the pinned release. */

#include "simdjson.h"

#include <algorithm>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>

#if defined(__linux__)
#include <time.h>
#endif

#ifndef SIMDJSON_VERSION
#error "SIMDJSON_VERSION is not defined; include the pinned dev output"
#endif

namespace {

constexpr char kPinnedVersion[] = "5.0.5";

uint64_t now_ns() {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC_RAW, &t) != 0) {
    std::perror("clock_gettime");
    std::exit(2);
  }
  return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}

uint64_t mix(uint64_t h, uint64_t v) { return (h ^ v) * 0x100000001B3ull; }

void reply(const std::string &s) {
  std::fwrite(s.data(), 1, s.size(), stdout);
  std::fputc('\n', stdout);
  std::fflush(stdout);
}

void err(const std::string &s) { reply("ERR " + s); }

struct Document {
  std::string bytes;
  simdjson::padded_string padded;
  uint64_t fnv = 0;
};

std::vector<Document> documents;

uint64_t fnv1a(const std::string &bytes) {
  uint64_t h = 14695981039346656037ull;
  for (unsigned char c : bytes) {
    h ^= (uint64_t)c;
    h *= 1099511628211ull;
  }
  return h;
}

std::string hex(const std::string &bytes) {
  static const char digits[] = "0123456789abcdef";
  std::string out;
  out.resize(bytes.size() * 2);
  size_t j = 0;
  for (unsigned char c : bytes) {
    out[j++] = digits[c >> 4];
    out[j++] = digits[c & 0xF];
  }
  return out;
}

/* ------------------------------------------------------------ the DOM walk */

simdjson::error_code g_err = simdjson::SUCCESS;

void set_error(simdjson::error_code e) {
  if (g_err == simdjson::SUCCESS) g_err = e;
}

/* Visit every node of the materialised DOM: every string's bytes, every
   member's key bytes, every number as a double, and every container's
   children.  The accumulator is returned, so a traversal cannot be dropped. */
uint64_t walk_value(simdjson::dom::element v) {
  using namespace simdjson;
  if (g_err != SUCCESS) return 0;

  dom::element_type t = v.type();

  switch (t) {
  case dom::element_type::NULL_VALUE:
    return 1;
  case dom::element_type::BOOL: {
    bool b;
    if (auto e = v.get_bool().get(b)) {
      set_error(e);
      return 0;
    }
    return 1 + (uint64_t)b;
  }
  case dom::element_type::INT64: {
    int64_t i;
    if (auto e = v.get_int64().get(i)) {
      set_error(e);
      return 0;
    }
    return 1 + (uint64_t)i;
  }
  case dom::element_type::UINT64: {
    uint64_t u;
    if (auto e = v.get_uint64().get(u)) {
      set_error(e);
      return 0;
    }
    return 1 + u;
  }
  case dom::element_type::DOUBLE: {
    double d;
    if (auto e = v.get_double().get(d)) {
      set_error(e);
      return 0;
    }
    uint64_t bits;
    std::memcpy(&bits, &d, sizeof bits);
    return 1 + bits;
  }
  case dom::element_type::STRING: {
    std::string_view s;
    if (auto e = v.get_string().get(s)) {
      set_error(e);
      return 0;
    }
    uint64_t n = (uint64_t)s.size();
    for (unsigned char c : s) n += c;
    return n + 1;
  }
  case dom::element_type::ARRAY: {
    dom::array arr;
    if (auto e = v.get_array().get(arr)) {
      set_error(e);
      return 0;
    }
    uint64_t n = 1;
    for (auto child : arr) {
      n += walk_value(child);
      if (g_err != simdjson::SUCCESS) break;
    }
    return n;
  }
  case dom::element_type::OBJECT: {
    dom::object obj;
    if (auto e = v.get_object().get(obj)) {
      set_error(e);
      return 0;
    }
    uint64_t n = 1;
    for (auto field : obj) {
      for (unsigned char c : field.key) n += c;
      n += walk_value(field.value);
      if (g_err != simdjson::SUCCESS) break;
    }
    return n;
  }
  case dom::element_type::BIGINT:
    set_error(simdjson::UNEXPECTED_ERROR);
    return 0;
  }
  return 0;
}

struct DomResult {
  simdjson::error_code err;
  uint64_t force;
};

DomResult dom_act(simdjson::dom::parser &parser, const simdjson::padded_string &ps) {
  DomResult r;
  r.err = simdjson::SUCCESS;
  r.force = 0;
  simdjson::dom::element elem;
  auto e = parser.parse(ps).get(elem);
  if (e) {
    r.err = e;
    return r;
  }
  g_err = simdjson::SUCCESS;
  r.force = walk_value(elem);
  r.err = g_err;
  return r;
}

/* ------------------------------------------------------- the owned tree */

/* An owned JSON tree with the shape Lean's `decodeTape` value has: one node
   per value, a copied string for every string and member key, an exact integer
   (signed or unsigned) where the DOM reports one, a `double` where it reports
   a float, and a vector of children for each container.  Nothing borrows from
   the input or from simdjson's scratch buffers. */
struct Tree {
  enum Kind : uint8_t { Null, Bool, Int, Uint, Double, Str, Array, Object };

  Kind kind = Null;
  bool boolean = false;
  int64_t integer = 0;
  uint64_t uinteger = 0;
  double real = 0.0;
  std::string string;
  std::vector<Tree> items;
  std::vector<std::pair<std::string, Tree>> members;
};

bool build_tree(simdjson::dom::element v, Tree &out,
                simdjson::error_code &error) {
  using namespace simdjson;

  switch (v.type()) {
  case dom::element_type::NULL_VALUE:
    out.kind = Tree::Null;
    return true;
  case dom::element_type::BOOL: {
    bool b;
    if (auto e = v.get_bool().get(b)) {
      error = e;
      return false;
    }
    out.kind = Tree::Bool;
    out.boolean = b;
    return true;
  }
  case dom::element_type::INT64: {
    int64_t i;
    if (auto e = v.get_int64().get(i)) {
      error = e;
      return false;
    }
    out.kind = Tree::Int;
    out.integer = i;
    return true;
  }
  case dom::element_type::UINT64: {
    uint64_t u;
    if (auto e = v.get_uint64().get(u)) {
      error = e;
      return false;
    }
    out.kind = Tree::Uint;
    out.uinteger = u;
    return true;
  }
  case dom::element_type::DOUBLE: {
    double d;
    if (auto e = v.get_double().get(d)) {
      error = e;
      return false;
    }
    out.kind = Tree::Double;
    out.real = d;
    return true;
  }
  case dom::element_type::STRING: {
    std::string_view s;
    // The DOM unescapes into its own buffer; the tree copies the result, so
    // no view into the input or into the parser outlives this call.
    if (auto e = v.get_string().get(s)) {
      error = e;
      return false;
    }
    out.kind = Tree::Str;
    out.string.assign(s.data(), s.size());
    return true;
  }
  case dom::element_type::ARRAY: {
    dom::array arr;
    if (auto e = v.get_array().get(arr)) {
      error = e;
      return false;
    }
    out.kind = Tree::Array;
    out.items.reserve(arr.size());
    for (auto child : arr) {
      out.items.emplace_back();
      if (!build_tree(child, out.items.back(), error)) return false;
    }
    return true;
  }
  case dom::element_type::OBJECT: {
    dom::object obj;
    if (auto e = v.get_object().get(obj)) {
      error = e;
      return false;
    }
    out.kind = Tree::Object;
    out.members.reserve(obj.size());
    for (auto field : obj) {
      // The DOM's key is the unescaped form held in the parser's string
      // buffer, the same bytes `decodeTape` produces from its tape.
      out.members.emplace_back();
      auto &member = out.members.back();
      member.first.assign(field.key.data(), field.key.size());
      if (!build_tree(field.value, member.second, error)) return false;
    }
    return true;
  }
  case dom::element_type::BIGINT:
    error = simdjson::UNEXPECTED_ERROR;
    return false;
  }
  error = simdjson::UNEXPECTED_ERROR;
  return false;
}

/* Visit every part of the owned tree: every string's bytes, every member key's
   bytes, every number, and every child.  The fold is outside the tree's
   construction but inside the timed region, as Lean's `forceValue` is. */
uint64_t fold_tree(const Tree &t) {
  switch (t.kind) {
  case Tree::Null:
    return 1;
  case Tree::Bool:
    return 1 + (uint64_t)t.boolean;
  case Tree::Int:
    return 1 + (uint64_t)t.integer;
  case Tree::Uint:
    return 1 + t.uinteger;
  case Tree::Double: {
    uint64_t bits;
    std::memcpy(&bits, &t.real, sizeof bits);
    return 1 + bits;
  }
  case Tree::Str: {
    uint64_t n = (uint64_t)t.string.size() + 1;
    for (unsigned char c : t.string) n += c;
    return n;
  }
  case Tree::Array: {
    uint64_t n = 1;
    for (const Tree &child : t.items) n += fold_tree(child);
    return n;
  }
  case Tree::Object: {
    uint64_t n = 1;
    for (const auto &member : t.members) {
      for (unsigned char c : member.first) n += c;
      n += fold_tree(member.second);
    }
    return n;
  }
  }
  return 0;
}

struct TreeResult {
  simdjson::error_code err = simdjson::SUCCESS;
  uint64_t force = 0;
  Tree tree;
};

/* Parse plus tree build plus fold: the same three stages Lean's
   `parseBytes` + `decodeTape` + `forceValue` performs.  The tree is returned
   by value so its destructor runs after the caller's second clock read; Lean
   reclaims its region wholesale rather than per node, and neither timed region
   prices reclamation. */
TreeResult tree_act(simdjson::dom::parser &parser,
                    const simdjson::padded_string &ps) {
  TreeResult r;
  simdjson::dom::element elem;
  auto e = parser.parse(ps).get(elem);
  if (e) {
    r.err = e;
    return r;
  }
  simdjson::error_code build_err = simdjson::SUCCESS;
  if (!build_tree(elem, r.tree, build_err)) {
    r.err = build_err;
    return r;
  }
  r.force = fold_tree(r.tree);
  return r;
}

/* --------------------------------------------------------------- stage 1 */

struct Stage1Result {
  simdjson::error_code err;
  uint32_t n;
};

Stage1Result stage1_act(simdjson::dom::parser &parser, const Document &doc) {
  Stage1Result r;
  r.err = parser.implementation->stage1(
      reinterpret_cast<const uint8_t *>(doc.padded.data()), doc.padded.size(),
      simdjson::stage1_mode::regular);
  r.n = parser.implementation->n_structural_indexes;
  return r;
}

uint64_t stage1_check(simdjson::dom::parser &parser, const Stage1Result &r) {
  uint64_t h = mix(0x84222325CBF29CE4ull, (uint64_t)r.err);
  h = mix(h, r.n);
  const uint32_t *idx = parser.implementation->structural_indexes.get();
  for (uint32_t i = 0; i < r.n; i++) h = mix(h, idx[i]);
  return h;
}

/* ------------------------------------------------------- canonical bytes */

void put_u64be(std::string &out, uint64_t v) {
  for (int shift = 56; shift >= 0; shift -= 8)
    out.push_back((char)((v >> shift) & 0xFF));
}

bool encode_value(simdjson::dom::element v, std::string &out,
                  simdjson::error_code &error) {
  using namespace simdjson;

  dom::element_type t = v.type();

  switch (t) {
  case dom::element_type::NULL_VALUE:
    out.push_back('N');
    return true;
  case dom::element_type::BOOL: {
    bool b;
    if (auto e = v.get_bool().get(b)) {
      error = e;
      return false;
    }
    out.push_back(b ? 'T' : 'F');
    return true;
  }
  case dom::element_type::INT64: {
    int64_t i;
    if (auto e = v.get_int64().get(i)) {
      error = e;
      return false;
    }
    out.push_back('I');
    out += std::to_string(i);
    out.push_back(';');
    return true;
  }
  case dom::element_type::UINT64: {
    uint64_t u;
    if (auto e = v.get_uint64().get(u)) {
      error = e;
      return false;
    }
    out.push_back('I');
    out += std::to_string(u);
    out.push_back(';');
    return true;
  }
  case dom::element_type::DOUBLE: {
    double d;
    if (auto e = v.get_double().get(d)) {
      error = e;
      return false;
    }
    uint64_t bits;
    std::memcpy(&bits, &d, sizeof bits);
    out.push_back('D');
    put_u64be(out, bits);
    return true;
  }
  case dom::element_type::STRING: {
    std::string_view s;
    if (auto e = v.get_string().get(s)) {
      error = e;
      return false;
    }
    out.push_back('S');
    put_u64be(out, (uint64_t)s.size());
    out.append(s.data(), s.size());
    return true;
  }
  case dom::element_type::ARRAY: {
    dom::array arr;
    if (auto e = v.get_array().get(arr)) {
      error = e;
      return false;
    }
    /* The encoding needs the count before the children.  Collect the child
       encodings, then emit count and body: the count is not known until the
       array has been walked, because simdjson's cursor does not expose it. */
    std::vector<std::string> children;
    for (auto child : arr) {
      std::string body;
      if (!encode_value(child, body, error)) return false;
      children.push_back(std::move(body));
    }
    out.push_back('[');
    put_u64be(out, (uint64_t)children.size());
    for (const std::string &body : children) out += body;
    out.push_back(']');
    return true;
  }
  case dom::element_type::OBJECT: {
    dom::object obj;
    if (auto e = v.get_object().get(obj)) {
      error = e;
      return false;
    }
    struct Member {
      std::string_view key;
      std::string body;
    };
    std::vector<Member> members;
    for (auto field : obj) {
      std::string body;
      if (!encode_value(field.value, body, error)) return false;
      members.push_back(Member{field.key, std::move(body)});
    }
    // `canonical.py` sorts members by key; UTF-8 byte order is code-point
    // order, so a byte comparison is the same ordering.
    std::sort(members.begin(), members.end(),
              [](const Member &a, const Member &b) { return a.key < b.key; });
    out.push_back('{');
    put_u64be(out, (uint64_t)members.size());
    for (const Member &m : members) {
      out.push_back('S');
      put_u64be(out, (uint64_t)m.key.size());
      out.append(m.key.data(), m.key.size());
      out += m.body;
    }
    out.push_back('}');
    return true;
  }
  case dom::element_type::BIGINT:
    error = simdjson::UNEXPECTED_ERROR;
    return false;
  }
  error = simdjson::UNEXPECTED_ERROR;
  return false;
}

/* The owned tree's canonical bytes.  The tree kept every type distinction the
   DOM reported, so this must produce the same bytes as `encode_value` for a
   document whose keys carry no escapes; for a key that does, this is the
   unescaped form, which is what the manifest pins. */
bool encode_tree(const Tree &t, std::string &out) {
  switch (t.kind) {
  case Tree::Null:
    out.push_back('N');
    return true;
  case Tree::Bool:
    out.push_back(t.boolean ? 'T' : 'F');
    return true;
  case Tree::Int:
    out.push_back('I');
    out += std::to_string(t.integer);
    out.push_back(';');
    return true;
  case Tree::Uint:
    out.push_back('I');
    out += std::to_string(t.uinteger);
    out.push_back(';');
    return true;
  case Tree::Double: {
    uint64_t bits;
    std::memcpy(&bits, &t.real, sizeof bits);
    out.push_back('D');
    put_u64be(out, bits);
    return true;
  }
  case Tree::Str:
    out.push_back('S');
    put_u64be(out, (uint64_t)t.string.size());
    out += t.string;
    return true;
  case Tree::Array:
    out.push_back('[');
    put_u64be(out, (uint64_t)t.items.size());
    for (const Tree &child : t.items)
      if (!encode_tree(child, out)) return false;
    out.push_back(']');
    return true;
  case Tree::Object: {
    std::vector<const std::pair<std::string, Tree> *> members;
    members.reserve(t.members.size());
    for (const auto &member : t.members) members.push_back(&member);
    std::sort(members.begin(), members.end(),
              [](const auto *a, const auto *b) { return a->first < b->first; });
    out.push_back('{');
    put_u64be(out, (uint64_t)members.size());
    for (const auto *member : members) {
      out.push_back('S');
      put_u64be(out, (uint64_t)member->first.size());
      out += member->first;
      if (!encode_tree(member->second, out)) return false;
    }
    out.push_back('}');
    return true;
  }
  }
  return false;
}

/* ------------------------------------------------------------------ main */

struct RepResult {
  std::vector<uint64_t> times;
  uint64_t force;
  bool ok;
};

RepResult repeat_dom(simdjson::dom::parser &parser, const Document &doc,
                     int reps) {
  RepResult r;
  r.ok = true;
  r.force = 0;
  DomResult warm = dom_act(parser, doc.padded);
  if (warm.err) {
    r.ok = false;
    return r;
  }
  uint64_t reference = warm.force;
  r.times.reserve((size_t)reps);
  for (int i = 0; i < reps; i++) {
    uint64_t t0 = now_ns();
    DomResult got = dom_act(parser, doc.padded);
    uint64_t t1 = now_ns();
    if (got.err || got.force != reference) {
      r.ok = false;
      return r;
    }
    r.times.push_back(t1 - t0);
    r.force += got.force;
  }
  return r;
}

RepResult repeat_tree(simdjson::dom::parser &parser, const Document &doc,
                      int reps) {
  RepResult r;
  r.ok = true;
  r.force = 0;
  {
    TreeResult warm = tree_act(parser, doc.padded);
    if (warm.err) {
      r.ok = false;
      return r;
    }
    uint64_t reference = warm.force;
    r.times.reserve((size_t)reps);
    for (int i = 0; i < reps; i++) {
      uint64_t t0 = now_ns();
      TreeResult got = tree_act(parser, doc.padded);
      uint64_t t1 = now_ns();
      if (got.err || got.force != reference) {
        r.ok = false;
        return r;
      }
      r.times.push_back(t1 - t0);
      r.force += got.force;
      // `got` is destroyed here, after the second clock read: the region is
      // parse + build + fold, not reclamation.
    }
  }
  return r;
}

RepResult repeat_stage1(simdjson::dom::parser &parser, const Document &doc,
                        int reps) {
  RepResult r;
  r.ok = true;
  r.force = 0;
  Stage1Result warm = stage1_act(parser, doc);
  uint64_t reference = stage1_check(parser, warm);
  r.times.reserve((size_t)reps);
  for (int i = 0; i < reps; i++) {
    uint64_t t0 = now_ns();
    Stage1Result got = stage1_act(parser, doc);
    uint64_t t1 = now_ns();
    uint64_t h = stage1_check(parser, got);
    if (h != reference) {
      r.ok = false;
      return r;
    }
    r.times.push_back(t1 - t0);
    r.force += h;
  }
  return r;
}

std::string times_line(size_t idx, const char *arm, const RepResult &r) {
  std::string out = "NS " + std::to_string(idx) + " " + arm;
  for (uint64_t t : r.times) out += " " + std::to_string(t);
  out += " " + std::to_string(r.force);
  return out;
}

void handle(const std::string &line) {
  // Split on spaces; paths in this corpus contain none.
  std::vector<std::string> w;
  size_t start = 0;
  while (start < line.size()) {
    size_t end = line.find(' ', start);
    if (end == std::string::npos) end = line.size();
    if (end > start) w.push_back(line.substr(start, end - start));
    start = end + 1;
  }
  if (w.empty()) {
    err("empty");
    return;
  }

  if (w[0] == "quit") {
    reply("OK bye");
    std::exit(0);
  }
  if (w[0] == "load" && w.size() == 3) {
    size_t idx = (size_t)std::strtoull(w[1].c_str(), nullptr, 10);
    FILE *f = std::fopen(w[2].c_str(), "rb");
    if (f == nullptr) {
      err("load " + std::string(std::strerror(errno)));
      return;
    }
    Document doc;
    char buf[65536];
    size_t got;
    while ((got = std::fread(buf, 1, sizeof buf, f)) > 0)
      doc.bytes.append(buf, got);
    if (std::ferror(f)) {
      std::fclose(f);
      err("load short read");
      return;
    }
    std::fclose(f);
    doc.fnv = fnv1a(doc.bytes);
    doc.padded = simdjson::padded_string(doc.bytes);
    if (documents.size() <= idx) documents.resize(idx + 1);
    documents[idx] = std::move(doc);
    char digest[32];
    std::snprintf(digest, sizeof digest, "%016" PRIx64, documents[idx].fnv);
    reply("OK " + std::to_string(idx) + " " +
          std::to_string(documents[idx].bytes.size()) + " " + digest);
    return;
  }
  if (w[0] == "rep" && w.size() == 4) {
    size_t idx = (size_t)std::strtoull(w[1].c_str(), nullptr, 10);
    int reps = std::atoi(w[3].c_str());
    if (idx >= documents.size() || reps <= 0) {
      err("rep argument");
      return;
    }
    static simdjson::dom::parser parser;
    Document &doc = documents[idx];
    RepResult r;
    if (w[2] == "stage1")
      r = repeat_stage1(parser, doc, reps);
    else if (w[2] == "tree")
      r = repeat_tree(parser, doc, reps);
    else
      r = repeat_dom(parser, doc, reps);
    if (!r.ok) {
      err("rep " + w[2] + " unstable or failed");
      return;
    }
    reply(times_line(idx, w[2].c_str(), r));
    return;
  }
  if (w[0] == "render" && (w.size() == 2 || w.size() == 3)) {
    size_t idx = (size_t)std::strtoull(w[1].c_str(), nullptr, 10);
    if (idx >= documents.size()) {
      err("render no-doc");
      return;
    }
    bool tree = w.size() == 3 && w[2] == "tree";
    static simdjson::dom::parser parser;
    simdjson::dom::element elem;
    auto e = parser.parse(documents[idx].padded).get(elem);
    if (e) {
      err("render parse");
      return;
    }
    std::string body;
    if (tree) {
      Tree root;
      simdjson::error_code build_err = simdjson::SUCCESS;
      if (!build_tree(elem, root, build_err)) {
        err("render tree build");
        return;
      }
      if (!encode_tree(root, body)) {
        err("render tree encode");
        return;
      }
    } else {
      simdjson::error_code error = simdjson::SUCCESS;
      if (!encode_value(elem, body, error)) {
        err("render encode");
        return;
      }
    }
    reply("VAL " + hex(body));
    return;
  }
  err("unknown");
}

}  // namespace

int main() {
  if (std::strcmp(SIMDJSON_VERSION, kPinnedVersion) != 0) {
    std::fprintf(stderr, "simdjson-dom-bench: header is simdjson %s, not %s\n",
                 SIMDJSON_VERSION, kPinnedVersion);
    return 2;
  }
  std::fprintf(stderr, "simdjson-dom-bench: version=%s implementation=%s\n",
               SIMDJSON_VERSION,
               std::string(simdjson::get_active_implementation()->name()).c_str());

  std::string line;
  int c;
  while ((c = std::fgetc(stdin)) != EOF) {
    if (c == '\n') {
      handle(line);
      line.clear();
    } else {
      line.push_back((char)c);
    }
  }
  if (!line.empty()) handle(line);
  return 0;
}
