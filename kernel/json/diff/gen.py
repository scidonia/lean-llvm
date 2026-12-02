#!/usr/bin/env python3
"""Generate the differential corpus, its manifest and its delegation table.

    python3 kernel/json/diff/gen.py OUTDIR

The output is a function of this file alone: fixed bytes in a fixed order, no
host input, no clock, no randomness.  Two runs into two directories are
byte-identical (`diff -r`), and `differential.sh` verifies that before either
driver runs.

OUTDIR receives one document per differential case, the manifest

    name<TAB>bytes<TAB>sha256<TAB>class<TAB>expect<TAB>reason

where `name` is the document's path relative to OUTDIR, `expect` is `accept`,
`refuse` or `record`, and `reason` names the reference `Reject` constructor the
case must produce (from docs/json-native-tape-pipeline.md's reference column);
`-` leaves the constructor unchecked.  `record` is a document whose verdict is
implementation-defined and whose golden row is reported but not asserted.

It also writes `delegation.tsv`

    name<TAB>cap<TAB>maxTokens

whose rows are calls the flat entry must hand to the committed entry and
return unchanged, because `cap < n` or `maxTokens < n`.

The manifest's sha256 is printed on stdout for provenance.
"""

import hashlib
import os
import sys

# One entry: (name, bytes, class, expect, reason).  Order here is the order the
# manifest is written in; names are unique.
CASES = []


def case(name, data, cls, expect, reason="-"):
    CASES.append((name, data, cls, expect, reason))


def utf8_in_string(body):
    """A document that is one string whose body is `body`."""
    return b'"' + body + b'"'


# --- UTF-8 classes (12) -----------------------------------------------------

# Overlong encodings: a two-byte form of U+0080 and a three-byte form of U+0041.
case("utf8/overlong-2byte.json", utf8_in_string(b"\xC0\x80"),
     "utf8-overlong", "refuse", "badUTF8")
case("utf8/overlong-3byte.json", utf8_in_string(b"\xE0\x80\x80"),
     "utf8-overlong", "refuse", "badUTF8")
# CESU-8's two surrogate halves, and one raw surrogate alone.
case("utf8/cesu8-pair.json", utf8_in_string(b"\xED\xA0\x80\xED\xB0\x80"),
     "utf8-cesu8", "refuse", "badUTF8")
case("utf8/raw-surrogate.json", utf8_in_string(b"\xED\xA0\x80"),
     "utf8-surrogate", "refuse", "badUTF8")
# Truncated sequences at end of document.
case("utf8/truncated-2byte.json", b'"\xC2',
     "utf8-truncated", "refuse")
case("utf8/truncated-4byte.json", b'"\xF0\x9F\x98',
     "utf8-truncated", "refuse")
# Lead bytes that cannot start a sequence.
case("utf8/lead-f5.json", utf8_in_string(b"\xF5\x80\x80\x80"),
     "utf8-lead", "refuse", "badUTF8")
case("utf8/lead-ff.json", utf8_in_string(b"\xFF"),
     "utf8-lead", "refuse", "badUTF8")
# Raw noncharacters.
case("utf8/noncharacter-fdd0.json", utf8_in_string(b"\xEF\xB7\x90"),
     "utf8-noncharacter", "refuse", "noncharacter")
case("utf8/noncharacter-ffff.json", utf8_in_string(b"\xEF\xBF\xBF"),
     "utf8-noncharacter", "refuse", "noncharacter")
# The 0xEE boundary: U+E000 in its three-byte form is accepted; the four-byte
# form of the same code point is overlong.
case("utf8/ee-three-accept.json", utf8_in_string(b"\xEE\x80\x80"),
     "utf8-boundary-pair", "accept")
case("utf8/ee-four-overlong.json", utf8_in_string(b"\xF0\x8E\x80\x80"),
     "utf8-boundary-pair", "refuse", "badUTF8")

# --- Escapes and surrogate pairs (8) ---------------------------------------

case("escape/lone-high.json", utf8_in_string(b"\\uD800"),
     "escape-lone-surrogate", "refuse", "unpairedSurrogate")
case("escape/lone-low.json", utf8_in_string(b"\\uDC00"),
     "escape-lone-surrogate", "refuse", "unpairedSurrogate")
case("escape/pair-accept.json", utf8_in_string(b"\\uD83D\\uDE00"),
     "escape-pair", "accept")
case("escape/u-truncated.json", b'"\\u12',
     "escape-truncated", "refuse")
case("escape/u-nonhex.json", utf8_in_string(b"\\u12ZZ"),
     "escape-nonhex", "refuse")
case("escape/unknown.json", utf8_in_string(b"\\q"),
     "escape-unknown", "refuse", "badEscape")
case("escape/noncharacter-fdd0.json", utf8_in_string(b"\\uFDD0"),
     "escape-noncharacter", "refuse", "noncharacter")
case("escape/noncharacter-ffff.json", utf8_in_string(b"\\uFFFF"),
     "escape-noncharacter", "refuse", "noncharacter")

# --- Number grammar (10) ---------------------------------------------------

NUMBERS = [
    ("leading-zero", b"01"),
    ("negative-leading-zero", b"-01"),
    ("plus-one", b"+1"),
    ("bare-minus", b"-"),
    ("trailing-dot", b"1."),
    ("leading-dot", b".1"),
    ("bare-exponent", b"1e"),
    ("empty-exponent", b"1e+"),
    ("double-minus", b"--1"),
    ("nan", b"NaN"),
]
for stem, text in NUMBERS:
    case("number/%s.json" % stem, text, "number-grammar", "refuse")

# --- Trailing input (4) ----------------------------------------------------

case("trailing/number.json", b"1 2", "trailing-input", "refuse", "trailingData")
case("trailing/object.json", b"{} {}", "trailing-input", "refuse", "trailingData")
case("trailing/array.json", b"[] []", "trailing-input", "refuse", "trailingData")
case("trailing/literal.json", b"true false", "trailing-input", "refuse",
     "trailingData")

# --- Zero-length input (1) -------------------------------------------------

case("zero/empty.json", b"", "zero-length", "refuse", "unexpectedEnd")

# --- SIMD and word boundaries (8) ------------------------------------------

# A closing quote at byte 63, 64 and 65 of the document (the document is one
# string, so the closing quote is the last byte).
case("simd/quote-63.json", b'"' + b"x" * 62 + b'"', "simd-boundary", "accept")
case("simd/quote-64.json", b'"' + b"x" * 63 + b'"', "simd-boundary", "accept")
case("simd/quote-65.json", b'"' + b"x" * 64 + b'"', "simd-boundary", "accept")
# A backslash starting an escape at byte 63 and 64.
case("simd/escape-63.json", b'"' + b"x" * 62 + b"\\n" + b'"',
     "simd-boundary", "accept")
case("simd/escape-64.json", b'"' + b"x" * 63 + b"\\t" + b'"',
     "simd-boundary", "accept")
# A valid three-byte UTF-8 sequence with its lead at byte 63.
case("simd/utf8-lead-63.json", b'"' + b"x" * 62 + b"\xE2\x82\xAC" + b'"',
     "simd-boundary", "accept")
# An invalid sequence at byte 63.
case("simd/bad-utf8-63.json", b'"' + b"x" * 62 + b"\xFF" + b'"',
     "simd-boundary", "refuse", "badUTF8")
# A backslash at byte 63 with the document ending after it.
case("simd/backslash-eof-63.json", b'"' + b"x" * 62 + b"\\",
     "simd-boundary", "refuse")

# --- Depth limits (3) ------------------------------------------------------

for depth, expect in ((127, "accept"), (128, "accept"), (129, "refuse")):
    case("depth/nested-%d.json" % depth,
         b"[" * depth + b"]" * depth, "depth-limit", expect,
         "depthExceeded" if expect == "refuse" else "-")

# --- Input too long (1) ----------------------------------------------------

# One valid string of 1,048,577 bytes: one byte over `Limits.default`.maxInput.
case("input-too-long/one-over.json", b'"' + b"a" * 1048575 + b'"',
     "input-too-long", "refuse", "inputTooLong")

# --- Byte order mark (1) ---------------------------------------------------

# The reference's verdict on a BOM is implementation-defined; the golden row is
# reported and the actors are compared with each other, not asserted.
case("bom/utf8-bom.json", b"\xEF\xBB\xBF" + b'{"a":1}', "bom", "record")

# --- Delegation rows -------------------------------------------------------

DELEGATION_DOCS = [
    ("delegation/object.json", b'{"a":1}'),
    ("delegation/array.json", b"[1,2,3]"),
]
for name, data in DELEGATION_DOCS:
    case(name, data, "delegation", "accept")

DELEGATION = [
    # cap < n: the flat entry must hand the call to the committed entry.
    ("delegation/object.json", 4, 1048576),
    # maxTokens < n.
    ("delegation/object.json", 7, 3),
    ("delegation/array.json", 5, 1048576),
    ("delegation/array.json", 7, 2),
]


def main(argv):
    if len(argv) != 2:
        sys.stderr.write("usage: gen.py OUTDIR\n")
        return 2
    outdir = argv[1]
    os.makedirs(outdir, exist_ok=True)

    seen = set()
    for name, data, _cls, _expect, _reason in CASES:
        if name in seen:
            sys.stderr.write("gen: duplicate name %s\n" % name)
            return 2
        seen.add(name)
        path = os.path.join(outdir, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(data)

    lines = []
    for name, data, cls, expect, reason in CASES:
        lines.append("%s\t%d\t%s\t%s\t%s\t%s\n" % (
            name, len(data), hashlib.sha256(data).hexdigest(), cls, expect,
            reason))
    manifest = "name\tbytes\tsha256\tclass\texpect\treason\n" + "".join(lines)
    mbytes = manifest.encode()
    with open(os.path.join(outdir, "manifest.tsv"), "wb") as f:
        f.write(mbytes)

    deleg = "name\tcap\tmaxTokens\n" + "".join(
        "%s\t%d\t%d\n" % row for row in DELEGATION)
    with open(os.path.join(outdir, "delegation.tsv"), "wb") as f:
        f.write(deleg.encode())

    print(hashlib.sha256(mbytes).hexdigest())
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
