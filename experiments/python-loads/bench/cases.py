"""Correctness cases for the declared decoder policy.

A case is either a value that must decode to a type-strict digest or an input
that must be rejected.  ``universal`` cases are those every compared decoder
must answer identically; ``candidate`` cases exercise the declared policy at
its edges (exact integers beyond binary64, the depth boundary) and are not run
against incumbents whose policies differ.

The policy declared in ``decision-record.md``:

* integral lexeme without a fraction or exponent -> exact Python ``int``,
  arbitrary precision, bounded only by the input-size limit;
* fraction or exponent -> finite binary64 Python ``float``; a non-finite
  result is a rejection;
* UTF-8 only; unpaired surrogate escapes, invalid UTF-8 and raw control bytes
  are rejections;
* duplicate names: last occurrence wins, including names that are equal after
  escape decoding;
* at most ``max_depth`` nested containers; one more is a rejection;
* trailing data after the value is a rejection.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


@dataclass(frozen=True)
class Policy:
    name: str = "exact"
    max_depth: int = 128


EXACT = Policy()


@dataclass
class Case:
    id: str
    tags: tuple[str, ...]
    data: bytes
    expect: Any = None
    reject: bool = False
    universal: bool = True
    note: str = ""
    expected_desc: str = ""


@dataclass
class CaseSet:
    policy: Policy
    cases: list[Case] = field(default_factory=list)

    def add(self, case: Case) -> None:
        self.cases.append(case)

    def universal(self) -> list[Case]:
        return [c for c in self.cases if c.universal]


def _nested(depth: int, leaf: Any = 0) -> Any:
    value = leaf
    for _ in range(depth):
        value = [value]
    return value


def _json_bytes(text: str) -> bytes:
    return text.encode("utf-8")


def build(policy: Policy = EXACT) -> CaseSet:
    cs = CaseSet(policy)

    def value(cid: str, data: bytes, expected: Any, tags: tuple[str, ...],
              universal: bool = True, note: str = "") -> None:
        cs.add(Case(cid, tags, data, expect=expected, universal=universal,
                    note=note))

    def reject(cid: str, data: bytes, tags: tuple[str, ...],
               universal: bool = True, note: str = "") -> None:
        cs.add(Case(cid, tags, data, reject=True, universal=universal,
                    note=note))

    # -- scalar types -------------------------------------------------------
    value("scalar-int", b"1", 1, ("type", "int"))
    value("scalar-int-zero", b"0", 0, ("type", "int"))
    value("scalar-neg-zero-int", b"-0", 0, ("type", "int"))
    value("scalar-float", b"1.0", 1.0, ("type", "float"))
    value("scalar-float-exp", b"1e2", 100.0, ("type", "float"))
    value("scalar-neg-zero-float", b"-0.0", -0.0, ("type", "float"))
    value("scalar-underflow", b"1e-400", 0.0, ("type", "float"))
    value("scalar-frac-exp", b"2.5E-3", 0.0025, ("type", "float"))
    value("scalar-int53", b"9007199254740991", 9007199254740991,
          ("type", "int", "precision"))
    value("scalar-int53-plus-one", b"9007199254740993", 9007199254740993,
          ("type", "int", "precision"))
    value("scalar-int64-max", b"9223372036854775807", 9223372036854775807,
          ("type", "int", "precision"))
    value("scalar-int64-min", b"-9223372036854775808", -9223372036854775808,
          ("type", "int", "precision"))
    value("scalar-true", b"true", True, ("type", "literal"))
    value("scalar-false", b"false", False, ("type", "literal"))
    value("scalar-null", b"null", None, ("type", "literal"))

    # -- strings ------------------------------------------------------------
    value(
        "string-escapes",
        _json_bytes('"\\" \\\\ \\/ \\b \\f \\n \\r \\t"'),
        '" \\ / \b \f \n \r \t',
        ("string", "escape"),
    )
    value("string-unicode-escape", _json_bytes('"\\u00e9"'), "é",
          ("string", "escape", "unicode"))
    value("string-surrogate-pair", _json_bytes('"\\ud83d\\ude00"'), "😀",
          ("string", "escape", "unicode"))
    value("string-raw-utf8", _json_bytes('"café🙂"'), "café🙂",
          ("string", "unicode"))
    value("string-nul-escape", _json_bytes('"\\u0000"'), "\x00",
          ("string", "escape"))
    value("string-empty", b'""', "", ("string",))
    value("string-whitespace", b'" \\t\\n "', " \t\n ", ("string",))

    # -- containers and duplicate names ------------------------------------
    value("array-mixed", b'[1,1.0,true,false,null,"s"]',
          [1, 1.0, True, False, None, "s"], ("container",))
    value("array-empty", b"[]", [], ("container",))
    value("array-nested", b"[[1],[2,[3]]]", [[1], [2, [3]]], ("container",))
    value(
        "object-simple",
        b'{"a":1,"b":[true,null],"c":{"d":"e"}}',
        {"a": 1, "b": [True, None], "c": {"d": "e"}},
        ("container",),
    )
    value("object-empty", b"{}", {}, ("container",))
    value("whitespace-around", b" \t\r\n [ 1 , 2 ] \n", [1, 2],
          ("container", "whitespace"))
    value("duplicate-last", b'{"a":1,"a":2}', {"a": 2},
          ("duplicate",))
    value("duplicate-escaped-key", _json_bytes('{"a":1,"\\u0061":2}'), {"a": 2},
          ("duplicate", "escape"))
    value("duplicate-nested", b'{"o":{"k":1,"k":2},"k":3}', {"o": {"k": 2}, "k": 3},
          ("duplicate",))
    value("duplicate-three", b'{"a":1,"a":2,"a":3}', {"a": 3},
          ("duplicate",))

    # -- exact integers beyond binary64 (declared policy) ------------------
    value("int-u64-max", b"18446744073709551615", 18446744073709551615,
          ("type", "int", "precision"), universal=False,
          note="exact-integer policy; orjson/yjson make this a float")
    value("int-u64-plus-one", b"18446744073709551616", 18446744073709551616,
          ("type", "int", "precision"), universal=False)
    value("int-below-signed-min", b"-9223372036854775809",
          -9223372036854775809, ("type", "int", "precision"), universal=False)
    value("int-thirty-digit", b"123456789012345678901234567890",
          123456789012345678901234567890, ("type", "int", "precision"),
          universal=False)
    # Probe scope, not a refusal boundary: the declared contract is exact
    # arbitrary precision, so a longer integral lexeme is simply outside the
    # predeclared probes rather than a case the candidate must reject.
    thousand = "9" * 1000
    value("int-thousand-digit", thousand.encode(), int(thousand),
          ("type", "int", "precision"), universal=False)

    # -- depth boundary -----------------------------------------------------
    value(f"depth-{policy.max_depth}", b"[" * policy.max_depth + b"0" + b"]" * policy.max_depth,
          _nested(policy.max_depth), ("depth", "boundary"), universal=False)
    reject(f"depth-{policy.max_depth + 1}-over",
           b"[" * (policy.max_depth + 1) + b"0" + b"]" * (policy.max_depth + 1),
           ("depth", "boundary"), universal=False)

    # -- malformed inputs after partially built containers -----------------
    reject("partial-array-element", b"[1,2,", ("malformed", "partial"))
    reject("partial-array-element-value", b"[1,2,", ("malformed", "partial"))
    reject("partial-object-value", b'{"a":1,"b":', ("malformed", "partial"))
    reject("partial-object-key", b'{"a":1,', ("malformed", "partial"))
    reject("partial-nested-array", b'[{"a":1},', ("malformed", "partial"))
    reject("partial-nested-object", b'{"a":[1,2],"b":', ("malformed", "partial"))
    reject("partial-after-string", b'{"a":"x","b":"y"', ("malformed", "partial"))
    reject("partial-string-element", b'["abc"', ("malformed", "partial"))
    reject("unclosed-array", b"[1,2", ("malformed", "unclosed"))
    reject("unclosed-object", b'{"a":1', ("malformed", "unclosed"))
    reject("unclosed-string", b'"abc', ("malformed", "unclosed"))
    reject("only-open-array", b"[", ("malformed", "unclosed"))
    reject("only-open-object", b"{", ("malformed", "unclosed"))
    reject("trailing-comma-array", b"[1,]", ("malformed", "comma"))
    reject("trailing-comma-object", b'{"a":1,}', ("malformed", "comma"))
    reject("missing-colon", b'{"a" 1}', ("malformed", "punctuation"))
    reject("missing-comma-array", b"[1 2]", ("malformed", "punctuation"))
    reject("missing-comma-object", b'{"a":1 "b":2}', ("malformed", "punctuation"))
    reject("double-colon", b'{"a"::1}', ("malformed", "punctuation"))
    reject("two-values", b"1 2", ("malformed", "trailing"))
    reject("trailing-data-object", b"{} {}", ("malformed", "trailing"))
    reject("trailing-garbage", b"[1]x", ("malformed", "trailing"))
    reject("empty-input", b"", ("malformed",))
    reject("whitespace-only", b"   \n\t", ("malformed",))

    # -- numbers that must be rejected -------------------------------------
    reject("float-overflow-1e400", b"1e400", ("number", "overflow"))
    reject("float-overflow-1e309", b"1e309", ("number", "overflow"))
    reject("number-nan", b"NaN", ("number", "nonfinite"))
    reject("number-inf", b"Infinity", ("number", "nonfinite"))
    reject("number-neg-inf", b"-Infinity", ("number", "nonfinite"))
    reject("leading-zero", b"01", ("number", "grammar"))
    reject("plus-sign", b"+1", ("number", "grammar"))
    reject("bare-dot", b".5", ("number", "grammar"))
    reject("trailing-dot", b"1.", ("number", "grammar"))
    reject("incomplete-exp", b"1e", ("number", "grammar"))
    reject("incomplete-exp-sign", b"1e+", ("number", "grammar"))
    reject("double-minus", b"--1", ("number", "grammar"))
    reject("bare-minus", b"-", ("number", "grammar"))

    # -- strings that must be rejected -------------------------------------
    reject("bad-escape", _json_bytes('"\\q"'), ("string", "escape"))
    reject("short-unicode", _json_bytes('"\\u12"'), ("string", "escape"))
    reject("truncated-unicode", b'"\\u', ("string", "escape"))
    reject("lone-high-surrogate", _json_bytes('"\\ud800"'),
           ("string", "unicode", "surrogate"))
    reject("lone-low-surrogate", _json_bytes('"\\udc00"'),
           ("string", "unicode", "surrogate"))
    reject("invalid-utf8", b'"\xff"', ("string", "utf8"))
    reject("invalid-utf8-cont", b'"\xc3"', ("string", "utf8"))
    reject("raw-control", b'"a\x01b"', ("string", "control"))
    reject("raw-nul", b'"a\x00b"', ("string", "control"))
    reject("bom", b"\xef\xbb\xbf{}", ("input", "bom"))

    # -- valid literals that look like prefixes ----------------------------
    value("literal-true-substring", b'["true","false","null"]',
          ["true", "false", "null"], ("literal",))
    value("keys-and-values", b'{"true":false,"null":true}',
          {"true": False, "null": True}, ("literal",))

    return cs


def small_values() -> dict[str, Any]:
    """The tiny-message expected values, keyed by corpus file name."""

    return {
        "small/empty-object.json": {},
        "small/empty-array.json": [],
        "small/true.json": True,
        "small/null.json": None,
        "small/int.json": 123,
        "small/float.json": 1.5,
        "small/string.json": "hello",
        "small/object.json": {"a": 1, "ok": True},
        "small/array.json": [1, 2, 3],
        "small/nested.json": [{"a": 1}, {"b": [True, None]}],
    }
