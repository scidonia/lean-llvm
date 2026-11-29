"""The frozen policies of the experimental ``loads()``.

Run against an installed wheel, from outside the source tree:

    python -X dev -m unittest discover -s tests -v

Every policy in ``README.md`` §1-§7 is exercised here; the two policies that
need C-level configuration (the depth/token/input limits and the sink's
failure channel) are also exercised by ``check_walk.c``.
"""

import gc
import json
import locale
import math
import struct
import sys
import unittest

import leanllvm_json_loads as L


def bits(x):
    return struct.pack("<d", x)


class Surface(unittest.TestCase):
    def test_returns_ordinary_values(self):
        self.assertIsNone(L.loads(b"null"))
        self.assertIs(L.loads(b"true"), True)
        self.assertIs(L.loads(b"false"), False)
        self.assertEqual(L.loads(b'"x"'), "x")
        self.assertEqual(L.loads(b"[1,2]"), [1, 2])
        self.assertEqual(L.loads(b'{"a":1}'), {"a": 1})

    def test_argument_is_bytes_only(self):
        for bad in (bytearray(b"1"), memoryview(b"1"), "1", 1, None):
            with self.assertRaises(TypeError):
                L.loads(bad)
        with self.assertRaises(TypeError):
            L.loads(b"1", 2)
        with self.assertRaises(TypeError):
            L.loads(data=b"1")

    def test_positional_only_signature(self):
        import inspect

        self.assertEqual(str(inspect.signature(L.loads)), "(data, /)")

    def test_exports(self):
        self.assertEqual(sorted(L.__all__), ["JSONDecodeError", "loads"])
        self.assertTrue(issubclass(L.JSONDecodeError, ValueError))
        self.assertEqual(L.JSONDecodeError.__module__, "leanllvm_json_loads")

    def test_error_attributes(self):
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(b"1 2")
        e = cm.exception
        self.assertIsInstance(e, ValueError)
        self.assertIsInstance(e.msg, str)
        self.assertIsInstance(e.pos, int)
        self.assertIsInstance(e.reason, str)
        self.assertTrue(0 <= e.pos <= len(b"1 2"))


class Integers(unittest.TestCase):
    def test_exact_beyond_2_53(self):
        for text in (
            b"9007199254740993",
            b"123456789012345678901234567890",
            b"-123456789012345678901234567890",
            b"18446744073709551616",
            b"1" + b"0" * 399,
        ):
            v = L.loads(text)
            self.assertIs(type(v), int)
            self.assertEqual(v, int(text.decode()))

    def test_negative_zero_is_integer_zero(self):
        v = L.loads(b"-0")
        self.assertIs(type(v), int)
        self.assertEqual(v, 0)

    def test_nested_exact(self):
        v = L.loads(b'{"n":[9007199254740993]}')
        self.assertEqual(v, {"n": [9007199254740993]})


class Floats(unittest.TestCase):
    def test_negative_zero_keeps_sign(self):
        v = L.loads(b"-0.0")
        self.assertIs(type(v), float)
        self.assertEqual(bits(v), bits(-0.0))
        self.assertEqual(math.copysign(1.0, v), -1.0)

    def test_underflow_is_signed_zero(self):
        self.assertEqual(bits(L.loads(b"1e-400")), bits(0.0))
        self.assertEqual(bits(L.loads(b"-1e-400")), bits(-0.0))

    def test_subnormal_is_rounded_not_flushed(self):
        self.assertEqual(bits(L.loads(b"5e-324")), bits(5e-324))
        self.assertEqual(bits(L.loads(b"2.2250738585072014e-308")),
                         bits(2.2250738585072014e-308))

    def test_correct_rounding_ties_to_even(self):
        # 2^53 + 1 is a tie between 2^53 and 2^53 + 2; even wins.
        self.assertEqual(bits(L.loads(b"9007199254740993.0")),
                         bits(9007199254740992.0))
        # The exact midpoint between 1.0 and the next double rounds to 1.0.
        midpoint = b"1.00000000000000011102230246251565404236316680908203125"
        self.assertEqual(bits(L.loads(midpoint)), bits(1.0))
        for text in (b"0.1", b"2.2250738585072011e-308", b"1.7976931348623157e308",
                     b"1E+2", b"-1.5e-3"):
            self.assertEqual(bits(L.loads(text)),
                             bits(json.loads(text.decode())), text)

    def test_overflow_is_refused_with_lexeme_position(self):
        for text in (b"1e400", b"-1e400", b"1e999999999999999999999"):
            with self.assertRaises(L.JSONDecodeError) as cm:
                L.loads(text)
            self.assertEqual(cm.exception.reason, "float_overflow")
            self.assertEqual(cm.exception.pos, 0)
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(b'{"a":[1.5,2e400]}')
        self.assertEqual(cm.exception.reason, "float_overflow")
        self.assertEqual(cm.exception.pos, 10)

    def test_locale_independent(self):
        saved = locale.setlocale(locale.LC_NUMERIC)
        try:
            try:
                locale.setlocale(locale.LC_NUMERIC, "de_DE.UTF-8")
            except locale.Error:
                self.skipTest("de_DE.UTF-8 is not installed")
            self.assertEqual(bits(L.loads(b"1.5")), bits(1.5))
        finally:
            locale.setlocale(locale.LC_NUMERIC, saved)


class UnicodePolicy(unittest.TestCase):
    def test_noncharacters_are_accepted(self):
        self.assertEqual(L.loads(b'"\xef\xb7\x90"'), "\ufdd0")
        self.assertEqual(L.loads(b'"\xef\xbf\xbf"'), "\uffff")
        self.assertEqual(L.loads(b'"\xf4\x8f\xbf\xbe"'), "\U0010fffe")
        self.assertEqual(L.loads(b'"\\uFFFF"'), "\uffff")
        self.assertEqual(L.loads(b'"\\uFDD0"'), "\ufdd0")

    def test_bom_only_at_offset_zero(self):
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(b"\xef\xbb\xbf1")
        self.assertEqual(cm.exception.reason, "byte_order_mark")
        self.assertEqual(L.loads(b'"\xef\xbb\xbf"'), "\ufeff")

    def test_two_character_escapes(self):
        self.assertEqual(L.loads(b'"\\" \\\\ \\/ \\b \\f \\n \\r \\t"'),
                         '" \\ / \b \f \n \r \t')
        self.assertEqual(L.loads(b'"\\u0000"'), "\x00")
        self.assertEqual(L.loads(b'"\\u00e9"'), "\u00e9")

    def test_surrogate_pairs_join(self):
        self.assertEqual(L.loads(b'"\\ud83d\\ude00"'), "\U0001f600")
        self.assertEqual(L.loads(b'"\\uD834\\uDD1E"'), "\U0001d11e")
        self.assertEqual(L.loads(b'"\xf0\x9f\x98\x80"'), "\U0001f600")

    def test_lone_surrogates_are_refused(self):
        for text in (b'"\\ud800"', b'"\\udc00"', b'"\\ud800\\u0041"',
                     b'"\\ud800x"', b'"a\\uD800"'):
            with self.assertRaises(L.JSONDecodeError) as cm:
                L.loads(text)
            self.assertEqual(cm.exception.reason, "unpaired_surrogate", text)

    def test_malformed_escapes(self):
        for text in (b'"\\x"', b'"\\u12"', b'"\\uZZZZ"', b'"\\u00"',
                     b'"\\uD800\\uD800"'):
            with self.assertRaises(L.JSONDecodeError) as cm:
                L.loads(text)
            self.assertIn(cm.exception.reason, ("bad_escape",
                                                "unpaired_surrogate"), text)

    def test_raw_control_bytes_are_refused(self):
        for byte in (b"\x00", b"\x01", b"\x1f"):
            with self.assertRaises(L.JSONDecodeError) as cm:
                L.loads(b'"a' + byte + b'b"')
            self.assertEqual(cm.exception.reason, "control_character")

    def test_invalid_utf8_is_bad_utf8_at_the_end(self):
        cases = (
            b'"\xc0\xaf"',          # overlong 2-byte
            b'"\xe0\x80\xaf"',      # overlong 3-byte
            b'"\xed\xa0\x80"',      # encoded surrogate
            b'"\xf4\x90\x80\x80"',  # above U+10FFFF
            b'"\x80"',              # lone continuation
            b'"\xc2"',              # truncated at a non-boundary
        )
        for text in cases:
            with self.assertRaises(L.JSONDecodeError) as cm:
                L.loads(text)
            self.assertEqual(cm.exception.reason, "bad_utf8", text)
            self.assertEqual(cm.exception.pos, len(text), text)

    def test_truncated_tail_at_block_boundary(self):
        doc = b'"' + b"a" * 62 + b"\xc2"
        self.assertEqual(len(doc), 64)
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(doc)
        self.assertEqual(cm.exception.reason, "bad_utf8")

    def test_result_has_no_surrogates(self):
        v = L.loads(b'"\\ud83d\\ude00\\u0000\\\\"')
        self.assertFalse(any(0xD800 <= ord(ch) <= 0xDFFF for ch in v))


class DuplicateKeys(unittest.TestCase):
    def test_last_value_first_position(self):
        v = L.loads(b'{"a":1,"b":2,"a":3}')
        self.assertEqual(v, {"a": 3, "b": 2})
        self.assertEqual(list(v), ["a", "b"])

    def test_recursive(self):
        v = L.loads(b'{"x":{"k":1,"k":2},"y":[{"k":1,"k":2}]}')
        self.assertEqual(v, {"x": {"k": 2}, "y": [{"k": 2}]})

    def test_decoded_key_equality(self):
        v = L.loads(b'{"\\u0061":1,"a":2}')
        self.assertEqual(v, {"a": 2})
        self.assertEqual(list(v), ["a"])


class Limits(unittest.TestCase):
    def test_input_too_long(self):
        doc = b"1" * ((1 << 20) + 1)
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(doc)
        self.assertEqual(cm.exception.reason, "input_too_long")
        self.assertEqual(cm.exception.pos, len(doc))

    def test_exactly_one_mebibyte_is_read(self):
        doc = b" " * (1 << 20)
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(doc)
        self.assertEqual(cm.exception.reason, "unexpected_end")
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(doc + b" ")
        self.assertEqual(cm.exception.reason, "input_too_long")

    def test_depth_boundary(self):
        self.assertIsInstance(L.loads(b"[" * 128 + b"]" * 128), list)
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(b"[" * 129 + b"]" * 129)
        self.assertEqual(cm.exception.reason, "depth_exceeded")
        self.assertEqual(cm.exception.pos, 128)

    def test_root_container_is_depth_one(self):
        self.assertEqual(L.loads(b"[0]"), [0])


class Errors(unittest.TestCase):
    def refused(self, text, reason):
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(text)
        self.assertEqual(cm.exception.reason, reason, text)
        return cm.exception

    def test_empty_and_whitespace(self):
        self.refused(b"", "unexpected_end")
        self.refused(b" \t\n\r ", "unexpected_end")

    def test_trailing_data(self):
        e = self.refused(b"1 2", "trailing_data")
        self.assertEqual(e.pos, 2)
        self.refused(b"{} []", "trailing_data")
        self.refused(b'{"a":1}x', "trailing_data")
        self.refused(b"[1] // comment", "trailing_data")

    def test_partial_containers_then_malformed(self):
        for text in (b'{"a":[1,}', b'[{"a":1},', b'{"a":', b'[[[',
                     b'{"a":1,', b'[1 2]', b'{"a" 1}'):
            with self.assertRaises(L.JSONDecodeError, msg=text):
                L.loads(text)

    def test_grammar_edges(self):
        for text, reason in (
            (b"{\"a\":1,}", "unexpected_byte"),
            (b"[1,]", "unexpected_byte"),
            (b"{1:2}", "unexpected_byte"),
            (b'{"a":1 "b":2}', "expected_comma"),
            (b'{"a" 1}', "expected_colon"),
            (b"01", "bad_number"),
            (b"+1", "unexpected_byte"),
            (b"1.", "bad_number"),
            (b"1e", "bad_number"),
            (b"tru", "bad_literal"),
            (b"falsy", "bad_literal"),
            (b"nul", "bad_literal"),
            (b"NaN", "unexpected_byte"),
            (b"Infinity", "unexpected_byte"),
            (b"-Infinity", "bad_number"),
            (b'"\\', "unterminated_string"),
        ):
            self.refused(text, reason)

    def test_no_partial_value_is_observable(self):
        # A failure inside a container raises; the container is not returned.
        try:
            L.loads(b'{"a":[1,2,{"b":[3,4,5]},]}/trailing')
        except L.JSONDecodeError as e:
            self.assertTrue(e.reason)
        else:
            self.fail("malformed document was accepted")


class NumberGrammar(unittest.TestCase):
    VALID = [
        b"0", b"-0", b"1", b"-1", b"1234567890",
        b"0.0", b"-0.0", b"0.5", b"1.0", b"-1.5",
        b"1e2", b"1E+2", b"1e-2", b"0.0001", b"-1.5e-3",
        b"5e-324", b"1.7976931348623157e308",
        b"9007199254740993", b"123456789012345678901234567890",
    ]
    INVALID = [
        b"-", b"00", b"01", b"1.", b".1", b"1e", b"1e+", b"1e-", b"+1",
        b"--1", b"1..2", b"1e1e1", b"-.5", b"0x10", b"1_0", b"1.e2",
        b"1e 2", b"1 2",
    ]

    def test_valid_set_matches_stdlib(self):
        for text in self.VALID:
            with self.subTest(text=text):
                mine = L.loads(text)
                ref = json.loads(text.decode())
                if isinstance(ref, float):
                    self.assertIs(type(mine), float)
                    self.assertEqual(bits(mine), bits(ref))
                else:
                    self.assertIs(type(mine), int)
                    self.assertEqual(mine, ref)

    def test_invalid_set_is_refused(self):
        for text in self.INVALID:
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    json.loads(text.decode())
                with self.assertRaises(L.JSONDecodeError):
                    L.loads(text)


class Large(unittest.TestCase):
    def test_one_mebibyte_document(self):
        # 524286 zero members, 1 048 575 bytes, 524 289 events.
        doc = b"[" + b"0," * 524286 + b"0]"
        self.assertLessEqual(len(doc), 1 << 20)
        v = L.loads(doc)
        self.assertEqual(len(v), 524287)
        self.assertEqual(v[-1], 0)

    def test_long_plain_string(self):
        body = b"a" * (1 << 19)
        self.assertEqual(L.loads(b'"' + body + b'"'), body.decode())

    def test_many_escapes_across_blocks(self):
        doc = b'"' + b"\\n" * 50000 + b'"'
        v = L.loads(doc)
        self.assertEqual(v, "\n" * 50000)

    def test_huge_integer_lexeme_at_end_of_document(self):
        # CPython's decimal-string digit cap would refuse this through
        # PyLong_FromString; the frozen policy says the lexeme is exact
        # whatever its length.  Build the expected value with the cap lifted
        # and let loads() use the default cap.
        text = b"7" * 100000
        mine = L.loads(text)
        old = sys.get_int_max_str_digits()
        try:
            sys.set_int_max_str_digits(0)
            expected = int(text.decode())
        finally:
            sys.set_int_max_str_digits(old)
        self.assertEqual(mine, expected)
        self.assertEqual(mine.bit_length(), expected.bit_length())

    def test_huge_negative_integer_beyond_the_cap(self):
        text = b"-" + b"1234567890" * 1000
        mine = L.loads(text)
        old = sys.get_int_max_str_digits()
        try:
            sys.set_int_max_str_digits(0)
            expected = int(text.decode())
        finally:
            sys.set_int_max_str_digits(old)
        self.assertEqual(mine, expected)

    def test_long_integer_with_lowered_digit_cap(self):
        old = sys.get_int_max_str_digits()
        try:
            sys.set_int_max_str_digits(640)
            mine = L.loads(b"9" * 5000)
            sys.set_int_max_str_digits(0)
            expected = int("9" * 5000)
        finally:
            sys.set_int_max_str_digits(old)
        self.assertEqual(mine, expected)

    def test_huge_integer_inside_a_container(self):
        text = b"123456789012345678901234567890"
        self.assertEqual(L.loads(b"[" + text + b"]"),
                         [int(text.decode())])

    def test_key_and_value_cross_block_boundaries(self):
        key = "k" * 63
        doc = ("{" + '"' + key + '":"' + "v" * 63 + '"}').encode()
        self.assertEqual(L.loads(doc), {key: "v" * 63})

    def test_depth_128_with_values(self):
        v = L.loads(b"[" * 128 + b"0" + b"]" * 128)
        depth = 0
        while isinstance(v, list):
            depth += 1
            if not v:
                break
            v = v[-1]
        self.assertGreaterEqual(depth, 127)


class ReferenceComparison(unittest.TestCase):
    """Within the shared language, compare type and value to the stdlib.

    The README names the deltas: noncharacters (the stdlib accepts them too,
    so nothing to compare), exact large integers (the stdlib is exact),
    duplicate keys (the stdlib is last-wins), and float overflow (the stdlib
    returns infinity, this decoder refuses).  Those are asserted as deltas,
    not compared as values.
    """

    CORPUS = [
        b"null", b"true", b"false", b"0", b"-0", b"1", b"-1",
        b"9007199254740993", b"123456789012345678901234567890",
        b"0.0", b"-0.0", b"1.5", b"1e-400", b"5e-324",
        b'"abc"', b'"\\u0000\\u00e9\\ud83d\\ude00"',
        b'"\xef\xbf\xbf"', b'"\xf0\x9f\x98\x80"',
        b"[]", b"{}", b"[1,[2,[3]]]",
        b'{"a":1,"b":[true,false,null],"a":2}',
        b'{"\\u0061":1,"a":2}',
        b'{"n":9007199254740993,"f":-1.5e-3,"s":"x\\ty","z":[]}',
        b" \t\n [ 1 , 2 ] \r ",
    ]

    @staticmethod
    def same(a, b):
        if type(a) is not type(b):
            return False
        if isinstance(a, float):
            return bits(a) == bits(b)
        if isinstance(a, list):
            return len(a) == len(b) and all(map(lambda p: ReferenceComparison.same(*p), zip(a, b)))
        if isinstance(a, dict):
            return (list(a) == list(b)
                    and all(ReferenceComparison.same(a[k], b[k]) for k in a))
        return a == b

    def test_values_match_stdlib(self):
        for text in self.CORPUS:
            with self.subTest(text=text):
                mine = L.loads(text)
                ref = json.loads(text.decode("utf-8"))
                self.assertTrue(self.same(mine, ref), (mine, ref))

    def test_float_overflow_delta(self):
        self.assertEqual(json.loads("1e400"), math.inf)
        with self.assertRaises(L.JSONDecodeError) as cm:
            L.loads(b"1e400")
        self.assertEqual(cm.exception.reason, "float_overflow")

    def test_no_partial_release_loop(self):
        doc = b'{"a":[1,2,{"b":{"c":[3,4,5]}},6],}'
        gc.collect()
        before = sys.getallocatedblocks()
        for _ in range(20000):
            try:
                L.loads(doc)
            except L.JSONDecodeError:
                pass
        gc.collect()
        after = sys.getallocatedblocks()
        self.assertLess(after - before, 200,
                        "repeated refusals of a partial container leak")


if __name__ == "__main__":
    unittest.main()
