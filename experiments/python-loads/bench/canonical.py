"""Type-strict canonical encoding of decoded JSON values.

Two decoders agree here only when every value has the same type and the same
value: ``1`` and ``1.0`` differ, ``-0.0`` and ``0.0`` differ (the sign bit is
in the encoding), object key order does not matter, and array order does.
The encoding is the digest the corpus manifest pins and the one the benchmark
compares after every timed arm, outside the timed region.

The encoding is not JSON.  It exists so that a decoder cannot pass by
coincidence of textual form.
"""

from __future__ import annotations

import hashlib
import math
import struct
from typing import Any


class NotCanonical(ValueError):
    """The value contains something a JSON decode must not produce."""


def _feed(value: Any, out: list[bytes]) -> None:
    if value is None:
        out.append(b"N")
    elif value is True:
        out.append(b"T")
    elif value is False:
        out.append(b"F")
    elif isinstance(value, int):
        out.append(b"I")
        out.append(str(value).encode("ascii"))
        out.append(b";")
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise NotCanonical(f"non-finite float {value!r}")
        out.append(b"D")
        out.append(struct.pack(">d", value))
    elif isinstance(value, str):
        try:
            body = value.encode("utf-8")
        except UnicodeEncodeError as exc:
            raise NotCanonical(f"string is not valid Unicode: {exc}") from None
        out.append(b"S")
        out.append(len(body).to_bytes(8, "big"))
        out.append(body)
    elif isinstance(value, list):
        out.append(b"[")
        out.append(len(value).to_bytes(8, "big"))
        for item in value:
            _feed(item, out)
        out.append(b"]")
    elif isinstance(value, dict):
        for key in value:
            if not isinstance(key, str):
                raise NotCanonical(f"non-string object key {key!r}")
        out.append(b"{")
        out.append(len(value).to_bytes(8, "big"))
        for key in sorted(value):
            _feed(key, out)
            _feed(value[key], out)
        out.append(b"}")
    else:
        raise NotCanonical(f"unexpected decoded type {type(value).__name__}")


def canonical_bytes(value: Any) -> bytes:
    out: list[bytes] = []
    _feed(value, out)
    return b"".join(out)


def canonical_digest(value: Any) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def describe(value: Any, limit: int = 120) -> str:
    """A short type-bearing description for a mismatch message."""

    text = repr(value)
    if len(text) > limit:
        text = text[: limit - 3] + "..."
    return f"{type(value).__name__}: {text}"
