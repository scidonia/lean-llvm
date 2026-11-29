"""The sink's portable record stream.

The producer's traversal observes a document and emits records; a replay sink
in Python reads the same records and constructs ordinary Python objects.  This
module owns the wire format and an encoder that turns an already-decoded value
back into records, so the construction cost can be measured without running a
parser.

Format ``PYJSONR1`` (little-endian)::

    magic       8 bytes  b"PYJSONR1"
    input_len   u64
    arena_len   u64
    input       input_len bytes
    arena       arena_len bytes
    records     until end of file

Each record starts with a tag byte:

    0x01 object open     0x02 object close
    0x03 array open      0x04 array close
    0x05 key             0x06 string
    0x07 number          0x08 true
    0x09 false           0x0A null
    0x0B failure

KEY and STR carry ``u32 length`` then ``u64 reference``.  NUM carries
``u32 length``, ``u64 reference`` and ``u8 kind`` (0: integral lexeme,
1: fraction/exponent lexeme).  A reference whose top bit is set names an offset
in the input; a reference whose top bit is clear names an offset in the arena.
The length is always the byte length of the body at that offset.  FAIL carries
``u64 input offset``, ``u32 message length`` and the message bytes.

A borrowed body may point into the read-only input for the duration of one sink
call.  An arena body points into scratch; a streaming producer is allowed to
reuse it after the call returns.  Both expire when the sink call returns, so a
sink must decode or copy synchronously.  This is the contract the replay sink
implements.
"""

from __future__ import annotations

import hashlib
import struct
from dataclasses import dataclass
from typing import Any, Iterator

MAGIC = b"PYJSONR1"
T_OBJ_OPEN = 0x01
T_OBJ_CLOSE = 0x02
T_ARR_OPEN = 0x03
T_ARR_CLOSE = 0x04
T_KEY = 0x05
T_STR = 0x06
T_NUM = 0x07
T_TRUE = 0x08
T_FALSE = 0x09
T_NULL = 0x0A
T_FAIL = 0x0B

NUM_INT = 0
NUM_FLOAT = 1

INPUT_BIT = 1 << 63
REF_MASK = INPUT_BIT - 1


@dataclass(frozen=True)
class Record:
    tag: int
    length: int = 0
    ref: int = 0
    kind: int = 0
    offset: int = 0
    message: memoryview | bytes = b""


class RecordError(ValueError):
    pass


def _ref(arena: bytearray, body: bytes) -> int:
    if len(arena) + len(body) > REF_MASK:
        raise RecordError("arena overflow")
    off = len(arena)
    arena.extend(body)
    return off


def _emit(records: bytearray, value: Any, arena: bytearray) -> None:
    if value is None:
        records.append(T_NULL)
    elif value is True:
        records.append(T_TRUE)
    elif value is False:
        records.append(T_FALSE)
    elif isinstance(value, int):
        body = str(value).encode("ascii")
        off = _ref(arena, body)
        records.append(T_NUM)
        records.extend(struct.pack("<IQB", len(body), off, NUM_INT))
    elif isinstance(value, float):
        if value != value or value in (float("inf"), float("-inf")):
            raise RecordError("cannot encode a non-finite number")
        body = repr(value).encode("ascii")
        off = _ref(arena, body)
        records.append(T_NUM)
        records.extend(struct.pack("<IQB", len(body), off, NUM_FLOAT))
    elif isinstance(value, str):
        body = value.encode("utf-8")
        off = _ref(arena, body)
        records.append(T_STR)
        records.extend(struct.pack("<IQ", len(body), off))
    elif isinstance(value, list):
        records.append(T_ARR_OPEN)
        for item in value:
            _emit(records, item, arena)
        records.append(T_ARR_CLOSE)
    elif isinstance(value, dict):
        records.append(T_OBJ_OPEN)
        for key, item in value.items():
            if not isinstance(key, str):
                raise RecordError(f"non-string key {key!r}")
            body = key.encode("utf-8")
            off = _ref(arena, body)
            records.append(T_KEY)
            records.extend(struct.pack("<IQ", len(body), off))
            _emit(records, item, arena)
        records.append(T_OBJ_CLOSE)
    else:
        raise RecordError(f"cannot encode {type(value).__name__}")


def encode(value: Any, input_bytes: bytes = b"") -> bytes:
    """Encode an already-decoded value as a record stream.

    All bodies go to the arena.  ``input_bytes`` may be supplied by a producer
    that wants to test borrowed spans; this encoder does not use it.
    """

    arena = bytearray()
    records = bytearray()
    _emit(records, value, arena)
    header = MAGIC + struct.pack("<QQ", len(input_bytes), len(arena))
    return header + input_bytes + bytes(arena) + bytes(records)


@dataclass(frozen=True)
class Prepared:
    digest: str
    input: memoryview
    arena: memoryview
    records: memoryview
    count: int

    @property
    def blob_sha256(self) -> str:
        return self.digest


def prepare(blob: bytes) -> Prepared:
    if len(blob) < len(MAGIC) + 16 or blob[: len(MAGIC)] != MAGIC:
        raise RecordError("not a PYJSONR1 record stream")
    input_len, arena_len = struct.unpack_from("<QQ", blob, len(MAGIC))
    pos = len(MAGIC) + 16
    end_input = pos + input_len
    end_arena = end_input + arena_len
    if end_arena > len(blob):
        raise RecordError("record stream header overruns the file")
    view = memoryview(blob)
    records = view[end_arena:]
    return Prepared(
        digest=hashlib.sha256(blob).hexdigest(),
        input=view[pos:end_input],
        arena=view[end_input:end_arena],
        records=records,
        count=count_records(records),
    )


def count_records(records: memoryview) -> int:
    """Count records without resolving any body."""

    pos = 0
    n = len(records)
    count = 0
    while pos < n:
        tag = records[pos]
        pos += 1
        count += 1
        if tag in (T_OBJ_OPEN, T_OBJ_CLOSE, T_ARR_OPEN, T_ARR_CLOSE,
                   T_TRUE, T_FALSE, T_NULL):
            continue
        if tag in (T_KEY, T_STR):
            if pos + 12 > n:
                raise RecordError("truncated key/string record")
            pos += 12
        elif tag == T_NUM:
            if pos + 13 > n:
                raise RecordError("truncated number record")
            pos += 13
        elif tag == T_FAIL:
            if pos + 12 > n:
                raise RecordError("truncated failure record")
            _, msglen = struct.unpack_from("<QI", records, pos)
            pos += 12 + msglen
            if pos > n:
                raise RecordError("truncated failure message")
        else:
            raise RecordError(f"unknown record tag 0x{tag:02x}")
    return count


def iter_records(
    records: memoryview,
    input_view: memoryview | None,
    arena: memoryview | None,
) -> Iterator[Record]:
    pos = 0
    n = len(records)
    while pos < n:
        tag = records[pos]
        pos += 1
        if tag in (T_OBJ_OPEN, T_OBJ_CLOSE, T_ARR_OPEN, T_ARR_CLOSE,
                   T_TRUE, T_FALSE, T_NULL):
            yield Record(tag)
        elif tag in (T_KEY, T_STR):
            if pos + 12 > n:
                raise RecordError("truncated key/string record")
            length, ref = struct.unpack_from("<IQ", records, pos)
            pos += 12
            body = _body(ref, length, input_view, arena)
            yield Record(tag, length=length, ref=ref, message=body)
        elif tag == T_NUM:
            if pos + 13 > n:
                raise RecordError("truncated number record")
            length, ref, kind = struct.unpack_from("<IQB", records, pos)
            pos += 13
            if kind not in (NUM_INT, NUM_FLOAT):
                raise RecordError(f"unknown number kind {kind}")
            body = _body(ref, length, input_view, arena)
            yield Record(tag, length=length, ref=ref, kind=kind, message=body)
        elif tag == T_FAIL:
            if pos + 12 > n:
                raise RecordError("truncated failure record")
            offset, msglen = struct.unpack_from("<QI", records, pos)
            pos += 12
            if pos + msglen > n:
                raise RecordError("truncated failure message")
            message = bytes(records[pos:pos + msglen])
            pos += msglen
            yield Record(tag, offset=offset, message=message)
        else:
            raise RecordError(f"unknown record tag 0x{tag:02x}")


def _body(
    ref: int,
    length: int,
    input_view: memoryview | None,
    arena: memoryview | None,
) -> memoryview:
    if ref & INPUT_BIT:
        if input_view is None:
            raise RecordError("borrowed body without an input buffer")
        off = ref & REF_MASK
        if off + length > len(input_view):
            raise RecordError("borrowed body overruns the input")
        return input_view[off:off + length]
    if arena is None:
        raise RecordError("arena body without an arena buffer")
    if ref + length > len(arena):
        raise RecordError("arena body overruns the arena")
    return arena[ref:ref + length]
