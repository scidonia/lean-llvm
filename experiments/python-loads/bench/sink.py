"""The sink contract and its replay implementation.

The producer's traversal calls a sink in document order.  This module states
that interface and implements it in Python by replaying the portable record
stream from :mod:`bench.records`.  Replay is diagnostic: it measures Python
object construction from already-observed records, with no parse or traversal.

Span lifetime
-------------

Every body is passed as a ``memoryview``.  A body may borrow the read-only
document (its reference has the top bit set) or may point into producer-owned
scratch (the arena).  Either way it is valid only for the duration of that sink
call; a producer may reuse the scratch on the next event.  A sink that needs
the bytes after the call must copy or decode them synchronously.  The replay
sink below does exactly that: it decodes keys and strings to ``str`` and
converts number lexemes to Python numbers inside the call.

Number contract
---------------

``number(view, kind)`` receives the original lexeme, not a binary64 value.
``kind`` is ``records.NUM_INT`` when the lexeme has no fraction and no
exponent and ``records.NUM_FLOAT`` otherwise.  The declared policy converts an
integral lexeme to an exact Python ``int`` and every other lexeme to a finite
Python ``float``.  A non-finite float is a failure.

Container contract
------------------

``open_object``/``close_object`` and ``open_array``/``close_array`` nest.  A
``key`` belongs to the innermost open object.  On failure the sink may be
discarded; the producer owns releasing a partial result.  Duplicate keys follow
the declared policy, last occurrence wins.
"""

from __future__ import annotations

import math
import struct

from . import records


class ReplayFailure(ValueError):
    def __init__(self, offset: int, message: str) -> None:
        super().__init__(f"failure at byte {offset}: {message}")
        self.offset = offset
        self.message = message


class SinkError(ValueError):
    pass


class ReplaySink:
    """A sink that builds ordinary Python objects."""

    __slots__ = ("_stack", "_root", "_key")

    def __init__(self) -> None:
        self._stack: list[list] = []
        self._root: object = _UNSET
        self._key: str | None = None

    # -- containers ---------------------------------------------------------

    def open_object(self) -> None:
        self._stack.append(["obj", {}, None])

    def close_object(self) -> None:
        self._close("obj", dict)

    def open_array(self) -> None:
        self._stack.append(["arr", [], None])

    def close_array(self) -> None:
        self._close("arr", list)

    def _close(self, kind: str, typ: type) -> None:
        if not self._stack:
            raise SinkError(f"close {kind} with no open container")
        frame = self._stack.pop()
        if frame[0] != kind or not isinstance(frame[1], typ):
            raise SinkError(f"close {kind} does not match open {frame[0]}")
        self._attach(frame[1])

    # -- members ------------------------------------------------------------

    def key(self, view: memoryview) -> None:
        if not self._stack or self._stack[-1][0] != "obj":
            raise SinkError("key outside an object")
        if self._stack[-1][2] is not None:
            raise SinkError("two keys for one value")
        self._stack[-1][2] = str(view, "utf-8")

    def string(self, view: memoryview) -> None:
        self._attach(str(view, "utf-8"))

    def number(self, view: memoryview, kind: int) -> None:
        if kind == records.NUM_INT:
            value = int(bytes(view))
        elif kind == records.NUM_FLOAT:
            value = float(bytes(view))
            if not math.isfinite(value):
                raise SinkError(f"non-finite number {bytes(view)!r}")
        else:
            raise SinkError(f"unknown number kind {kind}")
        self._attach(value)

    def boolean(self, value: bool) -> None:
        self._attach(bool(value))

    def null(self) -> None:
        self._attach(None)

    def fail(self, offset: int, message: str) -> None:
        raise ReplayFailure(offset, message)

    def finish(self) -> object:
        if self._root is _UNSET:
            raise SinkError("record stream ended before a value")
        if self._stack:
            raise SinkError("record stream ended with an open container")
        return self._root

    # -- attach -------------------------------------------------------------

    def _attach(self, value: object) -> None:
        if not self._stack:
            if self._root is not _UNSET:
                raise SinkError("more than one root value")
            self._root = value
            return
        frame = self._stack[-1]
        if frame[0] == "arr":
            frame[1].append(value)
        else:
            key = frame[2]
            if key is None:
                raise SinkError("object value without a key")
            frame[1][key] = value
            frame[2] = None


_UNSET = object()


def replay(prepared: records.Prepared) -> object:
    """Replay a prepared record stream and return the decoded value.

    The loop is written out rather than going through ``records.iter_records``
    so the diagnostic does not spend more time on record dataclasses than on
    the Python construction it exists to measure.
    """

    sink = ReplaySink()
    open_object = sink.open_object
    close_object = sink.close_object
    open_array = sink.open_array
    close_array = sink.close_array
    key = sink.key
    string = sink.string
    number = sink.number
    boolean = sink.boolean
    null = sink.null
    fail = sink.fail

    records_view = prepared.records
    input_view = prepared.input
    arena = prepared.arena
    pos = 0
    n = len(records_view)
    while pos < n:
        tag = records_view[pos]
        pos += 1
        if tag == records.T_OBJ_OPEN:
            open_object()
        elif tag == records.T_OBJ_CLOSE:
            close_object()
        elif tag == records.T_ARR_OPEN:
            open_array()
        elif tag == records.T_ARR_CLOSE:
            close_array()
        elif tag == records.T_KEY:
            length, ref = struct.unpack_from("<IQ", records_view, pos)
            pos += 12
            key(records._body(ref, length, input_view, arena))
        elif tag == records.T_STR:
            length, ref = struct.unpack_from("<IQ", records_view, pos)
            pos += 12
            string(records._body(ref, length, input_view, arena))
        elif tag == records.T_NUM:
            length, ref, kind = struct.unpack_from("<IQB", records_view, pos)
            pos += 13
            number(records._body(ref, length, input_view, arena), kind)
        elif tag == records.T_TRUE:
            boolean(True)
        elif tag == records.T_FALSE:
            boolean(False)
        elif tag == records.T_NULL:
            null()
        elif tag == records.T_FAIL:
            offset, msglen = struct.unpack_from("<QI", records_view, pos)
            pos += 12
            message = bytes(records_view[pos:pos + msglen]).decode("utf-8", "replace")
            pos += msglen
            fail(offset, message)
        else:
            raise SinkError(f"unknown record tag 0x{tag:02x}")
    return sink.finish()
