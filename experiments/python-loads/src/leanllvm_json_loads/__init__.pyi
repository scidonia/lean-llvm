"""Frozen Python surface of the experimental extension module.

The wheel installs this as ``leanllvm_json_loads/__init__.pyi`` beside a
``py.typed`` marker.  The module exports ``loads`` and ``JSONDecodeError``;
``JSONValue`` is the typing alias for a returned value.  Nothing else is part
of the surface, and no callable takes a keyword argument or an option.
"""

from typing import TypeAlias

JSONValue: TypeAlias = (
    None | bool | int | float | str | list["JSONValue"] | dict[str, "JSONValue"]
)

class JSONDecodeError(ValueError):
    """A refused document: ``msg`` is prose, ``pos`` a byte offset, ``reason``
    one of the stable tags listed in README.md.  No other attribute is
    promised (in particular there is no ``.doc``, unlike the stdlib class)."""

    msg: str
    pos: int
    reason: str

def loads(data: bytes, /) -> JSONValue:
    """Decode one JSON document.

    Returns ``None``, ``bool``, ``int``, ``float``, ``str``, ``list`` or
    ``dict``; dicts preserve first-insertion order and last-wins duplicates.
    Raises ``JSONDecodeError`` for a refused document, ``MemoryError`` if the
    build runs out of memory, and ``TypeError`` if ``data`` is not ``bytes``.
    The GIL is held for the whole call.
    """
