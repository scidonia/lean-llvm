"""Experimental ``loads()`` built on the native JSON walk.

The public surface is the frozen one (``loads.pyi``): :func:`loads` takes one
positional ``bytes`` and returns an ordinary Python value or raises
:class:`JSONDecodeError`.  ``_loads`` is the extension module; this package
only re-exports its two names.

The GIL is held for the whole call.  No Python bytecode runs between the
walk's sink callbacks, and other threads are blocked for the duration of a
call.
"""

from ._loads import JSONDecodeError, loads

__all__ = ["JSONDecodeError", "loads"]
