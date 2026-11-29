"""Build the experimental ``leanllvm-json-loads`` wheel.

Every flag below is pinned by ``run-manifest.md`` §5: the baseline kernel's
``-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
-falign-functions=64`` from ``tests/json-fair/run.sh``.  ``-fPIC`` is added
because the product here is a shared object rather than the baseline
executables; it changes no optimisation decision.

The walk is the experiment's own copy under ``walk/``: no file under
``kernel/`` is read at build time.
"""

import os
import sysconfig

from setuptools import Extension, setup

HERE = os.path.dirname(os.path.abspath(__file__))
WALK = os.path.join("walk")
INCLUDE = os.path.join("include")

# On a multiarch distribution `pyconfig.h` lives one level beside the
# interpreter's `include` directory (`/usr/include/<multiarch>/python3.12`);
# setuptools passes only the latter.  Add the platform directory when it
# exists, so the pinned clang (which has no implicit multiarch include) finds
# the same headers `sysconfig` names.
_includes = [INCLUDE, WALK]
_pyinclude = sysconfig.get_paths().get("include", "")
_multilib = sysconfig.get_config_var("MULTIARCH")
if _pyinclude and _multilib:
    # pyconfig.h includes <multiarch/pythonX.Y/pyconfig.h>, so the search path
    # needs the directory that *contains* multiarch.
    _root = os.path.dirname(_pyinclude)  # /usr/include
    _plat = os.path.join(_root, _multilib, os.path.basename(_pyinclude))
    if os.path.isdir(_plat) and _root not in _includes:
        _includes.append(_root)

CFLAGS = [
    "-O2",
    "-march=x86-64-v3",
    "-mpclmul",
    "-std=gnu11",
    "-falign-loops=64",
    "-falign-functions=64",
]

SOURCES = [
    os.path.join("src", "module.c"),
    os.path.join(WALK, "loads_run.c"),
    os.path.join(WALK, "stage2_noevent.c"),
    os.path.join(WALK, "escape.c"),
    os.path.join(WALK, "s1_block.c"),
    os.path.join(WALK, "entry.c"),
    os.path.join(WALK, "utf8.c"),
]

extension = Extension(
    "leanllvm_json_loads._loads",
    sources=SOURCES,
    include_dirs=_includes,
    extra_compile_args=CFLAGS + ["-fPIC"],
    language="c",
)

setup(
    name="leanllvm-json-loads",
    version="0.0.1",
    description="Experimental loads() from the native JSON walk",
    long_description=open(os.path.join(HERE, "README.md"), encoding="utf-8").read(),
    long_description_content_type="text/markdown",
    package_dir={"": "src"},
    packages=["leanllvm_json_loads"],
    package_data={"leanllvm_json_loads": ["__init__.pyi", "py.typed"]},
    ext_modules=[extension],
    python_requires="==3.12.*",
    zip_safe=False,
)
