#!/usr/bin/env bash
# build_ablate.sh -- build the parse-only ablation extension.
#
#   CC=clang SRC=<checkout> bash probes/bench/python-delivery/ablate/build_ablate.sh
#
# Every variant is a separate translation unit with its own symbol names, all
# linked into one `pdjson_ablate` module.  The delivery walk copy and the
# yyjson copy are checked against the unmodified sources with every diagnostic
# macro at its default: an object mismatch stops the build, so an ablation
# cannot silently price a different parser.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
src=${SRC:?set SRC to the repository checkout}
cc=${CC:-clang}
py=${PYTHON:-python3}
kdir=$src/kernel/json
ydir=$src/probes/bench/yyjson/build/yyjson-0.13.0/src
out=${OUT:-$here/build}
mkdir -p "$out"

pinc=$("$py" -c 'import sysconfig; print(sysconfig.get_paths()["include"])')
ext=$("$py" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$kdir")

objs=()
for f in s1_block entry escape utf8 tape_native; do
  "$cc" "${kflags[@]}" -c "$kdir/$f.c" -o "$out/$f.o"
  objs+=("$out/$f.o")
done

# ---------------------------------------------------------------- walks ----
# name | FLAT_ABLATE_STORE | FLAT_ABLATE_EXPAND | FLAT_ABLATE_CARRY | NUMVAL
walk_specs=(
  "full 0 0 0 0 0 0"
  "nostore 1 0 0 0 0 0"
  "nodecode 0 1 0 0 0 0"
  "noconv 0 0 1 0 0 0"
  "skel 1 1 1 0 0 0"
  "noscan 0 0 0 1 0 0"
  "nobody 0 0 0 0 1 0"
  "inlbody 0 0 0 0 0 1"
)
walks=()
for spec in "${walk_specs[@]}"; do
  read -r v store decode carry numval body inlinebody <<<"$spec"
  for pol in 0 1; do
    sfx=$([ "$pol" = 1 ] && echo pol || echo nopol)
    "$cc" "${kflags[@]}" \
      -DFLAT_DELIVER=1 -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 \
      -DFLAT_VALIDATE_ONLY=0 -DFLAT_BODYVAL_TABLE=0 -DTW_BODY_VECTOR_TAIL=1 \
      -DFLAT_ABLATE_STORE="$store" -DFLAT_ABLATE_DECODE="$decode" \
      -DFLAT_ABLATE_CARRY="$carry" -DFLAT_ABLATE_NUMVAL="$numval" \
      -DFLAT_ABLATE_BODY="$body" \
      -DFLAT_INLINE_BODY_FAST="$inlinebody" \
      -DFLAT_WALK_NAME="leanllvm_json_walk_diag_${v}_${sfx}" \
      -DFLAT_STAGE2_NAME="stage2_diag_${v}_${sfx}" -DFLAT_POLICY="$pol" \
      -c "$here/walk_diag.c" -o "$out/walk_${v}_${sfx}.o"
    walks+=("$out/walk_${v}_${sfx}.o")
  done
done
objs+=("${walks[@]}")

# Identity check: the diagnostic walk with every ablation at its default is
# the product's delivery walk object, byte for byte.  The product object is
# required: without it the comparison is not made and the run would price a
# walk nobody shipped, so a missing object stops the build.
walk_identity=absent
for pol in 0 1; do
  sfx=$([ "$pol" = 1 ] && echo pol || echo nopol)
  "$cc" "${kflags[@]}" \
    -DFLAT_DELIVER=1 -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 \
    -DFLAT_VALIDATE_ONLY=0 -DFLAT_BODYVAL_TABLE=0 -DTW_BODY_VECTOR_TAIL=1 \
    -DFLAT_WALK_NAME="leanllvm_json_walk_deliver_${sfx}" \
    -DFLAT_STAGE2_NAME="stage2_deliver_${sfx}" -DFLAT_POLICY="$pol" \
    -c "$here/walk_diag.c" -o "$out/walk_identity_${sfx}.o"
  prod="$src/probes/bench/python-delivery/build/tape_deliver_walk_${sfx}.o"
  if [ ! -f "$prod" ]; then
    echo "build_ablate: no product walk object at $prod; build the delivery" \
         "module first (probes/bench/python-delivery/build.sh)" >&2
    exit 3
  fi
  objcopy -O binary "$out/walk_identity_${sfx}.o" "$out/walk_identity_${sfx}.bin"
  objcopy -O binary "$prod" "$out/walk_product_${sfx}.bin"
  diag_sha=$(sha256sum "$out/walk_identity_${sfx}.bin" | cut -d' ' -f1)
  prod_sha=$(sha256sum "$out/walk_product_${sfx}.bin" | cut -d' ' -f1)
  if cmp -s "$out/walk_identity_${sfx}.bin" "$out/walk_product_${sfx}.bin"; then
    echo "build_ablate: walk_identity ${sfx} equal (diag $diag_sha, product $prod_sha)"
    walk_identity=equal
  else
    echo "build_ablate: walk_identity ${sfx} DIFFERS (diag $diag_sha, product $prod_sha)" >&2
    walk_identity=differ
    exit 3
  fi
done

# --------------------------------------------------------------- entries ---
# name | extra tape_flat flags | walk variant the entry calls
entry_specs=(
  "diag_full|-|full"
  "diag_nostore|-|nostore"
  "diag_nodecode|-|nodecode"
  "diag_noconv|-|noconv"
  "diag_skel|-|skel"
  "diag_noscan|-|noscan"
  "diag_nobody|-|nobody"
  "diag_inlbody|-|inlbody"
  "diag_noutf8|-DFLAT_ABLATE_UTF8=1|full"
  "diag_stage1|-DFLAT_STAGE1_ONLY=1|full"
  "diag_s1_noutf8|-DFLAT_STAGE1_ONLY=1 -DFLAT_ABLATE_UTF8=1|full"
  "diag_s1_noesc|-DFLAT_STAGE1_ONLY=1 -DFLAT_ABLATE_ESCLIST=1|full"
  "diag_s1_noentry|-DFLAT_STAGE1_ONLY=1 -DFLAT_ABLATE_ENTRY=1|full"
  "diag_s1_masks|-DFLAT_STAGE1_ONLY=1 -DFLAT_ABLATE_UTF8=1 -DFLAT_ABLATE_ESCLIST=1 -DFLAT_ABLATE_ENTRY=1|full"
)
for spec in "${entry_specs[@]}"; do
  IFS='|' read -r name extra walkv <<<"$spec"
  extra_args=()
  for a in $extra; do [ "$a" = "-" ] || extra_args+=("$a"); done
  "$cc" "${kflags[@]}" -DFLAT_DELIVER=1 -DFLAT_INLINE_S1=1 \
    -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 "${extra_args[@]}" \
    -DFLAT_ENTRY_NAME="leanllvm_json_tape_deliver_${name}" \
    -DFLAT_WALK_NOPOL="leanllvm_json_walk_diag_${walkv}_nopol" \
    -DFLAT_WALK_POL="leanllvm_json_walk_diag_${walkv}_pol" \
    -c "$kdir/tape_flat.c" -o "$out/entry_${name}.o"
  objs+=("$out/entry_${name}.o")
done

# ---------------------------------------------------------------- yyjson ---
# name | STORE | DECODE | NUMCONV
yy_specs=(
  "full 1 1 1"
  "nostore 0 1 1"
  "nodecode 1 0 1"
  "noconv 1 1 0"
  "skel 0 0 0"
)
yflags=(-std=c11 -O3 -DNDEBUG -Wall -Wextra -fPIC -I "$ydir")
for spec in "${yy_specs[@]}"; do
  read -r v store decode numconv <<<"$spec"
  keep=(--keep-global-symbol="yy_diag_${v}_parse"
        --keep-global-symbol="yy_diag_${v}_free")
  [ "$v" = full ] && keep+=(--keep-global-symbol=yy_diag_setup)
  "$cc" "${yflags[@]}" -DYYJSON_DIAG_NAME="yy_diag_${v}" \
    -DYYJSON_DIAG_STORE="$store" -DYYJSON_DIAG_DECODE="$decode" \
    -DYYJSON_DIAG_NUMCONV="$numconv" \
    -c "$here/yyjson_diag.c" -o "$out/yy_${v}_raw.o"
  objcopy "${keep[@]}" "$out/yy_${v}_raw.o" "$out/yy_${v}.o"
  objs+=("$out/yy_${v}.o")
done

# The unmodified source, non-LTO, beside the diagnostic copies: the yyjson
# reference and their calibration.
"$cc" "${yflags[@]}" -c "$ydir/yyjson.c" -o "$out/yy_base.o"
objs+=("$out/yy_base.o")

# Identity check: the yyjson copy with every diagnostic macro at 1, its
# appended entry stripped, is the pinned source's object.  Compile both with
# the same non-LTO flags so the comparison is meaningful.
awk '/#endif \/\* YYJSON_DISABLE_UTILS \*\//{print; exit} {print}' \
  "$here/yyjson_diag.c" > "$out/yyjson_cmp.c"
"$cc" "${yflags[@]}" -c "$out/yyjson_cmp.c" -o "$out/yyjson_cmp_diag.o"
"$cc" "${yflags[@]}" -c "$ydir/yyjson.c" -o "$out/yyjson_cmp_orig.o"
objcopy -O binary "$out/yyjson_cmp_diag.o" "$out/yyjson_cmp_diag.bin"
objcopy -O binary "$out/yyjson_cmp_orig.o" "$out/yyjson_cmp_orig.bin"
yy_diag_sha=$(sha256sum "$out/yyjson_cmp_diag.bin" | cut -d' ' -f1)
yy_orig_sha=$(sha256sum "$out/yyjson_cmp_orig.bin" | cut -d' ' -f1)
if cmp -s "$out/yyjson_cmp_diag.bin" "$out/yyjson_cmp_orig.bin"; then
  echo "build_ablate: yyjson_identity equal (diag $yy_diag_sha, pinned $yy_orig_sha)"
  yyjson_identity=equal
else
  echo "build_ablate: yyjson_identity DIFFERS (diag $yy_diag_sha, pinned $yy_orig_sha)" >&2
  yyjson_identity=differ
  exit 3
fi

# ---------------------------------------------------------------- module ---
extflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -fPIC -shared
          -I "$pinc" -I "$kdir" -I "$ydir")
"$cc" "${extflags[@]}" "$here/ablate_pdjson.c" "${objs[@]}" \
  -o "$out/pdjson_ablate$ext"

{
  echo "compiler=$("$cc" --version | head -1)"
  echo "compiler_path=$(command -v "$cc")"
  echo "python=$("$py" -VV | tr '\n' ' ')"
  echo "ext_suffix=$ext"
  echo "kernel_flags=${kflags[*]}"
  echo "yyjson_flags=${yflags[*]}"
  echo "source_tape_flat_c_sha256=$(sha256sum "$kdir/tape_flat.c" | cut -d' ' -f1)"
  echo "source_walk_diag_c_sha256=$(sha256sum "$here/walk_diag.c" | cut -d' ' -f1)"
  echo "source_yyjson_diag_c_sha256=$(sha256sum "$here/yyjson_diag.c" | cut -d' ' -f1)"
  echo "source_yyjson_c_sha256=$(sha256sum "$ydir/yyjson.c" | cut -d' ' -f1)"
  echo "walk_identity=$walk_identity"
  echo "yyjson_identity=$yyjson_identity"
  echo "product_walk_object=$src/probes/bench/python-delivery/build"
  echo "module_sha256=$(sha256sum "$out/pdjson_ablate$ext" | cut -d' ' -f1)"
  echo "built_utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
} | tee "$out/build-info.txt"

echo "build_ablate: $out/pdjson_ablate$ext"
