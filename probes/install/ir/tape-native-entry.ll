; tape-native-entry.ll -- the release entry module: the exported symbol and the
; adapter body it calls, composed from two provenances of kernel/json/tape_abi.c.
;
; Captured with clang 21.1.8:
;   clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I kernel/json \
;         -I <lean4>/include -S -emit-llvm kernel/json/tape_abi.c
;
; Source sha256: 254f23f795270803546ebd00bfd04d2b7d7a55e18d1568326878acd44ec24ecb
; Wrapper/declaration emission sha256:
;   3f30c8cec96f651367773f071880e50e7faa97f3e09d04678735cdaea0d8e94e
;
; The committed text is two definitions: @leanllvm_json_tape_native (the
; exported symbol) and @run_tape_entry (the adapter both exported wrappers
; call).  @leanllvm_json_tape_native_delivery is omitted: a sibling export, not
; reachable from the symbol the manifest names.
;
; The wrapper and the declarations are from the fresh emission above, reduced
; to the reader's accepted surfaces: the return attribute noundef, the call's
; tail/fastcc, argument attributes, the function group #0 and
; local_unnamed_addr are dropped; the declarations carry no parameter or
; function attributes (a declare's are refused by the reader).  The committed
; wrapper adds the `entry:` block label to the entry block the raw emission
; leaves unlabelled: without it the reader would synthesise a decimal block
; name, and the pinned body literal names the block `entry`.  The
; @run_tape_entry define block below is probes/install/ir/tape-abi.ll's
; committed text, byte-identical, whose own header records the raw emission
; sha256 39db33b1b921d45c0d1b90320e1c49c21ab24f7b617188b7d2c874e16fd40a59 and
; the [48 x i8] alloca rewrite.  Taking that block rather than re-normalising
; the same body here keeps the adapter identical to the text
; LeanLLVM/JSON/Refinement/JsonTapeAbiIR.lean pins.
;
; LeanLLVM/JSON/Refinement/JsonTapeEntryIR.lean pins this text: guards parse the
; file, compare the exported body with nativeEntryFunction, compare the adapter
; with tape-abi.ll's parsed body, and compare the module's call set with the
; release inventory.  The manifest records this file's sha256, text digest,
; length, target triple and data layout.
;
; Record of the module text, measured after writing (this record block is
; excluded from the measurement, because a file cannot contain its own hash):
; the text from the `source_filename` line to the end of the file (including
; the final newline) has
;   sha256   6aea38d51ba40435f85a4e5b09841a327656638ac1fdac37bf20f5486a8d612e
;   fnv1a64  0x847e0ed0170eb493
;   length   5412 bytes
; The whole committed file's sha256, fnv1a64 and byte length are carried in
; LeanLLVM/JSON/Refinement/JsonTapeEntryIR.lean as entrySha256, entryDigest and
; entryLength, measured from these bytes; the module's guards make the text
; digest and length kernel-checked pins, and the whole-file `sha256sum` is
; recorded beside the pins and verified outside Lean against the file (the value
; itself is not a check).
source_filename = "kernel/json/tape_abi.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @lean_alloc_object(i64)
declare void @lean_dec_ref_cold(ptr)
declare void @lean_internal_panic_out_of_memory()
declare void @lean_notify_assert(ptr, i32, ptr)
declare i64 @leanllvm_json_tape_flat(ptr, i64, i64, i64, i64, ptr, i64, ptr)
declare void @llvm.lifetime.end.p0(i64, ptr)
declare void @llvm.lifetime.start.p0(i64, ptr)

define ptr @leanllvm_json_tape_native(ptr %0, i64 %1, i64 %2, i64 %3) {
entry:
  %5 = call ptr @run_tape_entry(ptr %0, i64 %1, i64 %2, i64 %3, ptr @leanllvm_json_tape_flat)
  ret ptr %5
}

define ptr @run_tape_entry(ptr %0, i64 %1, i64 %2, i64 %3, ptr %4) {
entry:
  %6 = alloca [48 x i8]
  %7 = getelementptr i8, ptr %0, i64 4
  %8 = load i32, ptr %7
  %9 = and i32 %8, -16777216
  %10 = icmp eq i32 %9, -134217728
  br i1 %10, label %11, label %14
  11:
  %12 = getelementptr i8, ptr %0, i64 8
  %13 = load i64, ptr %12
  br label %21
  14:
  call void @lean_notify_assert(ptr @.str, i32 751, ptr @.str.1)
  %15 = load i32, ptr %7
  %16 = and i32 %15, -16777216
  %17 = icmp eq i32 %16, -134217728
  %18 = getelementptr i8, ptr %0, i64 8
  %19 = load i64, ptr %18
  br i1 %17, label %21, label %20
  20:
  call void @lean_notify_assert(ptr @.str, i32 751, ptr @.str.1)
  br label %21
  21:
  %22 = phi i64 [ %13, %11 ], [ %19, %14 ], [ %19, %20 ]
  call void @llvm.lifetime.start.p0(i64 48, ptr %6)
  %23 = icmp ugt i64 %22, %1
  %24 = icmp ugt i64 %22, 1073741823
  %25 = or i1 %23, %24
  br i1 %25, label %26, label %47
  26:
  %27 = call ptr @lean_alloc_object(i64 40)
  store i32 1, ptr %27
  %28 = getelementptr i8, ptr %27, i64 4
  %29 = load i32, ptr %28
  %30 = and i32 %29, 65535
  %31 = or i32 %30, -134152192
  store i32 %31, ptr %28
  %32 = getelementptr i8, ptr %27, i64 8
  %33 = getelementptr i8, ptr %27, i64 16
  store i64 16, ptr %33
  %34 = getelementptr i8, ptr %27, i64 24
  store i64 2, ptr %34
  %35 = getelementptr i8, ptr %27, i64 32
  store i64 %22, ptr %35
  store i64 16, ptr %32
  %36 = ptrtoint ptr %0 to i64
  %37 = and i64 %36, 1
  %38 = icmp eq i64 %37, 0
  br i1 %38, label %39, label %115
  39:
  %40 = load i32, ptr %0
  %41 = icmp sgt i32 %40, 1
  br i1 %41, label %42, label %44
  42:
  %43 = add i32 %40, -1
  store i32 %43, ptr %0
  br label %115
  44:
  %45 = icmp eq i32 %40, 0
  br i1 %45, label %115, label %46
  46:
  call void @lean_dec_ref_cold(ptr %0)
  br label %115
  47:
  %48 = getelementptr i8, ptr %0, i64 24
  %49 = shl i64 %22, 3
  %50 = add i64 %49, 16
  %51 = add i64 %49, 40
  %52 = call ptr @lean_alloc_object(i64 %51)
  store i32 1, ptr %52
  %53 = getelementptr i8, ptr %52, i64 4
  %54 = load i32, ptr %53
  %55 = and i32 %54, 65535
  %56 = or i32 %55, -134152192
  store i32 %56, ptr %53
  %57 = getelementptr i8, ptr %52, i64 8
  store i64 16, ptr %57
  %58 = getelementptr i8, ptr %52, i64 16
  store i64 %50, ptr %58
  %59 = getelementptr i8, ptr %52, i64 24
  %60 = getelementptr i8, ptr %52, i64 40
  %61 = call i64 %4(ptr %48, i64 %22, i64 %1, i64 %2, i64 %3, ptr %60, i64 %22, ptr %6)
  %62 = ptrtoint ptr %0 to i64
  %63 = and i64 %62, 1
  %64 = icmp eq i64 %63, 0
  br i1 %64, label %65, label %73
  65:
  %66 = load i32, ptr %0
  %67 = icmp sgt i32 %66, 1
  br i1 %67, label %68, label %70
  68:
  %69 = add i32 %66, -1
  store i32 %69, ptr %0
  br label %73
  70:
  %71 = icmp eq i32 %66, 0
  br i1 %71, label %73, label %72
  72:
  call void @lean_dec_ref_cold(ptr %0)
  br label %73
  73:
  %74 = load i64, ptr %6
  %75 = icmp eq i64 %74, 5
  br i1 %75, label %76, label %77
  76:
  call void @lean_internal_panic_out_of_memory()
  unreachable
  77:
  %78 = getelementptr i8, ptr %6, i64 8
  %79 = load i64, ptr %78
  %80 = shl i64 %79, 8
  %81 = getelementptr i8, ptr %6, i64 16
  %82 = load i64, ptr %81
  %83 = shl i64 %82, 16
  %84 = getelementptr i8, ptr %6, i64 24
  %85 = load i64, ptr %84
  %86 = shl i64 %85, 24
  %87 = or i64 %80, %83
  %88 = or i64 %87, %86
  %89 = or i64 %88, %74
  store i64 %89, ptr %59
  %90 = getelementptr i8, ptr %6, i64 32
  %91 = load i64, ptr %90
  %92 = getelementptr i8, ptr %52, i64 32
  store i64 %91, ptr %92
  %93 = getelementptr i8, ptr %6, i64 40
  %94 = load i64, ptr %93
  %95 = shl i64 %94, 3
  %96 = add i64 %95, 16
  %97 = load i32, ptr %52
  %98 = icmp eq i32 %97, 1
  br i1 %98, label %100, label %99
  99:
  call void @lean_notify_assert(ptr @.str, i32 1235, ptr @.str.3)
  br label %100
  100:
  %101 = load i32, ptr %53
  %102 = and i32 %101, -16777216
  %103 = icmp eq i32 %102, -134217728
  br i1 %103, label %105, label %104
  104:
  call void @lean_notify_assert(ptr @.str, i32 751, ptr @.str.1)
  br label %105
  105:
  %106 = load i64, ptr %58
  %107 = icmp ugt i64 %96, %106
  br i1 %107, label %108, label %109
  108:
  call void @lean_notify_assert(ptr @.str, i32 1236, ptr @.str.4)
  br label %109
  109:
  %110 = load i32, ptr %53
  %111 = and i32 %110, -16777216
  %112 = icmp eq i32 %111, -134217728
  br i1 %112, label %114, label %113
  113:
  call void @lean_notify_assert(ptr @.str, i32 751, ptr @.str.1)
  br label %114
  114:
  store i64 %96, ptr %57
  br label %115
  115:
  %116 = phi ptr [ %52, %114 ], [ %27, %26 ], [ %27, %42 ], [ %27, %44 ], [ %27, %46 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %6)
  ret ptr %116
}
