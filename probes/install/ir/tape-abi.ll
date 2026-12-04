; tape-abi.ll -- the Lean adapter body as emitted by clang -O2.
;
; Captured from kernel/json/tape_abi.c with clang 21.1.8:
;   clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I kernel/json \
;         -I <lean4>/include -S -emit-llvm kernel/json/tape_abi.c
; The committed text is the one `define` @run_tape_entry (the adapter body
; both exported wrappers call).  The normalisation, recorded in the record
; below, removed comments, target/attribute/metadata lines, the promise flags
; (inbounds, nuw, nsw, disjoint), parameter and call-site attributes, alignment
; and metadata attachments, and rewrote the %struct.tape_outcome alloca to
; [48 x i8].  The struct is six i64 fields with no padding, so that rewrite is
; layout-preserving (48 bytes, six 8-byte words); %6 is the outcome slot the
; producer writes and the adapter reads.  None of what was removed carries a
; value: it is a promise, a layout hint or a diagnostic.  The parameter names
; are clang's; the indirect callee is named %4.
;
; Source sha256: 254f23f795270803546ebd00bfd04d2b7d7a55e18d1568326878acd44ec24ecb
; Raw emission with the flags above sha256: 39db33b1b921d45c0d1b90320e1c49c21ab24f7b617188b7d2c874e16fd40a59
; Reapplying the normalisation above to the raw emission reproduces this file
; byte for byte, so the committed text is the measured emission and not a
; transcription of it.
;
; The module LeanLLVM/JSON/Refinement/JsonTapeAbiIR.lean pins this text: its
; #guard parses the file and compares the result with the literal abiBody, so a
; change to either side that the other does not carry fails elaboration.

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
