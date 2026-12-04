; The staging slice of the pinned producer, from capture 20261203T165115Z-SbMK7m
; `ir/tape_native.ll`: `@leanllvm_json_tape` (line 4621).
;
; The slice is the document gate and the block loop, plus the two slots the
; loop's stores need:
;
;   entry              the function's own entry block, verbatim (9 allocas, the
;                      gate's length tests, the memset of the outcome, the
;                      branch to the refusal block or the BOM test)
;   26, 27, 29, 32, 36, 40, 41, 55, 56
;                      the gate, verbatim: inputTooLong, the byte-order mark,
;                      the arena arithmetic and `malloc`
;   73, 80             the 64-byte block loop, verbatim
;   117                synthetic: the n = 0 exit, reached from 56's `%72`
;   120                synthetic: the loop's exit, reached from 80's `%116`
;   245                synthetic: the real epilogue phi restricted to the three
;                      gate-exit predecessors the slice contains, and its `ret`
;
; No instruction opcode or operand inside blocks 26-56 and 73/80 is edited.
; The 117/120/245 bodies stand in for code the slice does not follow: 117 is
; the walk's empty-document entry, 120 the walk's caller, 245 the epilogue that
; packs the gate's status.  In the pinned text 26, 40 and 55 branch to 245 and
; 56 to 117 or 73; the branch operands are the pinned ones.
;
; Text normalisation, recorded here because the item owns no strip table:
;
;   * `!tbaa !N` and `!llvm.loop !N` instruction suffixes dropped;
;   * `disjoint` dropped from the two `or disjoint` (%45 in block 41, %99 in
;     block 80): the reader's binary-operation flag reader takes `nuw`/`nsw`
;     only, and `disjoint` is a poison-only hint of the same kind, so no value
;     changes;
;   * the call-site group `#21` kept, with `attributes #21 = { nounwind }`
;     defined at the end (its one member is dropped by the reader); `#22` on
;     the `malloc` call dropped, because `allocsize(0)` is refused at a call
;     site;
;   * call-operand attributes: `noundef`, `dereferenceable(N)` and `range(...)` are dropped;
;     `nonnull`, `align N` and the `malloc` call's `noalias` return are kept where the pinned
;     text writes them (`ptr nonnull %9/%10/%11/%12/%13/%14/%15/%16`, `ptr align 16 %15`,
;     `ptr nonnull %86/%13/%14`, `noalias ptr` at :155) — the reader accepts them, so keeping
;     them is the smaller edit.  `readonly` is not listed: it does not occur in the pinned
;     blocks and the fixture does not drop it.
;   * the `define` line's function attribute group `#5`, and its
;     `attributes #5 = { ... }` line, are dropped: its members are the dropped
;     set (`nounwind`, `sspstrong`, `uwtable`, the target/codegen strings), and
;     the slice keeps no group it does not need;
;
; Scaffolding, not the pinned text:
;   * the pinned entry block is unnamed (the text's branch comments name it
;     `%8`); this file labels it `entry`.  The label is the only change to that
;     block.
;   * `117`, `120` and `245` are synthetic.  `245` carries the pinned phi
;     restricted to the three gate predecessors present here and the pinned
;     `ret`; the pinned block's four `llvm.lifetime.end` calls are omitted, and
;     they are memory no-ops in the modelled call environment (`stageCalls`
;     answers them with the caller's memory and allocator).
;   * `nuw`, `nsw`, `samesign`, `inbounds`, `tail call`, `align N`, `phi` and
;     `select` kept: all are accepted.
;
; The declaration list is the ten symbols the slice's calls name, in plain
; form (a declaration's parameter attributes are refused where a definition's
; are dropped), plus the six named struct types the entry block allocates.
; ModuleID = 'tape-flat-staging'
source_filename = "kernel/json/tape_native.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.loads_sink = type { ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr }
%struct.TapeWriter = type { ptr, i64, i64, ptr, i64, i64, i64, i64, i32 }
%struct.loads_limits = type { i64, i64, i64 }
%struct.loads_error = type { i32, i32, i64 }
%struct.s1_carry = type { i64, i64, i64 }
%struct.s1_masks = type { i64, i64, i64, i64, i64, i64 }

declare i64 @llvm.umax.i64(i64, i64)
declare void @llvm.lifetime.start.p0(i64, ptr)
declare void @llvm.lifetime.end.p0(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @leanllvm_json_s1_masks(ptr, ptr, ptr)
declare i64 @leanllvm_json_entry_b8(ptr, i64, i64, ptr, i64)
declare void @leanllvm_json_escape_list(i64, i64, i64, i64, ptr, ptr, ptr)

define i64 @leanllvm_json_tape(ptr %0, i64 %1, i64 %2, i64 %3, i64 %4, ptr %5, i64 %6, ptr %7) local_unnamed_addr align 64 {
entry:
  %9 = alloca i64, align 8
  %10 = alloca %struct.TapeWriter, align 8
  %11 = alloca %struct.loads_limits, align 8
  %12 = alloca %struct.loads_error, align 8
  %13 = alloca %struct.s1_carry, align 8
  %14 = alloca %struct.s1_masks, align 8
  %15 = alloca [2 x i64], align 16
  %16 = alloca i64, align 8
  %17 = alloca %struct.loads_sink, align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %9) #21
  store i64 0, ptr %9, align 8
  call void @llvm.lifetime.start.p0(i64 72, ptr nonnull %10) #21
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %11) #21
  call void @llvm.lifetime.start.p0(i64 16, ptr nonnull %12) #21
  %18 = getelementptr inbounds nuw i8, ptr %7, i64 8
  %19 = getelementptr inbounds nuw i8, ptr %7, i64 16
  %20 = getelementptr inbounds nuw i8, ptr %7, i64 24
  %21 = getelementptr inbounds nuw i8, ptr %7, i64 32
  %22 = getelementptr inbounds nuw i8, ptr %7, i64 40
  %23 = icmp ugt i64 %1, %2
  %24 = icmp ugt i64 %1, 1073741823
  %25 = or i1 %24, %23
  tail call void @llvm.memset.p0.i64(ptr %7, i8 0, i64 48, i1 false)
  br i1 %25, label %26, label %27

26:                                               ; preds = %8
  store i64 2, ptr %7, align 8
  store i64 %1, ptr %21, align 8
  br label %245

27:                                               ; preds = %8
  %28 = icmp samesign ugt i64 %1, 2
  br i1 %28, label %29, label %41

29:                                               ; preds = %27
  %30 = load i8, ptr %0, align 1
  %31 = icmp eq i8 %30, -17
  br i1 %31, label %32, label %41

32:                                               ; preds = %29
  %33 = getelementptr inbounds nuw i8, ptr %0, i64 1
  %34 = load i8, ptr %33, align 1
  %35 = icmp eq i8 %34, -69
  br i1 %35, label %36, label %41

36:                                               ; preds = %32
  %37 = getelementptr inbounds nuw i8, ptr %0, i64 2
  %38 = load i8, ptr %37, align 1
  %39 = icmp eq i8 %38, -65
  br i1 %39, label %40, label %41

40:                                               ; preds = %36
  store i64 1, ptr %7, align 8
  store i64 16, ptr %18, align 8
  br label %245

41:                                               ; preds = %36, %32, %29, %27
  %42 = add nuw nsw i64 %1, 63
  %43 = lshr i64 %42, 6
  %44 = and i64 %42, 2147483584
  %45 = or i64 %44, 8
  %46 = add nuw nsw i64 %44, 72
  %47 = add nuw nsw i64 %1, 64
  %48 = add nuw nsw i64 %45, %46
  %49 = shl nuw nsw i64 %48, 2
  %50 = add nuw nsw i64 %1, 163
  %51 = add nuw nsw i64 %50, %47
  %52 = add nuw nsw i64 %51, %49
  %53 = tail call noalias ptr @malloc(i64 %52)
  %54 = icmp eq ptr %53, null
  br i1 %54, label %55, label %56

55:                                               ; preds = %41
  store i64 5, ptr %7, align 8
  br label %245

56:                                               ; preds = %41
  %57 = ptrtoint ptr %53 to i64
  %58 = add i64 %57, 15
  %59 = and i64 %58, -16
  %60 = inttoptr i64 %59 to ptr
  %61 = shl nuw nsw i64 %45, 2
  %62 = add i64 %58, %61
  %63 = and i64 %62, -16
  %64 = inttoptr i64 %63 to ptr
  %65 = shl nuw nsw i64 %46, 2
  %66 = add i64 %63, %65
  %67 = inttoptr i64 %66 to ptr
  %68 = add i64 %66, %47
  %69 = inttoptr i64 %68 to ptr
  %70 = getelementptr inbounds nuw i8, ptr %69, i64 3
  tail call void @llvm.memset.p0.i64(ptr %69, i8 0, i64 3, i1 false) #21
  %71 = getelementptr inbounds nuw i8, ptr %70, i64 %1
  tail call void @llvm.memset.p0.i64(ptr %71, i8 0, i64 128, i1 false) #21
  tail call void @llvm.memcpy.p0.p0.i64(ptr %70, ptr %0, i64 %1, i1 false) #21
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %13) #21
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %14) #21
  call void @llvm.lifetime.start.p0(i64 16, ptr nonnull %15) #21
  call void @llvm.memset.p0.i64(ptr align 16 %15, i8 0, i64 16, i1 false)
  call void @llvm.memset.p0.i64(ptr %13, i8 0, i64 24, i1 false) #21
  %72 = icmp eq i64 %1, 0
  br i1 %72, label %117, label %73

73:                                               ; preds = %56
  %74 = getelementptr inbounds nuw i8, ptr %14, i64 8
  %75 = getelementptr inbounds nuw i8, ptr %14, i64 16
  %76 = getelementptr inbounds nuw i8, ptr %14, i64 24
  %77 = getelementptr inbounds nuw i8, ptr %14, i64 32
  %78 = getelementptr inbounds nuw i8, ptr %14, i64 40
  %79 = tail call i64 @llvm.umax.i64(i64 %43, i64 1)
  br label %80

80:                                               ; preds = %73, %80
  %81 = phi i64 [ 0, %73 ], [ %115, %80 ]
  %82 = phi i64 [ 0, %73 ], [ %111, %80 ]
  %83 = phi i64 [ 0, %73 ], [ %104, %80 ]
  %84 = phi i64 [ 0, %73 ], [ %88, %80 ]
  %85 = shl nuw nsw i64 %81, 6
  %86 = getelementptr inbounds nuw i8, ptr %70, i64 %85
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %16) #21
  call void @leanllvm_json_s1_masks(ptr nonnull %86, ptr nonnull %13, ptr nonnull %14) #21
  %87 = load i64, ptr %14, align 8
  %88 = or i64 %87, %84
  %89 = load i64, ptr %74, align 8
  %90 = load i64, ptr %75, align 8
  %91 = load i64, ptr %76, align 8
  %92 = or i64 %87, %91
  %93 = or i64 %92, %89
  %94 = or i64 %93, %90
  %95 = xor i64 %94, -1
  %96 = xor i64 %90, -1
  %97 = and i64 %89, %96
  %98 = shl i64 %95, 1
  %99 = or i64 %98, %83
  %100 = xor i64 %99, -1
  %101 = and i64 %100, %95
  %102 = or i64 %97, %101
  %103 = or i64 %102, %87
  %104 = lshr i64 %95, 63
  %105 = sub nsw i64 %1, %85
  %106 = icmp ult i64 %105, 64
  %107 = shl nsw i64 -1, %105
  %108 = xor i64 %107, -1
  %109 = select i1 %106, i64 %108, i64 -1
  %110 = and i64 %103, %109
  store i64 %110, ptr %16, align 8
  %111 = call i64 @leanllvm_json_entry_b8(ptr %16, i64 %81, i64 1, ptr %60, i64 %82) #21
  %112 = load i64, ptr %77, align 8
  %113 = load i64, ptr %78, align 8
  %114 = load i64, ptr %75, align 8
  call void @leanllvm_json_escape_list(i64 %112, i64 %113, i64 %114, i64 %81, ptr %64, ptr %9, ptr %15) #21
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %16) #21
  %115 = add nuw nsw i64 %81, 1
  %116 = icmp eq i64 %115, %79
  br i1 %116, label %120, label %80

117:                                              ; preds = %56
  ret i64 0

120:                                              ; preds = %80
  ret i64 0

245:                                              ; preds = %55, %40, %26
; (the pinned 245 also has %167 and %243, which this slice does not contain)
  %246 = phi i64 [ 2, %26 ], [ 1, %40 ], [ 5, %55 ]
  ret i64 %246
}

attributes #21 = { nounwind }
