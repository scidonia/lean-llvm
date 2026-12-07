; The staging slice of the pinned producer, from capture 20261207T200542Z-Q6Q5CC
; (`ir/tape_native.ll:4621`; capture directory
; `.lake/build/native-tape-ir/20261207T200542Z-Q6Q5CC/`, manifest `manifest.tsv`,
; checksums `SHA256SUMS`).  The capture was made at revision `794e816` by
;
;   nix develop -c bash probes/bench/native-tape-ir.sh capture
;
; and `SHA256SUMS` records its `ir/tape_native.ll` sha256
; (`08469f398fb8ffc81c64641c7abce3913f0a783e832d92c9cee6e2c1bef7b3cd`).  The
; text below is derived from that file, never retyped from an earlier copy of
; it.
;
; This file is not a Lake input: `Base.lean` reads it with `include_str` and
; `JsonTapeEntryIR.lean` pins its digest and length, so a fixture-only edit
; does not by itself re-elaborate either module's guards. Both are checked by
; elaborating them from source,
;
;   nix develop -c lake env lean LeanLLVM/JSON/Refinement/JsonTapeStaging/Base.lean
;   nix develop -c lake env lean LeanLLVM/JSON/Refinement/JsonTapeEntryIR.lean
;
;
; The slice is the document gate, the sixty-four-byte block loop, and the real
; post-loop through the walk call:
;
;   entry              the function's own entry block, verbatim (9 allocas, the
;                      gate's length tests, the memset of the outcome, the
;                      branch to the refusal block or the BOM test)
;   26, 27, 29, 32, 36, 40, 41, 55, 56
;                      the gate, verbatim: inputTooLong, the byte-order mark,
;                      the arena arithmetic and `malloc`
;   73, 80             the 64-byte block loop, verbatim
;   117, 120           the n = 0 and non-empty entries to the UTF-8 check,
;                      verbatim: the `leanllvm_json_utf8` call, its `icmp eq`
;                      on the result, and the branch to 168 or 167
;   124, 127, 130, 134, 137, 141, 145, 149, 154, 157, 160, 163
;                      the tail-completeness walk, verbatim: the backward
;                      scan, the `select` at 141, the phi at 149, the lead
;                      byte's class tests and the length test at 163
;   167                the refusal arm, verbatim: `free`, the outcome writes
;                      (status 1, reason 7, offset n) and the branch to 245
;   168                the writer stores, verbatim: the two phis at 169/170,
;                      the limits and `TapeWriter` fields, and the zeroed
;                      24-byte slots
;   180, 182, 186, 188, 195, 199, 202
;                      the `any_hi` prefilter and the walk supply, verbatim:
;                      the 32-byte vector scan, the byte switch, the phi at
;                      203, the `store i32` at `%10 + 64`, the sink's memcpy
;                      from the module constant, its `tw` store, and the
;                      `leanllvm_json_walk` call
;   245                synthetic: the real epilogue phi restricted to the gate
;                      exits and 167 (status 1), and its `ret`
;
; No instruction opcode or operand inside blocks 26-56, 73/80 and 117-202 is
; edited.  The 245 body stands in for the epilogue: only its phi's incoming list
; is restricted, because block 243 (the walk's status relay) is not in the
; slice.  The slice ends at the walk call `%206`; block 202's real terminator is
; the `switch i32 %206` whose arms are blocks 207 and later, which the slice
; does not contain, so 202 is terminated by a synthetic `ret i64 0`.
;
; Text normalisation, recorded here because the item owns no strip table:
;
;   * `!tbaa !N` instruction suffixes dropped;
;   * `!llvm.loop !N` suffixes on the back-edge terminators (80, 127, 134, 141,
;     188, 199) dropped: the reader refuses a metadata attachment on a
;     terminator;
;   * `disjoint` dropped from the two `or disjoint` (%45 in block 41, %99 in
;     block 80): the reader's binary-operation flag reader takes `nuw`/`nsw`
;     only, and `disjoint` is a poison-only hint of the same kind, so no value
;     changes;
;   * the call-site group `#21` kept, with `attributes #21 = { nounwind }`
;     defined at the end (its one member is dropped by the reader); `#22` on the
;     `malloc` call dropped, because `allocsize(0)` is refused at a call site;
;   * call-operand attributes:
;     - `noundef`, `dereferenceable(N)` and `range(...)` are dropped from every
;       call site;
;     - `nonnull` survives on the `llvm.lifetime.start.p0`/`llvm.lifetime.end.p0`
;       calls that take the entry and gate slots (`%9`-`%16`, `%13`/`%14`/`%15`)
;       and on `leanllvm_json_s1_masks` (`%86`/`%13`/`%14`); it is dropped on
;       block 202's `llvm.lifetime.start.p0` for `%17` and on every other call
;       operand;
;     - `align N` survives on `%15` (`align 16`), `%177` (`align 8`), and both
;       operands of block 202's `memcpy` (`%17` and the sink global, `align 8`);
;       it is dropped on the remaining call operands: the entry `memset` for
;       `%7`, the two `memset`s for `%69`/`%71`, the `memcpy` for `%70`/`%0`, and
;       the `memset` for `%13`;
;     - the `malloc` call keeps its `noalias` return.
;     The reader accepts either spelling, so each drop is a choice rather than a
;     requirement.  `readonly` does not occur in the pinned blocks;
;   * the `define` line's function attribute group `#5`, the return attribute
;     `range(i64 0, 6)`, and `%7`'s
;     `writeonly captures(none) initializes((0, 48))` are dropped, together with
;     the line `attributes #5 = { ... }`: the group's members are the dropped
;     set (`nounwind`, `sspstrong`, `uwtable`, the target/codegen strings), and
;     the slice keeps no group it does not need;
;   * `icmp samesign ugt` at 182 is kept: the reader accepts and drops
;     `samesign`;
;   * the vector scan's `splat (i8 N)` operands and the `<32 x i8>` /
;     `<32 x i1>` load, `and`, `icmp`, `bitcast` and `switch` shapes are the
;     emitted ones, kept as written.
;
; Scaffolding, not the pinned text:
;   * the pinned entry block is unnamed (the text's branch comments name it
;     `%8`); this file labels it `entry`.  The label is the only change to that
;     block.
;   * 245 is synthetic in the restricted sense above.  The pinned block's four
;     `llvm.lifetime.end` calls are omitted, and they are memory no-ops in the
;     modelled call environment (`stageCalls` answers them with the caller's
;     memory and allocator).
;   * block 202's `switch i32 %206` and blocks 207+ are omitted; a synthetic
;     `ret i64 0` ends the slice after the walk call.
;   * `@__const.leanllvm_json_tape.sink` is the capture's own global
;     initializer, included because block 202's `memcpy` reads it (80 bytes).
;     Its `@tw_*` callee references are not materialised: the reader drops a
;     global's initializer, so the sink's bytes come from a Lean-side model
;     definition (`sinkBytes`, once stated).
;   * `nuw`, `nsw`, `samesign`, `inbounds`, `tail call`, `align N`, `phi` and
;     `select` kept: all are accepted.
;
; The declaration list is the twelve symbols the slice's calls name, in plain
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

@__const.leanllvm_json_tape.sink = private unnamed_addr constant %struct.loads_sink { ptr null, ptr @tw_open_object, ptr @tw_close_object, ptr @tw_open_array, ptr @tw_close_array, ptr @tw_key, ptr @tw_string, ptr @tw_number, ptr @tw_boolean, ptr @tw_null }, align 8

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
declare i64 @leanllvm_json_utf8(ptr, i64, i32)
declare i32 @leanllvm_json_walk(ptr, ptr, i64, ptr, i64, ptr, i64, ptr, i64, ptr, ptr, ptr)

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
  %118 = tail call i64 @leanllvm_json_utf8(ptr %70, i64 %1, i32 0) #21
  %119 = icmp eq i64 %118, 0
  br i1 %119, label %168, label %167

120:                                              ; preds = %80
  %121 = icmp eq i64 %88, 0
  %122 = call i64 @leanllvm_json_utf8(ptr %70, i64 %1, i32 0) #21
  %123 = icmp eq i64 %122, 0
  br i1 %123, label %124, label %167

124:                                              ; preds = %120
  %125 = add nsw i64 %1, -1
  %126 = icmp eq i64 %125, 0
  br i1 %126, label %149, label %145

127:                                              ; preds = %145
  %128 = add nsw i64 %1, -2
  %129 = icmp eq i64 %128, 0
  br i1 %129, label %149, label %130

130:                                              ; preds = %127
  %131 = getelementptr inbounds nuw i8, ptr %70, i64 %128
  %132 = load i8, ptr %131, align 1
  %133 = icmp slt i8 %132, -64
  br i1 %133, label %134, label %149

134:                                              ; preds = %130
  %135 = add nsw i64 %1, -3
  %136 = icmp eq i64 %135, 0
  br i1 %136, label %149, label %137

137:                                              ; preds = %134
  %138 = getelementptr i8, ptr %69, i64 %1
  %139 = load i8, ptr %138, align 1
  %140 = icmp slt i8 %139, -64
  br i1 %140, label %141, label %149

141:                                              ; preds = %137
  %142 = add nsw i64 %1, -4
  %143 = icmp eq i64 %142, 0
  %144 = select i1 %143, i64 0, i64 %142
  br label %149

145:                                              ; preds = %124
  %146 = getelementptr inbounds nuw i8, ptr %70, i64 %125
  %147 = load i8, ptr %146, align 1
  %148 = icmp slt i8 %147, -64
  br i1 %148, label %127, label %149

149:                                              ; preds = %141, %145, %127, %130, %134, %137, %124
  %150 = phi i64 [ 0, %124 ], [ 0, %127 ], [ %125, %145 ], [ %128, %130 ], [ 0, %134 ], [ %135, %137 ], [ %144, %141 ]
  %151 = getelementptr inbounds nuw i8, ptr %70, i64 %150
  %152 = load i8, ptr %151, align 1
  %153 = icmp sgt i8 %152, -1
  br i1 %153, label %163, label %154

154:                                              ; preds = %149
  %155 = add nsw i8 %152, 62
  %156 = icmp ult i8 %155, 30
  br i1 %156, label %163, label %157

157:                                              ; preds = %154
  %158 = and i8 %152, -16
  %159 = icmp eq i8 %158, -32
  br i1 %159, label %163, label %160

160:                                              ; preds = %157
  %161 = add nsw i8 %152, 16
  %162 = icmp ult i8 %161, 5
  br i1 %162, label %163, label %167

163:                                              ; preds = %149, %154, %157, %160
  %164 = phi i64 [ 1, %149 ], [ 2, %154 ], [ 3, %157 ], [ 4, %160 ]
  %165 = sub nsw i64 %1, %150
  %166 = icmp eq i64 %165, %164
  br i1 %166, label %168, label %167

167:                                              ; preds = %120, %160, %163, %117
  call void @free(ptr %53) #21
  store i64 1, ptr %7, align 8
  store i64 7, ptr %18, align 8
  store i64 %1, ptr %21, align 8
  call void @llvm.lifetime.end.p0(i64 16, ptr nonnull %15) #21
  call void @llvm.lifetime.end.p0(i64 48, ptr nonnull %14) #21
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %13) #21
  br label %245

168:                                              ; preds = %117, %163
  %169 = phi i1 [ %121, %163 ], [ true, %117 ]
  %170 = phi i64 [ %111, %163 ], [ 0, %117 ]
  call void @llvm.lifetime.end.p0(i64 16, ptr nonnull %15) #21
  call void @llvm.lifetime.end.p0(i64 48, ptr nonnull %14) #21
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %13) #21
  store i64 %2, ptr %11, align 8
  %171 = getelementptr inbounds nuw i8, ptr %11, i64 8
  store i64 %3, ptr %171, align 8
  %172 = getelementptr inbounds nuw i8, ptr %11, i64 16
  store i64 %4, ptr %172, align 8
  store ptr %5, ptr %10, align 8
  %173 = getelementptr inbounds nuw i8, ptr %10, i64 8
  store i64 %6, ptr %173, align 8
  %174 = getelementptr inbounds nuw i8, ptr %10, i64 16
  store i64 0, ptr %174, align 8
  %175 = getelementptr inbounds nuw i8, ptr %10, i64 24
  store ptr %0, ptr %175, align 8
  %176 = getelementptr inbounds nuw i8, ptr %10, i64 32
  store i64 %1, ptr %176, align 8
  %177 = getelementptr inbounds nuw i8, ptr %10, i64 40
  %178 = getelementptr inbounds nuw i8, ptr %10, i64 48
  %179 = getelementptr inbounds nuw i8, ptr %10, i64 56
  call void @llvm.memset.p0.i64(ptr align 8 %177, i8 0, i64 24, i1 false)
  br i1 %169, label %202, label %180

180:                                              ; preds = %168
  %181 = and i64 %1, 1073741792
  br label %182

182:                                              ; preds = %188, %180
  %183 = phi i64 [ 0, %180 ], [ %184, %188 ]
  %184 = add nuw nsw i64 %183, 32
  %185 = icmp samesign ugt i64 %184, %1
  br i1 %185, label %186, label %188

186:                                              ; preds = %182
  %187 = icmp eq i64 %181, %1
  br i1 %187, label %202, label %195

188:                                              ; preds = %182
  %189 = getelementptr inbounds nuw i8, ptr %0, i64 %183
  %190 = load <32 x i8>, ptr %189, align 1
  %191 = and <32 x i8> %190, splat (i8 -9)
  %192 = icmp eq <32 x i8> %191, splat (i8 -73)
  %193 = bitcast <32 x i1> %192 to i32
  %194 = icmp eq i32 %193, 0
  br i1 %194, label %182, label %202

195:                                              ; preds = %186, %199
  %196 = phi i64 [ %200, %199 ], [ %181, %186 ]
  %197 = getelementptr inbounds nuw i8, ptr %0, i64 %196
  %198 = load i8, ptr %197, align 1
  switch i8 %198, label %199 [
    i8 -73, label %202
    i8 -65, label %202
  ]

199:                                              ; preds = %195
  %200 = add nuw nsw i64 %196, 1
  %201 = icmp eq i64 %200, %1
  br i1 %201, label %202, label %195

202:                                              ; preds = %188, %199, %195, %195, %186, %168
  %203 = phi i32 [ 0, %168 ], [ 0, %186 ], [ 0, %199 ], [ 1, %195 ], [ 1, %195 ], [ 1, %188 ]
  %204 = getelementptr inbounds nuw i8, ptr %10, i64 64
  store i32 %203, ptr %204, align 8
  call void @llvm.lifetime.start.p0(i64 80, ptr %17) #21
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %17, ptr align 8 @__const.leanllvm_json_tape.sink, i64 80, i1 false)
  store ptr %10, ptr %17, align 8
  %205 = load i64, ptr %9, align 8
  %206 = call i32 @leanllvm_json_walk(ptr %0, ptr %70, i64 %1, ptr %60, i64 %170, ptr %64, i64 %205, ptr %67, i64 %47, ptr %11, ptr %17, ptr %12)
  ret i64 0

245:                                              ; preds = %167, %55, %40, %26
  %246 = phi i64 [ 2, %26 ], [ 1, %40 ], [ 5, %55 ], [ 1, %167 ]
  ret i64 %246
}

attributes #21 = { nounwind }
