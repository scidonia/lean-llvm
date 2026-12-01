; The validate-only body check's emitted bodies, pinned.
;
; `kernel/json/tape_flat_walk.c` at `FLAT_VALIDATE_ONLY=1` decides a string body
; without materialising it.  This fixture holds the two definitions that decide
; it: `@flat_validate_body` (the walk itself) and `@flat_hex4` (the four-digit
; reader it calls; the optimiser keeps it out of line).
;
; Regenerate from the repository root:
;
;   nix develop -c bash -c 'clang -O3 -march=x86-64-v3 -mpclmul -std=gnu11 \
;     -falign-loops=64 -falign-functions=64 -fno-discard-value-names \
;     -DFLAT_VALIDATE_ONLY=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_SEP=1 \
;     -DFLAT_POLICY=0 -DFLAT_WALK_NAME=llvm_flat_walk_vnopol \
;     -DFLAT_STAGE2_NAME=stage2_vnopol -I kernel/json -S -emit-llvm \
;     kernel/json/tape_flat_walk.c -o <work>/flatv.ll'
;   nix develop -c opt -S -passes=lower-switch <work>/flatv.ll -o <work>/flatv.low.ll
;
; then the two `define` blocks are extracted and the textual normalisations below
; applied.  The compiler is clang 21.1.8 and the source is
;
;   sha256sum kernel/json/tape_flat_walk.c
;   67375b89f5bffb1998c8f7c3095b92b1af3a93798b493a24c4c9c1de47d58601
;
; at commit dcfcb07.  The flags are the measured kernel line
; (`probes/bench/flat/build.sh`: `-O3 -march=x86-64-v3 -mpclmul -std=gnu11
; -falign-loops=64 -falign-functions=64`) plus `-fno-discard-value-names`, which
; names values and the entry block and changes no instruction, and the `-D` set
; of the validate-only policy-free walk (`build.sh`'s `V` entry).  `FLAT_POLICY=0`
; is the arm the validator is compiled into; the policy arm's source-span scan is
; the sink's, not this function's.
;
; The importer does not model `switch`, so the emission is lowered with
; `opt -passes=lower-switch` before extraction, the way the stage-2 route's
; switches are.  `flat_validate_body`'s `switch` is the simple-escape dispatch;
; its lowering is a chain of compares on the same condition byte, and the
; successor correspondence is a property of the recorded pass rather than of this
; fragment.
;
; Removed from the emission: the module header, the attribute groups, the
; module metadata, `range(...)`/`captures(...)`/`noundef`/`nonnull`/`readonly`/
; `writeonly`/`readnone`, `local_unnamed_addr`, `align N` on instructions, the
; `!tbaa`/`!llvm.loop` metadata references, and the `fastcc` calling convention
; on the `call` to `@flat_hex4` (the importer reads a callee's convention from
; the definition, which is `fastcc` here and in the emission).
define internal fastcc i32 @flat_validate_body(ptr %p, i64 %len, ptr %xp, ptr %xj, i64 %nxp, i64 %pos0, ptr %reason, ptr %off) unnamed_addr {
entry:
 %lo = alloca i32
 %0 = load i64, ptr %xj
 %add = add nsw i64 %pos0, %len
 %cmp266 = icmp ult i64 %0, %nxp
 br i1 %cmp266, label %while.body, label %cleanup134

while.body: ; preds = %cleanup131, %entry
 %k.0267 = phi i64 [ %k.7, %cleanup131 ], [ %0, %entry ]
 %arrayidx = getelementptr inbounds nuw i32, ptr %xp, i64 %k.0267
 %1 = load i32, ptr %arrayidx
 %conv = zext i32 %1 to i64
 %cmp1.not = icmp ugt i64 %add, %conv
 br i1 %cmp1.not, label %if.end, label %cleanup134

if.end: ; preds = %while.body
 %inc = add nuw i64 %k.0267, 1
 %sub = sub nsw i64 %conv, %pos0
 %arrayidx3 = getelementptr inbounds nuw i8, ptr %p, i64 %sub
 %2 = load i8, ptr %arrayidx3
 %cmp5 = icmp ult i8 %2, 32
 br i1 %cmp5, label %cleanup134.sink.split, label %if.end8

if.end8: ; preds = %if.end
 %cmp11.not = icmp eq i8 %2, 92
 br i1 %cmp11.not, label %lor.lhs.false, label %cleanup134.sink.split

lor.lhs.false: ; preds = %if.end8
 %add13 = add nsw i64 %sub, 1
 %cmp14.not = icmp ult i64 %add13, %len
 br i1 %cmp14.not, label %if.end17, label %cleanup134.sink.split

if.end17: ; preds = %lor.lhs.false
 %arrayidx19 = getelementptr inbounds nuw i8, ptr %p, i64 %add13
 %3 = load i8, ptr %arrayidx19
 br label %NodeBlock27

NodeBlock27: ; preds = %if.end17
 %Pivot28 = icmp slt i8 %3, 102
 br i1 %Pivot28, label %NodeBlock9, label %NodeBlock25

NodeBlock25: ; preds = %NodeBlock27
 %Pivot26 = icmp slt i8 %3, 114
 br i1 %Pivot26, label %NodeBlock15, label %NodeBlock23

NodeBlock23: ; preds = %NodeBlock25
 %Pivot24 = icmp slt i8 %3, 116
 br i1 %Pivot24, label %LeafBlock17, label %NodeBlock21

NodeBlock21: ; preds = %NodeBlock23
 %Pivot22 = icmp slt i8 %3, 117
 br i1 %Pivot22, label %cleanup131, label %LeafBlock19

LeafBlock19: ; preds = %NodeBlock21
 %SwitchLeaf20 = icmp eq i8 %3, 117
 br i1 %SwitchLeaf20, label %lor.lhs.false47, label %cleanup134.sink.split

LeafBlock17: ; preds = %NodeBlock23
 %SwitchLeaf18 = icmp eq i8 %3, 114
 br i1 %SwitchLeaf18, label %cleanup131, label %cleanup134.sink.split

NodeBlock15: ; preds = %NodeBlock25
 %Pivot16 = icmp slt i8 %3, 110
 br i1 %Pivot16, label %LeafBlock11, label %LeafBlock13

LeafBlock13: ; preds = %NodeBlock15
 %SwitchLeaf14 = icmp eq i8 %3, 110
 br i1 %SwitchLeaf14, label %cleanup131, label %cleanup134.sink.split

LeafBlock11: ; preds = %NodeBlock15
 %SwitchLeaf12 = icmp eq i8 %3, 102
 br i1 %SwitchLeaf12, label %cleanup131, label %cleanup134.sink.split

NodeBlock9: ; preds = %NodeBlock27
 %Pivot10 = icmp slt i8 %3, 92
 br i1 %Pivot10, label %NodeBlock, label %NodeBlock7

NodeBlock7: ; preds = %NodeBlock9
 %Pivot8 = icmp slt i8 %3, 98
 br i1 %Pivot8, label %LeafBlock3, label %LeafBlock5

LeafBlock5: ; preds = %NodeBlock7
 %SwitchLeaf6 = icmp eq i8 %3, 98
 br i1 %SwitchLeaf6, label %cleanup131, label %cleanup134.sink.split

LeafBlock3: ; preds = %NodeBlock7
 %SwitchLeaf4 = icmp eq i8 %3, 92
 br i1 %SwitchLeaf4, label %cleanup131, label %cleanup134.sink.split

NodeBlock: ; preds = %NodeBlock9
 %Pivot = icmp slt i8 %3, 47
 br i1 %Pivot, label %LeafBlock, label %LeafBlock1

LeafBlock1: ; preds = %NodeBlock
 %SwitchLeaf2 = icmp eq i8 %3, 47
 br i1 %SwitchLeaf2, label %cleanup131, label %cleanup134.sink.split

LeafBlock: ; preds = %NodeBlock
 %SwitchLeaf = icmp eq i8 %3, 34
 br i1 %SwitchLeaf, label %cleanup131, label %cleanup134.sink.split

lor.lhs.false47: ; preds = %LeafBlock19
 %add48 = add nsw i64 %sub, 6
 %cmp49 = icmp ugt i64 %add48, %len
 br i1 %cmp49, label %cleanup134.sink.split, label %if.end52

if.end52: ; preds = %lor.lhs.false47
 %add.ptr53 = getelementptr inbounds nuw i8, ptr %arrayidx3, i64 2
 %4 = load i8, ptr %add.ptr53
 %conv.i = zext i8 %4 to i32
 %5 = add i8 %4, -48
 %or.cond.i = icmp ult i8 %5, 10
 br i1 %or.cond.i, label %for.inc.i, label %if.else.i

if.else.i: ; preds = %if.end52
 %6 = add i8 %4, -97
 %or.cond37.i = icmp ult i8 %6, 6
 br i1 %or.cond37.i, label %for.inc.i, label %if.else17.i

if.else17.i: ; preds = %if.else.i
 %7 = add i8 %4, -65
 %or.cond38.i = icmp ult i8 %7, 6
 br i1 %or.cond38.i, label %for.inc.i, label %cleanup134.sink.split

for.inc.i: ; preds = %if.else17.i, %if.else.i, %if.end52
 %.sink.i = phi i32 [ -48, %if.end52 ], [ -87, %if.else.i ], [ -55, %if.else17.i ]
 %sub.i = add nsw i32 %.sink.i, %conv.i
 %arrayidx.1.i = getelementptr inbounds nuw i8, ptr %arrayidx3, i64 3
 %8 = load i8, ptr %arrayidx.1.i
 %conv.1.i = zext i8 %8 to i32
 %9 = add i8 %8, -48
 %or.cond.1.i = icmp ult i8 %9, 10
 br i1 %or.cond.1.i, label %for.inc.1.i, label %if.else.1.i

if.else.1.i: ; preds = %for.inc.i
 %10 = add i8 %8, -97
 %or.cond37.1.i = icmp ult i8 %10, 6
 br i1 %or.cond37.1.i, label %for.inc.1.i, label %if.else17.1.i

if.else17.1.i: ; preds = %if.else.1.i
 %11 = add i8 %8, -65
 %or.cond38.1.i = icmp ult i8 %11, 6
 br i1 %or.cond38.1.i, label %for.inc.1.i, label %cleanup134.sink.split

for.inc.1.i: ; preds = %if.else17.1.i, %if.else.1.i, %for.inc.i
 %.sink60.i = phi i32 [ -55, %if.else17.1.i ], [ -87, %if.else.1.i ], [ -48, %for.inc.i ]
 %sub.1.i = add nsw i32 %.sink60.i, %conv.1.i
 %arrayidx.2.i = getelementptr inbounds nuw i8, ptr %arrayidx3, i64 4
 %12 = load i8, ptr %arrayidx.2.i
 %conv.2.i = zext i8 %12 to i32
 %13 = add i8 %12, -48
 %or.cond.2.i = icmp ult i8 %13, 10
 br i1 %or.cond.2.i, label %for.inc.2.i, label %if.else.2.i

if.else.2.i: ; preds = %for.inc.1.i
 %14 = add i8 %12, -97
 %or.cond37.2.i = icmp ult i8 %14, 6
 br i1 %or.cond37.2.i, label %for.inc.2.i, label %if.else17.2.i

if.else17.2.i: ; preds = %if.else.2.i
 %15 = add i8 %12, -65
 %or.cond38.2.i = icmp ult i8 %15, 6
 br i1 %or.cond38.2.i, label %for.inc.2.i, label %cleanup134.sink.split

for.inc.2.i: ; preds = %if.else17.2.i, %if.else.2.i, %for.inc.1.i
 %.sink61.i = phi i32 [ -55, %if.else17.2.i ], [ -87, %if.else.2.i ], [ -48, %for.inc.1.i ]
 %sub.2.i = add nsw i32 %.sink61.i, %conv.2.i
 %16 = shl nsw i32 %sub.i, 8
 %17 = shl nsw i32 %sub.1.i, 4
 %shl.2.i = or i32 %17, %16
 %or.2.i = or i32 %shl.2.i, %sub.2.i
 %arrayidx.3.i = getelementptr inbounds nuw i8, ptr %arrayidx3, i64 5
 %18 = load i8, ptr %arrayidx.3.i
 %conv.3.i = zext i8 %18 to i32
 %19 = add i8 %18, -48
 %or.cond.3.i = icmp ult i8 %19, 10
 br i1 %or.cond.3.i, label %if.end56, label %if.else.3.i

if.else.3.i: ; preds = %for.inc.2.i
 %20 = add i8 %18, -97
 %or.cond37.3.i = icmp ult i8 %20, 6
 br i1 %or.cond37.3.i, label %if.end56, label %if.else17.3.i

if.else17.3.i: ; preds = %if.else.3.i
 %21 = add i8 %18, -65
 %or.cond38.3.i = icmp ult i8 %21, 6
 br i1 %or.cond38.3.i, label %if.end56, label %cleanup134.sink.split

if.end56: ; preds = %if.else17.3.i, %if.else.3.i, %for.inc.2.i
 %.sink62.i = phi i32 [ -55, %if.else17.3.i ], [ -87, %if.else.3.i ], [ -48, %for.inc.2.i ]
 %sub.3.i = add nsw i32 %.sink62.i, %conv.3.i
 %shl.3.i = shl nsw i32 %or.2.i, 4
 %or.3.i = or i32 %sub.3.i, %shl.3.i
 %22 = and i32 %or.3.i, -1024
 br label %NodeBlock33

NodeBlock33: ; preds = %if.end56
 %Pivot34 = icmp slt i32 %22, 56320
 br i1 %Pivot34, label %LeafBlock29, label %LeafBlock31

LeafBlock31: ; preds = %NodeBlock33
 %SwitchLeaf32 = icmp eq i32 %22, 56320
 br i1 %SwitchLeaf32, label %cleanup134.sink.split, label %if.end106

LeafBlock29: ; preds = %NodeBlock33
 %SwitchLeaf30 = icmp eq i32 %22, 55296
 br i1 %SwitchLeaf30, label %if.then61, label %if.end106

if.then61: ; preds = %LeafBlock29
 %add62 = add nsw i64 %sub, 12
 %cmp63.not = icmp ugt i64 %add62, %len
 br i1 %cmp63.not, label %cleanup134.sink.split, label %land.lhs.true65

land.lhs.true65: ; preds = %if.then61
 %arrayidx67 = getelementptr inbounds nuw i8, ptr %p, i64 %add48
 %23 = load i8, ptr %arrayidx67
 %cmp69 = icmp eq i8 %23, 92
 br i1 %cmp69, label %land.lhs.true71, label %cleanup134.sink.split

land.lhs.true71: ; preds = %land.lhs.true65
 %arrayidx73 = getelementptr i8, ptr %arrayidx3, i64 7
 %24 = load i8, ptr %arrayidx73
 %cmp75 = icmp eq i8 %24, 117
 br i1 %cmp75, label %if.then77, label %cleanup134.sink.split

if.then77: ; preds = %land.lhs.true71
 call void @llvm.lifetime.start.p0(i64 4, ptr %lo)
 %add.ptr79 = getelementptr inbounds nuw i8, ptr %arrayidx3, i64 8
 %call80 = call i32 @flat_hex4(ptr %add.ptr79, ptr %lo)
 %tobool81 = icmp eq i32 %call80, 0
 %25 = load i32, ptr %lo
 %26 = and i32 %25, -1024
 %27 = icmp ne i32 %26, 56320
 %or.cond146.not = select i1 %tobool81, i1 true, i1 %27
 br i1 %or.cond146.not, label %if.end95.thread232, label %if.end95

if.end95.thread232: ; preds = %if.then77
 call void @llvm.lifetime.end.p0(i64 4, ptr %lo)
 br label %cleanup134.sink.split

if.end95: ; preds = %if.then77
 %sub89 = shl nuw nsw i32 %or.3.i, 10
 %sub91 = add nsw i32 %sub89, -56613888
 %add92 = add nsw i32 %sub91, %25
 %add93 = add i64 %k.0267, 2
 call void @llvm.lifetime.end.p0(i64 4, ptr %lo)
 br label %if.end106

if.end106: ; preds = %LeafBlock31, %LeafBlock29, %if.end95
 %cp.3 = phi i32 [ %add92, %if.end95 ], [ %or.3.i, %LeafBlock29 ], [ %or.3.i, %LeafBlock31 ]
 %k.3 = phi i64 [ %add93, %if.end95 ], [ %inc, %LeafBlock29 ], [ %inc, %LeafBlock31 ]
 %28 = add i32 %cp.3, -64976
 %or.cond148 = icmp ult i32 %28, 32
 %and = and i32 %cp.3, 65534
 %switch = icmp eq i32 %and, 65534
 %or.cond = or i1 %or.cond148, %switch
 br i1 %or.cond, label %cleanup134.sink.split, label %cleanup131

cleanup131: ; preds = %NodeBlock21, %LeafBlock17, %LeafBlock13, %LeafBlock11, %LeafBlock5, %LeafBlock3, %LeafBlock1, %LeafBlock, %if.end106
 %k.7 = phi i64 [ %inc, %LeafBlock ], [ %inc, %LeafBlock1 ], [ %inc, %LeafBlock3 ], [ %inc, %LeafBlock5 ], [ %inc, %LeafBlock11 ], [ %inc, %LeafBlock13 ], [ %inc, %LeafBlock17 ], [ %inc, %NodeBlock21 ], [ %k.3, %if.end106 ]
 %cmp = icmp ult i64 %k.7, %nxp
 br i1 %cmp, label %while.body, label %cleanup134

cleanup134.sink.split: ; preds = %LeafBlock31, %LeafBlock19, %LeafBlock17, %LeafBlock13, %LeafBlock11, %LeafBlock5, %LeafBlock3, %LeafBlock1, %LeafBlock, %if.end106, %if.end95.thread232, %land.lhs.true71, %land.lhs.true65, %if.then61, %if.else17.3.i, %if.else17.2.i, %if.else17.1.i, %if.else17.i, %lor.lhs.false47, %lor.lhs.false, %if.end8, %if.end
 %.sink = phi i32 [ 8, %if.end95.thread232 ], [ 9, %if.end ], [ 6, %lor.lhs.false ], [ 6, %if.end8 ], [ 6, %lor.lhs.false47 ], [ 6, %if.else17.3.i ], [ 6, %if.else17.2.i ], [ 6, %if.else17.1.i ], [ 6, %if.else17.i ], [ 8, %if.then61 ], [ 8, %land.lhs.true65 ], [ 8, %land.lhs.true71 ], [ 8, %LeafBlock31 ], [ 16, %if.end106 ], [ 6, %LeafBlock ], [ 6, %LeafBlock1 ], [ 6, %LeafBlock3 ], [ 6, %LeafBlock5 ], [ 6, %LeafBlock11 ], [ 6, %LeafBlock13 ], [ 6, %LeafBlock17 ], [ 6, %LeafBlock19 ]
 %inc.lcssa288.sink.ph = phi i64 [ %inc, %if.end95.thread232 ], [ %inc, %if.end ], [ %inc, %lor.lhs.false ], [ %inc, %if.end8 ], [ %inc, %lor.lhs.false47 ], [ %inc, %if.else17.3.i ], [ %inc, %if.else17.2.i ], [ %inc, %if.else17.1.i ], [ %inc, %if.else17.i ], [ %inc, %if.then61 ], [ %inc, %land.lhs.true65 ], [ %inc, %land.lhs.true71 ], [ %inc, %LeafBlock31 ], [ %k.3, %if.end106 ], [ %inc, %LeafBlock ], [ %inc, %LeafBlock1 ], [ %inc, %LeafBlock3 ], [ %inc, %LeafBlock5 ], [ %inc, %LeafBlock11 ], [ %inc, %LeafBlock13 ], [ %inc, %LeafBlock17 ], [ %inc, %LeafBlock19 ]
 store i32 %.sink, ptr %reason
 store i64 %conv, ptr %off
 br label %cleanup134

cleanup134: ; preds = %cleanup134.sink.split, %cleanup131, %while.body, %entry
 %inc.lcssa288.sink = phi i64 [ %0, %entry ], [ %inc.lcssa288.sink.ph, %cleanup134.sink.split ], [ %k.0267, %while.body ], [ %k.7, %cleanup131 ]
 %retval.7 = phi i32 [ 1, %entry ], [ 0, %cleanup134.sink.split ], [ 1, %cleanup131 ], [ 1, %while.body ]
 store i64 %inc.lcssa288.sink, ptr %xj
 ret i32 %retval.7
}
define internal fastcc i32 @flat_hex4(ptr %q, ptr %out) unnamed_addr {
entry:
 %0 = load i8, ptr %q
 %conv = zext i8 %0 to i32
 %1 = add i8 %0, -48
 %or.cond = icmp ult i8 %1, 10
 br i1 %or.cond, label %for.inc, label %if.else

if.else: ; preds = %entry
 %2 = add i8 %0, -97
 %or.cond37 = icmp ult i8 %2, 6
 br i1 %or.cond37, label %for.inc, label %if.else17

if.else17: ; preds = %if.else
 %3 = add i8 %0, -65
 %or.cond38 = icmp ult i8 %3, 6
 br i1 %or.cond38, label %for.inc, label %cleanup35

for.inc: ; preds = %if.else17, %if.else, %entry
 %.sink = phi i32 [ -48, %entry ], [ -87, %if.else ], [ -55, %if.else17 ]
 %sub = add nsw i32 %.sink, %conv
 %arrayidx.1 = getelementptr inbounds nuw i8, ptr %q, i64 1
 %4 = load i8, ptr %arrayidx.1
 %conv.1 = zext i8 %4 to i32
 %5 = add i8 %4, -48
 %or.cond.1 = icmp ult i8 %5, 10
 br i1 %or.cond.1, label %for.inc.1, label %if.else.1

if.else.1: ; preds = %for.inc
 %6 = add i8 %4, -97
 %or.cond37.1 = icmp ult i8 %6, 6
 br i1 %or.cond37.1, label %for.inc.1, label %if.else17.1

if.else17.1: ; preds = %if.else.1
 %7 = add i8 %4, -65
 %or.cond38.1 = icmp ult i8 %7, 6
 br i1 %or.cond38.1, label %for.inc.1, label %cleanup35

for.inc.1: ; preds = %if.else17.1, %if.else.1, %for.inc
 %.sink60 = phi i32 [ -55, %if.else17.1 ], [ -87, %if.else.1 ], [ -48, %for.inc ]
 %sub.1 = add nsw i32 %.sink60, %conv.1
 %arrayidx.2 = getelementptr inbounds nuw i8, ptr %q, i64 2
 %8 = load i8, ptr %arrayidx.2
 %conv.2 = zext i8 %8 to i32
 %9 = add i8 %8, -48
 %or.cond.2 = icmp ult i8 %9, 10
 br i1 %or.cond.2, label %for.inc.2, label %if.else.2

if.else.2: ; preds = %for.inc.1
 %10 = add i8 %8, -97
 %or.cond37.2 = icmp ult i8 %10, 6
 br i1 %or.cond37.2, label %for.inc.2, label %if.else17.2

if.else17.2: ; preds = %if.else.2
 %11 = add i8 %8, -65
 %or.cond38.2 = icmp ult i8 %11, 6
 br i1 %or.cond38.2, label %for.inc.2, label %cleanup35

for.inc.2: ; preds = %if.else17.2, %if.else.2, %for.inc.1
 %.sink61 = phi i32 [ -55, %if.else17.2 ], [ -87, %if.else.2 ], [ -48, %for.inc.1 ]
 %sub.2 = add nsw i32 %.sink61, %conv.2
 %12 = shl nsw i32 %sub, 8
 %13 = shl nsw i32 %sub.1, 4
 %shl.2 = or i32 %12, %13
 %or.2 = or i32 %sub.2, %shl.2
 %arrayidx.3 = getelementptr inbounds nuw i8, ptr %q, i64 3
 %14 = load i8, ptr %arrayidx.3
 %conv.3 = zext i8 %14 to i32
 %15 = add i8 %14, -48
 %or.cond.3 = icmp ult i8 %15, 10
 br i1 %or.cond.3, label %for.inc.3, label %if.else.3

if.else.3: ; preds = %for.inc.2
 %16 = add i8 %14, -97
 %or.cond37.3 = icmp ult i8 %16, 6
 br i1 %or.cond37.3, label %for.inc.3, label %if.else17.3

if.else17.3: ; preds = %if.else.3
 %17 = add i8 %14, -65
 %or.cond38.3 = icmp ult i8 %17, 6
 br i1 %or.cond38.3, label %for.inc.3, label %cleanup35

for.inc.3: ; preds = %if.else17.3, %if.else.3, %for.inc.2
 %.sink62 = phi i32 [ -55, %if.else17.3 ], [ -87, %if.else.3 ], [ -48, %for.inc.2 ]
 %sub.3 = add nsw i32 %.sink62, %conv.3
 %shl.3 = shl nsw i32 %or.2, 4
 %or.3 = or i32 %sub.3, %shl.3
 store i32 %or.3, ptr %out
 br label %cleanup35

cleanup35: ; preds = %for.inc.3, %if.else17.3, %if.else17.2, %if.else17.1, %if.else17
 %retval.3 = phi i32 [ 1, %for.inc.3 ], [ 0, %if.else17.3 ], [ 0, %if.else17.2 ], [ 0, %if.else17.1 ], [ 0, %if.else17 ]
 ret i32 %retval.3
}
