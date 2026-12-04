; The pinned flat walk's whole function, extracted from the scored nopol lane's
; emission of kernel/json/tape_flat_walk.c (lane capture 20261203T123211Z-Np4kF3
; for the three blocks the string-cut slice pins).  Regenerate with clang 21.1.8:
;
;   clang -O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 \
;     -falign-functions=64 -I kernel/json \
;     -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1 \
;     -DFLAT_BODYVAL_TABLE=1 -DFLAT_PADDED_BASE=1 -DFLAT_FAST_NUM=1 \
;     -DFLAT_RUNTIME_NOESC=0 -DFLAT_WALK_NAME=leanllvm_json_walk_flat_nopol \
;     -DFLAT_STAGE2_NAME=stage2_flat_nopol -DFLAT_POLICY=0 -S -emit-llvm \
;     kernel/json/tape_flat_walk.c
;
; kernel/json/tape_flat_walk.c at the base revision hashes
;   93bb66f320c71406f7cadc133c3c4fe6e5417555d931560b67ef914bd4160b72
; (it is unchanged since the source json-tape-validate.ll records at dcfcb07).
;
; @leanllvm_json_walk_flat_nopol's 134 blocks (133 numbered plus the unlabeled
; entry) are carried here whole.  Blocks 160, 167 and 198 are byte-identical to
; probes/install/ir/tape-flat-walk-string-cut.ll's pinned copies, which is how
; this file is tied to the capture the earlier cutpoint cites.
;
; The reader's fragment is smaller than the emission, so the text below is the
; normalised emission, not the raw one.  Every change is one of six classes:
;
;   1. the module header is the capture's type definitions and globals;
;   2. the `define` line is the string-cut fixture's: the parameter attributes
;      the model has no field for (`readnone`, `captures(none)`, `writeonly`,
;      `initializes((0, 16))`) and the function attribute group (`#2`) are
;      dropped; `noundef` is kept;
;   3. constraining instruction flags are stripped: `disjoint`, `nneg`, and
;      `nuw`/`nsw` on `trunc`.  Stripping a flag widens the instruction; each
;      dropped promise the proof needs is an obligation in the module that
;      states the run, and the record words' field disjointness is proved there
;      rather than assumed here;
;   4. `!llvm.loop` metadata references are removed (`!tbaa` is kept; it is the
;      one attachment kind the reader models);
;   5. call-site surface is removed: `tail`/`fastcc`, `#N` call-site group
;      references, and argument/result attributes (`nonnull`, `noundef`,
;      `align N`, `dereferenceable(N)`);
;   6. two intrinsics are lowered to modelled equivalents, with the lowering's
;      reason beside it:
;        - block 39: `%40 = call i64 @llvm.umin.i64(i64 %26, i64 520)` becomes
;          `%40c = icmp ult i64 %26, 520` and
;          `%40 = select i1 %40c, i64 %26, i64 520` (same minimum: exact);
;        - block 382: `%388 = call i16 @llvm.cttz.i16(i16 %387, i1 false)`
;          becomes `%388w = zext i16 %387 to i64`,
;          `%388l = call i64 @llvm.cttz.i64(i64 %388w, i1 false)`,
;          `%388 = trunc i64 %388l to i16` (trailing-zero count below 17 is the
;          same at both widths: exact).
;
; No `declare` line is needed: the reader resolves a callee through its calls
; environment, and the calls that remain are `llvm.lifetime.*`, `llvm.memset`,
; `llvm.cttz.i64`, plus `od_gap_recover` and `flat_validate_body`.
;
; What is checked in LeanLLVM/JSON/Refinement/JsonTapeWalkIR.lean is that this
; text parses to the function the cutpoint relation is stated over.
; ModuleID = 'kernel/json/tape_flat_walk.c'
source_filename = "kernel/json/tape_flat_walk.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.OdCur = type { ptr, i64, ptr, i64, i64, i64, [520 x i8], [520 x i8], i32, i32, i64, i32, ptr, ptr, ptr, ptr, ptr, i32, i32, i64, i64, i64, i64 }
%struct.Err = type { i32, i64, ptr }
%struct.EPow = type { i64, i64, i32 }
%struct.Stk = type { %struct.StkBn, %struct.StkBn, i64, i32 }
%struct.StkBn = type { [96 x i64], i32 }

@.str = private unnamed_addr constant [3 x i8] c"ok\00", align 1
@.str.11 = private unnamed_addr constant [12 x i8] c"extra token\00", align 1
@.str.15 = private unnamed_addr constant [7 x i8] c"scalar\00", align 1
@.str.16 = private unnamed_addr constant [7 x i8] c"number\00", align 1
@.str.17 = private unnamed_addr constant [5 x i8] c"true\00", align 1
@.str.18 = private unnamed_addr constant [6 x i8] c"false\00", align 1
@.str.19 = private unnamed_addr constant [5 x i8] c"null\00", align 1
@.str.20 = private unnamed_addr constant [8 x i8] c"literal\00", align 1
@NUMF_EL1_P10 = internal unnamed_addr constant [20 x i64] [i64 1, i64 10, i64 100, i64 1000, i64 10000, i64 100000, i64 1000000, i64 10000000, i64 100000000, i64 1000000000, i64 10000000000, i64 100000000000, i64 1000000000000, i64 10000000000000, i64 100000000000000, i64 1000000000000000, i64 10000000000000000, i64 100000000000000000, i64 1000000000000000000, i64 -8446744073709551616], align 16
@NUMF_EL1_POW10 = internal unnamed_addr constant [23 x double] [double 1.000000e+00, double 1.000000e+01, double 1.000000e+02, double 1.000000e+03, double 1.000000e+04, double 1.000000e+05, double 1.000000e+06, double 1.000000e+07, double 1.000000e+08, double 1.000000e+09, double 1.000000e+10, double 1.000000e+11, double 1.000000e+12, double 1.000000e+13, double 1.000000e+14, double 1.000000e+15, double 1.000000e+16, double 1.000000e+17, double 1.000000e+18, double 1.000000e+19, double 1.000000e+20, double 1.000000e+21, double 1.000000e+22], align 16
@g_nume1_el = internal unnamed_addr global i64 0, align 8
@g_nume1_slow = internal unnamed_addr global i64 0, align 8
@g_el_window = internal unnamed_addr global i64 0, align 8
@EPOW = internal unnamed_addr constant [91 x { i64, i64, i32, [4 x i8] }] [{ i64, i64, i32, [4 x i8] } { i64 -5282707615139903279, i64 4422670725869800738, i32 -277, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1991698500497491195, i64 -8306719647944912790, i32 -274, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8162340590452013853, i64 8643358275316593218, i32 -270, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5591239719637629412, i64 6192511825718353619, i32 -267, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2377363631119648861, i64 7740639782147942024, i32 -264, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8403381297090862394, i64 2532056854628769813, i32 -260, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5892540602936190089, i64 -6058300968568813542, i32 -257, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2753989735242849707, i64 -7572876210711016927, i32 -254, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8638772612167862923, i64 9102010423587778132, i32 -250, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6186779746782440750, i64 -2457545025797441047, i32 -247, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3121788665050663033, i64 -7683617300674189212, i32 -244, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8868646943297746252, i64 -4802260812921368258, i32 -240, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6474122660694794911, i64 -1391139997724322418, i32 -237, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3480967307441105734, i64 7484447039699372786, i32 -234, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -9093133594791772940, i64 -9157278655470055721, i32 -230, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6754730975062328271, i64 -6834912300910181747, i32 -227, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3831727700400522434, i64 679731660717048624, i32 -224, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -177973607073265139, i64 -8373707460958465028, i32 -221, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7028762532061872568, i64 8601490892183123069, i32 -217, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4174267146649952806, i64 -7694880458480647779, i32 -214, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -606147914885053103, i64 4216457482181353988, i32 -211, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7296371474444240046, i64 -4282243101277735614, i32 -207, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4508778324627912153, i64 8482254178684994195, i32 -204, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1024286887357502287, i64 5991131704928854840, i32 -201, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7557708332239520786, i64 -3173071712060547581, i32 -197, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4835449396872013078, i64 -8578025658503072380, i32 -194, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1432625727662628443, i64 3112525982153323237, i32 -191, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7812920107430224633, i64 4251171748059520975, i32 -187, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5154464115860392887, i64 702278666647013314, i32 -184, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1831394126398103205, i64 5489534351736154547, i32 -181, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8062150356639896359, i64 1125115960621402640, i32 -177, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5466001927372482545, i64 6018080969204141204, i32 -174, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2220816390788215277, i64 2910915193077788601, i32 -171, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8305539271883716405, i64 -486521013540076077, i32 -167, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5770238071427257602, i64 -608151266925095096, i32 -164, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2601111570856684098, i64 -5371875102083756773, i32 -161, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8543223759426509417, i64 3560107088838733872, i32 -157, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6067343680855748868, i64 -161552157378970563, i32 -154, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2972493582642298180, i64 4409745821703674700, i32 -151, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8775337516792518219, i64 -6467280898289979121, i32 -147, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6357485877563259869, i64 1139270913992301907, i32 -144, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3335171328526686933, i64 -3187597375937010520, i32 -141, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -9002011107970261189, i64 7231123676894144233, i32 -137, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6640827866535438582, i64 4427218577690292387, i32 -134, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3689348814741910324, i64 -3689348814741910324, i32 -131, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -9223372036854775808, i64 0, i32 -127, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6917529027641081856, i64 0, i32 -124, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4035225266123964416, i64 0, i32 -121, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -432345564227567616, i64 0, i32 -118, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7187745005283311616, i64 0, i32 -114, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4372995238176751616, i64 0, i32 -111, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -854558029293551616, i64 0, i32 -108, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7451627795949551616, i64 0, i32 -104, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4702848726509551616, i64 0, i32 -101, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1266874889709551616, i64 0, i32 -98, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7709325833709551616, i64 0, i32 -94, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5024971273709551616, i64 0, i32 -91, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1669528073709551616, i64 0, i32 -88, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7960984073709551616, i64 0, i32 -84, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5339544073709551616, i64 0, i32 -81, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2062744073709551616, i64 0, i32 -78, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8206744073709551616, i64 0, i32 -74, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5646744073709551616, i64 0, i32 -71, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2446744073709551616, i64 0, i32 -68, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8446744073709551616, i64 0, i32 -64, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5946744073709551616, i64 0, i32 -61, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -2821744073709551616, i64 0, i32 -58, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8681119073709551616, i64 0, i32 -54, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6239712823709551616, i64 0, i32 -51, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3187955011209551616, i64 0, i32 -48, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8910000909647051616, i64 0, i32 -44, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6525815118631426616, i64 0, i32 -41, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3545582879861895366, i64 0, i32 -38, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -9133518327554766460, i64 4611686018427387904, i32 -34, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -6805211891016070171, i64 5764607523034234880, i32 -31, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -3894828845342699810, i64 -6629298651489370112, i32 -28, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -256850038250986858, i64 5548434740920451072, i32 -25, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7078060301547948643, i64 -1143914305352105984, i32 -21, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4235889358507547899, i64 7793479155164643328, i32 -18, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -683175679707046970, i64 -4093209111326359552, i32 -15, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7344513827457986212, i64 4359273333062107136, i32 -11, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4568956265895094861, i64 5449091666327633920, i32 -8, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1099509313941480672, i64 2199678564482154496, i32 -5, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7604722348854507276, i64 1374799102801346560, i32 -1, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -4894216917640746191, i64 1718498878501683200, i32 2, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1506085128623544835, i64 6759809616554491904, i32 5, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -7858832233030797378, i64 6530724019560251392, i32 9, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5211854272861108819, i64 -1059967012404461568, i32 12, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -1903131822648998119, i64 7898413271349198848, i32 15, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -8106986416796705681, i64 -1981020733047832576, i32 19, [4 x i8] zeroinitializer }, { i64, i64, i32, [4 x i8] } { i64 -5522047002568494197, i64 -2476275916309790720, i32 22, [4 x i8] zeroinitializer }], align 16
@g_el_undec = internal unnamed_addr global i64 0, align 8
@g_el_range = internal unnamed_addr global i64 0, align 8
@STK_P5 = internal unnamed_addr constant [27 x i64] [i64 1, i64 5, i64 25, i64 125, i64 625, i64 3125, i64 15625, i64 78125, i64 390625, i64 1953125, i64 9765625, i64 48828125, i64 244140625, i64 1220703125, i64 6103515625, i64 30517578125, i64 152587890625, i64 762939453125, i64 3814697265625, i64 19073486328125, i64 95367431640625, i64 476837158203125, i64 2384185791015625, i64 11920928955078125, i64 59604644775390625, i64 298023223876953125, i64 1490116119384765625], align 16
@flat_simplev = internal unnamed_addr constant <{ [117 x i8], [139 x i8] }> <{ [117 x i8] c"\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\01\00\00\00\00\00\00\00\00\00\00\00\00\01\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\01\00\00\00\00\00\01\00\00\00\01\00\00\00\00\00\00\00\01\00\00\00\01\00\01", [139 x i8] zeroinitializer }>, align 16
@flat_hexv = internal unnamed_addr constant [256 x i8] c"\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\00\01\02\03\04\05\06\07\08\09\FF\FF\FF\FF\FF\FF\FF\0A\0B\0C\0D\0E\0F\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\0A\0B\0C\0D\0E\0F\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF\FF", align 16

; Function Attrs: nounwind sspstrong uwtable
define range(i32 0, 3) i32 @leanllvm_json_walk_flat_nopol(ptr noundef %0, ptr noundef %1, i64 noundef %2, ptr noundef %3, ptr noundef %4, i64 noundef %5, i32 noundef %6, ptr noundef %7, ptr noundef %8, ptr noundef %9, ptr noundef %10, ptr noundef %11, ptr noundef %12, ptr noundef %13) local_unnamed_addr align 64 {
  %15 = alloca i32, align 4
  %16 = alloca i64, align 8
  %17 = alloca i32, align 4
  %18 = alloca i64, align 8
  %19 = alloca i64, align 8
  %20 = alloca [520 x i8], align 16
  %21 = alloca %struct.OdCur, align 8
  %22 = alloca %struct.Err, align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr %19)
  store i64 0, ptr %19, align 8, !tbaa !6
  call void @llvm.lifetime.start.p0(i64 520, ptr %20)
  call void @llvm.lifetime.start.p0(i64 1192, ptr %21)
  call void @llvm.lifetime.start.p0(i64 24, ptr %22)
  %23 = getelementptr inbounds nuw i8, ptr %13, i64 4
  %24 = getelementptr inbounds nuw i8, ptr %13, i64 8
  %25 = getelementptr inbounds nuw i8, ptr %8, i64 8
  call void @llvm.memset.p0.i64(ptr %13, i8 0, i64 16, i1 false)
  %26 = load i64, ptr %25, align 8, !tbaa !44
  store i32 1, ptr %22, align 8, !tbaa !27
  %27 = getelementptr inbounds nuw i8, ptr %22, i64 8
  store i64 0, ptr %27, align 8, !tbaa !29
  %28 = getelementptr inbounds nuw i8, ptr %22, i64 16
  store ptr @.str, ptr %28, align 8, !tbaa !30
  call void @llvm.memset.p0.i64(ptr %21, i8 0, i64 1192, i1 false)
  %29 = getelementptr inbounds nuw i8, ptr %21, i64 8
  store i64 %2, ptr %29, align 8, !tbaa !17
  %30 = getelementptr inbounds nuw i8, ptr %21, i64 16
  store ptr %3, ptr %30, align 8, !tbaa !18
  %31 = getelementptr inbounds nuw i8, ptr %21, i64 24
  store i64 -1, ptr %31, align 8, !tbaa !19
  %32 = getelementptr inbounds nuw i8, ptr %21, i64 1112
  store ptr %22, ptr %32, align 8, !tbaa !20
  %33 = getelementptr i8, ptr %1, i64 -1
  %34 = getelementptr inbounds nuw i8, ptr %1, i64 1
  %35 = getelementptr i8, ptr %9, i64 8
  %36 = load i32, ptr %3, align 4, !tbaa !21
  %37 = zext i32 %36 to i64
  %38 = icmp ugt i64 %2, %37
  br i1 %38, label %39, label %43

39:                                               ; preds = %14
  %40c = icmp ult i64 %26, 520
  %40 = select i1 %40c, i64 %26, i64 520
  %41 = getelementptr inbounds nuw i8, ptr %21, i64 32
  %42 = trunc i64 %40 to i32
  br label %45

43:                                               ; preds = %233, %14
  %44 = phi i64 [ %37, %14 ], [ %241, %233 ]
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %44, ptr %24, align 8, !tbaa !49
  br label %579

45:                                               ; preds = %39, %233
  %46 = phi i64 [ %37, %39 ], [ %241, %233 ]
  %47 = phi i32 [ %36, %39 ], [ %240, %233 ]
  %48 = phi i64 [ 1, %39 ], [ %238, %233 ]
  %49 = phi i64 [ 0, %39 ], [ %237, %233 ]
  %50 = phi i32 [ 0, %39 ], [ %236, %233 ]
  %51 = phi i8 [ 0, %39 ], [ %235, %233 ]
  %52 = phi i64 [ 0, %39 ], [ %234, %233 ]
  %53 = getelementptr inbounds nuw i8, ptr %1, i64 %46
  %54 = load i8, ptr %53, align 1, !tbaa !22
  switch i8 %54, label %343 [
    i8 123, label %55
    i8 91, label %77
    i8 34, label %160
  ]

55:                                               ; preds = %45
  %56 = icmp ult i32 %50, %42
  br i1 %56, label %58, label %57

57:                                               ; preds = %55
  store i32 2, ptr %13, align 8, !tbaa !46
  store i32 18, ptr %23, align 4, !tbaa !48
  store i64 %46, ptr %24, align 8, !tbaa !49
  br label %579

58:                                               ; preds = %55
  %59 = icmp eq i32 %50, 0
  br i1 %59, label %64, label %60

60:                                               ; preds = %58
  %61 = add nsw i32 %50, -1
  %62 = zext i32 %61 to i64
  %63 = getelementptr inbounds nuw [520 x i8], ptr %20, i64 0, i64 %62
  store i8 %51, ptr %63, align 1, !tbaa !22
  br label %64

64:                                               ; preds = %60, %58
  %65 = add nuw i32 %50, 1
  %66 = shl nuw nsw i64 %46, 4
  %67 = shl i64 %46, 34
  %68 = add i64 %67, 17179869184
  %69 = or i64 %66, %68
  %70 = or i64 %69, 2
  %71 = getelementptr inbounds nuw i64, ptr %9, i64 %52
  store i64 %70, ptr %71, align 8, !tbaa !6
  %72 = add i64 %52, 1
  %73 = getelementptr inbounds nuw i32, ptr %3, i64 %48
  %74 = load i32, ptr %73, align 4, !tbaa !21
  %75 = zext i32 %74 to i64
  %76 = icmp ugt i64 %2, %75
  br i1 %76, label %98, label %97

77:                                               ; preds = %45
  %78 = icmp ult i32 %50, %42
  br i1 %78, label %80, label %79

79:                                               ; preds = %77
  store i32 2, ptr %13, align 8, !tbaa !46
  store i32 18, ptr %23, align 4, !tbaa !48
  store i64 %46, ptr %24, align 8, !tbaa !49
  br label %579

80:                                               ; preds = %77
  %81 = icmp eq i32 %50, 0
  br i1 %81, label %86, label %82

82:                                               ; preds = %80
  %83 = add nsw i32 %50, -1
  %84 = zext i32 %83 to i64
  %85 = getelementptr inbounds nuw [520 x i8], ptr %20, i64 0, i64 %84
  store i8 %51, ptr %85, align 1, !tbaa !22
  br label %86

86:                                               ; preds = %82, %80
  %87 = shl nuw nsw i64 %46, 4
  %88 = shl i64 %46, 34
  %89 = add i64 %88, 17179869184
  %90 = or i64 %89, %87
  %91 = getelementptr inbounds nuw i64, ptr %9, i64 %52
  store i64 %90, ptr %91, align 8, !tbaa !6
  %92 = add i64 %52, 1
  %93 = getelementptr inbounds nuw i32, ptr %3, i64 %48
  %94 = load i32, ptr %93, align 4, !tbaa !21
  %95 = zext i32 %94 to i64
  %96 = icmp ugt i64 %2, %95
  br i1 %96, label %244, label %243

97:                                               ; preds = %64
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %75, ptr %24, align 8, !tbaa !49
  br label %579

98:                                               ; preds = %64
  %99 = getelementptr inbounds nuw i8, ptr %1, i64 %75
  %100 = load i8, ptr %99, align 1, !tbaa !22
  switch i8 %100, label %110 [
    i8 125, label %101
    i8 34, label %118
  ]

101:                                              ; preds = %98
  %102 = add i64 %49, 2
  %103 = shl nuw nsw i64 %75, 4
  %104 = shl i64 %75, 34
  %105 = add i64 %104, 17179869184
  %106 = or i64 %103, %105
  %107 = or i64 %106, 3
  %108 = getelementptr inbounds nuw i64, ptr %9, i64 %72
  store i64 %107, ptr %108, align 8, !tbaa !6
  %109 = add i64 %52, 2
  br label %258

110:                                              ; preds = %98
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %75, ptr %24, align 8, !tbaa !49
  br label %579

111:                                              ; preds = %313
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %322, ptr %24, align 8, !tbaa !49
  br label %579

112:                                              ; preds = %313
  %113 = add i64 %281, 1
  %114 = getelementptr inbounds nuw i8, ptr %1, i64 %322
  %115 = load i8, ptr %114, align 1, !tbaa !22
  %116 = icmp eq i8 %115, 34
  br i1 %116, label %118, label %117

117:                                              ; preds = %112
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %322, ptr %24, align 8, !tbaa !49
  br label %579

118:                                              ; preds = %112, %98
  %119 = phi i64 [ %113, %112 ], [ %72, %98 ]
  %120 = phi i32 [ %321, %112 ], [ %74, %98 ]
  %121 = phi i32 [ %283, %112 ], [ %65, %98 ]
  %122 = phi i64 [ %284, %112 ], [ %49, %98 ]
  %123 = getelementptr i32, ptr %3, i64 %122
  %124 = getelementptr i8, ptr %123, i64 8
  %125 = load i32, ptr %124, align 4, !tbaa !21
  %126 = zext i32 %125 to i64
  %127 = icmp ugt i64 %2, %126
  %128 = zext i32 %120 to i64
  br i1 %127, label %130, label %129

129:                                              ; preds = %118
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 1, ptr %23, align 4, !tbaa !48
  store i64 %128, ptr %24, align 8, !tbaa !49
  br label %579

130:                                              ; preds = %118
  %131 = xor i64 %128, -1
  %132 = add nsw i64 %126, %131
  %133 = add nuw nsw i64 %128, 1
  %134 = load i64, ptr %19, align 8, !tbaa !6
  %135 = icmp ult i64 %134, %5
  br i1 %135, label %136, label %207

136:                                              ; preds = %130
  %137 = getelementptr inbounds nuw i32, ptr %4, i64 %134
  %138 = load i32, ptr %137, align 4, !tbaa !21
  %139 = icmp ult i32 %120, %138
  br i1 %139, label %148, label %144

140:                                              ; preds = %144
  %141 = getelementptr inbounds nuw i32, ptr %4, i64 %146
  %142 = load i32, ptr %141, align 4, !tbaa !21
  %143 = icmp ult i32 %120, %142
  br i1 %143, label %148, label %144

144:                                              ; preds = %136, %140
  %145 = phi i64 [ %146, %140 ], [ %134, %136 ]
  %146 = add i64 %145, 1
  %147 = icmp eq i64 %146, %5
  br i1 %147, label %206, label %140

148:                                              ; preds = %140, %136
  %149 = phi i64 [ %134, %136 ], [ %146, %140 ]
  %150 = phi i32 [ %138, %136 ], [ %142, %140 ]
  store i64 %149, ptr %19, align 8
  %151 = icmp ult i32 %150, %125
  br i1 %151, label %152, label %207

152:                                              ; preds = %148
  call void @llvm.lifetime.start.p0(i64 4, ptr %17)
  call void @llvm.lifetime.start.p0(i64 8, ptr %18)
  %153 = getelementptr inbounds nuw i8, ptr %34, i64 %128
  %154 = call i32 @flat_validate_body(ptr %153, i64 %132, ptr %4, ptr %19, i64 %5, i64 %133, ptr %17, ptr %18)
  %155 = icmp eq i32 %154, 0
  br i1 %155, label %157, label %156

156:                                              ; preds = %152
  call void @llvm.lifetime.end.p0(i64 8, ptr %18)
  call void @llvm.lifetime.end.p0(i64 4, ptr %17)
  br label %207

157:                                              ; preds = %152
  %158 = load i32, ptr %17, align 4, !tbaa !21
  %159 = load i64, ptr %18, align 8, !tbaa !6
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 %158, ptr %23, align 4, !tbaa !48
  store i64 %159, ptr %24, align 8, !tbaa !49
  call void @llvm.lifetime.end.p0(i64 8, ptr %18)
  call void @llvm.lifetime.end.p0(i64 4, ptr %17)
  br label %579

160:                                              ; preds = %45
  %161 = add i64 %49, 2
  %162 = getelementptr inbounds nuw i32, ptr %3, i64 %48
  %163 = load i32, ptr %162, align 4, !tbaa !21
  %164 = zext i32 %163 to i64
  %165 = icmp ugt i64 %2, %164
  br i1 %165, label %167, label %166

166:                                              ; preds = %160
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 1, ptr %23, align 4, !tbaa !48
  store i64 %46, ptr %24, align 8, !tbaa !49
  br label %579

167:                                              ; preds = %160
  %168 = xor i64 %46, -1
  %169 = add nsw i64 %164, %168
  %170 = add nuw nsw i64 %46, 1
  %171 = load i64, ptr %19, align 8, !tbaa !6
  %172 = icmp ult i64 %171, %5
  br i1 %172, label %173, label %198

173:                                              ; preds = %167
  %174 = getelementptr inbounds nuw i32, ptr %4, i64 %171
  %175 = load i32, ptr %174, align 4, !tbaa !21
  %176 = icmp ult i32 %47, %175
  br i1 %176, label %185, label %181

177:                                              ; preds = %181
  %178 = getelementptr inbounds nuw i32, ptr %4, i64 %183
  %179 = load i32, ptr %178, align 4, !tbaa !21
  %180 = icmp ult i32 %47, %179
  br i1 %180, label %185, label %181

181:                                              ; preds = %173, %177
  %182 = phi i64 [ %183, %177 ], [ %171, %173 ]
  %183 = add i64 %182, 1
  %184 = icmp eq i64 %183, %5
  br i1 %184, label %197, label %177

185:                                              ; preds = %177, %173
  %186 = phi i64 [ %171, %173 ], [ %183, %177 ]
  %187 = phi i32 [ %175, %173 ], [ %179, %177 ]
  store i64 %186, ptr %19, align 8
  %188 = icmp ult i32 %187, %163
  br i1 %188, label %189, label %198

189:                                              ; preds = %185
  call void @llvm.lifetime.start.p0(i64 4, ptr %15)
  call void @llvm.lifetime.start.p0(i64 8, ptr %16)
  %190 = getelementptr inbounds nuw i8, ptr %53, i64 1
  %191 = call i32 @flat_validate_body(ptr %190, i64 %169, ptr %4, ptr %19, i64 %5, i64 %170, ptr %15, ptr %16)
  %192 = icmp eq i32 %191, 0
  br i1 %192, label %193, label %196

193:                                              ; preds = %189
  %194 = load i32, ptr %15, align 4, !tbaa !21
  %195 = load i64, ptr %16, align 8, !tbaa !6
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 %194, ptr %23, align 4, !tbaa !48
  store i64 %195, ptr %24, align 8, !tbaa !49
  call void @llvm.lifetime.end.p0(i64 8, ptr %16)
  call void @llvm.lifetime.end.p0(i64 4, ptr %15)
  br label %579

196:                                              ; preds = %189
  call void @llvm.lifetime.end.p0(i64 8, ptr %16)
  call void @llvm.lifetime.end.p0(i64 4, ptr %15)
  br label %198

197:                                              ; preds = %181
  store i64 %5, ptr %19, align 8
  br label %198

198:                                              ; preds = %197, %167, %185, %196
  %199 = shl nuw nsw i64 %170, 4
  %200 = add nsw i64 %199, -6
  %201 = shl i64 %164, 34
  %202 = add i64 %201, 17179869184
  %203 = or i64 %202, %200
  %204 = getelementptr inbounds nuw i64, ptr %9, i64 %52
  store i64 %203, ptr %204, align 8, !tbaa !6
  %205 = add i64 %52, 1
  br label %280

206:                                              ; preds = %144
  store i64 %5, ptr %19, align 8
  br label %207

207:                                              ; preds = %206, %130, %148, %156
  %208 = shl nuw nsw i64 %133, 4
  %209 = add nsw i64 %208, -6
  %210 = shl i64 %126, 34
  %211 = add i64 %210, 17179869184
  %212 = or i64 %211, %209
  %213 = getelementptr inbounds nuw i64, ptr %9, i64 %119
  store i64 %212, ptr %213, align 8, !tbaa !6
  %214 = add i64 %122, 4
  %215 = getelementptr i8, ptr %123, i64 12
  %216 = load i32, ptr %215, align 4, !tbaa !21
  %217 = zext i32 %216 to i64
  %218 = icmp ugt i64 %2, %217
  br i1 %218, label %220, label %219

219:                                              ; preds = %207
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 10, ptr %23, align 4, !tbaa !48
  store i64 %217, ptr %24, align 8, !tbaa !49
  br label %579

220:                                              ; preds = %207
  %221 = getelementptr inbounds nuw i8, ptr %1, i64 %217
  %222 = load i8, ptr %221, align 1, !tbaa !22
  %223 = icmp eq i8 %222, 58
  br i1 %223, label %225, label %224

224:                                              ; preds = %220
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 10, ptr %23, align 4, !tbaa !48
  store i64 %217, ptr %24, align 8, !tbaa !49
  br label %579

225:                                              ; preds = %220
  %226 = shl nuw nsw i64 %217, 4
  %227 = shl i64 %217, 34
  %228 = add i64 %227, 17179869184
  %229 = or i64 %226, %228
  %230 = or i64 %229, 5
  %231 = getelementptr i64, ptr %35, i64 %119
  store i64 %230, ptr %231, align 8, !tbaa !6
  %232 = add i64 %119, 2
  br label %233

233:                                              ; preds = %225, %335, %244
  %234 = phi i64 [ %232, %225 ], [ %342, %335 ], [ %92, %244 ]
  %235 = phi i8 [ 0, %225 ], [ %282, %335 ], [ 1, %244 ]
  %236 = phi i32 [ %121, %225 ], [ %283, %335 ], [ %245, %244 ]
  %237 = phi i64 [ %214, %225 ], [ %293, %335 ], [ %48, %244 ]
  %238 = add i64 %237, 1
  %239 = getelementptr inbounds nuw i32, ptr %3, i64 %237
  %240 = load i32, ptr %239, align 4, !tbaa !21
  %241 = zext i32 %240 to i64
  %242 = icmp ugt i64 %2, %241
  br i1 %242, label %45, label %43

243:                                              ; preds = %86
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %95, ptr %24, align 8, !tbaa !49
  br label %579

244:                                              ; preds = %86
  %245 = add nuw i32 %50, 1
  %246 = getelementptr inbounds nuw i8, ptr %1, i64 %95
  %247 = load i8, ptr %246, align 1, !tbaa !22
  %248 = icmp eq i8 %247, 93
  br i1 %248, label %249, label %233

249:                                              ; preds = %244
  %250 = add i64 %49, 2
  %251 = shl nuw nsw i64 %95, 4
  %252 = shl i64 %95, 34
  %253 = add i64 %252, 17179869184
  %254 = or i64 %251, %253
  %255 = or i64 %254, 1
  %256 = getelementptr inbounds nuw i64, ptr %9, i64 %92
  store i64 %255, ptr %256, align 8, !tbaa !6
  %257 = add i64 %52, 2
  br label %269

258:                                              ; preds = %304, %101
  %259 = phi i64 [ %311, %304 ], [ %109, %101 ]
  %260 = phi i32 [ %283, %304 ], [ %65, %101 ]
  %261 = phi i64 [ %293, %304 ], [ %102, %101 ]
  %262 = add i32 %260, -1
  %263 = icmp eq i32 %262, 0
  br i1 %263, label %280, label %264

264:                                              ; preds = %258
  %265 = add i32 %260, -2
  %266 = zext i32 %265 to i64
  %267 = getelementptr inbounds nuw [520 x i8], ptr %20, i64 0, i64 %266
  %268 = load i8, ptr %267, align 1, !tbaa !22
  br label %280

269:                                              ; preds = %325, %249
  %270 = phi i64 [ %332, %325 ], [ %257, %249 ]
  %271 = phi i8 [ %282, %325 ], [ 1, %249 ]
  %272 = phi i32 [ %333, %325 ], [ %50, %249 ]
  %273 = phi i64 [ %293, %325 ], [ %250, %249 ]
  %274 = icmp eq i32 %272, 0
  br i1 %274, label %280, label %275

275:                                              ; preds = %269
  %276 = add i32 %272, -1
  %277 = zext i32 %276 to i64
  %278 = getelementptr inbounds nuw [520 x i8], ptr %20, i64 0, i64 %277
  %279 = load i8, ptr %278, align 1, !tbaa !22
  br label %280

280:                                              ; preds = %574, %269, %275, %258, %264, %565, %198
  %281 = phi i64 [ %205, %198 ], [ %568, %565 ], [ %259, %264 ], [ %259, %258 ], [ %270, %275 ], [ %270, %269 ], [ %568, %574 ]
  %282 = phi i8 [ %51, %198 ], [ %51, %565 ], [ %268, %264 ], [ 0, %258 ], [ %279, %275 ], [ %271, %269 ], [ %51, %574 ]
  %283 = phi i32 [ %50, %198 ], [ %50, %565 ], [ %262, %264 ], [ %262, %258 ], [ %272, %275 ], [ %272, %269 ], [ %50, %574 ]
  %284 = phi i64 [ %161, %198 ], [ %48, %565 ], [ %261, %264 ], [ %261, %258 ], [ %273, %275 ], [ %273, %269 ], [ %48, %574 ]
  %285 = icmp eq i32 %283, 0
  br i1 %285, label %286, label %292

286:                                              ; preds = %280
  %287 = getelementptr inbounds nuw i32, ptr %3, i64 %284
  %288 = load i32, ptr %287, align 4, !tbaa !21
  %289 = zext i32 %288 to i64
  %290 = icmp ugt i64 %2, %289
  br i1 %290, label %291, label %578

291:                                              ; preds = %286
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 14, ptr %23, align 4, !tbaa !48
  store i64 %289, ptr %24, align 8, !tbaa !49
  br label %579

292:                                              ; preds = %280
  %293 = add i64 %284, 1
  %294 = getelementptr inbounds nuw i32, ptr %3, i64 %284
  %295 = load i32, ptr %294, align 4, !tbaa !21
  %296 = zext i32 %295 to i64
  %297 = icmp ugt i64 %2, %296
  br i1 %297, label %299, label %298

298:                                              ; preds = %292
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 11, ptr %23, align 4, !tbaa !48
  store i64 %296, ptr %24, align 8, !tbaa !49
  br label %579

299:                                              ; preds = %292
  %300 = icmp eq i8 %282, 0
  %301 = getelementptr inbounds nuw i8, ptr %1, i64 %296
  %302 = load i8, ptr %301, align 1, !tbaa !22
  br i1 %300, label %303, label %324

303:                                              ; preds = %299
  switch i8 %302, label %312 [
    i8 125, label %304
    i8 44, label %313
  ]

304:                                              ; preds = %303
  %305 = shl nuw nsw i64 %296, 4
  %306 = shl i64 %296, 34
  %307 = add i64 %306, 17179869184
  %308 = or i64 %305, %307
  %309 = or i64 %308, 3
  %310 = getelementptr inbounds nuw i64, ptr %9, i64 %281
  store i64 %309, ptr %310, align 8, !tbaa !6
  %311 = add i64 %281, 1
  br label %258

312:                                              ; preds = %303
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 11, ptr %23, align 4, !tbaa !48
  store i64 %296, ptr %24, align 8, !tbaa !49
  br label %579

313:                                              ; preds = %303
  %314 = shl nuw nsw i64 %296, 4
  %315 = shl i64 %296, 34
  %316 = add i64 %315, 17179869184
  %317 = or i64 %314, %316
  %318 = or i64 %317, 4
  %319 = getelementptr inbounds nuw i64, ptr %9, i64 %281
  store i64 %318, ptr %319, align 8, !tbaa !6
  %320 = getelementptr inbounds nuw i32, ptr %3, i64 %293
  %321 = load i32, ptr %320, align 4, !tbaa !21
  %322 = zext i32 %321 to i64
  %323 = icmp ugt i64 %2, %322
  br i1 %323, label %112, label %111

324:                                              ; preds = %299
  switch i8 %302, label %334 [
    i8 93, label %325
    i8 44, label %335
  ]

325:                                              ; preds = %324
  %326 = shl nuw nsw i64 %296, 4
  %327 = shl i64 %296, 34
  %328 = add i64 %327, 17179869184
  %329 = or i64 %326, %328
  %330 = or i64 %329, 1
  %331 = getelementptr inbounds nuw i64, ptr %9, i64 %281
  store i64 %330, ptr %331, align 8, !tbaa !6
  %332 = add i64 %281, 1
  %333 = add i32 %283, -1
  br label %269

334:                                              ; preds = %324
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 11, ptr %23, align 4, !tbaa !48
  store i64 %296, ptr %24, align 8, !tbaa !49
  br label %579

335:                                              ; preds = %324
  %336 = shl nuw nsw i64 %296, 4
  %337 = shl i64 %296, 34
  %338 = add i64 %337, 17179869184
  %339 = or i64 %336, %338
  %340 = or i64 %339, 4
  %341 = getelementptr inbounds nuw i64, ptr %9, i64 %281
  store i64 %340, ptr %341, align 8, !tbaa !6
  %342 = add i64 %281, 1
  br label %233

343:                                              ; preds = %45
  %344 = getelementptr inbounds nuw i32, ptr %3, i64 %48
  %345 = load i32, ptr %344, align 4, !tbaa !21
  %346 = zext i32 %345 to i64
  %347 = icmp ugt i32 %345, %47
  br i1 %347, label %348, label %351

348:                                              ; preds = %343
  %349 = getelementptr i8, ptr %33, i64 %346
  %350 = load i8, ptr %349, align 1, !tbaa !22
  switch i8 %350, label %360 [
    i8 32, label %351
    i8 13, label %351
    i8 10, label %351
    i8 9, label %351
  ]

351:                                              ; preds = %348, %348, %348, %348, %343
  %352 = icmp samesign ult i64 %46, %346
  br i1 %352, label %353, label %360

353:                                              ; preds = %351, %357
  %354 = phi i64 [ %358, %357 ], [ %46, %351 ]
  %355 = getelementptr inbounds nuw i8, ptr %1, i64 %354
  %356 = load i8, ptr %355, align 1, !tbaa !22
  switch i8 %356, label %357 [
    i8 32, label %360
    i8 13, label %360
    i8 10, label %360
    i8 9, label %360
  ]

357:                                              ; preds = %353
  %358 = add nuw nsw i64 %354, 1
  %359 = icmp eq i64 %358, %346
  br i1 %359, label %360, label %353

360:                                              ; preds = %357, %353, %353, %353, %353, %351, %348
  %361 = phi i64 [ %346, %348 ], [ %46, %351 ], [ %346, %357 ], [ %354, %353 ], [ %354, %353 ], [ %354, %353 ], [ %354, %353 ]
  %362 = icmp eq i8 %54, 45
  %363 = add i8 %54, -48
  %364 = icmp ult i8 %363, 10
  %365 = or i1 %362, %364
  br i1 %365, label %366, label %480

366:                                              ; preds = %360
  %367 = sub nsw i64 %361, %46
  %368 = icmp eq i64 %361, %46
  br i1 %368, label %392, label %369

369:                                              ; preds = %366
  %370 = zext i1 %362 to i64
  %371 = icmp ugt i64 %367, %370
  br i1 %371, label %372, label %392

372:                                              ; preds = %369
  %373 = getelementptr inbounds nuw i8, ptr %53, i64 %370
  %374 = load i8, ptr %373, align 1, !tbaa !22
  %375 = icmp eq i8 %374, 48
  %376 = select i1 %362, i64 2, i64 1
  %377 = icmp eq i64 %376, %367
  %378 = select i1 %375, i1 %377, i1 false
  br i1 %378, label %475, label %379

379:                                              ; preds = %372
  %380 = add i8 %374, -49
  %381 = icmp ult i8 %380, 9
  br i1 %381, label %382, label %392

382:                                              ; preds = %379
  %383 = load <16 x i8>, ptr %373, align 1, !tbaa !22
  %384 = add <16 x i8> %383, splat (i8 -48)
  %385 = icmp ult <16 x i8> %384, splat (i8 10)
  %386 = bitcast <16 x i1> %385 to i16
  %387 = xor i16 %386, -1
  %388w = zext i16 %387 to i64
  %388l = call i64 @llvm.cttz.i64(i64 %388w, i1 false)
  %388 = trunc i64 %388l to i16
  %389 = zext i16 %388 to i64
  %390 = add nuw nsw i64 %389, %370
  %391 = icmp eq i64 %390, %367
  br i1 %391, label %475, label %392

392:                                              ; preds = %369, %382, %379, %366
  %393 = phi i64 [ 0, %366 ], [ %370, %379 ], [ %370, %382 ], [ 1, %369 ]
  %394 = icmp ult i64 %393, %367
  br i1 %394, label %395, label %471

395:                                              ; preds = %392
  %396 = getelementptr inbounds nuw i8, ptr %53, i64 %393
  %397 = load i8, ptr %396, align 1, !tbaa !22
  %398 = icmp eq i8 %397, 48
  br i1 %398, label %399, label %401

399:                                              ; preds = %395
  %400 = add nuw nsw i64 %393, 1
  br label %413

401:                                              ; preds = %395
  %402 = add i8 %397, -49
  %403 = icmp ult i8 %402, 9
  br i1 %403, label %404, label %471

404:                                              ; preds = %401, %410
  %405 = phi i64 [ %411, %410 ], [ %393, %401 ]
  %406 = getelementptr inbounds nuw i8, ptr %53, i64 %405
  %407 = load i8, ptr %406, align 1, !tbaa !22
  %408 = add i8 %407, -48
  %409 = icmp ult i8 %408, 10
  br i1 %409, label %410, label %413

410:                                              ; preds = %404
  %411 = add i64 %405, 1
  %412 = icmp eq i64 %411, %367
  br i1 %412, label %475, label %404

413:                                              ; preds = %404, %399
  %414 = phi i64 [ %400, %399 ], [ %405, %404 ]
  %415 = icmp ult i64 %414, %367
  br i1 %415, label %416, label %437

416:                                              ; preds = %413
  %417 = getelementptr inbounds nuw i8, ptr %53, i64 %414
  %418 = load i8, ptr %417, align 1, !tbaa !22
  %419 = icmp eq i8 %418, 46
  br i1 %419, label %420, label %437

420:                                              ; preds = %416
  %421 = add nuw i64 %414, 1
  %422 = icmp ult i64 %421, %367
  br i1 %422, label %423, label %471

423:                                              ; preds = %420
  %424 = getelementptr inbounds nuw i8, ptr %53, i64 %421
  %425 = load i8, ptr %424, align 1, !tbaa !22
  %426 = add i8 %425, -58
  %427 = icmp ult i8 %426, -10
  br i1 %427, label %471, label %428

428:                                              ; preds = %423, %434
  %429 = phi i64 [ %435, %434 ], [ %421, %423 ]
  %430 = getelementptr inbounds nuw i8, ptr %53, i64 %429
  %431 = load i8, ptr %430, align 1, !tbaa !22
  %432 = add i8 %431, -48
  %433 = icmp ult i8 %432, 10
  br i1 %433, label %434, label %437

434:                                              ; preds = %428
  %435 = add i64 %429, 1
  %436 = icmp eq i64 %435, %367
  br i1 %436, label %475, label %428

437:                                              ; preds = %428, %416, %413
  %438 = phi i64 [ %414, %416 ], [ %414, %413 ], [ %429, %428 ]
  %439 = icmp ult i64 %438, %367
  br i1 %439, label %440, label %468

440:                                              ; preds = %437
  %441 = getelementptr inbounds nuw i8, ptr %53, i64 %438
  %442 = load i8, ptr %441, align 1, !tbaa !22
  switch i8 %442, label %468 [
    i8 101, label %443
    i8 69, label %443
  ]

443:                                              ; preds = %440, %440
  %444 = add nuw i64 %438, 1
  %445 = icmp ult i64 %444, %367
  br i1 %445, label %446, label %451

446:                                              ; preds = %443
  %447 = getelementptr inbounds nuw i8, ptr %53, i64 %444
  %448 = load i8, ptr %447, align 1, !tbaa !22
  switch i8 %448, label %451 [
    i8 43, label %449
    i8 45, label %449
  ]

449:                                              ; preds = %446, %446
  %450 = add nuw i64 %438, 2
  br label %451

451:                                              ; preds = %449, %446, %443
  %452 = phi i64 [ %450, %449 ], [ %444, %443 ], [ %444, %446 ]
  %453 = icmp ult i64 %452, %367
  br i1 %453, label %454, label %471

454:                                              ; preds = %451
  %455 = getelementptr inbounds nuw i8, ptr %53, i64 %452
  %456 = load i8, ptr %455, align 1, !tbaa !22
  %457 = add i8 %456, -58
  %458 = icmp ult i8 %457, -10
  br i1 %458, label %471, label %459

459:                                              ; preds = %454, %465
  %460 = phi i64 [ %466, %465 ], [ %452, %454 ]
  %461 = getelementptr inbounds nuw i8, ptr %53, i64 %460
  %462 = load i8, ptr %461, align 1, !tbaa !22
  %463 = add i8 %462, -48
  %464 = icmp ult i8 %463, 10
  br i1 %464, label %465, label %468

465:                                              ; preds = %459
  %466 = add i64 %460, 1
  %467 = icmp eq i64 %466, %367
  br i1 %467, label %475, label %459

468:                                              ; preds = %459, %440, %437
  %469 = phi i64 [ %438, %437 ], [ %438, %440 ], [ %460, %459 ]
  %470 = icmp eq i64 %469, %367
  br i1 %470, label %475, label %471

471:                                              ; preds = %392, %401, %420, %423, %451, %454, %468
  %472 = phi i64 [ %452, %451 ], [ %452, %454 ], [ %421, %420 ], [ %421, %423 ], [ %393, %401 ], [ %393, %392 ], [ %469, %468 ]
  store i64 %48, ptr %41, align 8
  store ptr %1, ptr %21, align 8
  %473 = add i64 %472, %46
  store i64 %473, ptr %27, align 8, !tbaa !29
  call void @od_gap_recover(ptr %21, i64 %46)
  %474 = load i64, ptr %27, align 8, !tbaa !29
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 4, ptr %23, align 4, !tbaa !48
  store i64 %474, ptr %24, align 8, !tbaa !49
  br label %579

475:                                              ; preds = %410, %434, %465, %372, %382, %468
  %476 = shl nuw nsw i64 %46, 4
  %477 = shl i64 %361, 34
  %478 = or i64 %476, %477
  %479 = or i64 %478, 9
  br label %565

480:                                              ; preds = %360
  switch i8 %54, label %483 [
    i8 116, label %485
    i8 102, label %481
    i8 110, label %482
  ]

481:                                              ; preds = %480
  br label %485

482:                                              ; preds = %480
  br label %485

483:                                              ; preds = %480
  store i64 %48, ptr %41, align 8
  store ptr %1, ptr %21, align 8
  store i64 %46, ptr %27, align 8, !tbaa !29
  call void @od_gap_recover(ptr %21, i64 %46)
  %484 = load i64, ptr %27, align 8, !tbaa !29
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %484, ptr %24, align 8, !tbaa !49
  br label %579

485:                                              ; preds = %480, %481, %482
  %486 = phi i64 [ 435728179558, %481 ], [ 1819047278, %482 ], [ 1702195828, %480 ]
  %487 = phi i1 [ false, %481 ], [ true, %482 ], [ true, %480 ]
  %488 = phi i32 [ 5, %481 ], [ 4, %482 ], [ 4, %480 ]
  %489 = phi i1 [ false, %481 ], [ true, %482 ], [ false, %480 ]
  %490 = phi i1 [ true, %481 ], [ true, %482 ], [ false, %480 ]
  %491 = sub nsw i64 %361, %46
  %492 = zext i32 %488 to i64
  %493 = icmp eq i64 %491, %492
  br i1 %493, label %494, label %539

494:                                              ; preds = %485
  %495 = load i64, ptr %53, align 1
  %496 = shl nuw nsw i32 %488, 3
  %497 = zext i32 %496 to i64
  %498 = shl nsw i64 -1, %497
  %499 = xor i64 %498, -1
  %500 = and i64 %495, %499
  %501 = icmp eq i64 %500, %486
  br i1 %501, label %550, label %539

502:                                              ; preds = %541
  %503 = icmp eq i64 %491, 1
  br i1 %503, label %546, label %504

504:                                              ; preds = %502
  %505 = getelementptr inbounds nuw i8, ptr %53, i64 1
  %506 = load i8, ptr %505, align 1, !tbaa !22
  %507 = lshr i64 %486, 8
  %508 = trunc i64 %507 to i8
  %509 = icmp eq i8 %506, %508
  br i1 %509, label %510, label %546

510:                                              ; preds = %504
  %511 = icmp eq i64 %491, 2
  br i1 %511, label %546, label %512

512:                                              ; preds = %510
  %513 = getelementptr inbounds nuw i8, ptr %53, i64 2
  %514 = load i8, ptr %513, align 1, !tbaa !22
  %515 = lshr i64 %486, 16
  %516 = trunc i64 %515 to i8
  %517 = icmp eq i8 %514, %516
  br i1 %517, label %518, label %546

518:                                              ; preds = %512
  %519 = icmp eq i64 %491, 3
  br i1 %519, label %546, label %520

520:                                              ; preds = %518
  %521 = getelementptr inbounds nuw i8, ptr %53, i64 3
  %522 = load i8, ptr %521, align 1, !tbaa !22
  %523 = lshr i64 %486, 24
  %524 = trunc i64 %523 to i8
  %525 = icmp eq i8 %522, %524
  br i1 %525, label %526, label %546

526:                                              ; preds = %520
  br i1 %487, label %545, label %527

527:                                              ; preds = %526
  %528 = icmp eq i64 %491, 4
  br i1 %528, label %546, label %529

529:                                              ; preds = %527
  %530 = getelementptr inbounds nuw i8, ptr %53, i64 4
  %531 = load i8, ptr %530, align 1, !tbaa !22
  %532 = lshr i64 %486, 32
  %533 = trunc i64 %532 to i8
  %534 = icmp eq i8 %531, %533
  %535 = xor i1 %534, true
  %536 = xor i1 %493, true
  %537 = or i1 %535, %536
  %538 = select i1 %535, i64 4, i64 %492
  br i1 %537, label %546, label %550

539:                                              ; preds = %485, %494
  %540 = icmp eq i64 %491, 0
  br i1 %540, label %546, label %541

541:                                              ; preds = %539
  %542 = load i8, ptr %53, align 1, !tbaa !22
  %543 = trunc i64 %486 to i8
  %544 = icmp eq i8 %542, %543
  br i1 %544, label %502, label %546

545:                                              ; preds = %526
  br i1 %493, label %550, label %546

546:                                              ; preds = %529, %545, %541, %539, %502, %504, %510, %512, %518, %520, %527
  %547 = phi i64 [ 0, %541 ], [ %491, %539 ], [ %491, %502 ], [ 1, %504 ], [ %491, %510 ], [ 2, %512 ], [ %491, %518 ], [ 3, %520 ], [ %491, %527 ], [ %538, %529 ], [ %492, %545 ]
  store i64 %48, ptr %41, align 8
  store ptr %1, ptr %21, align 8
  %548 = add nsw i64 %547, %46
  store i64 %548, ptr %27, align 8, !tbaa !29
  call void @od_gap_recover(ptr %21, i64 %46)
  %549 = load i64, ptr %27, align 8, !tbaa !29
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 3, ptr %23, align 4, !tbaa !48
  store i64 %549, ptr %24, align 8, !tbaa !49
  br label %579

550:                                              ; preds = %529, %545, %494
  br i1 %489, label %559, label %551

551:                                              ; preds = %550
  %552 = select i1 %490, i64 8, i64 7
  %553 = select i1 %490, i64 5, i64 4
  %554 = add nuw nsw i64 %553, %46
  %555 = shl nuw nsw i64 %46, 4
  %556 = or i64 %552, %555
  %557 = shl i64 %554, 34
  %558 = or i64 %557, %556
  br label %565

559:                                              ; preds = %550
  %560 = shl nuw nsw i64 %46, 4
  %561 = shl i64 %46, 34
  %562 = add i64 %561, 68719476736
  %563 = or i64 %560, %562
  %564 = or i64 %563, 6
  br label %565

565:                                              ; preds = %551, %559, %475
  %566 = phi i64 [ %558, %551 ], [ %564, %559 ], [ %479, %475 ]
  %567 = getelementptr inbounds nuw i64, ptr %9, i64 %52
  store i64 %566, ptr %567, align 8, !tbaa !6
  %568 = add i64 %52, 1
  %569 = icmp ult i64 %361, %346
  br i1 %569, label %570, label %280

570:                                              ; preds = %565, %574
  %571 = phi i64 [ %575, %574 ], [ %361, %565 ]
  %572 = getelementptr inbounds nuw i8, ptr %1, i64 %571
  %573 = load i8, ptr %572, align 1, !tbaa !22
  switch i8 %573, label %577 [
    i8 32, label %574
    i8 13, label %574
    i8 10, label %574
    i8 9, label %574
  ]

574:                                              ; preds = %570, %570, %570, %570
  %575 = add nuw nsw i64 %571, 1
  %576 = icmp eq i64 %575, %346
  br i1 %576, label %280, label %570

577:                                              ; preds = %570
  store i32 1, ptr %13, align 8, !tbaa !46
  store i32 2, ptr %23, align 4, !tbaa !48
  store i64 %571, ptr %24, align 8, !tbaa !49
  br label %579

578:                                              ; preds = %286
  store i64 %281, ptr %10, align 8, !tbaa !6
  store i64 0, ptr %11, align 8, !tbaa !6
  store i64 0, ptr %12, align 8, !tbaa !6
  call void @llvm.memset.p0.i64(ptr %13, i8 0, i64 16, i1 false)
  br label %579

579:                                              ; preds = %577, %471, %546, %483, %193, %166, %157, %129, %578, %334, %312, %298, %291, %243, %224, %219, %117, %111, %110, %97, %79, %57, %43
  %580 = phi i32 [ 1, %43 ], [ 2, %57 ], [ 1, %97 ], [ 1, %291 ], [ 0, %578 ], [ 1, %298 ], [ 1, %312 ], [ 1, %111 ], [ 1, %117 ], [ 1, %219 ], [ 1, %224 ], [ 1, %157 ], [ 1, %334 ], [ 1, %110 ], [ 2, %79 ], [ 1, %243 ], [ 1, %129 ], [ 1, %166 ], [ 1, %193 ], [ 1, %483 ], [ 1, %546 ], [ 1, %471 ], [ 1, %577 ]
  call void @llvm.lifetime.end.p0(i64 24, ptr %22)
  call void @llvm.lifetime.end.p0(i64 1192, ptr %21)
  call void @llvm.lifetime.end.p0(i64 520, ptr %20)
  call void @llvm.lifetime.end.p0(i64 8, ptr %19)
  ret i32 %580
}
