; The delegate walk's whole function, extracted from the native tape capture's
; emission of kernel/json/tape_native.c (capture 20261207T200542Z-Q6Q5CC).
;
; Identity.  The capture is at
;   .lake/build/native-tape-ir/20261207T200542Z-Q6Q5CC/
; whose manifest.tsv has sha256
;   f950064a966a3c4ff51630817b9d3ee25f90a57d6b9465c1589e50f74bab260a
; and whose ir/tape_native.ll has sha256
;   08469f398fb8ffc81c64641c7abce3913f0a783e832d92c9cee6e2c1bef7b3cd
; (both recorded in that directory's SHA256SUMS).  The capture was made by
;
;   CC=<wrap> bash probes/bench/native-tape.sh --lib-only
;
; at repository revision 794e81641c732f34528e90fe348ed09d01d39516 in the lane
; FLAT_VALIDATE=1 TAPE_BATCH=0.  The source is kernel/json/tape_native.c at
; sha256
;   b27ca8229b437ad85569f39312b993c85b789efd55264a42b1cdd9318083cb8a
; which is the capture's own source_sha256 for that object.
;
; The function is `@leanllvm_json_walk`, the sink-driven walk from
; kernel/json/tape_walk.c included by tape_native.c under TAPE_WALK_DIRECT.  Its
; twelve parameters are the document, the window, the length, the entry stream
; and its count, the escape stream and its count, the scratch buffer and its
; capacity, the limits, the sink and the caller's error record.  All 220 blocks
; (219 labelled plus the unlabelled entry) are carried here whole.
;
; The reader's fragment is smaller than the emission, so the text below is the
; normalised emission, not the raw one.  Every change is one of seven classes:
;
;   1. the module header is the capture's type definitions and globals, with
;      two edits: the capture's absolute `ModuleID` is recorded as a comment and
;      its absolute `source_filename` is written `kernel/json/tape_native.c`
;      (the reader refuses a `ModuleID` declaration, so the module's name is
;      kept in the comment), and the attribute-group (`attributes #N = { ... }`)
;      and metadata-node definitions are dropped, because the reader checks
;      their shape and drops them and the walk's own text refers to none after
;      class 5;
;   2. the `define` line drops the parameter attributes the model has no field
;      for (`readonly`, `captures(none)`, `initializes((0, 16))`) and the
;      function attribute group (`#2`); `range(i32 0, 5)`, `noundef`,
;      `local_unnamed_addr` and `align 64` are kept;
;   3. constraining instruction flags are stripped: `disjoint` on `or`, and
;      `nuw`/`nsw` on `trunc`.  Stripping a flag widens the instruction; each
;      dropped promise the proof needs is an obligation in the module that
;      states the run, and the record words' field disjointness is proved there
;      rather than assumed here;
;   4. `!llvm.loop` metadata references are removed (`!tbaa` is kept; it is the
;      one attachment kind the reader models);
;   5. call-site surface is removed: `tail`/`fastcc`, `#N` call-site group
;      references, and argument attributes (`nonnull`, `noundef`, `readonly`,
;      `align N`, `dereferenceable(N)`);
;   6. the one model-free intrinsic is lowered to a modelled equivalent, with
;      the lowering's reason beside it:
;        - block 36: `%37 = call i64 @llvm.umin.i64(i64 %26, i64 520)` becomes
;          `%37c = icmp ult i64 %26, 520` and
;          `%37 = select i1 %37c, i64 %26, i64 520` (same minimum: exact);
;   7. the two helper boundaries the walk calls inside this module are recorded
;      as declarations with the reader's accepted declaration surface — bare
;      parameter types and no attribute group: `fastcc i32 @walk_body` with its
;      eleven parameters and `fastcc void @od_gap_recover` with its two.  Their
;      bodies are the helpers' own text (kernel/json/tape_walk.c and
;      kernel/json/stage2.c), not this fixture: the reader resolves a callee
;      through its calls environment, and the walk's row states the selection.
;
; What is checked in LeanLLVM/JSON/Refinement/JsonTapeDelegateWalkIR.lean is
; that this text parses to the function the entry row is stated over.
; ModuleID = 'kernel/json/tape_native.c'
source_filename = "kernel/json/tape_native.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
%struct.loads_sink = type { ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr }
%struct.OdCur = type { ptr, i64, ptr, i64, i64, i64, [520 x i8], [520 x i8], i32, i32, i64, i32, ptr, ptr, ptr, ptr, ptr, i32, i32, i64, i64, i64, i64 }
%struct.Err = type { i32, i64, ptr }
%struct.EPow = type { i64, i64, i32 }
%struct.Walk = type { ptr, ptr, ptr, i64, i64 }
%struct.TapeWriter = type { ptr, i64, i64, ptr, i64, i64, i64, i64, i32 }
%struct.loads_limits = type { i64, i64, i64 }
%struct.loads_error = type { i32, i32, i64 }
%struct.s1_carry = type { i64, i64, i64 }
%struct.s1_masks = type { i64, i64, i64, i64, i64, i64 }
%struct.Stk = type { %struct.StkBn, %struct.StkBn, i64, i32 }
%struct.StkBn = type { [96 x i64], i32 }
@.str = private unnamed_addr constant [3 x i8] c"ok\00", align 1
@__const.leanllvm_json_tape.sink = private unnamed_addr constant %struct.loads_sink { ptr null, ptr @tw_open_object, ptr @tw_close_object, ptr @tw_open_array, ptr @tw_close_array, ptr @tw_key, ptr @tw_string, ptr @tw_number, ptr @tw_boolean, ptr @tw_null }, align 8
@.str.11 = private unnamed_addr constant [12 x i8] c"extra token\00", align 1
@.str.14 = private unnamed_addr constant [7 x i8] c"string\00", align 1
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
@switch.table.tape_reject_of = private unnamed_addr constant [16 x i64] [i64 1, i64 2, i64 3, i64 4, i64 5, i64 6, i64 7, i64 8, i64 10, i64 11, i64 12, i64 13, i64 14, i64 15, i64 16, i64 9], align 8

declare fastcc i32 @walk_body(ptr, ptr, ptr, ptr, i64, ptr, ptr, i64, i32, i32, i32)
declare fastcc void @od_gap_recover(ptr, i64)

define range(i32 0, 5) i32 @leanllvm_json_walk(ptr noundef %0, ptr noundef %1, i64 noundef %2, ptr noundef %3, i64 noundef %4, ptr noundef %5, i64 noundef %6, ptr noundef %7, i64 noundef %8, ptr noundef %9, ptr noundef %10, ptr noundef %11) local_unnamed_addr align 64 {
  %13 = alloca i64, align 8
  %14 = alloca [520 x i8], align 16
  %15 = alloca %struct.OdCur, align 8
  %16 = alloca %struct.Err, align 8
  %17 = alloca %struct.Walk, align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr %13)
  store i64 0, ptr %13, align 8, !tbaa !6
  call void @llvm.lifetime.start.p0(i64 520, ptr %14)
  call void @llvm.lifetime.start.p0(i64 1192, ptr %15)
  call void @llvm.lifetime.start.p0(i64 24, ptr %16)
  call void @llvm.lifetime.start.p0(i64 40, ptr %17)
  call void @llvm.memset.p0.i64(ptr %11, i8 0, i64 16, i1 false)
  store ptr %11, ptr %17, align 8, !tbaa !44
  %18 = getelementptr inbounds nuw i8, ptr %17, i64 8
  store ptr %10, ptr %18, align 8, !tbaa !48
  %19 = load ptr, ptr %10, align 8, !tbaa !49
  %20 = getelementptr inbounds nuw i8, ptr %17, i64 16
  store ptr %19, ptr %20, align 8, !tbaa !51
  %21 = getelementptr inbounds nuw i8, ptr %17, i64 24
  store i64 0, ptr %21, align 8, !tbaa !52
  %22 = getelementptr inbounds nuw i8, ptr %9, i64 16
  %23 = load i64, ptr %22, align 8, !tbaa !53
  %24 = getelementptr inbounds nuw i8, ptr %17, i64 32
  store i64 %23, ptr %24, align 8, !tbaa !55
  %25 = getelementptr inbounds nuw i8, ptr %9, i64 8
  %26 = load i64, ptr %25, align 8, !tbaa !56
  store i32 1, ptr %16, align 8, !tbaa !27
  %27 = getelementptr inbounds nuw i8, ptr %16, i64 8
  store i64 0, ptr %27, align 8, !tbaa !29
  %28 = getelementptr inbounds nuw i8, ptr %16, i64 16
  store ptr @.str, ptr %28, align 8, !tbaa !30
  %29 = getelementptr inbounds nuw i8, ptr %15, i64 32
  call void @llvm.memset.p0.i64(ptr %29, i8 0, i64 1160, i1 false)
  store ptr %0, ptr %15, align 8, !tbaa !10
  %30 = getelementptr inbounds nuw i8, ptr %15, i64 8
  store i64 %2, ptr %30, align 8, !tbaa !17
  %31 = getelementptr inbounds nuw i8, ptr %15, i64 16
  store ptr %3, ptr %31, align 8, !tbaa !18
  %32 = getelementptr inbounds nuw i8, ptr %15, i64 24
  store i64 %4, ptr %32, align 8, !tbaa !19
  %33 = getelementptr inbounds nuw i8, ptr %15, i64 1112
  store ptr %16, ptr %33, align 8, !tbaa !20
  %34 = getelementptr i8, ptr %0, i64 -1
  %35 = icmp eq i64 %4, 0
  br i1 %35, label %42, label %36

36:                                               ; preds = %12
  %37c = icmp ult i64 %26, 520
  %37 = select i1 %37c, i64 %26, i64 520
  %38 = getelementptr inbounds nuw i8, ptr %15, i64 32
  %39 = trunc i64 %37 to i32
  br label %46

40:                                               ; preds = %345
  %41 = load ptr, ptr %17, align 8, !tbaa !44
  br label %42

42:                                               ; preds = %40, %12
  %43 = phi ptr [ %41, %40 ], [ %11, %12 ]
  store i32 1, ptr %43, align 8, !tbaa !57
  %44 = getelementptr inbounds nuw i8, ptr %43, i64 4
  store i32 1, ptr %44, align 4, !tbaa !59
  %45 = getelementptr inbounds nuw i8, ptr %43, i64 8
  store i64 %2, ptr %45, align 8, !tbaa !60
  br label %991

46:                                               ; preds = %36, %345
  %47 = phi i64 [ 0, %36 ], [ %348, %345 ]
  %48 = phi i32 [ 0, %36 ], [ %347, %345 ]
  %49 = phi i8 [ 0, %36 ], [ %346, %345 ]
  %50 = add nuw i64 %47, 1
  %51 = getelementptr inbounds nuw i32, ptr %3, i64 %47
  %52 = load i32, ptr %51, align 4, !tbaa !21
  %53 = zext i32 %52 to i64
  %54 = getelementptr inbounds nuw i8, ptr %0, i64 %53
  %55 = load i8, ptr %54, align 1, !tbaa !22
  switch i8 %55, label %616 [
    i8 123, label %56
    i8 91, label %125
    i8 34, label %312
  ]

56:                                               ; preds = %46
  %57 = icmp ult i32 %48, %39
  br i1 %57, label %62, label %58

58:                                               ; preds = %56
  %59 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %59, align 8, !tbaa !57
  %60 = getelementptr inbounds nuw i8, ptr %59, i64 4
  store i32 18, ptr %60, align 4, !tbaa !59
  %61 = getelementptr inbounds nuw i8, ptr %59, i64 8
  store i64 %53, ptr %61, align 8, !tbaa !60
  br label %991

62:                                               ; preds = %56
  %63 = icmp eq i32 %48, 0
  br i1 %63, label %68, label %64

64:                                               ; preds = %62
  %65 = add nsw i32 %48, -1
  %66 = zext i32 %65 to i64
  %67 = getelementptr inbounds nuw [520 x i8], ptr %14, i64 0, i64 %66
  store i8 %49, ptr %67, align 1, !tbaa !22
  br label %68

68:                                               ; preds = %64, %62
  %69 = add nuw i32 %48, 1
  %70 = load i64, ptr %21, align 8, !tbaa !52
  %71 = load i64, ptr %24, align 8, !tbaa !55
  %72 = icmp ult i64 %70, %71
  br i1 %72, label %77, label %73

73:                                               ; preds = %68
  %74 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %74, align 8, !tbaa !57
  %75 = getelementptr inbounds nuw i8, ptr %74, i64 4
  store i32 19, ptr %75, align 4, !tbaa !59
  %76 = getelementptr inbounds nuw i8, ptr %74, i64 8
  store i64 %53, ptr %76, align 8, !tbaa !60
  br label %991

77:                                               ; preds = %68
  %78 = add nuw i64 %70, 1
  store i64 %78, ptr %21, align 8, !tbaa !52
  %79 = load ptr, ptr %20, align 8, !tbaa !51
  %80 = add nuw nsw i64 %53, 1
  %81 = getelementptr inbounds nuw i8, ptr %79, i64 40
  %82 = load i64, ptr %81, align 8, !tbaa !61
  %83 = getelementptr inbounds nuw i8, ptr %79, i64 16
  %84 = icmp ult i64 %82, %53
  br i1 %84, label %85, label %116

85:                                               ; preds = %77
  %86 = getelementptr inbounds nuw i8, ptr %79, i64 24
  %87 = load ptr, ptr %86, align 8, !tbaa !63
  %88 = getelementptr inbounds nuw i8, ptr %79, i64 8
  br label %89

89:                                               ; preds = %112, %85
  %90 = phi i64 [ %82, %85 ], [ %113, %112 ]
  %91 = getelementptr inbounds nuw i8, ptr %87, i64 %90
  %92 = load i8, ptr %91, align 1, !tbaa !22
  switch i8 %92, label %115 [
    i8 32, label %112
    i8 13, label %112
    i8 10, label %112
    i8 9, label %112
    i8 44, label %93
    i8 58, label %97
  ]

93:                                               ; preds = %89
  %94 = load i64, ptr %83, align 8, !tbaa !65
  %95 = load i64, ptr %88, align 8, !tbaa !66
  %96 = icmp ult i64 %94, %95
  br i1 %96, label %101, label %121

97:                                               ; preds = %89
  %98 = load i64, ptr %83, align 8, !tbaa !65
  %99 = load i64, ptr %88, align 8, !tbaa !66
  %100 = icmp ult i64 %98, %99
  br i1 %100, label %101, label %121

101:                                              ; preds = %97, %93
  %102 = phi i64 [ 4, %93 ], [ 5, %97 ]
  %103 = phi i64 [ %94, %93 ], [ %98, %97 ]
  %104 = shl i64 %90, 4
  %105 = shl i64 %90, 34
  %106 = add i64 %105, 17179869184
  %107 = or i64 %106, %104
  %108 = or i64 %107, %102
  %109 = load ptr, ptr %79, align 8, !tbaa !67
  %110 = add nuw i64 %103, 1
  store i64 %110, ptr %83, align 8, !tbaa !65
  %111 = getelementptr inbounds nuw i64, ptr %109, i64 %103
  store i64 %108, ptr %111, align 8, !tbaa !6
  br label %112

112:                                              ; preds = %101, %89, %89, %89, %89
  %113 = add i64 %90, 1
  %114 = icmp eq i64 %113, %53
  br i1 %114, label %116, label %89

115:                                              ; preds = %89
  br label %116

116:                                              ; preds = %112, %115, %77
  %117 = load i64, ptr %83, align 8, !tbaa !65
  %118 = getelementptr inbounds nuw i8, ptr %79, i64 8
  %119 = load i64, ptr %118, align 8, !tbaa !66
  %120 = icmp ult i64 %117, %119
  br i1 %120, label %194, label %121

121:                                              ; preds = %116, %93, %97
  %122 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %122, align 8, !tbaa !57
  %123 = getelementptr inbounds nuw i8, ptr %122, i64 4
  store i32 20, ptr %123, align 4, !tbaa !59
  %124 = getelementptr inbounds nuw i8, ptr %122, i64 8
  store i64 %53, ptr %124, align 8, !tbaa !60
  br label %991

125:                                              ; preds = %46
  %126 = icmp ult i32 %48, %39
  br i1 %126, label %131, label %127

127:                                              ; preds = %125
  %128 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %128, align 8, !tbaa !57
  %129 = getelementptr inbounds nuw i8, ptr %128, i64 4
  store i32 18, ptr %129, align 4, !tbaa !59
  %130 = getelementptr inbounds nuw i8, ptr %128, i64 8
  store i64 %53, ptr %130, align 8, !tbaa !60
  br label %991

131:                                              ; preds = %125
  %132 = icmp eq i32 %48, 0
  br i1 %132, label %137, label %133

133:                                              ; preds = %131
  %134 = add nsw i32 %48, -1
  %135 = zext i32 %134 to i64
  %136 = getelementptr inbounds nuw [520 x i8], ptr %14, i64 0, i64 %135
  store i8 %49, ptr %136, align 1, !tbaa !22
  br label %137

137:                                              ; preds = %133, %131
  %138 = add nuw i32 %48, 1
  %139 = load i64, ptr %21, align 8, !tbaa !52
  %140 = load i64, ptr %24, align 8, !tbaa !55
  %141 = icmp ult i64 %139, %140
  br i1 %141, label %146, label %142

142:                                              ; preds = %137
  %143 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %143, align 8, !tbaa !57
  %144 = getelementptr inbounds nuw i8, ptr %143, i64 4
  store i32 19, ptr %144, align 4, !tbaa !59
  %145 = getelementptr inbounds nuw i8, ptr %143, i64 8
  store i64 %53, ptr %145, align 8, !tbaa !60
  br label %991

146:                                              ; preds = %137
  %147 = add nuw i64 %139, 1
  store i64 %147, ptr %21, align 8, !tbaa !52
  %148 = load ptr, ptr %20, align 8, !tbaa !51
  %149 = add nuw nsw i64 %53, 1
  %150 = getelementptr inbounds nuw i8, ptr %148, i64 40
  %151 = load i64, ptr %150, align 8, !tbaa !61
  %152 = getelementptr inbounds nuw i8, ptr %148, i64 16
  %153 = icmp ult i64 %151, %53
  br i1 %153, label %154, label %185

154:                                              ; preds = %146
  %155 = getelementptr inbounds nuw i8, ptr %148, i64 24
  %156 = load ptr, ptr %155, align 8, !tbaa !63
  %157 = getelementptr inbounds nuw i8, ptr %148, i64 8
  br label %158

158:                                              ; preds = %181, %154
  %159 = phi i64 [ %151, %154 ], [ %182, %181 ]
  %160 = getelementptr inbounds nuw i8, ptr %156, i64 %159
  %161 = load i8, ptr %160, align 1, !tbaa !22
  switch i8 %161, label %184 [
    i8 32, label %181
    i8 13, label %181
    i8 10, label %181
    i8 9, label %181
    i8 44, label %162
    i8 58, label %166
  ]

162:                                              ; preds = %158
  %163 = load i64, ptr %152, align 8, !tbaa !65
  %164 = load i64, ptr %157, align 8, !tbaa !66
  %165 = icmp ult i64 %163, %164
  br i1 %165, label %170, label %190

166:                                              ; preds = %158
  %167 = load i64, ptr %152, align 8, !tbaa !65
  %168 = load i64, ptr %157, align 8, !tbaa !66
  %169 = icmp ult i64 %167, %168
  br i1 %169, label %170, label %190

170:                                              ; preds = %166, %162
  %171 = phi i64 [ 4, %162 ], [ 5, %166 ]
  %172 = phi i64 [ %163, %162 ], [ %167, %166 ]
  %173 = shl i64 %159, 4
  %174 = shl i64 %159, 34
  %175 = add i64 %174, 17179869184
  %176 = or i64 %175, %173
  %177 = or i64 %176, %171
  %178 = load ptr, ptr %148, align 8, !tbaa !67
  %179 = add nuw i64 %172, 1
  store i64 %179, ptr %152, align 8, !tbaa !65
  %180 = getelementptr inbounds nuw i64, ptr %178, i64 %172
  store i64 %177, ptr %180, align 8, !tbaa !6
  br label %181

181:                                              ; preds = %170, %158, %158, %158, %158
  %182 = add i64 %159, 1
  %183 = icmp eq i64 %182, %53
  br i1 %183, label %185, label %158

184:                                              ; preds = %158
  br label %185

185:                                              ; preds = %181, %184, %146
  %186 = load i64, ptr %152, align 8, !tbaa !65
  %187 = getelementptr inbounds nuw i8, ptr %148, i64 8
  %188 = load i64, ptr %187, align 8, !tbaa !66
  %189 = icmp ult i64 %186, %188
  br i1 %189, label %354, label %190

190:                                              ; preds = %185, %162, %166
  %191 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %191, align 8, !tbaa !57
  %192 = getelementptr inbounds nuw i8, ptr %191, i64 4
  store i32 20, ptr %192, align 4, !tbaa !59
  %193 = getelementptr inbounds nuw i8, ptr %191, i64 8
  store i64 %53, ptr %193, align 8, !tbaa !60
  br label %991

194:                                              ; preds = %116
  %195 = shl nuw nsw i64 %53, 4
  %196 = shl i64 %80, 34
  %197 = or i64 %195, %196
  %198 = or i64 %197, 2
  %199 = load ptr, ptr %79, align 8, !tbaa !67
  %200 = add nuw i64 %117, 1
  store i64 %200, ptr %83, align 8, !tbaa !65
  %201 = getelementptr inbounds nuw i64, ptr %199, i64 %117
  store i64 %198, ptr %201, align 8, !tbaa !6
  store i64 %80, ptr %81, align 8, !tbaa !61
  %202 = icmp ult i64 %50, %4
  br i1 %202, label %207, label %203

203:                                              ; preds = %194
  %204 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %204, align 8, !tbaa !57
  %205 = getelementptr inbounds nuw i8, ptr %204, i64 4
  store i32 1, ptr %205, align 4, !tbaa !59
  %206 = getelementptr inbounds nuw i8, ptr %204, i64 8
  store i64 %2, ptr %206, align 8, !tbaa !60
  br label %991

207:                                              ; preds = %194
  %208 = getelementptr inbounds nuw i32, ptr %3, i64 %50
  %209 = load i32, ptr %208, align 4, !tbaa !21
  %210 = zext i32 %209 to i64
  %211 = getelementptr inbounds nuw i8, ptr %0, i64 %210
  %212 = load i8, ptr %211, align 1, !tbaa !22
  switch i8 %212, label %268 [
    i8 125, label %213
    i8 34, label %287
  ]

213:                                              ; preds = %207
  %214 = add i64 %47, 2
  %215 = icmp ult i64 %78, %71
  br i1 %215, label %220, label %216

216:                                              ; preds = %213
  %217 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %217, align 8, !tbaa !57
  %218 = getelementptr inbounds nuw i8, ptr %217, i64 4
  store i32 19, ptr %218, align 4, !tbaa !59
  %219 = getelementptr inbounds nuw i8, ptr %217, i64 8
  store i64 %210, ptr %219, align 8, !tbaa !60
  br label %991

220:                                              ; preds = %213
  %221 = add nuw i64 %70, 2
  store i64 %221, ptr %21, align 8, !tbaa !52
  %222 = add nuw nsw i64 %210, 1
  %223 = icmp samesign ult i64 %80, %210
  br i1 %223, label %224, label %253

224:                                              ; preds = %220
  %225 = getelementptr inbounds nuw i8, ptr %79, i64 24
  %226 = load ptr, ptr %225, align 8, !tbaa !63
  br label %227

227:                                              ; preds = %249, %224
  %228 = phi i64 [ %80, %224 ], [ %250, %249 ]
  %229 = getelementptr inbounds nuw i8, ptr %226, i64 %228
  %230 = load i8, ptr %229, align 1, !tbaa !22
  switch i8 %230, label %252 [
    i8 32, label %249
    i8 13, label %249
    i8 10, label %249
    i8 9, label %249
    i8 44, label %231
    i8 58, label %235
  ]

231:                                              ; preds = %227
  %232 = load i64, ptr %83, align 8, !tbaa !65
  %233 = load i64, ptr %118, align 8, !tbaa !66
  %234 = icmp ult i64 %232, %233
  br i1 %234, label %239, label %264

235:                                              ; preds = %227
  %236 = load i64, ptr %83, align 8, !tbaa !65
  %237 = load i64, ptr %118, align 8, !tbaa !66
  %238 = icmp ult i64 %236, %237
  br i1 %238, label %239, label %264

239:                                              ; preds = %235, %231
  %240 = phi i64 [ 4, %231 ], [ 5, %235 ]
  %241 = phi i64 [ %232, %231 ], [ %236, %235 ]
  %242 = shl i64 %228, 4
  %243 = shl i64 %228, 34
  %244 = add i64 %243, 17179869184
  %245 = or i64 %244, %242
  %246 = or i64 %245, %240
  %247 = add nuw i64 %241, 1
  store i64 %247, ptr %83, align 8, !tbaa !65
  %248 = getelementptr inbounds nuw i64, ptr %199, i64 %241
  store i64 %246, ptr %248, align 8, !tbaa !6
  br label %249

249:                                              ; preds = %239, %227, %227, %227, %227
  %250 = add i64 %228, 1
  %251 = icmp eq i64 %250, %210
  br i1 %251, label %253, label %227

252:                                              ; preds = %227
  br label %253

253:                                              ; preds = %249, %252, %220
  %254 = load i64, ptr %83, align 8, !tbaa !65
  %255 = load i64, ptr %118, align 8, !tbaa !66
  %256 = icmp ult i64 %254, %255
  br i1 %256, label %257, label %264

257:                                              ; preds = %253
  %258 = shl nuw nsw i64 %210, 4
  %259 = shl i64 %222, 34
  %260 = or i64 %258, %259
  %261 = or i64 %260, 3
  %262 = add nuw i64 %254, 1
  store i64 %262, ptr %83, align 8, !tbaa !65
  %263 = getelementptr inbounds nuw i64, ptr %199, i64 %254
  store i64 %261, ptr %263, align 8, !tbaa !6
  store i64 %222, ptr %81, align 8, !tbaa !61
  br label %428

264:                                              ; preds = %253, %231, %235
  %265 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %265, align 8, !tbaa !57
  %266 = getelementptr inbounds nuw i8, ptr %265, i64 4
  store i32 20, ptr %266, align 4, !tbaa !59
  %267 = getelementptr inbounds nuw i8, ptr %265, i64 8
  store i64 %210, ptr %267, align 8, !tbaa !60
  br label %991

268:                                              ; preds = %207
  %269 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %269, align 8, !tbaa !57
  %270 = getelementptr inbounds nuw i8, ptr %269, i64 4
  store i32 2, ptr %270, align 4, !tbaa !59
  %271 = getelementptr inbounds nuw i8, ptr %269, i64 8
  store i64 %210, ptr %271, align 8, !tbaa !60
  br label %991

272:                                              ; preds = %545
  %273 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %273, align 8, !tbaa !57
  %274 = getelementptr inbounds nuw i8, ptr %273, i64 4
  store i32 1, ptr %274, align 4, !tbaa !59
  %275 = getelementptr inbounds nuw i8, ptr %273, i64 8
  store i64 %2, ptr %275, align 8, !tbaa !60
  br label %991

276:                                              ; preds = %545
  %277 = getelementptr inbounds nuw i32, ptr %3, i64 %469
  %278 = load i32, ptr %277, align 4, !tbaa !21
  %279 = zext i32 %278 to i64
  %280 = getelementptr inbounds nuw i8, ptr %0, i64 %279
  %281 = load i8, ptr %280, align 1, !tbaa !22
  %282 = icmp eq i8 %281, 34
  br i1 %282, label %287, label %283

283:                                              ; preds = %276
  %284 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %284, align 8, !tbaa !57
  %285 = getelementptr inbounds nuw i8, ptr %284, i64 4
  store i32 2, ptr %285, align 4, !tbaa !59
  %286 = getelementptr inbounds nuw i8, ptr %284, i64 8
  store i64 %279, ptr %286, align 8, !tbaa !60
  br label %991

287:                                              ; preds = %276, %207
  %288 = phi i32 [ %209, %207 ], [ %278, %276 ]
  %289 = phi i32 [ %69, %207 ], [ %449, %276 ]
  %290 = phi i64 [ %47, %207 ], [ %450, %276 ]
  %291 = add i64 %290, 2
  %292 = icmp ult i64 %291, %4
  br i1 %292, label %298, label %293

293:                                              ; preds = %287
  %294 = zext i32 %288 to i64
  %295 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %295, align 8, !tbaa !57
  %296 = getelementptr inbounds nuw i8, ptr %295, i64 4
  store i32 5, ptr %296, align 4, !tbaa !59
  %297 = getelementptr inbounds nuw i8, ptr %295, i64 8
  store i64 %294, ptr %297, align 8, !tbaa !60
  br label %991

298:                                              ; preds = %287
  %299 = add i64 %290, 3
  %300 = getelementptr inbounds nuw i32, ptr %3, i64 %291
  %301 = load i32, ptr %300, align 4, !tbaa !21
  store i64 %299, ptr %38, align 8, !tbaa !26
  %302 = zext i32 %301 to i64
  %303 = icmp ugt i64 %2, %302
  br i1 %303, label %309, label %304

304:                                              ; preds = %298
  %305 = zext i32 %288 to i64
  %306 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %306, align 8, !tbaa !57
  %307 = getelementptr inbounds nuw i8, ptr %306, i64 4
  store i32 1, ptr %307, align 4, !tbaa !59
  %308 = getelementptr inbounds nuw i8, ptr %306, i64 8
  store i64 %305, ptr %308, align 8, !tbaa !60
  br label %991

309:                                              ; preds = %298
  %310 = call i32 @walk_body(ptr %17, ptr %15, ptr %1, ptr %7, i64 %8, ptr %5, ptr %13, i64 %6, i32 %288, i32 %301, i32 1)
  %311 = icmp eq i32 %310, 0
  br i1 %311, label %331, label %991

312:                                              ; preds = %46
  %313 = icmp ult i64 %50, %4
  br i1 %313, label %318, label %314

314:                                              ; preds = %312
  %315 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %315, align 8, !tbaa !57
  %316 = getelementptr inbounds nuw i8, ptr %315, i64 4
  store i32 5, ptr %316, align 4, !tbaa !59
  %317 = getelementptr inbounds nuw i8, ptr %315, i64 8
  store i64 %53, ptr %317, align 8, !tbaa !60
  br label %991

318:                                              ; preds = %312
  %319 = add nuw i64 %47, 2
  %320 = getelementptr inbounds nuw i32, ptr %3, i64 %50
  %321 = load i32, ptr %320, align 4, !tbaa !21
  store i64 %319, ptr %38, align 8, !tbaa !26
  %322 = zext i32 %321 to i64
  %323 = icmp ugt i64 %2, %322
  br i1 %323, label %328, label %324

324:                                              ; preds = %318
  %325 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %325, align 8, !tbaa !57
  %326 = getelementptr inbounds nuw i8, ptr %325, i64 4
  store i32 1, ptr %326, align 4, !tbaa !59
  %327 = getelementptr inbounds nuw i8, ptr %325, i64 8
  store i64 %53, ptr %327, align 8, !tbaa !60
  br label %991

328:                                              ; preds = %318
  %329 = call i32 @walk_body(ptr %17, ptr %15, ptr %1, ptr %7, i64 %8, ptr %5, ptr %13, i64 %6, i32 %52, i32 %321, i32 0)
  %330 = icmp eq i32 %329, 0
  br i1 %330, label %447, label %991

331:                                              ; preds = %309
  %332 = icmp ult i64 %299, %4
  br i1 %332, label %337, label %333

333:                                              ; preds = %331
  %334 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %334, align 8, !tbaa !57
  %335 = getelementptr inbounds nuw i8, ptr %334, i64 4
  store i32 10, ptr %335, align 4, !tbaa !59
  %336 = getelementptr inbounds nuw i8, ptr %334, i64 8
  store i64 %2, ptr %336, align 8, !tbaa !60
  br label %991

337:                                              ; preds = %331
  %338 = add i64 %290, 4
  %339 = getelementptr inbounds nuw i32, ptr %3, i64 %299
  %340 = load i32, ptr %339, align 4, !tbaa !21
  %341 = zext i32 %340 to i64
  %342 = getelementptr inbounds nuw i8, ptr %0, i64 %341
  %343 = load i8, ptr %342, align 1, !tbaa !22
  %344 = icmp eq i8 %343, 58
  br i1 %344, label %345, label %350

345:                                              ; preds = %337, %366, %547
  %346 = phi i8 [ 0, %337 ], [ 1, %366 ], [ %448, %547 ]
  %347 = phi i32 [ %289, %337 ], [ %138, %366 ], [ %449, %547 ]
  %348 = phi i64 [ %338, %337 ], [ %50, %366 ], [ %469, %547 ]
  %349 = icmp ult i64 %348, %4
  br i1 %349, label %46, label %40

350:                                              ; preds = %337
  %351 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %351, align 8, !tbaa !57
  %352 = getelementptr inbounds nuw i8, ptr %351, i64 4
  store i32 10, ptr %352, align 4, !tbaa !59
  %353 = getelementptr inbounds nuw i8, ptr %351, i64 8
  store i64 %341, ptr %353, align 8, !tbaa !60
  br label %991

354:                                              ; preds = %185
  %355 = shl nuw nsw i64 %53, 4
  %356 = shl i64 %149, 34
  %357 = or i64 %356, %355
  %358 = load ptr, ptr %148, align 8, !tbaa !67
  %359 = add nuw i64 %186, 1
  store i64 %359, ptr %152, align 8, !tbaa !65
  %360 = getelementptr inbounds nuw i64, ptr %358, i64 %186
  store i64 %357, ptr %360, align 8, !tbaa !6
  store i64 %149, ptr %150, align 8, !tbaa !61
  %361 = icmp ult i64 %50, %4
  br i1 %361, label %366, label %362

362:                                              ; preds = %354
  %363 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %363, align 8, !tbaa !57
  %364 = getelementptr inbounds nuw i8, ptr %363, i64 4
  store i32 1, ptr %364, align 4, !tbaa !59
  %365 = getelementptr inbounds nuw i8, ptr %363, i64 8
  store i64 %2, ptr %365, align 8, !tbaa !60
  br label %991

366:                                              ; preds = %354
  %367 = getelementptr inbounds nuw i32, ptr %3, i64 %50
  %368 = load i32, ptr %367, align 4, !tbaa !21
  %369 = zext i32 %368 to i64
  %370 = getelementptr inbounds nuw i8, ptr %0, i64 %369
  %371 = load i8, ptr %370, align 1, !tbaa !22
  %372 = icmp eq i8 %371, 93
  br i1 %372, label %373, label %345

373:                                              ; preds = %366
  %374 = add i64 %47, 2
  %375 = icmp ult i64 %147, %140
  br i1 %375, label %380, label %376

376:                                              ; preds = %373
  %377 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %377, align 8, !tbaa !57
  %378 = getelementptr inbounds nuw i8, ptr %377, i64 4
  store i32 19, ptr %378, align 4, !tbaa !59
  %379 = getelementptr inbounds nuw i8, ptr %377, i64 8
  store i64 %369, ptr %379, align 8, !tbaa !60
  br label %991

380:                                              ; preds = %373
  %381 = add nuw i64 %139, 2
  store i64 %381, ptr %21, align 8, !tbaa !52
  %382 = add nuw nsw i64 %369, 1
  %383 = icmp samesign ult i64 %149, %369
  br i1 %383, label %384, label %413

384:                                              ; preds = %380
  %385 = getelementptr inbounds nuw i8, ptr %148, i64 24
  %386 = load ptr, ptr %385, align 8, !tbaa !63
  br label %387

387:                                              ; preds = %409, %384
  %388 = phi i64 [ %149, %384 ], [ %410, %409 ]
  %389 = getelementptr inbounds nuw i8, ptr %386, i64 %388
  %390 = load i8, ptr %389, align 1, !tbaa !22
  switch i8 %390, label %412 [
    i8 32, label %409
    i8 13, label %409
    i8 10, label %409
    i8 9, label %409
    i8 44, label %391
    i8 58, label %395
  ]

391:                                              ; preds = %387
  %392 = load i64, ptr %152, align 8, !tbaa !65
  %393 = load i64, ptr %187, align 8, !tbaa !66
  %394 = icmp ult i64 %392, %393
  br i1 %394, label %399, label %424

395:                                              ; preds = %387
  %396 = load i64, ptr %152, align 8, !tbaa !65
  %397 = load i64, ptr %187, align 8, !tbaa !66
  %398 = icmp ult i64 %396, %397
  br i1 %398, label %399, label %424

399:                                              ; preds = %395, %391
  %400 = phi i64 [ 4, %391 ], [ 5, %395 ]
  %401 = phi i64 [ %392, %391 ], [ %396, %395 ]
  %402 = shl i64 %388, 4
  %403 = shl i64 %388, 34
  %404 = add i64 %403, 17179869184
  %405 = or i64 %404, %402
  %406 = or i64 %405, %400
  %407 = add nuw i64 %401, 1
  store i64 %407, ptr %152, align 8, !tbaa !65
  %408 = getelementptr inbounds nuw i64, ptr %358, i64 %401
  store i64 %406, ptr %408, align 8, !tbaa !6
  br label %409

409:                                              ; preds = %399, %387, %387, %387, %387
  %410 = add i64 %388, 1
  %411 = icmp eq i64 %410, %369
  br i1 %411, label %413, label %387

412:                                              ; preds = %387
  br label %413

413:                                              ; preds = %409, %412, %380
  %414 = load i64, ptr %152, align 8, !tbaa !65
  %415 = load i64, ptr %187, align 8, !tbaa !66
  %416 = icmp ult i64 %414, %415
  br i1 %416, label %417, label %424

417:                                              ; preds = %413
  %418 = shl nuw nsw i64 %369, 4
  %419 = shl i64 %382, 34
  %420 = or i64 %418, %419
  %421 = or i64 %420, 1
  %422 = add nuw i64 %414, 1
  store i64 %422, ptr %152, align 8, !tbaa !65
  %423 = getelementptr inbounds nuw i64, ptr %358, i64 %414
  store i64 %421, ptr %423, align 8, !tbaa !6
  store i64 %382, ptr %150, align 8, !tbaa !61
  br label %433

424:                                              ; preds = %413, %391, %395
  %425 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %425, align 8, !tbaa !57
  %426 = getelementptr inbounds nuw i8, ptr %425, i64 4
  store i32 20, ptr %426, align 4, !tbaa !59
  %427 = getelementptr inbounds nuw i8, ptr %425, i64 8
  store i64 %369, ptr %427, align 8, !tbaa !60
  br label %991

428:                                              ; preds = %529, %257
  %429 = phi i32 [ %69, %257 ], [ %449, %529 ]
  %430 = phi i64 [ %214, %257 ], [ %469, %529 ]
  %431 = add i32 %429, -1
  %432 = icmp eq i32 %431, 0
  br i1 %432, label %447, label %439

433:                                              ; preds = %600, %417
  %434 = phi i8 [ 1, %417 ], [ %448, %600 ]
  %435 = phi i32 [ %138, %417 ], [ %449, %600 ]
  %436 = phi i64 [ %374, %417 ], [ %469, %600 ]
  %437 = add i32 %435, -1
  %438 = icmp eq i32 %437, 0
  br i1 %438, label %447, label %439

439:                                              ; preds = %433, %428
  %440 = phi i32 [ %429, %428 ], [ %435, %433 ]
  %441 = phi i32 [ %431, %428 ], [ %437, %433 ]
  %442 = phi i64 [ %430, %428 ], [ %436, %433 ]
  %443 = add i32 %440, -2
  %444 = zext i32 %443 to i64
  %445 = getelementptr inbounds nuw [520 x i8], ptr %14, i64 0, i64 %444
  %446 = load i8, ptr %445, align 1, !tbaa !22
  br label %447

447:                                              ; preds = %983, %439, %433, %428, %977, %328
  %448 = phi i8 [ %49, %328 ], [ %49, %977 ], [ 0, %428 ], [ %434, %433 ], [ %446, %439 ], [ %49, %983 ]
  %449 = phi i32 [ %48, %328 ], [ %48, %977 ], [ %431, %428 ], [ %437, %433 ], [ %441, %439 ], [ %48, %983 ]
  %450 = phi i64 [ %319, %328 ], [ %50, %977 ], [ %430, %428 ], [ %436, %433 ], [ %442, %439 ], [ %50, %983 ]
  %451 = icmp eq i32 %449, 0
  %452 = icmp ult i64 %450, %4
  br i1 %451, label %453, label %461

453:                                              ; preds = %447
  br i1 %452, label %454, label %990

454:                                              ; preds = %453
  %455 = getelementptr inbounds nuw i32, ptr %3, i64 %450
  %456 = load i32, ptr %455, align 4, !tbaa !21
  %457 = zext i32 %456 to i64
  %458 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %458, align 8, !tbaa !57
  %459 = getelementptr inbounds nuw i8, ptr %458, i64 4
  store i32 14, ptr %459, align 4, !tbaa !59
  %460 = getelementptr inbounds nuw i8, ptr %458, i64 8
  store i64 %457, ptr %460, align 8, !tbaa !60
  br label %991

461:                                              ; preds = %447
  br i1 %452, label %468, label %462

462:                                              ; preds = %461
  %463 = icmp eq i8 %448, 0
  %464 = select i1 %463, i32 13, i32 12
  %465 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %465, align 8, !tbaa !57
  %466 = getelementptr inbounds nuw i8, ptr %465, i64 4
  store i32 %464, ptr %466, align 4, !tbaa !59
  %467 = getelementptr inbounds nuw i8, ptr %465, i64 8
  store i64 %2, ptr %467, align 8, !tbaa !60
  br label %991

468:                                              ; preds = %461
  %469 = add nuw i64 %450, 1
  %470 = getelementptr inbounds nuw i32, ptr %3, i64 %450
  %471 = load i32, ptr %470, align 4, !tbaa !21
  %472 = icmp eq i8 %448, 0
  %473 = zext i32 %471 to i64
  %474 = getelementptr inbounds nuw i8, ptr %0, i64 %473
  %475 = load i8, ptr %474, align 1, !tbaa !22
  br i1 %472, label %476, label %547

476:                                              ; preds = %468
  switch i8 %475, label %541 [
    i8 125, label %477
    i8 44, label %545
  ]

477:                                              ; preds = %476
  %478 = load i64, ptr %21, align 8, !tbaa !52
  %479 = load i64, ptr %24, align 8, !tbaa !55
  %480 = icmp ult i64 %478, %479
  br i1 %480, label %485, label %481

481:                                              ; preds = %477
  %482 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %482, align 8, !tbaa !57
  %483 = getelementptr inbounds nuw i8, ptr %482, i64 4
  store i32 19, ptr %483, align 4, !tbaa !59
  %484 = getelementptr inbounds nuw i8, ptr %482, i64 8
  store i64 %473, ptr %484, align 8, !tbaa !60
  br label %991

485:                                              ; preds = %477
  %486 = add nuw i64 %478, 1
  store i64 %486, ptr %21, align 8, !tbaa !52
  %487 = load ptr, ptr %20, align 8, !tbaa !51
  %488 = add nuw nsw i64 %473, 1
  %489 = getelementptr inbounds nuw i8, ptr %487, i64 40
  %490 = load i64, ptr %489, align 8, !tbaa !61
  %491 = getelementptr inbounds nuw i8, ptr %487, i64 16
  %492 = icmp ult i64 %490, %473
  br i1 %492, label %493, label %524

493:                                              ; preds = %485
  %494 = getelementptr inbounds nuw i8, ptr %487, i64 24
  %495 = load ptr, ptr %494, align 8, !tbaa !63
  %496 = getelementptr inbounds nuw i8, ptr %487, i64 8
  br label %497

497:                                              ; preds = %520, %493
  %498 = phi i64 [ %490, %493 ], [ %521, %520 ]
  %499 = getelementptr inbounds nuw i8, ptr %495, i64 %498
  %500 = load i8, ptr %499, align 1, !tbaa !22
  switch i8 %500, label %523 [
    i8 32, label %520
    i8 13, label %520
    i8 10, label %520
    i8 9, label %520
    i8 44, label %501
    i8 58, label %505
  ]

501:                                              ; preds = %497
  %502 = load i64, ptr %491, align 8, !tbaa !65
  %503 = load i64, ptr %496, align 8, !tbaa !66
  %504 = icmp ult i64 %502, %503
  br i1 %504, label %509, label %537

505:                                              ; preds = %497
  %506 = load i64, ptr %491, align 8, !tbaa !65
  %507 = load i64, ptr %496, align 8, !tbaa !66
  %508 = icmp ult i64 %506, %507
  br i1 %508, label %509, label %537

509:                                              ; preds = %505, %501
  %510 = phi i64 [ 4, %501 ], [ 5, %505 ]
  %511 = phi i64 [ %502, %501 ], [ %506, %505 ]
  %512 = shl i64 %498, 4
  %513 = shl i64 %498, 34
  %514 = add i64 %513, 17179869184
  %515 = or i64 %514, %512
  %516 = or i64 %515, %510
  %517 = load ptr, ptr %487, align 8, !tbaa !67
  %518 = add nuw i64 %511, 1
  store i64 %518, ptr %491, align 8, !tbaa !65
  %519 = getelementptr inbounds nuw i64, ptr %517, i64 %511
  store i64 %516, ptr %519, align 8, !tbaa !6
  br label %520

520:                                              ; preds = %509, %497, %497, %497, %497
  %521 = add i64 %498, 1
  %522 = icmp eq i64 %521, %473
  br i1 %522, label %524, label %497

523:                                              ; preds = %497
  br label %524

524:                                              ; preds = %520, %523, %485
  %525 = load i64, ptr %491, align 8, !tbaa !65
  %526 = getelementptr inbounds nuw i8, ptr %487, i64 8
  %527 = load i64, ptr %526, align 8, !tbaa !66
  %528 = icmp ult i64 %525, %527
  br i1 %528, label %529, label %537

529:                                              ; preds = %524
  %530 = shl nuw nsw i64 %473, 4
  %531 = shl i64 %488, 34
  %532 = or i64 %530, %531
  %533 = or i64 %532, 3
  %534 = load ptr, ptr %487, align 8, !tbaa !67
  %535 = add nuw i64 %525, 1
  store i64 %535, ptr %491, align 8, !tbaa !65
  %536 = getelementptr inbounds nuw i64, ptr %534, i64 %525
  store i64 %533, ptr %536, align 8, !tbaa !6
  store i64 %488, ptr %489, align 8, !tbaa !61
  br label %428

537:                                              ; preds = %524, %501, %505
  %538 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %538, align 8, !tbaa !57
  %539 = getelementptr inbounds nuw i8, ptr %538, i64 4
  store i32 20, ptr %539, align 4, !tbaa !59
  %540 = getelementptr inbounds nuw i8, ptr %538, i64 8
  store i64 %473, ptr %540, align 8, !tbaa !60
  br label %991

541:                                              ; preds = %476
  %542 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %542, align 8, !tbaa !57
  %543 = getelementptr inbounds nuw i8, ptr %542, i64 4
  store i32 11, ptr %543, align 4, !tbaa !59
  %544 = getelementptr inbounds nuw i8, ptr %542, i64 8
  store i64 %473, ptr %544, align 8, !tbaa !60
  br label %991

545:                                              ; preds = %476
  %546 = icmp ult i64 %469, %4
  br i1 %546, label %276, label %272

547:                                              ; preds = %468
  switch i8 %475, label %612 [
    i8 93, label %548
    i8 44, label %345
  ]

548:                                              ; preds = %547
  %549 = load i64, ptr %21, align 8, !tbaa !52
  %550 = load i64, ptr %24, align 8, !tbaa !55
  %551 = icmp ult i64 %549, %550
  br i1 %551, label %556, label %552

552:                                              ; preds = %548
  %553 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %553, align 8, !tbaa !57
  %554 = getelementptr inbounds nuw i8, ptr %553, i64 4
  store i32 19, ptr %554, align 4, !tbaa !59
  %555 = getelementptr inbounds nuw i8, ptr %553, i64 8
  store i64 %473, ptr %555, align 8, !tbaa !60
  br label %991

556:                                              ; preds = %548
  %557 = add nuw i64 %549, 1
  store i64 %557, ptr %21, align 8, !tbaa !52
  %558 = load ptr, ptr %20, align 8, !tbaa !51
  %559 = add nuw nsw i64 %473, 1
  %560 = getelementptr inbounds nuw i8, ptr %558, i64 40
  %561 = load i64, ptr %560, align 8, !tbaa !61
  %562 = getelementptr inbounds nuw i8, ptr %558, i64 16
  %563 = icmp ult i64 %561, %473
  br i1 %563, label %564, label %595

564:                                              ; preds = %556
  %565 = getelementptr inbounds nuw i8, ptr %558, i64 24
  %566 = load ptr, ptr %565, align 8, !tbaa !63
  %567 = getelementptr inbounds nuw i8, ptr %558, i64 8
  br label %568

568:                                              ; preds = %591, %564
  %569 = phi i64 [ %561, %564 ], [ %592, %591 ]
  %570 = getelementptr inbounds nuw i8, ptr %566, i64 %569
  %571 = load i8, ptr %570, align 1, !tbaa !22
  switch i8 %571, label %594 [
    i8 32, label %591
    i8 13, label %591
    i8 10, label %591
    i8 9, label %591
    i8 44, label %572
    i8 58, label %576
  ]

572:                                              ; preds = %568
  %573 = load i64, ptr %562, align 8, !tbaa !65
  %574 = load i64, ptr %567, align 8, !tbaa !66
  %575 = icmp ult i64 %573, %574
  br i1 %575, label %580, label %608

576:                                              ; preds = %568
  %577 = load i64, ptr %562, align 8, !tbaa !65
  %578 = load i64, ptr %567, align 8, !tbaa !66
  %579 = icmp ult i64 %577, %578
  br i1 %579, label %580, label %608

580:                                              ; preds = %576, %572
  %581 = phi i64 [ 4, %572 ], [ 5, %576 ]
  %582 = phi i64 [ %573, %572 ], [ %577, %576 ]
  %583 = shl i64 %569, 4
  %584 = shl i64 %569, 34
  %585 = add i64 %584, 17179869184
  %586 = or i64 %585, %583
  %587 = or i64 %586, %581
  %588 = load ptr, ptr %558, align 8, !tbaa !67
  %589 = add nuw i64 %582, 1
  store i64 %589, ptr %562, align 8, !tbaa !65
  %590 = getelementptr inbounds nuw i64, ptr %588, i64 %582
  store i64 %587, ptr %590, align 8, !tbaa !6
  br label %591

591:                                              ; preds = %580, %568, %568, %568, %568
  %592 = add i64 %569, 1
  %593 = icmp eq i64 %592, %473
  br i1 %593, label %595, label %568

594:                                              ; preds = %568
  br label %595

595:                                              ; preds = %591, %594, %556
  %596 = load i64, ptr %562, align 8, !tbaa !65
  %597 = getelementptr inbounds nuw i8, ptr %558, i64 8
  %598 = load i64, ptr %597, align 8, !tbaa !66
  %599 = icmp ult i64 %596, %598
  br i1 %599, label %600, label %608

600:                                              ; preds = %595
  %601 = shl nuw nsw i64 %473, 4
  %602 = shl i64 %559, 34
  %603 = or i64 %601, %602
  %604 = or i64 %603, 1
  %605 = load ptr, ptr %558, align 8, !tbaa !67
  %606 = add nuw i64 %596, 1
  store i64 %606, ptr %562, align 8, !tbaa !65
  %607 = getelementptr inbounds nuw i64, ptr %605, i64 %596
  store i64 %604, ptr %607, align 8, !tbaa !6
  store i64 %559, ptr %560, align 8, !tbaa !61
  br label %433

608:                                              ; preds = %595, %572, %576
  %609 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %609, align 8, !tbaa !57
  %610 = getelementptr inbounds nuw i8, ptr %609, i64 4
  store i32 20, ptr %610, align 4, !tbaa !59
  %611 = getelementptr inbounds nuw i8, ptr %609, i64 8
  store i64 %473, ptr %611, align 8, !tbaa !60
  br label %991

612:                                              ; preds = %547
  %613 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %613, align 8, !tbaa !57
  %614 = getelementptr inbounds nuw i8, ptr %613, i64 4
  store i32 11, ptr %614, align 4, !tbaa !59
  %615 = getelementptr inbounds nuw i8, ptr %613, i64 8
  store i64 %473, ptr %615, align 8, !tbaa !60
  br label %991

616:                                              ; preds = %46
  %617 = icmp ult i64 %50, %4
  br i1 %617, label %618, label %622

618:                                              ; preds = %616
  %619 = getelementptr inbounds nuw i32, ptr %3, i64 %50
  %620 = load i32, ptr %619, align 4, !tbaa !21
  %621 = zext i32 %620 to i64
  br label %622

622:                                              ; preds = %616, %618
  %623 = phi i64 [ %621, %618 ], [ %2, %616 ]
  %624 = icmp ugt i64 %623, %53
  br i1 %624, label %625, label %636

625:                                              ; preds = %622
  %626 = getelementptr i8, ptr %34, i64 %623
  %627 = load i8, ptr %626, align 1, !tbaa !22
  switch i8 %627, label %636 [
    i8 32, label %628
    i8 13, label %628
    i8 10, label %628
    i8 9, label %628
  ]

628:                                              ; preds = %625, %625, %625, %625
  br label %629

629:                                              ; preds = %628, %633
  %630 = phi i64 [ %634, %633 ], [ %53, %628 ]
  %631 = getelementptr inbounds nuw i8, ptr %0, i64 %630
  %632 = load i8, ptr %631, align 1, !tbaa !22
  switch i8 %632, label %633 [
    i8 32, label %636
    i8 13, label %636
    i8 10, label %636
    i8 9, label %636
  ]

633:                                              ; preds = %629
  %634 = add nuw i64 %630, 1
  %635 = icmp eq i64 %634, %623
  br i1 %635, label %636, label %629

636:                                              ; preds = %633, %629, %629, %629, %629, %622, %625
  %637 = phi i64 [ %623, %625 ], [ %53, %622 ], [ %623, %633 ], [ %630, %629 ], [ %630, %629 ], [ %630, %629 ], [ %630, %629 ]
  store i64 %50, ptr %38, align 8, !tbaa !26
  %638 = icmp eq i8 %55, 45
  %639 = add i8 %55, -48
  %640 = icmp ult i8 %639, 10
  %641 = or i1 %638, %640
  br i1 %641, label %642, label %794

642:                                              ; preds = %636
  %643 = sub i64 %637, %53
  %644 = icmp ne i64 %637, %53
  %645 = and i1 %638, %644
  %646 = zext i1 %645 to i64
  %647 = icmp ugt i64 %643, %646
  br i1 %647, label %648, label %724

648:                                              ; preds = %642
  %649 = getelementptr inbounds nuw i8, ptr %54, i64 %646
  %650 = load i8, ptr %649, align 1, !tbaa !22
  %651 = icmp eq i8 %650, 48
  br i1 %651, label %652, label %654

652:                                              ; preds = %648
  %653 = select i1 %645, i64 2, i64 1
  br label %666

654:                                              ; preds = %648
  %655 = add i8 %650, -49
  %656 = icmp ult i8 %655, 9
  br i1 %656, label %657, label %724

657:                                              ; preds = %654, %663
  %658 = phi i64 [ %664, %663 ], [ %646, %654 ]
  %659 = getelementptr inbounds nuw i8, ptr %54, i64 %658
  %660 = load i8, ptr %659, align 1, !tbaa !22
  %661 = add i8 %660, -48
  %662 = icmp ult i8 %661, 10
  br i1 %662, label %663, label %666

663:                                              ; preds = %657
  %664 = add nuw i64 %658, 1
  %665 = icmp eq i64 %664, %643
  br i1 %665, label %731, label %657

666:                                              ; preds = %657, %652
  %667 = phi i64 [ %653, %652 ], [ %658, %657 ]
  %668 = icmp ult i64 %667, %643
  br i1 %668, label %669, label %690

669:                                              ; preds = %666
  %670 = getelementptr inbounds nuw i8, ptr %54, i64 %667
  %671 = load i8, ptr %670, align 1, !tbaa !22
  %672 = icmp eq i8 %671, 46
  br i1 %672, label %673, label %690

673:                                              ; preds = %669
  %674 = add nuw i64 %667, 1
  %675 = icmp ult i64 %674, %643
  br i1 %675, label %676, label %724

676:                                              ; preds = %673
  %677 = getelementptr inbounds nuw i8, ptr %54, i64 %674
  %678 = load i8, ptr %677, align 1, !tbaa !22
  %679 = add i8 %678, -58
  %680 = icmp ult i8 %679, -10
  br i1 %680, label %724, label %681

681:                                              ; preds = %676, %687
  %682 = phi i64 [ %688, %687 ], [ %674, %676 ]
  %683 = getelementptr inbounds nuw i8, ptr %54, i64 %682
  %684 = load i8, ptr %683, align 1, !tbaa !22
  %685 = add i8 %684, -48
  %686 = icmp ult i8 %685, 10
  br i1 %686, label %687, label %690

687:                                              ; preds = %681
  %688 = add i64 %682, 1
  %689 = icmp eq i64 %688, %643
  br i1 %689, label %731, label %681

690:                                              ; preds = %681, %669, %666
  %691 = phi i64 [ %667, %669 ], [ %667, %666 ], [ %682, %681 ]
  %692 = icmp ult i64 %691, %643
  br i1 %692, label %693, label %721

693:                                              ; preds = %690
  %694 = getelementptr inbounds nuw i8, ptr %54, i64 %691
  %695 = load i8, ptr %694, align 1, !tbaa !22
  switch i8 %695, label %721 [
    i8 101, label %696
    i8 69, label %696
  ]

696:                                              ; preds = %693, %693
  %697 = add nuw i64 %691, 1
  %698 = icmp ult i64 %697, %643
  br i1 %698, label %699, label %704

699:                                              ; preds = %696
  %700 = getelementptr inbounds nuw i8, ptr %54, i64 %697
  %701 = load i8, ptr %700, align 1, !tbaa !22
  switch i8 %701, label %704 [
    i8 43, label %702
    i8 45, label %702
  ]

702:                                              ; preds = %699, %699
  %703 = add nuw i64 %691, 2
  br label %704

704:                                              ; preds = %702, %699, %696
  %705 = phi i64 [ %703, %702 ], [ %697, %696 ], [ %697, %699 ]
  %706 = icmp ult i64 %705, %643
  br i1 %706, label %707, label %724

707:                                              ; preds = %704
  %708 = getelementptr inbounds nuw i8, ptr %54, i64 %705
  %709 = load i8, ptr %708, align 1, !tbaa !22
  %710 = add i8 %709, -58
  %711 = icmp ult i8 %710, -10
  br i1 %711, label %724, label %712

712:                                              ; preds = %707, %718
  %713 = phi i64 [ %719, %718 ], [ %705, %707 ]
  %714 = getelementptr inbounds nuw i8, ptr %54, i64 %713
  %715 = load i8, ptr %714, align 1, !tbaa !22
  %716 = add i8 %715, -48
  %717 = icmp ult i8 %716, 10
  br i1 %717, label %718, label %721

718:                                              ; preds = %712
  %719 = add nuw i64 %713, 1
  %720 = icmp eq i64 %719, %643
  br i1 %720, label %731, label %712

721:                                              ; preds = %712, %693, %690
  %722 = phi i64 [ %691, %690 ], [ %691, %693 ], [ %713, %712 ]
  %723 = icmp eq i64 %722, %643
  br i1 %723, label %731, label %724

724:                                              ; preds = %721, %707, %704, %676, %673, %654, %642
  %725 = phi i64 [ %705, %704 ], [ %705, %707 ], [ %674, %673 ], [ %674, %676 ], [ %646, %654 ], [ %646, %642 ], [ %722, %721 ]
  %726 = add i64 %725, %53
  store i64 %726, ptr %27, align 8, !tbaa !29
  call void @od_gap_recover(ptr %15, i64 %53)
  %727 = load i64, ptr %27, align 8, !tbaa !29
  %728 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %728, align 8, !tbaa !57
  %729 = getelementptr inbounds nuw i8, ptr %728, i64 4
  store i32 4, ptr %729, align 4, !tbaa !59
  %730 = getelementptr inbounds nuw i8, ptr %728, i64 8
  store i64 %727, ptr %730, align 8, !tbaa !60
  br label %991

731:                                              ; preds = %663, %687, %718, %721
  %732 = load i64, ptr %21, align 8, !tbaa !52
  %733 = load i64, ptr %24, align 8, !tbaa !55
  %734 = icmp ult i64 %732, %733
  br i1 %734, label %739, label %735

735:                                              ; preds = %731
  %736 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %736, align 8, !tbaa !57
  %737 = getelementptr inbounds nuw i8, ptr %736, i64 4
  store i32 19, ptr %737, align 4, !tbaa !59
  %738 = getelementptr inbounds nuw i8, ptr %736, i64 8
  store i64 %53, ptr %738, align 8, !tbaa !60
  br label %991

739:                                              ; preds = %731
  %740 = add nuw i64 %732, 1
  store i64 %740, ptr %21, align 8, !tbaa !52
  %741 = load ptr, ptr %20, align 8, !tbaa !51
  %742 = getelementptr inbounds nuw i8, ptr %741, i64 40
  %743 = load i64, ptr %742, align 8, !tbaa !61
  %744 = getelementptr inbounds nuw i8, ptr %741, i64 16
  %745 = icmp ult i64 %743, %53
  br i1 %745, label %746, label %777

746:                                              ; preds = %739
  %747 = getelementptr inbounds nuw i8, ptr %741, i64 24
  %748 = load ptr, ptr %747, align 8, !tbaa !63
  %749 = getelementptr inbounds nuw i8, ptr %741, i64 8
  br label %750

750:                                              ; preds = %773, %746
  %751 = phi i64 [ %743, %746 ], [ %774, %773 ]
  %752 = getelementptr inbounds nuw i8, ptr %748, i64 %751
  %753 = load i8, ptr %752, align 1, !tbaa !22
  switch i8 %753, label %776 [
    i8 32, label %773
    i8 13, label %773
    i8 10, label %773
    i8 9, label %773
    i8 44, label %754
    i8 58, label %758
  ]

754:                                              ; preds = %750
  %755 = load i64, ptr %744, align 8, !tbaa !65
  %756 = load i64, ptr %749, align 8, !tbaa !66
  %757 = icmp ult i64 %755, %756
  br i1 %757, label %762, label %790

758:                                              ; preds = %750
  %759 = load i64, ptr %744, align 8, !tbaa !65
  %760 = load i64, ptr %749, align 8, !tbaa !66
  %761 = icmp ult i64 %759, %760
  br i1 %761, label %762, label %790

762:                                              ; preds = %758, %754
  %763 = phi i64 [ 4, %754 ], [ 5, %758 ]
  %764 = phi i64 [ %755, %754 ], [ %759, %758 ]
  %765 = shl i64 %751, 4
  %766 = shl i64 %751, 34
  %767 = add i64 %766, 17179869184
  %768 = or i64 %767, %765
  %769 = or i64 %768, %763
  %770 = load ptr, ptr %741, align 8, !tbaa !67
  %771 = add nuw i64 %764, 1
  store i64 %771, ptr %744, align 8, !tbaa !65
  %772 = getelementptr inbounds nuw i64, ptr %770, i64 %764
  store i64 %769, ptr %772, align 8, !tbaa !6
  br label %773

773:                                              ; preds = %762, %750, %750, %750, %750
  %774 = add i64 %751, 1
  %775 = icmp eq i64 %774, %53
  br i1 %775, label %777, label %750

776:                                              ; preds = %750
  br label %777

777:                                              ; preds = %773, %776, %739
  %778 = load i64, ptr %744, align 8, !tbaa !65
  %779 = getelementptr inbounds nuw i8, ptr %741, i64 8
  %780 = load i64, ptr %779, align 8, !tbaa !66
  %781 = icmp ult i64 %778, %780
  br i1 %781, label %782, label %790

782:                                              ; preds = %777
  %783 = shl nuw nsw i64 %53, 4
  %784 = shl i64 %637, 34
  %785 = or i64 %783, %784
  %786 = or i64 %785, 9
  %787 = load ptr, ptr %741, align 8, !tbaa !67
  %788 = add nuw i64 %778, 1
  store i64 %788, ptr %744, align 8, !tbaa !65
  %789 = getelementptr inbounds nuw i64, ptr %787, i64 %778
  store i64 %786, ptr %789, align 8, !tbaa !6
  store i64 %637, ptr %742, align 8, !tbaa !61
  br label %977

790:                                              ; preds = %777, %754, %758
  %791 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %791, align 8, !tbaa !57
  %792 = getelementptr inbounds nuw i8, ptr %791, i64 4
  store i32 20, ptr %792, align 4, !tbaa !59
  %793 = getelementptr inbounds nuw i8, ptr %791, i64 8
  store i64 %53, ptr %793, align 8, !tbaa !60
  br label %991

794:                                              ; preds = %636
  switch i8 %55, label %797 [
    i8 116, label %802
    i8 102, label %795
    i8 110, label %796
  ]

795:                                              ; preds = %794
  br label %802

796:                                              ; preds = %794
  br label %802

797:                                              ; preds = %794
  store i64 %53, ptr %27, align 8, !tbaa !29
  call void @od_gap_recover(ptr %15, i64 %53)
  %798 = load i64, ptr %27, align 8, !tbaa !29
  %799 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %799, align 8, !tbaa !57
  %800 = getelementptr inbounds nuw i8, ptr %799, i64 4
  store i32 2, ptr %800, align 4, !tbaa !59
  %801 = getelementptr inbounds nuw i8, ptr %799, i64 8
  store i64 %798, ptr %801, align 8, !tbaa !60
  br label %991

802:                                              ; preds = %794, %795, %796
  %803 = phi i64 [ 435728179558, %795 ], [ 1819047278, %796 ], [ 1702195828, %794 ]
  %804 = phi i1 [ false, %795 ], [ true, %796 ], [ true, %794 ]
  %805 = phi i64 [ 5, %795 ], [ 4, %796 ], [ 4, %794 ]
  %806 = phi i1 [ false, %795 ], [ true, %796 ], [ false, %794 ]
  %807 = phi i1 [ true, %795 ], [ true, %796 ], [ false, %794 ]
  %808 = sub i64 %637, %53
  %809 = icmp eq i64 %808, 0
  br i1 %809, label %849, label %843

810:                                              ; preds = %843
  %811 = icmp eq i64 %808, 1
  br i1 %811, label %849, label %812

812:                                              ; preds = %810
  %813 = getelementptr inbounds nuw i8, ptr %54, i64 1
  %814 = load i8, ptr %813, align 1, !tbaa !22
  %815 = lshr i64 %803, 8
  %816 = trunc i64 %815 to i8
  %817 = icmp eq i8 %814, %816
  br i1 %817, label %818, label %849

818:                                              ; preds = %812
  %819 = icmp eq i64 %808, 2
  br i1 %819, label %849, label %820

820:                                              ; preds = %818
  %821 = getelementptr inbounds nuw i8, ptr %54, i64 2
  %822 = load i8, ptr %821, align 1, !tbaa !22
  %823 = lshr i64 %803, 16
  %824 = trunc i64 %823 to i8
  %825 = icmp eq i8 %822, %824
  br i1 %825, label %826, label %849

826:                                              ; preds = %820
  %827 = icmp eq i64 %808, 3
  br i1 %827, label %849, label %828

828:                                              ; preds = %826
  %829 = getelementptr inbounds nuw i8, ptr %54, i64 3
  %830 = load i8, ptr %829, align 1, !tbaa !22
  %831 = lshr i64 %803, 24
  %832 = trunc i64 %831 to i8
  %833 = icmp eq i8 %830, %832
  br i1 %833, label %834, label %849

834:                                              ; preds = %828
  br i1 %804, label %847, label %835

835:                                              ; preds = %834
  %836 = icmp eq i64 %808, 4
  br i1 %836, label %849, label %837

837:                                              ; preds = %835
  %838 = getelementptr inbounds nuw i8, ptr %54, i64 4
  %839 = load i8, ptr %838, align 1, !tbaa !22
  %840 = lshr i64 %803, 32
  %841 = trunc i64 %840 to i8
  %842 = icmp eq i8 %839, %841
  br i1 %842, label %847, label %849

843:                                              ; preds = %802
  %844 = load i8, ptr %54, align 1, !tbaa !22
  %845 = trunc i64 %803 to i8
  %846 = icmp eq i8 %844, %845
  br i1 %846, label %810, label %849

847:                                              ; preds = %837, %834
  %848 = icmp eq i64 %808, %805
  br i1 %848, label %856, label %849

849:                                              ; preds = %847, %843, %802, %810, %812, %818, %820, %826, %828, %835, %837
  %850 = phi i64 [ %808, %802 ], [ 0, %843 ], [ %808, %810 ], [ 1, %812 ], [ %808, %818 ], [ 2, %820 ], [ %808, %826 ], [ 3, %828 ], [ %808, %835 ], [ 4, %837 ], [ %805, %847 ]
  %851 = add nsw i64 %850, %53
  store i64 %851, ptr %27, align 8, !tbaa !29
  call void @od_gap_recover(ptr %15, i64 %53)
  %852 = load i64, ptr %27, align 8, !tbaa !29
  %853 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %853, align 8, !tbaa !57
  %854 = getelementptr inbounds nuw i8, ptr %853, i64 4
  store i32 3, ptr %854, align 4, !tbaa !59
  %855 = getelementptr inbounds nuw i8, ptr %853, i64 8
  store i64 %852, ptr %855, align 8, !tbaa !60
  br label %991

856:                                              ; preds = %847
  %857 = load i64, ptr %21, align 8, !tbaa !52
  %858 = load i64, ptr %24, align 8, !tbaa !55
  %859 = icmp ult i64 %857, %858
  br i1 %859, label %864, label %860

860:                                              ; preds = %856
  %861 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 2, ptr %861, align 8, !tbaa !57
  %862 = getelementptr inbounds nuw i8, ptr %861, i64 4
  store i32 19, ptr %862, align 4, !tbaa !59
  %863 = getelementptr inbounds nuw i8, ptr %861, i64 8
  store i64 %53, ptr %863, align 8, !tbaa !60
  br label %991

864:                                              ; preds = %856
  %865 = add nuw i64 %857, 1
  store i64 %865, ptr %21, align 8, !tbaa !52
  %866 = load ptr, ptr %20, align 8, !tbaa !51
  br i1 %806, label %923, label %867

867:                                              ; preds = %864
  %868 = select i1 %807, i64 8, i64 7
  %869 = select i1 %807, i64 5, i64 4
  %870 = add nuw nsw i64 %869, %53
  %871 = getelementptr inbounds nuw i8, ptr %866, i64 40
  %872 = load i64, ptr %871, align 8, !tbaa !61
  %873 = getelementptr inbounds nuw i8, ptr %866, i64 16
  %874 = icmp ult i64 %872, %53
  br i1 %874, label %875, label %906

875:                                              ; preds = %867
  %876 = getelementptr inbounds nuw i8, ptr %866, i64 24
  %877 = load ptr, ptr %876, align 8, !tbaa !63
  %878 = getelementptr inbounds nuw i8, ptr %866, i64 8
  br label %879

879:                                              ; preds = %902, %875
  %880 = phi i64 [ %872, %875 ], [ %903, %902 ]
  %881 = getelementptr inbounds nuw i8, ptr %877, i64 %880
  %882 = load i8, ptr %881, align 1, !tbaa !22
  switch i8 %882, label %905 [
    i8 32, label %902
    i8 13, label %902
    i8 10, label %902
    i8 9, label %902
    i8 44, label %883
    i8 58, label %887
  ]

883:                                              ; preds = %879
  %884 = load i64, ptr %873, align 8, !tbaa !65
  %885 = load i64, ptr %878, align 8, !tbaa !66
  %886 = icmp ult i64 %884, %885
  br i1 %886, label %891, label %919

887:                                              ; preds = %879
  %888 = load i64, ptr %873, align 8, !tbaa !65
  %889 = load i64, ptr %878, align 8, !tbaa !66
  %890 = icmp ult i64 %888, %889
  br i1 %890, label %891, label %919

891:                                              ; preds = %887, %883
  %892 = phi i64 [ 4, %883 ], [ 5, %887 ]
  %893 = phi i64 [ %884, %883 ], [ %888, %887 ]
  %894 = shl i64 %880, 4
  %895 = shl i64 %880, 34
  %896 = add i64 %895, 17179869184
  %897 = or i64 %896, %894
  %898 = or i64 %897, %892
  %899 = load ptr, ptr %866, align 8, !tbaa !67
  %900 = add nuw i64 %893, 1
  store i64 %900, ptr %873, align 8, !tbaa !65
  %901 = getelementptr inbounds nuw i64, ptr %899, i64 %893
  store i64 %898, ptr %901, align 8, !tbaa !6
  br label %902

902:                                              ; preds = %891, %879, %879, %879, %879
  %903 = add i64 %880, 1
  %904 = icmp eq i64 %903, %53
  br i1 %904, label %906, label %879

905:                                              ; preds = %879
  br label %906

906:                                              ; preds = %902, %905, %867
  %907 = load i64, ptr %873, align 8, !tbaa !65
  %908 = getelementptr inbounds nuw i8, ptr %866, i64 8
  %909 = load i64, ptr %908, align 8, !tbaa !66
  %910 = icmp ult i64 %907, %909
  br i1 %910, label %911, label %919

911:                                              ; preds = %906
  %912 = shl nuw nsw i64 %53, 4
  %913 = or i64 %868, %912
  %914 = shl i64 %870, 34
  %915 = or i64 %914, %913
  %916 = load ptr, ptr %866, align 8, !tbaa !67
  %917 = add nuw i64 %907, 1
  store i64 %917, ptr %873, align 8, !tbaa !65
  %918 = getelementptr inbounds nuw i64, ptr %916, i64 %907
  store i64 %915, ptr %918, align 8, !tbaa !6
  store i64 %870, ptr %871, align 8, !tbaa !61
  br label %977

919:                                              ; preds = %906, %887, %883
  %920 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %920, align 8, !tbaa !57
  %921 = getelementptr inbounds nuw i8, ptr %920, i64 4
  store i32 20, ptr %921, align 4, !tbaa !59
  %922 = getelementptr inbounds nuw i8, ptr %920, i64 8
  store i64 %53, ptr %922, align 8, !tbaa !60
  br label %991

923:                                              ; preds = %864
  %924 = add nuw nsw i64 %53, 4
  %925 = getelementptr inbounds nuw i8, ptr %866, i64 40
  %926 = load i64, ptr %925, align 8, !tbaa !61
  %927 = getelementptr inbounds nuw i8, ptr %866, i64 16
  %928 = icmp ult i64 %926, %53
  br i1 %928, label %929, label %960

929:                                              ; preds = %923
  %930 = getelementptr inbounds nuw i8, ptr %866, i64 24
  %931 = load ptr, ptr %930, align 8, !tbaa !63
  %932 = getelementptr inbounds nuw i8, ptr %866, i64 8
  br label %933

933:                                              ; preds = %956, %929
  %934 = phi i64 [ %926, %929 ], [ %957, %956 ]
  %935 = getelementptr inbounds nuw i8, ptr %931, i64 %934
  %936 = load i8, ptr %935, align 1, !tbaa !22
  switch i8 %936, label %959 [
    i8 32, label %956
    i8 13, label %956
    i8 10, label %956
    i8 9, label %956
    i8 44, label %937
    i8 58, label %941
  ]

937:                                              ; preds = %933
  %938 = load i64, ptr %927, align 8, !tbaa !65
  %939 = load i64, ptr %932, align 8, !tbaa !66
  %940 = icmp ult i64 %938, %939
  br i1 %940, label %945, label %973

941:                                              ; preds = %933
  %942 = load i64, ptr %927, align 8, !tbaa !65
  %943 = load i64, ptr %932, align 8, !tbaa !66
  %944 = icmp ult i64 %942, %943
  br i1 %944, label %945, label %973

945:                                              ; preds = %941, %937
  %946 = phi i64 [ 4, %937 ], [ 5, %941 ]
  %947 = phi i64 [ %938, %937 ], [ %942, %941 ]
  %948 = shl i64 %934, 4
  %949 = shl i64 %934, 34
  %950 = add i64 %949, 17179869184
  %951 = or i64 %950, %948
  %952 = or i64 %951, %946
  %953 = load ptr, ptr %866, align 8, !tbaa !67
  %954 = add nuw i64 %947, 1
  store i64 %954, ptr %927, align 8, !tbaa !65
  %955 = getelementptr inbounds nuw i64, ptr %953, i64 %947
  store i64 %952, ptr %955, align 8, !tbaa !6
  br label %956

956:                                              ; preds = %945, %933, %933, %933, %933
  %957 = add i64 %934, 1
  %958 = icmp eq i64 %957, %53
  br i1 %958, label %960, label %933

959:                                              ; preds = %933
  br label %960

960:                                              ; preds = %956, %959, %923
  %961 = load i64, ptr %927, align 8, !tbaa !65
  %962 = getelementptr inbounds nuw i8, ptr %866, i64 8
  %963 = load i64, ptr %962, align 8, !tbaa !66
  %964 = icmp ult i64 %961, %963
  br i1 %964, label %965, label %973

965:                                              ; preds = %960
  %966 = shl nuw nsw i64 %53, 4
  %967 = shl i64 %924, 34
  %968 = or i64 %966, %967
  %969 = or i64 %968, 6
  %970 = load ptr, ptr %866, align 8, !tbaa !67
  %971 = add nuw i64 %961, 1
  store i64 %971, ptr %927, align 8, !tbaa !65
  %972 = getelementptr inbounds nuw i64, ptr %970, i64 %961
  store i64 %969, ptr %972, align 8, !tbaa !6
  store i64 %924, ptr %925, align 8, !tbaa !61
  br label %977

973:                                              ; preds = %960, %941, %937
  %974 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 3, ptr %974, align 8, !tbaa !57
  %975 = getelementptr inbounds nuw i8, ptr %974, i64 4
  store i32 20, ptr %975, align 4, !tbaa !59
  %976 = getelementptr inbounds nuw i8, ptr %974, i64 8
  store i64 %53, ptr %976, align 8, !tbaa !60
  br label %991

977:                                              ; preds = %965, %911, %782
  %978 = icmp ult i64 %637, %623
  br i1 %978, label %979, label %447

979:                                              ; preds = %977, %983
  %980 = phi i64 [ %984, %983 ], [ %637, %977 ]
  %981 = getelementptr inbounds nuw i8, ptr %0, i64 %980
  %982 = load i8, ptr %981, align 1, !tbaa !22
  switch i8 %982, label %986 [
    i8 32, label %983
    i8 13, label %983
    i8 10, label %983
    i8 9, label %983
  ]

983:                                              ; preds = %979, %979, %979, %979
  %984 = add i64 %980, 1
  %985 = icmp eq i64 %984, %623
  br i1 %985, label %447, label %979

986:                                              ; preds = %979
  %987 = load ptr, ptr %17, align 8, !tbaa !44
  store i32 1, ptr %987, align 8, !tbaa !57
  %988 = getelementptr inbounds nuw i8, ptr %987, i64 4
  store i32 2, ptr %988, align 4, !tbaa !59
  %989 = getelementptr inbounds nuw i8, ptr %987, i64 8
  store i64 %980, ptr %989, align 8, !tbaa !60
  br label %991

990:                                              ; preds = %453
  call void @llvm.memset.p0.i64(ptr %11, i8 0, i64 16, i1 false)
  br label %991

991:                                              ; preds = %328, %309, %973, %919, %986, %790, %735, %724, %860, %849, %797, %324, %314, %304, %293, %608, %537, %424, %264, %190, %121, %990, %612, %552, %541, %481, %462, %454, %376, %362, %350, %333, %283, %272, %268, %216, %203, %142, %127, %73, %58, %42
  %992 = phi i32 [ 1, %42 ], [ 2, %58 ], [ 2, %73 ], [ 1, %203 ], [ 2, %216 ], [ 0, %990 ], [ 1, %454 ], [ 1, %462 ], [ 2, %481 ], [ 3, %537 ], [ 1, %541 ], [ 1, %272 ], [ 1, %283 ], [ 1, %333 ], [ 1, %350 ], [ 2, %552 ], [ 3, %608 ], [ 1, %612 ], [ 3, %264 ], [ 1, %268 ], [ 3, %121 ], [ 2, %127 ], [ 2, %142 ], [ 1, %362 ], [ 2, %376 ], [ 3, %424 ], [ 3, %190 ], [ 1, %293 ], [ 1, %304 ], [ 1, %314 ], [ 1, %324 ], [ 3, %790 ], [ 1, %724 ], [ 2, %735 ], [ 1, %797 ], [ 1, %849 ], [ 2, %860 ], [ 1, %986 ], [ 3, %919 ], [ 3, %973 ], [ %329, %328 ], [ %310, %309 ]
  call void @llvm.lifetime.end.p0(i64 40, ptr %17)
  call void @llvm.lifetime.end.p0(i64 24, ptr %16)
  call void @llvm.lifetime.end.p0(i64 1192, ptr %15)
  call void @llvm.lifetime.end.p0(i64 520, ptr %14)
  call void @llvm.lifetime.end.p0(i64 8, ptr %13)
  ret i32 %992
}
