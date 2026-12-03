/-
Checks for the public interface, written from outside the library module.

Behavioural checks are `#guard`s over the parser, the printer and the
executable semantics; the semantic checks are the certified passes applied to a
concrete program; the kernel checks pin that the soundness theorems rest on the
standard axioms only.
-/
import LeanLLVM

open LeanLLVM

def sample : String :=
"define i32 @main(i32 %x) {
entry:
  %a = add i32 %x, 1
  %t = add i32 1, 2
  %c = icmp eq i32 %t, 3
  br i1 %c, label %yes, label %no
yes:
  ret i32 %a
no:
  ret i32 %x
}
"

def sampleModule : Module :=
  match parseModule sample with
  | .ok m => m
  | .error _ => ⟨[], []⟩

def sampleFunction : Function :=
  match sampleModule.functions with
  | f :: _ => f
  | [] => ⟨"", .void, [], []⟩

-- The parser accepts the modelled subset.
#guard
  match parseModule sample with
  | .ok _ => true
  | .error _ => false

-- The printer emits canonical textual IR that parses back to the same AST.
#guard
  match parseModule (Module.render sampleModule) with
  | .ok m => m = sampleModule
  | .error _ => false

-- A function definition's header is checked for attributes the semantics does
-- not model.  `sample` above is the control: an attribute-free header parses.
-- A return attribute the reader has a shape rule for is read and dropped (the
-- widening is recorded at `checkReturnAttrs` and pinned with its pair below); a
-- return attribute it has no reading for, and an attribute that changes what the
-- function promises its caller, are refused with a diagnostic naming them rather
-- than parsed past and printed back without them.  `nofpclass`'s argument names
-- a vocabulary of floating-point classes the model has no reading of.
def returnAttrSample : String :=
"define nofpclass(nan) i64 @f(i64 %x) {
entry:
  ret i64 %x
}
"

def functionAttrSample : String :=
"define i64 @f(i64 %x) noreturn {
entry:
  ret i64 %x
}
"

/-- Whether `sub` occurs in `s`. -/
def mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

#guard
  match parseModule returnAttrSample with
  | .error e => mentions e "unsupported" && mentions e "nofpclass"
  | .ok _ => false

#guard
  match parseModule functionAttrSample with
  | .error e => mentions e "unsupported" && mentions e "noreturn"
  | .ok _ => false

/-- A definition's function-attribute tail with the group it names declared
later in the module — the shape the production emission has. -/
def functionTailSrc (tail : String) (group : String) : String :=
"define i64 @f(i64 %x) " ++ tail ++ " {
entry:
  ret i64 %x
}

attributes #0 = { " ++ group ++ " }
"

-- `local_unnamed_addr`, the group reference and `align N` each leave no field;
-- the group's members are classified where the reference stands.
#guard
  match parseModule (functionTailSrc "local_unnamed_addr #0 align 64"
      "nounwind sspstrong uwtable \"frame-pointer\" = \"all\" \
       \"target-features\" = \"+avx,+avx2\"") with
  | .ok _ => true
  | .error _ => false

-- A group member that is a caller contract is refused through the reference,
-- not accepted because the reference is only a number.
#guard
  match parseModule (functionTailSrc "#0 align 64" "nounwind noreturn") with
  | .error e => mentions e "noreturn" && mentions e "unsupported"
  | .ok _ => false

-- An unknown group is refused by name rather than dropped.
#guard
  match parseModule (functionTailSrc "#9" "nounwind") with
  | .error e => mentions e "#9" && mentions e "unsupported"
  | .ok _ => false

-- `align` needs its number.
#guard
  match parseModule (functionTailSrc "align" "nounwind") with
  | .error e => mentions e "align" && mentions e "decimal"
  | .ok _ => false

/-- An instruction carries a TBAA attachment the way the production emission
writes one: `, !tbaa !6`, at both a load and a store.  It is read and dropped —
`checkAttach` records that the drop widens — so the two bodies parse to the same
function, and the printer's output (which omits it) parses back to that AST. -/
def tbaaSrc (att : String) : String :=
"define i64 @f(ptr %p) {
entry:
  %v = load i64, ptr %p" ++ att ++ "
  store i64 %v, ptr %p" ++ att ++ "
  ret i64 %v
}

!6 = !{!7, !7, i64 0}
!7 = !{!\"long\", !8, i64 0}
!8 = !{!\"omnipotent char\", !9, i64 0}
!9 = !{!\"Simple C/C++ TBAA\"}
"

#guard
  match parseModule (tbaaSrc ", !tbaa !6"), parseModule (tbaaSrc "") with
  | .ok m, .ok n => m = n
  | _, _ => false

#guard
  match parseModule (tbaaSrc ", !tbaa !6") with
  | .ok m =>
      match parseModule (Module.render m) with
      | .ok m' => m' = m
      | .error _ => false
  | .error _ => false

-- The control: an attachment of a kind the reader has no reading for is refused
-- by name rather than dropped silently.
#guard
  match parseModule (tbaaSrc ", !prof !23") with
  | .error e => mentions e "!prof" && mentions e "not modelled"
  | .ok _ => false

-- The second control: a TBAA value written inline is refused, because the
-- module header never sees the type it would state.
#guard
  match parseModule (tbaaSrc ", !tbaa !{!0, !0, i64 0}") with
  | .error e => mentions e "!tbaa" && mentions e "node reference"
  | .ok _ => false

-- The same refusal covers a terminator's attachments, which no field reads.
#guard
  match parseModule (
"define void @g(i1 %c) {
entry:
  br i1 %c, label %a, label %b, !llvm.loop !2
a:
  ret void
b:
  ret void
}

!2 = distinct !{!2, !3}
!3 = !{!\"llvm.loop.mustprogress\"}
") with
  | .error e => mentions e "!llvm.loop" && mentions e "not modelled"
  | .ok _ => false

-- Acceptance is by instruction kind, not by spelling: `!tbaa` is read and
-- dropped at the load and store above, and refused at a terminator, which names
-- no access for the attachment to constrain.
#guard
  match parseModule (
"define void @g(i1 %c) {
entry:
  br i1 %c, label %a, label %b, !tbaa !6
a:
  ret void
b:
  ret void
}

!6 = distinct !{!6, !7}
!7 = !{!\"omnipotent char\"}
") with
  | .error e => mentions e "!tbaa" && mentions e "load, store or alloca"
  | .ok _ => false

-- The `ret` reader is a second terminator call site, and it refuses the same
-- attachment with the same reason, so the restriction is on the instruction kind
-- and not on the `br` spelling.
#guard
  match parseModule (
"define i32 @h() {
entry:
  ret i32 0, !tbaa !6
}

!6 = distinct !{!6, !7}
!7 = !{!\"omnipotent char\"}
") with
  | .error e => mentions e "!tbaa" && mentions e "terminator"
  | .ok _ => false

/-- A call argument's attribute constrains a value the body computed, and the
reader drops the set recorded at `callArgAttributes` with its obligation; the
argument parses as if the attribute were absent. -/
def callArgAttrSrc (att : String) : String :=
"define void @f(ptr %p) {
entry:
  call void @llvm.lifetime.start.p0(i64 8, ptr" ++ att ++ " %p)
  ret void
}
"

#guard
  match parseModule (callArgAttrSrc " nonnull"),
      parseModule (callArgAttrSrc "") with
  | .ok m, .ok n => m = n
  | _, _ => false

-- `readonly`, `align N`, `dereferenceable(N)` and `range(...)` are the rest of
-- the set the pinned walk writes at a call argument; each is dropped with its
-- argument, so the operand parses as if the attribute were absent.
#guard
  match parseModule (callArgAttrSrc " readonly"), parseModule (callArgAttrSrc "") with
  | .ok m, .ok n => m = n
  | _, _ => false

#guard
  match parseModule (callArgAttrSrc " align 8"), parseModule (callArgAttrSrc "") with
  | .ok m, .ok n => m = n
  | _, _ => false

#guard
  match parseModule (callArgAttrSrc " noundef"), parseModule (callArgAttrSrc "") with
  | .ok m, .ok n => m = n
  | _, _ => false

#guard
  match parseModule (callArgAttrSrc " dereferenceable(16)"),
      parseModule (callArgAttrSrc "") with
  | .ok m, .ok n => m = n
  | _, _ => false

#guard
  match parseModule (callArgAttrSrc " noundef nonnull align 8 dereferenceable(1160)"),
      parseModule (callArgAttrSrc "") with
  | .ok m, .ok n => m = n
  | _, _ => false

-- A member outside the observed set stays refused by name, with its position.
#guard
  match parseModule (callArgAttrSrc " byval(ptr)") with
  | .error e => mentions e "byval" && mentions e "not modelled"
  | .ok _ => false

-- A declaration's header is checked with the same discipline as a definition's:
-- a token the model has no field for is refused by name rather than read past
-- the closing parenthesis and dropped.  `declarationCleanSample` is the control.
def declarationCleanSample : String :=
"declare internal i32 @g(i32 %n)
"

def declarationAttrGroupSample : String :=
"declare void @f() #0
"

def declarationFnAttrSample : String :=
"declare void @f() noreturn
"

def declarationReturnAttrSample : String :=
"declare range(i64 0, 1) i64 @f(i64)
"

def declarationParamAttrSample : String :=
"declare i32 @g(ptr noundef %p)
"

def declarationVarargSample : String :=
"declare i32 @h(i32, ...)
"

-- The linkage and the parameter name are carried in the text and not in `Decl`,
-- so they are dropped; the printed declaration is the modelled part only.
#guard
  match parseModule declarationCleanSample with
  | .ok m => m.render = "declare i32 @g(i32)\n"
  | .error _ => false

#guard
  match parseModule declarationAttrGroupSample with
  | .error e => mentions e "unsupported" && mentions e "#0"
  | .ok _ => false

#guard
  match parseModule declarationFnAttrSample with
  | .error e => mentions e "unsupported" && mentions e "noreturn"
  | .ok _ => false

-- A multi-token tail is named whole and not mislabelled as a function
-- attribute: `align 4` is an alignment, not the declaration's promise.
#guard
  match parseModule "declare void @f() align 4\n" with
  | .error e => e = "unsupported token(s) 'align 4' after the parameter list of @f"
  | .ok _ => false

-- An attribute group reference is still classified as one.
#guard
  match parseModule declarationAttrGroupSample with
  | .error e => e = "unsupported attribute group '#0' after the parameter list of @f"
  | .ok _ => false

#guard
  match parseModule declarationReturnAttrSample with
  | .error e => mentions e "unsupported" && mentions e "range"
  | .ok _ => false

#guard
  match parseModule declarationParamAttrSample with
  | .error e => mentions e "noundef" && mentions e "not modelled"
  | .ok _ => false

#guard
  match parseModule declarationVarargSample with
  | .error e => mentions e "..." && mentions e "not modelled"
  | .ok _ => false

-- A parameter's attribute carries its own parenthesised argument list, so the
-- close that follows that list is the attribute's and not the parameter
-- list's.  The scanner reads to the `)` that matches the `(` it was entered
-- after: a nested group, the comma and second parameter, the outer close, and
-- the sentinel that follows all of it.  Only the sentinel is left over.
#guard
  takeParenGroup ["range", "(", "i32", "0", ",", "8", ")", ",", "i32", ")",
      "sentinel"] =
    .ok (["range", "(", "i32", "0", ",", "8", ")", ",", "i32"], ["sentinel"])

def declarationNestedParamAttrSample : String :=
"declare void @f(i32 range(i32 0, 8), i32)
"

-- The attribute's argument list therefore does not end the parameter list: the
-- list splits at its own comma, and the refusal names the first parameter's
-- attribute rather than reporting the rest of the list as trailing header text.
#guard
  match parseModule declarationNestedParamAttrSample with
  | .error e =>
      mentions e "parameter 1" && mentions e "range" && mentions e "not modelled" &&
        !mentions e "after the parameter list"
  | .ok _ => false

-- A call is modelled end to end: it round-trips through the printer, the
-- environment supplies its result, and an unresolved call is `ub`.
def callSample : String :=
"declare i64 @f(i64)

define i64 @caller(i64 %arg) {
entry:
  %r = call i64 @f(i64 %arg)
  ret i64 %r
}
"

#guard
  match parseModule callSample with
  | .ok m => m.render = callSample
  | .error _ => false

/-- An environment in which `f` returns its argument plus one and leaves the
caller's memory and allocator exactly as it found them. -/
def plusOneEnv : Calls := fun callee args mem next =>
  if callee = "f" then
    match args with
    | [.int 64 x] => some { ret := .int 64 (x + 1), mem := mem, next := next }
    | _ => none
  else none

#guard
  match parseModule callSample with
  | .ok m =>
      match m.functions with
      | [f] => run plusOneEnv f [.int 64 41] =
          some (.ret (some (.int 64 42)) []) ∧
          run noCalls f [.int 64 41] = some .ub
      | _ => false
  | .error _ => false

-- A 64-bit store is read back by a 64-bit load at the same address, including
-- when a later store overwrites it.
def memory64Sample : String :=
"define i64 @mem64() {
entry:
  %p = alloca i64, align 8
  store i64 1234567890123456789, ptr %p
  %v = load i64, ptr %p
  ret i64 %v
}
"

#guard
  match parseModule memory64Sample with
  | .ok m =>
      match m.functions with
      | [f] =>
          match run noCalls f [] with
          | some (.ret (some v) _) => v == .int 64 (BitVec.ofInt 64 1234567890123456789)
          | _ => false
      | _ => false
  | .error _ => false

def memory64Overwrite : String :=
"define i64 @mem64b() {
entry:
  %p = alloca i64, align 8
  store i64 1, ptr %p
  store i64 2, ptr %p
  %v = load i64, ptr %p
  ret i64 %v
}
"

#guard
  match parseModule memory64Overwrite with
  | .ok m =>
      match m.functions with
      | [f] =>
          match run noCalls f [] with
          | some (.ret (some v) _) => v == .int 64 2
          | _ => false
      | _ => false
  | .error _ => false

-- The semantics computes the taken branch (`%a` is 3).
#guard run noCalls sampleFunction [.int 32 (BitVec.ofInt 32 2)] =
  some (.ret (some (.int 32 (BitVec.ofInt 32 3))) [])

-- The semantics computes the other input.
#guard run noCalls sampleFunction [.int 32 (BitVec.ofInt 32 7)] =
  some (.ret (some (.int 32 (BitVec.ofInt 32 8))) [])

-- Constant propagation makes the comparison's operands literal and the branch
-- condition folds; the conditional edge disappears.
#guard
  match (optimizeFunction sampleFunction).blocks with
  | b :: _ => b.term = .br "yes"
  | [] => false

-- The pipeline leaves observable behaviour unchanged on this program.
#guard run noCalls sampleFunction [.int 32 (BitVec.ofInt 32 2)] =
  run noCalls (optimizeFunction sampleFunction) [.int 32 (BitVec.ofInt 32 2)]

#guard run noCalls sampleFunction [.int 32 (BitVec.ofInt 32 7)] =
  run noCalls (optimizeFunction sampleFunction) [.int 32 (BitVec.ofInt 32 7)]

-- Refinement is what the pipeline theorem provides.
example : ∀ calls, Refines calls (optimizeFunction sampleFunction) sampleFunction :=
  fun calls => optimisationPipeline_sound calls sampleFunction

/-- info: 'LeanLLVM.constantPropagation_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.constantPropagation_sound

/-- info: 'LeanLLVM.optimisationPipeline_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.optimisationPipeline_sound

/-- Memory: `alloca`, `store`, `load` and arithmetic round-trip through the
byte-addressed memory model. -/
def memorySample : String :=
"define i32 @mem() {
entry:
  %p = alloca i32, align 4
  store i32 41, ptr %p
  %v = load i32, ptr %p
  %r = add i32 %v, 1
  ret i32 %r
}
"

def memoryFunction : Function :=
  match parseModule memorySample with
  | .ok ⟨_, f :: _⟩ => f
  | _ => ⟨"", .void, [], []⟩

def returnsValue (o : Option Outcome) (v : Value) : Bool :=
  match o with
  | some (.ret (some w) _) => w = v
  | _ => false

#guard returnsValue (run noCalls memoryFunction []) (.int 32 (BitVec.ofInt 32 42))

/-- Signed division truncates toward zero and `srem` follows the dividend's
sign, as LLVM specifies; `-5 / 2 = -2`, `-5 % 2 = -1`. -/
def signedSample : String :=
"define i32 @signed() {
entry:
  %d = sdiv i32 -5, 2
  %r = srem i32 -5, 2
  %s = mul i32 %d, 10
  %t = add i32 %s, %r
  ret i32 %t
}
"

def signedFunction : Function :=
  match parseModule signedSample with
  | .ok ⟨_, f :: _⟩ => f
  | _ => ⟨"", .void, [], []⟩

#guard returnsValue (run noCalls signedFunction []) (.int 32 (BitVec.ofInt 32 (-21)))

-- The pipeline preserves the signed-division program's behaviour.
#guard run noCalls signedFunction [] = run noCalls (optimizeFunction signedFunction) []

-- The printer keeps the type on register operands where the grammar requires
-- it (`store`'s value, `select`'s arms), and omits `, align 0` from an
-- align-less `alloca`.  Both forms are common LLVM syntax and both used to
-- print to IR that `llvm-as` rejects.
def roundTripSample : String :=
"define i32 @roundtrip(i32 %x, ptr %p) {
entry:
  %a = alloca i32
  store i32 %x, ptr %p
  %c = icmp eq i32 %x, 0
  %s = select i1 %c, i32 %x, i32 5
  ret i32 %s
}
"

#guard
  match parseModule roundTripSample with
  | .ok m =>
      match parseModule (Module.render m) with
      | .ok m' => m' = m
      | .error _ => false
  | .error _ => false

-- The vector sample: the load of `<32 x i8>`, the lane-wise comparison and
-- operation, the mask `bitcast`, the `splat` operand and the constructs a
-- lane-accessing body uses — a literal vector operand, `extractelement` and
-- `insertelement`.  The text must parse to these exact constructors, and the
-- printed form must parse back to the same module, so a wrong `<n x iw>` type, a
-- `splat` without its element type, a `bitcast` without its result width, a
-- literal vector read as one of its lanes, or a lane index dropped on the way
-- out fails here rather than only in an emitted body.
def vectorRoundTripSample : String :=
"define i32 @vector_roundtrip(ptr %p) {
entry:
  %v = load <32 x i8>, ptr %p
  %c = icmp eq <32 x i8> %v, splat (i8 34)
  %d = icmp ult <32 x i8> %v, splat (i8 2)
  %o = or <32 x i1> %c, %d
  %a = add <32 x i8> %v, splat (i8 -9)
  %m = bitcast <32 x i1> %o to i32
  %lane = extractelement <32 x i8> %v, i32 3
  %ins = insertelement <32 x i8> %v, i8 7, i32 2
  %q = icmp eq <4 x i32> <i32 1, i32 2, i32 3, i32 4>, <i32 4, i32 3, i32 2, i32 1>
  ret i32 %m
}
"

#guard
  match parseModule vectorRoundTripSample with
  | .ok ⟨_, f :: _⟩ =>
      match f.blocks with
      | [b] =>
          b.instrs =
            [ .load "%v" (.vec 32 (.int 8)) (.reg "%p"),
              .icmpVec "%c" .eq 32 8 (.reg "%v") (.imm (.splat 32 8 34)),
              .icmpVec "%d" .ult 32 8 (.reg "%v") (.imm (.splat 32 8 2)),
              .binopVec "%o" .or 32 1 (.reg "%c") (.reg "%d"),
              .binopVec "%a" .add 32 8 (.reg "%v") (.imm (.splat 32 8 (BitVec.ofInt 8 (-9)))),
              .bitcastMask "%m" 32 (.reg "%o"),
              .extractelement "%lane" 32 8 (.reg "%v") (.imm (.int 32 3)),
              .insertelement "%ins" 32 8 (.reg "%v") (.imm (.int 8 7)) (.imm (.int 32 2)),
              .icmpVec "%q" .eq 4 32
                (.imm (.vector 32 [1, 2, 3, 4]))
                (.imm (.vector 32 [4, 3, 2, 1])) ]
      | _ => false
  | _ => false

#guard
  match parseModule vectorRoundTripSample with
  | .ok m => parseModule (Module.render m) = .ok m
  | .error _ => false

-- The UTF-8 stage's two intrinsic spellings, at the shapes the emission writes:
-- the saturating vector subtract at `<32 x i8>` and the zero test at
-- `<4 x i64>`.  Both must parse to calls at those symbols and result types and
-- print back to the same module, so a spelled symbol the parser accepts as an
-- unmodelled callee cannot pass here as the modelled one.
def utf8IntrinsicSample : String :=
"define i32 @utf8_intrinsics(ptr %p) {
entry:
  %a = load <32 x i8>, ptr %p
  %b = load <32 x i8>, ptr %p
  %s = tail call <32 x i8> @llvm.usub.sat.v32i8(<32 x i8> %a, <32 x i8> %b)
  %w = load <4 x i64>, ptr %p
  %x = load <4 x i64>, ptr %p
  %z = tail call i32 @llvm.x86.avx.ptestz.256(<4 x i64> %w, <4 x i64> %x)
  ret i32 %z
}
"

#guard
  match parseModule utf8IntrinsicSample with
  | .ok ⟨_, f :: _⟩ =>
      match f.blocks with
      | [b] =>
          b.instrs.any (fun i => match i with
            | .call "%s" (.vec 32 (.int 8)) "llvm.usub.sat.v32i8" _ => true
            | _ => false) ∧
          b.instrs.any (fun i => match i with
            | .call "%z" (.int 32) "llvm.x86.avx.ptestz.256" _ => true
            | _ => false)
      | _ => false
  | _ => false

#guard
  match parseModule utf8IntrinsicSample with
  | .ok m => parseModule (Module.render m) = .ok m
  | .error _ => false

-- The shapes the two spellings do not have are refused by name rather than read
-- as unmodelled calls: a lane count the symbol does not carry, a wrong arity, a
-- wrong operand type, the neighbour `ptest` spelling, and a wrong result type.
def utf8BadLanes : String :=
"define i32 @utf8_bad_lanes(ptr %p) {
entry:
  %a = load <16 x i8>, ptr %p
  %b = load <16 x i8>, ptr %p
  %r = tail call <16 x i8> @llvm.usub.sat.v16i8(<16 x i8> %a, <16 x i8> %b)
  ret i32 0
}
"

def utf8BadArity : String :=
"define i32 @utf8_bad_arity(ptr %p) {
entry:
  %a = load <32 x i8>, ptr %p
  %r = tail call <32 x i8> @llvm.usub.sat.v32i8(<32 x i8> %a)
  ret i32 0
}
"

def utf8BadOperand : String :=
"define i32 @utf8_bad_operand(ptr %p, i32 %n) {
entry:
  %a = load <32 x i8>, ptr %p
  %r = tail call <32 x i8> @llvm.usub.sat.v32i8(<32 x i8> %a, i32 %n)
  ret i32 0
}
"

def utf8BadPtest : String :=
"define i32 @utf8_bad_ptest(ptr %p) {
entry:
  %a = load <4 x i64>, ptr %p
  %b = load <4 x i64>, ptr %p
  %r = tail call i32 @llvm.x86.avx.ptest.256(<4 x i64> %a, <4 x i64> %b)
  ret i32 %r
}
"

def utf8BadResult : String :=
"define i64 @utf8_bad_result(ptr %p) {
entry:
  %a = load <4 x i64>, ptr %p
  %b = load <4 x i64>, ptr %p
  %r = tail call i64 @llvm.x86.avx.ptestz.256(<4 x i64> %a, <4 x i64> %b)
  ret i64 %r
}
"

#guard
  match parseModule utf8BadLanes with
  | .error e => mentions e "llvm.usub.sat.v16i8"
  | .ok _ => false

#guard
  match parseModule utf8BadArity with
  | .error e => mentions e "llvm.usub.sat.v32i8"
  | .ok _ => false

#guard
  match parseModule utf8BadOperand with
  | .error e => mentions e "llvm.usub.sat.v32i8"
  | .ok _ => false

#guard
  match parseModule utf8BadPtest with
  | .error e => mentions e "llvm.x86.avx.ptest.256"
  | .ok _ => false

#guard
  match parseModule utf8BadResult with
  | .error e => mentions e "llvm.x86.avx.ptestz.256"
  | .ok _ => false

-- `zeroinitializer` at a vector type is the all-zero vector, and the splat of
-- zero is that same value: the two spellings parse to the same module, so
-- reading one as the other changes no instruction.  The printed form is the
-- splat, so the round trip through the printer is stable.
def zeroInitializerSample : String :=
"define i32 @zeroinit(ptr %p) {
entry:
  %v = load <4 x i64>, ptr %p
  %w = add <4 x i64> %v, zeroinitializer
  ret i32 0
}
"

def zeroSplatSample : String :=
"define i32 @zeroinit(ptr %p) {
entry:
  %v = load <4 x i64>, ptr %p
  %w = add <4 x i64> %v, splat (i64 0)
  ret i32 0
}
"

#guard parseModule zeroInitializerSample = parseModule zeroSplatSample

-- Strength reduction fires on `mul i32 %x, 2` and preserves behaviour.
def strengthSample : String :=
"define i32 @twice(i32 %x) {
entry:
  %y = mul i32 %x, 2
  ret i32 %y
}
"

def strengthFunction : Function :=
  match parseModule strengthSample with
  | .ok ⟨_, f :: _⟩ => f
  | _ => ⟨"", .void, [], []⟩

#guard
  match (strengthReduction.run strengthFunction).blocks with
  | b :: _ =>
      match b.instrs with
      | [i] => i = .binop "%y" .shl 32 (.reg "%x") (.imm (.int 32 (BitVec.ofNat 32 1)))
      | _ => false
  | [] => false

#guard run noCalls strengthFunction [.int 32 (BitVec.ofInt 32 21)] =
  run noCalls (strengthReduction.run strengthFunction) [.int 32 (BitVec.ofInt 32 21)]

/-- info: 'LeanLLVM.strengthReduction_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.strengthReduction_sound

/-- The byte-offset `getelementptr`: a pointer and a byte count, printed in the
canonical form the parser accepts back. -/
def gepSample : String :=
"define ptr @gep(ptr %p, i64 %k) {
entry:
  %q = getelementptr inbounds i8, ptr %p, i64 %k
  ret ptr %q
}
"

#guard
  match parseModule gepSample with
  | .ok m => parseModule (Module.render m) = .ok m
  | .error _ => false

/-- The entry fragment's spellings, one text: the three intrinsics the entry
kernels call at the symbols and arities the parser validates, the integer-lane
vector `store`, and the vector `getelementptr` element type the table read is
captured as.  Each must parse to its constructor, print to text the parser reads
back, and print the vector element type rather than a scalar the token suggests,
so a printer rule that dropped the element type, invented a `nuw` the source did
not write, or wrote an intrinsic's operand types wrong fails here rather than in an
emitted body. -/
def entryFragmentSample : String :=
"declare i32 @llvm.ctpop.i32(i32)
declare i64 @llvm.ctpop.i64(i64)
declare i64 @llvm.cttz.i64(i64, i1)
define i64 @entry_fragment(ptr %p, i64 %k) {
entry:
  %v = load <8 x i32>, ptr %p
  store <8 x i32> %v, ptr %p
  %q = getelementptr inbounds <8 x i32>, ptr %p, i64 %k
  %w = load i32, ptr %q
  %a = tail call i32 @llvm.ctpop.i32(i32 %w)
  %b = zext i32 %a to i64
  %c = tail call i64 @llvm.ctpop.i64(i64 %b)
  %d = tail call i64 @llvm.cttz.i64(i64 %c, i1 true)
  %e = tail call i64 @llvm.cttz.i64(i64 %c, i1 false)
  %f = add i64 %d, %e
  ret i64 %f
}
"

#guard
  match parseModule entryFragmentSample with
  | .ok ⟨_, [f]⟩ =>
      match f.blocks with
      | [b] =>
          b.instrs =
            [ .load "%v" (.vec 8 (.int 32)) (.reg "%p"),
              .store (.vec 8 (.int 32)) (.reg "%v") (.reg "%p"),
              .gep "%q" (.vec 8 (.int 32)) (.reg "%p") (.reg "%k"),
              .load "%w" (.int 32) (.reg "%q"),
              .call "%a" (.int 32) "llvm.ctpop.i32" [(.int 32, .reg "%w")],
              .zext "%b" 32 64 (.reg "%a"),
              .call "%c" (.int 64) "llvm.ctpop.i64" [(.int 64, .reg "%b")],
              .call "%d" (.int 64) "llvm.cttz.i64"
                [(.int 64, .reg "%c"), (.int 1, .imm (.int 1 1))],
              .call "%e" (.int 64) "llvm.cttz.i64"
                [(.int 64, .reg "%c"), (.int 1, .imm (.int 1 0))],
              .binop "%f" .add 64 (.reg "%d") (.reg "%e") ]
      | _ => false
  | _ => false

-- The `mentions` detector the printed-text guard reads with: it finds `nuw` in a
-- text that carries the modifier, and `tail` and `inbounds` in the source sample,
-- so the three absence halves of the next guard are about the printed module and
-- not about a detector that matches nothing.
#guard mentions "  %q = getelementptr nuw i8, ptr %p, i64 %k" "nuw" ∧
  mentions entryFragmentSample "tail" ∧
  mentions entryFragmentSample "inbounds" ∧
  !mentions "  %q = getelementptr inbounds <8 x i32>, ptr %p, i64 %k" "nuw"

-- The printed text is the parser's form: the vector element type and the vector
-- store's type are written, `tail` is dropped because the parser does not keep
-- it, no `nuw` appears because the parser drops it and the printer adds none, and
-- no `inbounds` appears because the parser drops the source's flag and the
-- printer adds none.
#guard
  match parseModule entryFragmentSample with
  | .ok m =>
      let printed := Module.render m
      mentions printed "store <8 x i32> %v, ptr %p" ∧
        mentions printed "getelementptr <8 x i32>, ptr %p, i64 %k" ∧
        mentions printed "call i32 @llvm.ctpop.i32(i32 %w)" ∧
        mentions printed "call i64 @llvm.cttz.i64(i64 %c, i1 1)" ∧
        !mentions printed "nuw" ∧
        !mentions printed "inbounds" ∧
        !mentions printed "tail"
  | .error _ => false

#guard
  match parseModule entryFragmentSample with
  | .ok m => parseModule (Module.render m) = .ok m
  | .error _ => false

/-- `getelementptr` where a byte-walking body uses it: the address of one byte
inside a word, read back through the memory model.  The offset is a parameter,
so the check below reads every offset of the word rather than only the first.
A negative offset is not refused for its sign, so it cannot be observed here as a
refusal; the fixture below reads one back from a byte the body wrote. -/
def gepByteProgram (off : String) : String :=
"define i32 @gep_byte(ptr %p) {
entry:
  store i32 16909060, ptr %p
  %q = getelementptr inbounds i8, ptr %p, i64 " ++ off ++ "
  %v = load i8, ptr %q
  %w = zext i8 %v to i32
  ret i32 %w
}
"

def gepByteRun (off : String) : Option Outcome :=
  match parseModule (gepByteProgram off) with
  | .ok ⟨_, f :: _⟩ => run noCalls f [.ptr 1]
  | _ => none

-- `16909060` is `0x01020304`, which the byte-addressed memory holds as
-- `04 03 02 01`, so the byte at offset `k` of the word is `4 - k`.
#guard returnsValue (gepByteRun "0") (.int 32 (BitVec.ofNat 32 4))
#guard returnsValue (gepByteRun "1") (.int 32 (BitVec.ofNat 32 3))
#guard returnsValue (gepByteRun "2") (.int 32 (BitVec.ofNat 32 2))
#guard returnsValue (gepByteRun "3") (.int 32 (BitVec.ofNat 32 1))

-- Past the word the byte was never written, which is `ub`.
#guard gepByteRun "4" = some .ub

/-- The backward step through the memory model, from a base whose preceding byte
the body wrote: `%z` is `%p - 1` and the store puts a value there before the read
of the offset under test names it. -/
def gepBackProgram (off : String) : String :=
"define i32 @gep_back(ptr %p) {
entry:
  store i32 16909060, ptr %p
  %z = getelementptr inbounds i8, ptr %p, i64 -1
  store i8 42, ptr %z
  %q = getelementptr inbounds i8, ptr %p, i64 " ++ off ++ "
  %v = load i8, ptr %q
  %w = zext i8 %v to i32
  ret i32 %w
}
"

def gepBackRun (off : String) : Option Outcome :=
  match parseModule (gepBackProgram off) with
  | .ok ⟨_, f :: _⟩ => run noCalls f [.ptr 1]
  | _ => none

-- The backward step at a written byte: `%p - 1` from `%p = 1` is address 0,
-- which the body wrote before the read, so the run returns 42.  This is a
-- definedness control — a step that refused the negative index for its sign
-- would make the run `ub` here, so the guard fails if that refusal returns.
#guard returnsValue (gepBackRun "-1") (.int 32 (BitVec.ofNat 32 42))

-- The defect a negative index can still be is a displacement larger than the
-- base: `%p - 2` would leave the address space below zero and the step is
-- refused.  The byte it would name — address 0 — is written above, so a step
-- that admitted the case by saturating the subtraction would read 42 here
-- rather than reach `ub`.
#guard gepBackRun "-2" = some .ub

-- The step's facts, restated from `LeanLLVM.Semantics`: the forward accepting
-- case with the element-type scaling, the `i8` case where the scaling is the
-- byte count the earlier model computed, the backward accepting case, the
-- displacement past the base that is refused, the refusal of each other operand
-- shape, and the memory it leaves alone.  A `#guard` above observes the step on
-- values this file chose; these are the statements a later proof composes with,
-- and each is pinned below to the standard axioms.
example {calls : Calls} {s : State} {d : String} {elemTy : Ty} {base off : Operand}
    {a w : Nat} {n : BitVec w} (hb : evalOperand s base = some (.ptr a))
    (ho : evalOperand s off = some (.int w n)) (hpos : (n.signExtend 64).toNat < 2 ^ 63) :
    evalInstr calls s (.gep d elemTy base off) =
      some (s.bind d (.ptr (a + (n.signExtend 64).toNat * elemTy.sizeBytes))) :=
  evalInstr_gep hb ho hpos

example {calls : Calls} {s : State} {d : String} {base off : Operand}
    {a w : Nat} {n : BitVec w} (hb : evalOperand s base = some (.ptr a))
    (ho : evalOperand s off = some (.int w n)) (hpos : (n.signExtend 64).toNat < 2 ^ 63) :
    evalInstr calls s (.gep d (.int 8) base off) =
      some (s.bind d (.ptr (a + (n.signExtend 64).toNat))) :=
  evalInstr_gep_i8 hb ho hpos

example {calls : Calls} {s : State} {d : String} {elemTy : Ty} {base off : Operand}
    {a w : Nat} {n : BitVec w} (hb : evalOperand s base = some (.ptr a))
    (ho : evalOperand s off = some (.int w n))
    (hneg : ¬ (n.signExtend 64).toNat < 2 ^ 63)
    (hk : (2 ^ 64 - (n.signExtend 64).toNat) * elemTy.sizeBytes ≤ a) :
    evalInstr calls s (.gep d elemTy base off) =
      some (s.bind d (.ptr (a - (2 ^ 64 - (n.signExtend 64).toNat) * elemTy.sizeBytes))) :=
  evalInstr_gep_back hb ho hneg hk

example {calls : Calls} {s : State} {d : String} {elemTy : Ty} {base off : Operand}
    {a w : Nat} {n : BitVec w} (hb : evalOperand s base = some (.ptr a))
    (ho : evalOperand s off = some (.int w n))
    (hneg : ¬ (n.signExtend 64).toNat < 2 ^ 63)
    (hunder : a < (2 ^ 64 - (n.signExtend 64).toNat) * elemTy.sizeBytes) :
    evalInstr calls s (.gep d elemTy base off) = none :=
  evalInstr_gep_negative hb ho hneg hunder

example {calls : Calls} {s : State} {d : String} {elemTy : Ty} {base off : Operand}
    {v : Value} (hb : evalOperand s base = some v) (hv : ∀ a, v ≠ .ptr a) :
    evalInstr calls s (.gep d elemTy base off) = none :=
  evalInstr_gep_none_of_base hb hv

example {calls : Calls} {s : State} {d : String} {elemTy : Ty} {base off : Operand}
    {a : Nat} (hb : evalOperand s base = some (.ptr a)) {v : Value}
    (ho : evalOperand s off = some v) (hv : ∀ w n, v ≠ .int w n) :
    evalInstr calls s (.gep d elemTy base off) = none :=
  evalInstr_gep_none_of_off hb ho hv

example {calls : Calls} {s : State} {d : String} {elemTy : Ty} {base off : Operand}
    (h : evalOperand s base = none ∨ evalOperand s off = none) :
    evalInstr calls s (.gep d elemTy base off) = none :=
  evalInstr_gep_none_of_unbound h

example {calls : Calls} {s s' : State} {d : String} {elemTy : Ty} {base off : Operand}
    (h : evalInstr calls s (.gep d elemTy base off) = some s') : s'.mem = s.mem :=
  evalInstr_gep_mem h

/-- info: 'LeanLLVM.evalInstr_gep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep

/-- info: 'LeanLLVM.evalInstr_gep_i8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep_i8

/-- info: 'LeanLLVM.evalInstr_gep_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep_back

/-- info: 'LeanLLVM.evalInstr_gep_negative' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep_negative

/-- info: 'LeanLLVM.evalInstr_gep_none_of_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep_none_of_base

/-- info: 'LeanLLVM.evalInstr_gep_none_of_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep_none_of_off

/-- info: 'LeanLLVM.evalInstr_gep_none_of_unbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep_none_of_unbound

/-- info: 'LeanLLVM.evalInstr_gep_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_gep_mem

-- The lane access facts, restated and pinned.  A lane read inside the range
-- binds that lane; an index at or past the lane count is undefined behaviour,
-- which is the model's reading of LLVM's poison; and a lane write inside the
-- range binds the vector with that lane replaced.  The pair is what makes the
-- range rule a statement rather than a comment: the same instruction returns the
-- lane at a valid index and `none` at `k ≥ n`.
example {calls : Calls} {s : State} {d : String} {n w : Nat} {v idx : Operand}
    {vv : Value} {lanes : List (BitVec w)} {wi : Nat} {k : BitVec wi} {x : BitVec w}
    (hv : evalOperand s v = some vv) (hl : vv.vecLanes n w = some lanes)
    (hi : evalOperand s idx = some (.int wi k)) (hx : lanes[k.toNat]? = some x) :
    evalInstr calls s (.extractelement d n w v idx) = some (s.bind d (.int w x)) :=
  evalInstr_extractelement hv hl hi hx

example {calls : Calls} {s : State} {d : String} {n w : Nat} {v idx : Operand}
    {vv : Value} {lanes : List (BitVec w)} {wi : Nat} {k : BitVec wi}
    (hv : evalOperand s v = some vv) (hl : vv.vecLanes n w = some lanes)
    (hi : evalOperand s idx = some (.int wi k)) (hge : lanes.length ≤ k.toNat) :
    evalInstr calls s (.extractelement d n w v idx) = none :=
  evalInstr_extractelement_out_of_range hv hl hi hge

example {calls : Calls} {s : State} {d : String} {n w : Nat} {v elt idx : Operand}
    {vv ev : Value} {lanes : List (BitVec w)} {wi x : Nat} {k : BitVec wi}
    (hv : evalOperand s v = some vv) (hl : vv.vecLanes n w = some lanes)
    (he : evalOperand s elt = some ev) (hx : ev.intToNat w = some x)
    (hi : evalOperand s idx = some (.int wi k)) (hk : k.toNat < lanes.length) :
    evalInstr calls s (.insertelement d n w v elt idx) =
      some (s.bind d (.vec n w (lanes.set k.toNat (BitVec.ofNat w x)))) :=
  evalInstr_insertelement hv hl he hx hi hk

example {calls : Calls} {s : State} {d : String} {n w : Nat} {v elt idx : Operand}
    {vv ev : Value} {lanes : List (BitVec w)} {wi x : Nat} {k : BitVec wi}
    (hv : evalOperand s v = some vv) (hl : vv.vecLanes n w = some lanes)
    (he : evalOperand s elt = some ev) (hx : ev.intToNat w = some x)
    (hi : evalOperand s idx = some (.int wi k)) (hge : lanes.length ≤ k.toNat) :
    evalInstr calls s (.insertelement d n w v elt idx) = none :=
  evalInstr_insertelement_out_of_range hv hl he hx hi hge

example {α : Type} {l : List α} {i : Nat} (h : l.length ≤ i) : l[i]? = none :=
  laneList_getElem?_eq_none h

/-- info: 'LeanLLVM.evalInstr_extractelement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_extractelement

/-- info: 'LeanLLVM.evalInstr_extractelement_out_of_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_extractelement_out_of_range

/-- info: 'LeanLLVM.evalInstr_insertelement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_insertelement

/-- info: 'LeanLLVM.evalInstr_insertelement_out_of_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_insertelement_out_of_range

-- A vector literal with a `poison` lane is the per-lane form, so the lane's
-- position is in the AST.  The two spellings below are the poison-lane literal
-- and the same literal with poison in another lane: they differ, so a reader that
-- dropped the poison lane or read it as zero is not the same AST.
#guard
  match parseModule "define i64 @pl() {
entry:
  %v = insertelement <2 x i64> <i64 poison, i64 0>, i64 7, i32 0
  ret i64 0
}
" with
  | .ok ⟨_, f :: _⟩ =>
      (f.blocks.map (·.instrs)).head? =
        some [.insertelement "%v" 2 64
          (.imm (.vectorPoison 64 [none, some 0])) (.imm (.int 64 7)) (.imm (.int 32 0))]
  | _ => false

/-- A lane write over the sole poison lane gives the fully defined vector, lane
`k` from the element and the other lanes from the literal. -/
example {calls : Calls} {s : State} {d : String} {n w : Nat}
    {lanes : List (Option (BitVec w))} {elt idx : Operand} {ev : Value}
    {wi x : Nat} {k : BitVec wi}
    (he : evalOperand s elt = some ev) (hx : ev.intToNat w = some x)
    (hi : evalOperand s idx = some (.int wi k))
    (hk : lanes[k.toNat]? = some none) (hlen : lanes.length = n)
    (hall : (lanes.set k.toNat (some (BitVec.ofNat w x))).all
      (fun l => l.isSome) = true) :
    evalInstr calls s
        (.insertelement d n w (.imm (.vectorPoison w lanes)) elt idx) =
      some (s.bind d (.vec n w
        ((lanes.map (fun l => l.getD 0)).set k.toNat (BitVec.ofNat w x)))) :=
  evalInstr_insertelement_poison_lane he hx hi hk hlen hall

/-- A write that leaves a poison lane uncovered is `ub`, the pair's other side. -/
example {calls : Calls} {s : State} {d : String} {n w : Nat}
    {lanes : List (Option (BitVec w))} {elt idx : Operand} {ev : Value}
    {wi x : Nat} {k : BitVec wi}
    (he : evalOperand s elt = some ev) (hx : ev.intToNat w = some x)
    (hi : evalOperand s idx = some (.int wi k))
    (hk : lanes[k.toNat]? = some none) (hlen : lanes.length = n)
    (hall : (lanes.set k.toNat (some (BitVec.ofNat w x))).all
      (fun l => l.isSome) = false) :
    evalInstr calls s
        (.insertelement d n w (.imm (.vectorPoison w lanes)) elt idx) = none :=
  evalInstr_insertelement_poison_lane_survives he hx hi hk hlen hall

/-- A read of a literal carrying a poison lane is `ub`: there is no value to read. -/
example {calls : Calls} {s : State} {d : String} {n w : Nat}
    {lanes : List (Option (BitVec w))} {idx : Operand} :
    evalInstr calls s (.extractelement d n w (.imm (.vectorPoison w lanes)) idx) =
      none :=
  evalInstr_extractelement_poison_lane

/-- info: 'LeanLLVM.evalInstr_insertelement_poison_lane' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_insertelement_poison_lane

/-- info: 'LeanLLVM.evalInstr_insertelement_poison_lane_survives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_insertelement_poison_lane_survives

/-- info: 'LeanLLVM.evalInstr_extractelement_poison_lane' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_extractelement_poison_lane

/-- info: 'LeanLLVM.laneList_getElem?_eq_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.laneList_getElem?_eq_none

-- The readback lemma the byte walk rests on, restated: a range the body read
-- supplies each of its bytes at the offset the body asks for.
example {m : Mem} {addr n : Nat} {bs : List UInt8}
    (h : readBytes m addr n = some bs) {k : Nat} (hk : k < n) :
    readByte m (addr + k) = some (bs.getD k 0) :=
  readByte_of_readBytes h hk

/-- info: 'LeanLLVM.readByte_of_readBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.readByte_of_readBytes

/-! ### `phi`

The instruction's text, its selection, and the non-interference theorem that
says adding it changes no existing run.  The pins are the load-bearing ones: a
`phi`-free program's outcome is the same whatever predecessor its starting state
carries.  The round trip is the parser/printer half.
-/

/-- A loop whose `phi` takes a different value on entry than on the back-edge,
printed in the canonical form. -/
def phiSample : String :=
"define i32 @loop() {
entry:
  br label %head
head:
  %i = phi i32 [ 0, %entry ], [ %j, %body ]
  %c = icmp ult i32 %i, 3
  br i1 %c, label %body, label %exit
body:
  %j = add i32 %i, 1
  br label %head
exit:
  ret i32 %i
}
"

#guard
  match parseModule phiSample with
  | .ok m => parseModule (Module.render m) = .ok m
  | .error _ => false

-- The instruction reaches the AST with its type and its two labelled entries in
-- order, so a printer or parser that dropped either would fail here.
#guard
  match parseModule phiSample with
  | .ok ⟨_, f :: _⟩ =>
      match f.findBlock "head" with
      | some b =>
          b.instrs.head? = some (.phi "%i" (.int 32)
            [("entry", .imm (.int 32 0)), ("body", .reg "%j")])
      | none => false
  | _ => false

-- Running it returns 3, which is the answer only edge timing produces: the
-- entry value is 0 and the loop needs three back-edges.
#guard
  match parseModule phiSample with
  | .ok ⟨_, f :: _⟩ => run noCalls f [] = some (.ret (some (.int 32 3)) [])
  | _ => false

/-- Non-interference, restated: a `phi`-free function's run is the same from a
state and from that state with any predecessor whatever.  The statement is
spelled out here so a narrowing of the theorem fails this file. -/
example (f : Function) (hf : f.phiFree = true) (n : Nat) (s : State)
    (q : Option String) :
    runFuel noCalls n f (s.setPre q) = runFuel noCalls n f s :=
  runFuel_setPre hf n s q

/-- The same fact between two states that agree on every field but the
predecessor. -/
example (f : Function) (hf : f.phiFree = true) {s t : State}
    (h : s.SameExceptPre t) (n : Nat) :
    runFuel noCalls n f s = runFuel noCalls n f t :=
  runFuel_sameExceptPre hf h n

/-- And at the initial state, which is the claim that existing runs — the ones
recorded before `phi` existed — are unchanged. -/
example (f : Function) (hf : f.phiFree = true) (n : Nat) (args : List Value)
    (q : Option String) :
    runFuel noCalls n f ((initState f args).setPre q) =
      runFuel noCalls n f (initState f args) :=
  runFuel_init_setPre hf n args q

/-- info: 'LeanLLVM.runFuel_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.runFuel_setPre

/-- info: 'LeanLLVM.runFuel_sameExceptPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.runFuel_sameExceptPre

/-- info: 'LeanLLVM.runFuel_init_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.runFuel_init_setPre

/-- info: 'LeanLLVM.evalInstr_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_phi

/-- info: 'LeanLLVM.evalInstr_phi_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_phi_missing

/-- info: 'LeanLLVM.evalInstr_phi_no_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_phi_no_pred

/-- info: 'LeanLLVM.step_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.step_setPre

/-! The rest of the chain, pinned.

`runFuel_init_setPre` is the claim; these are the lemmas it is built from, and
`AGENTS.md` asks for a footprint pin on every theorem that carries a soundness
claim.  The helpers the chain uses (`evalOperand_setPre`, `evalOperands_setPre`,
`storeValue_setPre`) and the `phi` facts the proof layers consume are here too, so
a widening — a `Classical.choice` arriving through a rewrite, or a statement
narrowed to a special case — changes this file rather than passing unnoticed.
-/

/-- info: 'LeanLLVM.evalInstr_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_setPre

/-- info: 'LeanLLVM.denoteCode_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.denoteCode_setPre

/-- info: 'LeanLLVM.execTerm_setPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.execTerm_setPre

/-- info: 'LeanLLVM.step_sameExceptPre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.step_sameExceptPre

/-- info: 'LeanLLVM.evalInstr_pre_of_not_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_pre_of_not_phi

/-- info: 'LeanLLVM.evalOperand_setPre' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.evalOperand_setPre

/-- info: 'LeanLLVM.evalOperands_setPre' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.evalOperands_setPre

/-- info: 'LeanLLVM.storeValue_setPre' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.storeValue_setPre

/-- info: 'LeanLLVM.evalInstr_phi_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_phi_mem

/-- info: 'LeanLLVM.evalInstr_phi_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_phi_env

/-- info: 'LeanLLVM.phiIncoming_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.phiIncoming_map

/-! The chain's statements, spelled out.

Each `example` restates a member of the non-interference chain in full and
discharges it by the theorem, so a narrowed statement — an extra hypothesis, a
special case in place of the general one — fails here rather than at a consumer.
-/

example {calls : Calls} (i : Instr) (hi : i.isPhi = false) (s : State)
    (p : Option String) :
    evalInstr calls (s.setPre p) i = (evalInstr calls s i).map (·.setPre p) :=
  evalInstr_setPre i hi s p

example (calls : Calls) (is : List Instr) (h : ∀ i ∈ is, i.isPhi = false)
    (s : State) (p : Option String) :
    denoteCode calls is (s.setPre p) = (denoteCode calls is s).map (·.setPre p) :=
  denoteCode_setPre calls is h s p

example (s : State) (p : Option String) (t : Term) :
    execTerm (s.setPre p) t = (execTerm s t).setPre p :=
  execTerm_setPre s p t

example {calls : Calls} {f : Function} (hf : f.phiFree = true) (s : State)
    (p : Option String) :
    step calls f (s.setPre p) = (step calls f s).setPre p :=
  step_setPre hf s p

example {calls : Calls} {f : Function} (hf : f.phiFree = true) {s t : State}
    (h : s.SameExceptPre t) :
    Ctrl.SameExceptPre (step calls f s) (step calls f t) :=
  step_sameExceptPre hf h

/-! The supporting lemmas, pinned.  Each is a step the chain or the parser's
checks rest on; none is left unpinned, including the `rfl` conveniences, so a
proof that starts to depend on a choice axiom shows up here. -/

/-- info: 'LeanLLVM.Function.phiFree_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Function.phiFree_block

/-- info: 'LeanLLVM.findBlockList_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.findBlockList_mem

/-- info: 'LeanLLVM.Ctrl.sameExceptPre_setPre' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Ctrl.sameExceptPre_setPre

/-- info: 'LeanLLVM.State.setPre_eq_of_sameExceptPre' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.setPre_eq_of_sameExceptPre

/-- info: 'LeanLLVM.State.sameExceptPre_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.sameExceptPre_refl

/-- info: 'LeanLLVM.State.bind_setPre' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.bind_setPre

/-- info: 'LeanLLVM.evalInstr_phi_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_phi_subst

/-- info: 'LeanLLVM.State.setPre_pc' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.setPre_pc

/-- info: 'LeanLLVM.State.setPre_env' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.setPre_env

/-- info: 'LeanLLVM.State.setPre_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.setPre_mem

/-- info: 'LeanLLVM.State.setPre_next' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.setPre_next

/-- info: 'LeanLLVM.State.setPre_self' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.State.setPre_self

/-! ### Surfaces the parser accepts and drops

Four pieces of LLVM's text that the model does not represent: the `tail` marker on
a call, a function header's linkage and calling convention (on a definition or a
declaration), the `samesign` flag on an integer comparison, and a call written
without a destination register.  Each is checked the same way — the construct
parses to the AST the same program without it parses to, and the program runs to
the same answer.  The first half fails a parser that dropped something else or
kept the token in a field; the second fails a semantics that gave the construct a
meaning.  The reason each is droppable is with the parser, at the point of the
decision.
-/

/-- The function a module defines, when it parses and defines exactly one.  A
failed parse or another arity is `none`, and every check below makes `none` fail:
a `Function` placeholder would let two failed parses compare equal and prove
nothing. -/
def onlyFunction (src : String) : Option Function :=
  match parseModule src with
  | .ok ⟨_, [f]⟩ => some f
  | _ => none

/-- Whether two texts parse to one function each and to the same function.  A
failed parse on either side is `false`, never an equality of placeholders. -/
def sameFunction (a b : String) : Bool :=
  match onlyFunction a, onlyFunction b with
  | some f, some g => f = g
  | _, _ => false

/-- Whether `src` is refused with a message naming every token. -/
def refusedWith (src : String) (tokens : List String) : Bool :=
  match parseModule src with
  | .error e => tokens.all (mentions e)
  | .ok _ => false

/-- A call's prefix: a calling convention and call-site return attributes are
read and dropped before the return type. -/
def callPrefixSrc (pre : String) : String :=
"declare i32 @g(i32)

define void @f() {
entry:
  %r = call " ++ pre ++ "i32 @g(i32 1)
  ret void
}
"

#guard sameFunction (callPrefixSrc "fastcc ") (callPrefixSrc "")
#guard sameFunction (callPrefixSrc "range(i64 0, 65) ") (callPrefixSrc "")
#guard refusedWith (callPrefixSrc "cc 10 ") ["calling convention", "cc <n>"]

/-- The integer a run returns, or `none` for `ub` and for an unfinished run. -/
def intOut (o : Option Outcome) : Option Nat :=
  match o with
  | some (.ret (some (.int _ v)) _) => some v.toNat
  | _ => none

/-- The outcome of a run, when `src` parses to one function: a failed parse is
`none` and an outcome is `some o`, so a check cannot mistake one for the other. -/
def runOf (calls : Calls) (src : String) (args : List Value) : Option (Option Outcome) :=
  (onlyFunction src).map fun f => run calls f args

/-- The integer a run returns, at the same two levels: `some (some n)` is the
answer, `some none` is `ub` or an unfinished run, and `none` is a failed parse. -/
def intOf (calls : Calls) (src : String) (args : List Value) : Option (Option Nat) :=
  (runOf calls src args).map intOut

/-- A call with and without the `tail` marker. -/
def tailSrc (marker : String) : String :=
"define i32 @tailer(i32 %x) {
entry:
  %y = " ++ marker ++ "call i32 @g(i32 %x)
  ret i32 %y
}
"

/-- `@g` adds one and leaves the caller's memory and allocator alone. -/
def plusOneCalls : Calls := fun callee args mem next =>
  if callee = "g" then
    match args with
    | [.int 32 v] => some { ret := .int 32 (v + 1), mem := mem, next := next }
    | _ => none
  else none

-- The marker is dropped: both texts parse to one function.
#guard sameFunction (tailSrc "tail ") (tailSrc "")

-- And the call still does what it did: the environment answers, and the answer is
-- the one the plain call gives (the ASTs are equal above, so one run decides both).
#guard runOf plusOneCalls (tailSrc "tail ") [.int 32 (BitVec.ofNat 32 41)] =
  some (some (.ret (some (.int 32 (BitVec.ofNat 32 42))) []))

/-- A definition with and without header surface in front of its return type. -/
def headerSrc (surface : String) : String :=
"define " ++ surface ++ "i32 @header(i32 %x) {
entry:
  %y = add i32 %x, 1
  ret i32 %y
}
"

-- Linkage, a calling convention, a preemption or visibility specifier and a
-- numbered calling convention are dropped, alone and together.
#guard sameFunction (headerSrc "internal ") (headerSrc "")
#guard sameFunction (headerSrc "internal fastcc ") (headerSrc "")
#guard sameFunction (headerSrc "dso_local hidden cc 10 ") (headerSrc "")
#guard sameFunction (headerSrc "private dso_preemptable dllimport coldcc ") (headerSrc "")

-- The target-specific calling conventions are the same kind of token as `fastcc`:
-- each is a calling convention, and none is modelled, so each is dropped rather
-- than reported as a property of the returned value.
#guard sameFunction (headerSrc "x86_stdcallcc ") (headerSrc "")
#guard sameFunction (headerSrc "win64cc ") (headerSrc "")
#guard sameFunction (headerSrc "x86_fastcallcc ") (headerSrc "")
#guard sameFunction (headerSrc "aarch64_vector_pcs ") (headerSrc "")
#guard sameFunction (headerSrc "aarch64_sve_vector_pcs ") (headerSrc "")
#guard sameFunction (headerSrc "arm_aapcs_vfpcc ") (headerSrc "")
#guard sameFunction (headerSrc "cxx_fast_tlscc ") (headerSrc "")
#guard sameFunction (headerSrc "amdgpu_kernel ") (headerSrc "")
-- And in the position clang writes them, mixed with linkage and visibility.
#guard sameFunction (headerSrc "internal win64cc dso_local hidden ") (headerSrc "")

-- The body is the body: the run is the same answer.
#guard runOf noCalls (headerSrc "internal fastcc ") [.int 32 (BitVec.ofNat 32 1)] =
  some (some (.ret (some (.int 32 (BitVec.ofNat 32 2))) []))

/-- A module whose one function calls `@f`, with header surface on `@f`'s
declaration: `Decl` carries the symbol, its return type and its parameter
types, so linkage, visibility and a calling convention leave no field behind. -/
def declSurfaceSrc (surface : String) : String :=
"declare " ++ surface ++ "i64 @f(i64)

define i64 @caller(i64 %arg) {
entry:
  %r = call i64 @f(i64 %arg)
  ret i64 %r
}
"

-- The declaration's header is the same: both texts parse to one module, the
-- declaration included.
#guard
  match parseModule (declSurfaceSrc "internal dso_local hidden fastcc "),
        parseModule (declSurfaceSrc "") with
  | .ok a, .ok b => a = b
  | _, _ => false

-- And the caller's run is the same answer, with `plusOneEnv` answering `@f`:
-- `41 + 1` returns, so the pin cannot pass on two `ub`s.
#guard
  runOf plusOneEnv (declSurfaceSrc "internal dso_local hidden fastcc ")
      [.int 64 (BitVec.ofNat 64 41)] =
    some (some (.ret (some (.int 64 (BitVec.ofNat 64 42))) []))

-- The boundary is where the return attributes end: a definition's return
-- attribute the reader has a shape rule for is dropped, and a token in that
-- position it has no rule for is refused by name.
#guard refusedWith (headerSrc "cold ") ["cold", "return attribute"]

/-- An integer comparison with and without the `samesign` flag. -/
def samesignSrc (flag : String) : String :=
"define i32 @cmp(i32 %x) {
entry:
  %c = icmp " ++ flag ++ "ugt i32 %x, 5
  br i1 %c, label %big, label %small
big:
  ret i32 1
small:
  ret i32 0
}
"

-- Dropped: the flag leaves no field behind, so both texts parse to one function.
#guard sameFunction (samesignSrc "samesign ") (samesignSrc "")

-- The comparison still decides, both ways: `6 > 5` and `3 > 5`.
#guard runOf noCalls (samesignSrc "samesign ") [.int 32 (BitVec.ofNat 32 6)] =
  some (some (.ret (some (.int 32 (BitVec.ofNat 32 1))) []))
#guard runOf noCalls (samesignSrc "samesign ") [.int 32 (BitVec.ofNat 32 3)] =
  some (some (.ret (some (.int 32 (BitVec.ofNat 32 0))) []))

/-! ### The module header, return attributes, unlabelled entries and overflow flags

Four more pieces of LLVM's text the model has no field for, each checked the way
the four above are: the construct parses to the AST the same program without it
parses to, and the program runs to the same answer.  The module header is the one
place where "dropped" needs a second half: a named struct's `type` line is
dropped as text, but the byte extent its fields and the target data layout
determine is exactly what `Ty.struct` carries, so it is read, computed and
checked against a declared `Layout` where the caller gives one.  The reason each
is droppable — or must be read — is with the parser, at the point of the
decision.
-/

/-- A definition with and without a return attribute in front of its return type. -/
def returnAttrSrc (attr : String) : String :=
"define " ++ attr ++ "i32 @rether(i32 %x) {
entry:
  %y = add i32 %x, 1
  ret i32 %y
}
"

-- Read, checked for the shape its name requires, and dropped: every spelling
-- parses to the AST the attribute-free spelling does.
#guard sameFunction (returnAttrSrc "zeroext ") (returnAttrSrc "")
#guard sameFunction (returnAttrSrc "range(i32 0, 2) ") (returnAttrSrc "")
#guard sameFunction (returnAttrSrc "noalias nonnull noundef ") (returnAttrSrc "")
#guard sameFunction (returnAttrSrc "dereferenceable(8) ") (returnAttrSrc "")
#guard sameFunction (returnAttrSrc "inreg range(i32 -1, 2) ") (returnAttrSrc "")

-- And the run is the same answer: the attribute left nothing behind.
#guard runOf noCalls (returnAttrSrc "range(i32 0, 2) ") [.int 32 (BitVec.ofNat 32 41)] =
  some (some (.ret (some (.int 32 (BitVec.ofNat 32 42))) []))

-- The boundary: a return attribute whose argument the reader has no reading
-- for is refused by name, and so is a malformed one.
#guard refusedWith (returnAttrSrc "nofpclass(nan) ") ["nofpclass", "return attribute"]
#guard refusedWith (returnAttrSrc "cold ") ["cold", "return attribute"]
#guard refusedWith (returnAttrSrc "range(i32 1) ") ["range"]

/-- A definition's parameter, with the attributes in front of its name.  A
parameter attribute is a caller obligation, not a constraint on a result: the
reader drops the closed set whose violation the model already reads — `noundef`
is discharged by the value domain and by `evalOperand_ne_poison`, the ABI and
capture tokens are claims about the emitted body rather than caller obligations
— and refuses the obligations that change definedness, naming the obligation. -/
def paramAttrSrc (ty attrs : String) : String :=
"define i64 @paramattr(" ++ ty ++ " " ++ attrs ++ "%x) {
entry:
  ret i64 0
}
"

-- The dropped set leaves no field behind: every spelling parses to the AST the
-- attribute-free spelling does.
#guard sameFunction (paramAttrSrc "i64" "noundef ") (paramAttrSrc "i64" "")
#guard sameFunction (paramAttrSrc "i8" "signext inreg noundef ") (paramAttrSrc "i8" "")
#guard sameFunction (paramAttrSrc "i32" "zeroext ") (paramAttrSrc "i32" "")
#guard sameFunction (paramAttrSrc "ptr" "noundef readonly captures(none) ")
  (paramAttrSrc "ptr" "")
#guard sameFunction (paramAttrSrc "ptr" "writeonly nocapture nofree captures(address) ")
  (paramAttrSrc "ptr" "")
#guard sameFunction (paramAttrSrc "ptr" "readnone ") (paramAttrSrc "ptr" "")
#guard sameFunction (paramAttrSrc "i64" "returned ") (paramAttrSrc "i64" "")

-- And the run is the same answer: the attributes left nothing behind.
#guard runOf noCalls (paramAttrSrc "i64" "noundef ") [.int 64 (BitVec.ofNat 64 41)] =
  some (some (.ret (some (.int 64 (BitVec.ofNat 64 0))) []))

-- The boundary: a caller obligation that changes definedness is refused by name,
-- with the obligation stated, rather than dropped on a wider argument set.
#guard refusedWith (paramAttrSrc "ptr" "nonnull ") ["nonnull", "caller obligation"]
#guard refusedWith (paramAttrSrc "ptr" "align 8 ") ["align 8", "caller obligation"]
#guard refusedWith (paramAttrSrc "ptr" "dereferenceable(8) ")
  ["dereferenceable", "caller obligation"]
#guard refusedWith (paramAttrSrc "i64" "range(i64 0, 2) ") ["range", "caller obligation"]
#guard refusedWith (paramAttrSrc "ptr" "noalias ") ["noalias", "caller obligation"]

-- The shape checks and the unmodelled-ABI refusals: an unknown `captures`
-- argument, a hidden argument, and a token the reader does not know at all.
#guard refusedWith (paramAttrSrc "ptr" "captures(foo) ") ["captures(foo)"]
#guard refusedWith (paramAttrSrc "ptr" "sret ") ["sret", "not modelled"]
#guard refusedWith (paramAttrSrc "i64" "cold ") ["cold"]

/-- A function whose entry block carries no label, beside the same program with
the label the parser synthesizes written out. -/
def unlabelledEntrySrc : String :=
"define i32 @unlabelled(i32 %x) {
  %y = add i32 %x, 1
  ret i32 %y
}
"

def labelledEntrySrc (label : String) : String :=
"define i32 @unlabelled(i32 %x) {
" ++ label ++ ":
  %y = add i32 %x, 1
  ret i32 %y
}
"

-- The label is the smallest decimal the body's tokens do not use — here `0` — so
-- the unlabelled spelling parses to the AST the labelled one does.
#guard sameFunction unlabelledEntrySrc (labelledEntrySrc "0")

-- And it runs: the entry block is the entry block either way.
#guard runOf noCalls unlabelledEntrySrc [.int 32 (BitVec.ofNat 32 41)] =
  some (some (.ret (some (.int 32 (BitVec.ofNat 32 42))) []))

-- The entry is the only block that may stand unlabelled.
#guard refusedWith "define i32 @f(i32 %x) {
  %y = add i32 %x, 1
  ret i32 %y
  ret i32 %x
}" ["expected a block label"]

/-- An addition with and without an arithmetic overflow flag. -/
def overflowSrc (flag : String) : String :=
"define i32 @flags(i32 %x) {
entry:
  %y = add " ++ flag ++ "i32 %x, 1
  ret i32 %y
}
"

-- Dropped: no field carries the flag, so every spelling parses to one function.
#guard sameFunction (overflowSrc "nuw ") (overflowSrc "")
#guard sameFunction (overflowSrc "nsw ") (overflowSrc "")
#guard sameFunction (overflowSrc "nuw nsw ") (overflowSrc "")
#guard sameFunction (overflowSrc "nsw nuw ") (overflowSrc "")

#guard runOf noCalls (overflowSrc "nuw nsw ") [.int 32 (BitVec.ofNat 32 41)] =
  some (some (.ret (some (.int 32 (BitVec.ofNat 32 42))) []))

-- The flags belong to the four operations that take them and to no others: a
-- flag on `udiv`, and the `nusw` spelling, are still refused by name.
#guard refusedWith "define i32 @division(i32 %x) {
entry:
  %y = udiv nuw i32 %x, 2
  ret i32 %y
}
" ["nuw", "unsupported type"]

#guard refusedWith (overflowSrc "nusw ") ["nusw"]

/-- A `getelementptr` with and without the `nuw` modifier. -/
def gepFlagSrc (flag : String) : String :=
"define ptr @gepflags(ptr %p) {
entry:
  %q = getelementptr " ++ flag ++ "i8, ptr %p, i64 4
  ret ptr %q
}
"

#guard sameFunction (gepFlagSrc "inbounds nuw ") (gepFlagSrc "inbounds ")

-- `nusw` is the signed-wrap flag, and the model's address arithmetic is
-- unsigned; it stays refused by name.
#guard refusedWith (gepFlagSrc "nusw ") ["nusw", "getelementptr"]

/-- The header a production emission carries, around one definition: the source
name, the target, a global, an attribute group and a metadata node. -/
def moduleHeaderSrc : String :=
"source_filename = \"kernel/json/stage2.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [5 x i8] c\"true\\00\", align 1
attributes #0 = { nounwind }
!0 = !{i32 1}

"

/-- The two named struct definitions, the first naming the second before it is
defined: the header pass resolves forward references. -/
def structDefsSrc : String :=
"%struct.Stk = type { %struct.StkBn, %struct.StkBn, i64, i32 }
%struct.StkBn = type { [96 x i64], i32 }
"

def structBodySrc : String :=
"define i64 @hdr(ptr %p) {
entry:
  %v = alloca %struct.Stk, align 8
  %w = alloca %struct.StkBn, align 8
  ret i64 0
}
"

-- The non-type header is dropped: the same module as the text without it.
#guard parseModule (moduleHeaderSrc ++ structDefsSrc ++ structBodySrc) =
  parseModule (structDefsSrc ++ structBodySrc)

-- The type definitions are read rather than dropped: the module parses to what
-- the declared-layout spelling of the same function parses to.
#guard parseModule (structDefsSrc ++ structBodySrc) =
  parseModuleWith [("Stk", 1568), ("StkBn", 776)] structBodySrc

-- And the extents are the target's — fields on their allocated sizes, the
-- struct rounded to its largest field alignment.
#guard
  match parseModule (structDefsSrc ++ structBodySrc) with
  | .ok ⟨_, f :: _⟩ =>
      match f.blocks with
      | [b] => decide (b.instrs =
          [.alloca "%v" (.struct "Stk" 1568) 8,
           .alloca "%w" (.struct "StkBn" 776) 8])
      | _ => false
  | _ => false

-- Where a declared layout and the module disagree, the text is refused by name
-- rather than one side silently winning.
#guard
  match parseModuleWith [("Stk", 1)] (structDefsSrc ++ structBodySrc) with
  | .error e => mentions e "Stk" && mentions e "1"
  | .ok _ => false

-- The header rule is a shape rule: a line the parser has no reading for is still
-- refused, and so is a header construct whose shape is wrong.
#guard refusedWith "source_filename = stage2.c\n" ["source_filename"]

#guard refusedWith "module asm \"nop\"\n" ["module asm"]

#guard refusedWith "%struct.Bad = type { i32 }\nfoo = type i32\n" ["expected a module declaration"]

#guard refusedWith "%struct.Cycle = type { %struct.Cycle }\n" ["contains itself"]

#guard refusedWith "target datalayout = \"e-v33:33\"\n" ["v33:33"]

#guard refusedWith "attributes #0 = { nounwind\n" ["attribute group"]

/-! ### Pointer comparison

A pointer is compared by its address.  The two programs below make the failure
mode a naive reading would have: comparing integer *values* rather than
addresses, or a signed 64-bit order rather than an unsigned one. -/

/-- Two different objects at the same offset: `%pa` and `%pb` both add zero to
the address of a distinct `i32`, so only their addresses distinguish them. -/
def ptrCmpSrc (pred : String) : String :=
"define i1 @pcmp() {
entry:
  %a = alloca i32
  %b = alloca i32
  %pa = getelementptr inbounds i32, ptr %a, i64 0
  %pb = getelementptr inbounds i32, ptr %b, i64 0
  %c = icmp " ++ pred ++ " ptr %pa, %pb
  ret i1 %c
}
"

-- Different objects compare unequal even at equal offsets, and equality says
-- they are not equal.
#guard intOf noCalls (ptrCmpSrc "ne") [] = some (some 1)
#guard intOf noCalls (ptrCmpSrc "eq") [] = some (some 0)

-- The printer emits the pointer form and the parser reads it back: one function,
-- so no field of the written address comparison is lost.
#guard
  match onlyFunction (ptrCmpSrc "eq") with
  | some f => parseModule (Module.render ⟨[], [f]⟩) = .ok ⟨[], [f]⟩
  | none => false

-- The control: one pointer compares equal to itself.
def ptrSelfSrc (pred : String) : String :=
"define i1 @pself() {
entry:
  %a = alloca i32
  %c = icmp " ++ pred ++ " ptr %a, %a
  ret i1 %c
}
"

#guard intOf noCalls (ptrSelfSrc "eq") [] = some (some 1)
#guard intOf noCalls (ptrSelfSrc "ne") [] = some (some 0)

/-- `%hi` is `0x8000000000000004`: `%a` is the first `i32`, at address 1 (address
0 is `null`), `%b` is the second, at 5, and the index is the largest one the
`getelementptr` step admits. -/
def highPtrCmpSrc (pred : String) : String :=
"define i1 @hcmp() {
entry:
  %a = alloca i32
  %b = alloca i32
  %hi = getelementptr inbounds i8, ptr %b, i64 0x7FFFFFFFFFFFFFFF
  %c = icmp " ++ pred ++ " ptr %hi, %a
  ret i1 %c
}
"

-- An address at or above `2 ^ 63` is *above* a low one unsigned, and a signed
-- 64-bit order would put it below: `ugt` and `uge` are true, `ult` and `ule` are
-- false.  A signed reading of the same bit pattern would answer the other way.
#guard intOf noCalls (highPtrCmpSrc "ugt") [] = some (some 1)
#guard intOf noCalls (highPtrCmpSrc "uge") [] = some (some 1)
#guard intOf noCalls (highPtrCmpSrc "ult") [] = some (some 0)
#guard intOf noCalls (highPtrCmpSrc "ule") [] = some (some 0)

-- The ordered pair the other way round, so the answers above are the order and
-- not a constant.
def highPtrCmpRevSrc (pred : String) : String :=
"define i1 @hrev() {
entry:
  %a = alloca i32
  %b = alloca i32
  %hi = getelementptr inbounds i8, ptr %b, i64 0x7FFFFFFFFFFFFFFF
  %c = icmp " ++ pred ++ " ptr %a, %hi
  ret i1 %c
}
"

#guard intOf noCalls (highPtrCmpRevSrc "ugt") [] = some (some 0)
#guard intOf noCalls (highPtrCmpRevSrc "ult") [] = some (some 1)

-- A signed predicate over pointers is not LLVM-valid and is refused by name.
#guard refusedWith (ptrCmpSrc "slt") ["slt", "pointer", "signed order"]
#guard refusedWith (ptrCmpSrc "sge") ["sge", "pointer", "signed order"]

/-- A pointer comparison with one operand bound at an integer type, in the left
position and in the right.  The text parses as `icmp <pred> ptr ...`, so the
instruction's type is a pointer and the register's type disagrees with it. -/
def mixedPtrSrc (l r : String) : String :=
"define i1 @mixed(i32 %i) {
entry:
  %a = alloca i32
  %c = icmp eq ptr " ++ l ++ ", " ++ r ++ "
  ret i1 %c
}
"

#guard refusedWith (mixedPtrSrc "%i" "%a") ["left operand", "%i", "i32", "not comparable"]
#guard refusedWith (mixedPtrSrc "%a" "%i") ["right operand", "%i", "i32", "not comparable"]

-- The semantics' answer for a hand-built AST, where no register table exists:
-- an operand that is not a pointer is `none`, which `step` reads as `ub`.
def handBuiltMixedCmp : Function :=
  ⟨"hand", .int 1, [],
   [⟨"entry",
     [ .binop "%i" .add 32 (.imm (.int 32 1)) (.imm (.int 32 2)),
       .icmpPtr "%c" .eq (.reg "%i") (.reg "%i") ],
     .ret (.int 1) (some (.reg "%c"))⟩]⟩

#guard run noCalls handBuiltMixedCmp [] = some .ub

-- And a hand-built signed predicate over two real pointers is `ub` too: the
-- parser refuses the text, and `evalICmpPtr` refuses the predicate.
def handBuiltSignedCmp : Function :=
  ⟨"hand", .int 1, [],
   [⟨"entry",
     [ .alloca "%a" (.int 32) 0, .alloca "%b" (.int 32) 0,
       .icmpPtr "%c" .slt (.reg "%a") (.reg "%b") ],
     .ret (.int 1) (some (.reg "%c"))⟩]⟩

#guard run noCalls handBuiltSignedCmp [] = some .ub
#guard evalICmpPtr .slt 0 0 = none

/-- The unsigned order over addresses, restated: an address at or above `2 ^ 63`
is greater than a low one. -/
example : evalICmpPtr .ugt (2 ^ 63) 0 = some (1 : BitVec 1) :=
  evalICmpPtr_high_address_unsigned.1

/-- info: 'LeanLLVM.evalICmpPtr_high_address_unsigned' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.evalICmpPtr_high_address_unsigned

/-- A signed predicate over addresses is refused, restated. -/
example : evalICmpPtr .slt 5 7 = none :=
  evalICmpPtr_signed_none .slt (Or.inl rfl) 5 7

/-- info: 'LeanLLVM.evalICmpPtr_signed_none' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.evalICmpPtr_signed_none

/-- The accepting case of the instruction, restated: two pointer operands bind
the predicate's result on their addresses. -/
example {calls : Calls} {s : State} {d : String} {pr : IPred} {a b : Operand}
    {x y : Nat} {r : BitVec 1}
    (ha : evalOperand s a = some (.ptr x)) (hb : evalOperand s b = some (.ptr y))
    (hr : evalICmpPtr pr x y = some r) :
    evalInstr calls s (.icmpPtr d pr a b) = some (s.bind d (.int 1 r)) :=
  evalInstr_icmpPtr ha hb hr

/-- info: 'LeanLLVM.evalInstr_icmpPtr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_icmpPtr

/-- A pointer comparison writes no memory, restated. -/
example {calls : Calls} {s s' : State} {d : String} {pr : IPred} {a b : Operand}
    (h : evalInstr calls s (.icmpPtr d pr a b) = some s') : s'.mem = s.mem :=
  evalInstr_icmpPtr_mem h

/-- info: 'LeanLLVM.evalInstr_icmpPtr_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_icmpPtr_mem

/-- A pointer comparison binds exactly its destination, restated. -/
example {calls : Calls} {s s' : State} {d : String} {pr : IPred} {a b : Operand}
    (h : evalInstr calls s (.icmpPtr d pr a b) = some s') :
    ∃ v, s'.env = (d, v) :: s.env :=
  evalInstr_icmpPtr_env h

/-- info: 'LeanLLVM.evalInstr_icmpPtr_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_icmpPtr_env

/-- Two void calls in one function, the second written with `tail`.  Both bind
nothing, so the function defines no register at all. -/
def twoVoidSrc : String :=
"define void @two(i32 %x) {
entry:
  call void @sink(i32 %x)
  tail call void @sink(i32 %x)
  ret void
}
"

#guard
  match onlyFunction twoVoidSrc with
  | some f =>
      match f.blocks with
      | [b] => b.instrs =
          [ .callVoid "sink" [(.int 32, .reg "%x")],
            .callVoid "sink" [(.int 32, .reg "%x")] ]
      | _ => false
  | none => false

-- The two-call case is the one a destination sentinel would have refused as a
-- repeated definition: a void call has no destination, so `definedNames` is empty
-- however many of them the function makes.
#guard
  match onlyFunction twoVoidSrc with
  | some f => f.definedNames = []
  | none => false

#guard
  match onlyFunction twoVoidSrc with
  | some f => parseModule (Module.render ⟨[], [f]⟩) = .ok ⟨[], [f]⟩
  | none => false

/-- The callee of the state test: it writes `77` through the pointer it is given,
writes `111` at the caller's allocator cursor and `555` four bytes further on, and
hands the caller a cursor four bytes on — so it writes and it allocates. -/
def fittingCalls : Calls := fun callee args mem next =>
  if callee = "fit" then
    match args with
    | [.ptr a] =>
        some { ret := .int 32 0,
               mem := writeBytes (writeBytes (writeBytes mem a (natToBytes 77 4))
                 next (natToBytes 111 4)) (next + 4) (natToBytes 555 4),
               next := next + 4 }
    | _ => none
  else none

/-- A void call whose effect the caller then observes: through the pointer it
passed, and through the allocator cursor it resumes from. -/
def fitSrc : String :=
"define i32 @fitter(i32 %x) {
entry:
  %p = alloca i32
  store i32 %x, ptr %p
  call void @fit(ptr %p)
  %q = alloca i32
  %a = load i32, ptr %p
  %b = load i32, ptr %q
  %r = add i32 %a, %b
  ret i32 %r
}
"

-- 632 = 77 + 555 is the answer only when the call's memory *and* its allocator
-- cursor are adopted: a model that kept its own cursor would land the second
-- `alloca` on 111 and answer 188, and one that kept its own memory would leave
-- `%q` unreadable and the run `ub`.
#guard intOf fittingCalls fitSrc [.int 32 (BitVec.ofNat 32 0)] = some (some 632)

/-- The control: a callee that leaves the state alone. -/
def idleCalls : Calls := fun callee _ mem next =>
  if callee = "fit" then some { ret := .int 32 0, mem := mem, next := next } else none

-- With nothing written, the caller's second `alloca` lands on a byte no
-- instruction wrote, so the 632 above is the callee's state and not the caller's.
-- `some (some .ub)` also pins that the program parsed: a failed parse is `none`.
#guard runOf idleCalls fitSrc [.int 32 (BitVec.ofNat 32 0)] = some (some .ub)

/-- One body line in a function that returns `i32`. -/
def withLine (line : String) : String :=
"define i32 @line(i32 %x) {
entry:
  " ++ line ++ "
  ret i32 %x
}
"

-- A `void` call binds nothing, so a destination register is refused by name; a
-- call with no destination whose result is not `void` is refused too.
#guard refusedWith (withLine "%d = call void @sink()") ["void", "%d"]
#guard refusedWith (withLine "call i32 @g()") ["no destination", "i32"]

-- Their control: the void call with no destination parses.
#guard (onlyFunction (withLine "call void @sink()")).isSome

/-- A call with a written callee function type in front of its symbol. -/
def typedCallSrc (sig : String) : String :=
"define i32 @typed(i32 %x) {
entry:
  %r = call i32 " ++ sig ++ "@g(i32 %x)
  ret i32 %r
}
"

-- The written type leaves no field behind: the text with it parses to the same
-- function as the text without it, for a scalar and for a variadic signature.
#guard sameFunction (typedCallSrc "(i32) ") (typedCallSrc "")
#guard
  sameFunction
    (withLine "call void (ptr, i64, ptr, ...) @printf(ptr null, i64 0, ptr null)")
    (withLine "call void @printf(ptr null, i64 0, ptr null)")

-- And the call still runs: the environment answers by symbol, and the written
-- type changed none of the values it receives.
#guard intOf plusOneCalls (typedCallSrc "(i32) ") [.int 32 (BitVec.ofNat 32 41)] =
  some (some 42)

-- The printer has no field for the written type, so the canonical text omits it
-- and re-parses to the same instruction.
#guard
  match onlyFunction (typedCallSrc "(i32) ") with
  | some f => parseModule (Module.render ⟨[], [f]⟩) = .ok ⟨[], [f]⟩
  | none => false

-- The check is not vacuous: a written type that disagrees with the arguments is
-- refused, by argument position and with both types named.
#guard refusedWith (withLine "%d = call i32 (i64) @g(i32 1)")
  ["argument 1", "i64", "i32"]
-- The written return type is the type the destination is bound at, so the
-- function-level table already sees it.  The `phi` check reads that table: a
-- call at `i64` feeding a `phi i32` is refused by the same check that refuses
-- any other incoming-type disagreement.
def typedCallPhiSrc (ty : String) : String :=
"define " ++ ty ++ " @pcf() {
entry:
  %r = call " ++ ty ++ " (i32) @g(i32 1)
  br label %b
b:
  %p = phi " ++ ty ++ " [ %r, %entry ]
  ret " ++ ty ++ " %p
}
"

#guard (onlyFunction (typedCallPhiSrc "i32")).isSome

def typedCallPhiMismatch : String :=
"define i32 @pcf() {
entry:
  %r = call i64 (i32) @g(i32 1)
  br label %b
b:
  %p = phi i32 [ %r, %entry ]
  ret i32 %p
}
"

#guard refusedWith typedCallPhiMismatch ["phi %p", "i32", "i64"]

-- A variadic signature still constrains its fixed prefix.
#guard refusedWith (withLine "call void (ptr, ...) @printf()")
  ["writes 1 parameter", "passes 0 argument"]
#guard refusedWith (withLine "call void (ptr, ...) @printf(i32 1)")
  ["argument 1", "ptr", "i32"]
-- A `...` is only a suffix.
#guard refusedWith (withLine "call void (..., ptr) @printf(ptr null)")
  ["variadic", "last"]

/-- A void call whose argument list is written by the parameter. -/
def argsSrc (args : String) : String :=
"define i32 @argscanner(i32 %x) {
entry:
  call void @takesargs(" ++ args ++ ")
  ret i32 %x
}
"

-- The scanner reads to the `)` that closes the list and not the first `)`, and a
-- comma inside a nested group does not separate arguments: this is one call with
-- two arguments, the second a `splat`.
#guard
  match onlyFunction (argsSrc "i32 1, <4 x i32> splat (i32 7)") with
  | some f =>
      match f.blocks with
      | [b] => b.instrs = [ .callVoid "takesargs"
          [(.int 32, .imm (.int 32 1)), (.vec 4 (.int 32), .imm (.splat 4 32 7))] ]
      | _ => false
  | none => false

-- A `poison` argument is read, and the model gives it no value: the call is `ub`,
-- which is the conservative reading of a poison operand rather than a narrowing.
-- The same holds at a vector type, where the literal is not a lane list.
#guard runOf noCalls (argsSrc "i32 poison") [.int 32 (BitVec.ofNat 32 0)] = some (some .ub)
#guard runOf noCalls (argsSrc "<4 x i32> poison") [.int 32 (BitVec.ofNat 32 0)] =
  some (some .ub)

-- A literal vector argument is read at the type its position writes: the lane
-- list carries its lanes and the vector type supplies the count.  An argument
-- attribute is still refused by name, with the argument's position.
#guard
  match onlyFunction (argsSrc "i32 1, <4 x i32> <i32 1, i32 2, i32 3, i32 4>") with
  | some f =>
      match f.blocks with
      | [b] => b.instrs = [ .callVoid "takesargs"
          [(.int 32, .imm (.int 32 1)),
           (.vec 4 (.int 32), .imm (.vector 32 [1, 2, 3, 4]))] ]
      | _ => false
  | none => false
#guard
  match parseModule (argsSrc "i32 1, i32 range(i32 0, 65) %x"),
      parseModule (argsSrc "i32 1, i32 %x") with
  | .ok m, .ok n => m = n
  | _, _ => false

#guard
  match parseModule (argsSrc "i64 noundef range(i64 -4294967296, 4294967295) %n"),
      parseModule (argsSrc "i64 %n") with
  | .ok m, .ok n => m = n
  | _, _ => false

-- A `switch` dispatches on an integer register: the terminator keeps the written
-- type, the default label and the case list, and the run selects a case by
-- integer equality or falls through to the default.  The shape below is the
-- pinned walk's form, one case per line between `[` and `]`.
def switchSample : String :=
"define i32 @sw(i32 %x) {
entry:
  switch i32 %x, label %def [
    i32 1, label %one
    i32 2, label %two
  ]
one:
  ret i32 10
two:
  ret i32 20
def:
  ret i32 30
}
"

#guard
  match onlyFunction switchSample with
  | some f =>
      match f.blocks with
      | b :: _ =>
          b.term = .switch (.int 32) (.reg "%x") "def"
            [(.int 32 (BitVec.ofNat 32 1), "one"),
             (.int 32 (BitVec.ofNat 32 2), "two")]
      | [] => false
  | none => false

-- Selection, the second arm, and fallthrough to the default.
#guard intOf noCalls switchSample [.int 32 (BitVec.ofNat 32 1)] = some (some 10)
#guard intOf noCalls switchSample [.int 32 (BitVec.ofNat 32 2)] = some (some 20)
#guard intOf noCalls switchSample [.int 32 (BitVec.ofNat 32 3)] = some (some 30)

-- The printed switch re-parses to the same module.
#guard
  match parseModule switchSample with
  | .ok m => parseModule (Module.render m) = .ok m
  | .error _ => false

-- A switch on a non-integer, a case at another type, a repeated constant and a
-- poison case are each refused by name.
#guard refusedWith "define i32 @p(ptr %p) {
entry:
  switch ptr %p, label %d [
    ptr null, label %a
  ]
}
" ["integer type"]

#guard refusedWith "define i32 @p(i32 %x) {
entry:
  switch i32 %x, label %d [
    i8 1, label %a
  ]
}
" ["written i8", "switch type", "i32"]

#guard refusedWith "define i32 @p(i32 %x) {
entry:
  switch i32 %x, label %d [
    i32 1, label %a
    i32 1, label %b
  ]
}
" ["two cases", "constant 1", "%a", "%b"]

#guard refusedWith "define i32 @p(i32 %x) {
entry:
  switch i32 %x, label %d [
    i32 poison, label %a
  ]
}
" ["integer", "poison"]

-- The value dispatch of the pinned walk, verbatim: block 33's switch over the
-- loaded byte, with its seven arms.  Only the surrounding function is stubbed.
def pinnedSwitchSample : String :=
"define i32 @pinned(i8 %45) {
entry:
  switch i8 %45, label %234 [
    i8 123, label %46
    i8 91, label %46
    i8 125, label %78
    i8 93, label %78
    i8 44, label %113
    i8 58, label %129
    i8 34, label %142
  ]
}
"

#guard
  match onlyFunction pinnedSwitchSample with
  | some f =>
      match f.blocks with
      | b :: _ =>
          b.term = .switch (.int 8) (.reg "%45") "234"
            [(.int 8 (BitVec.ofNat 8 123), "46"),
             (.int 8 (BitVec.ofNat 8 91), "46"),
             (.int 8 (BitVec.ofNat 8 125), "78"),
             (.int 8 (BitVec.ofNat 8 93), "78"),
             (.int 8 (BitVec.ofNat 8 44), "113"),
             (.int 8 (BitVec.ofNat 8 58), "129"),
             (.int 8 (BitVec.ofNat 8 34), "142")]
      | [] => false
  | none => false

-- The pinned dispatch selects each written label; a selector of another width
-- is `ub` rather than a miss, matching `execTerm`'s width rule.
#guard
  match onlyFunction pinnedSwitchSample with
  | some f =>
      match f.blocks with
      | b :: _ =>
          (match execTerm ⟨[("%45", .int 8 91)], [], 0, "entry", none⟩ b.term with
           | .jump s' => s'.pc = "46"
           | _ => false) &&
          (match execTerm ⟨[("%45", .int 8 123)], [], 0, "entry", none⟩ b.term with
           | .jump s' => s'.pc = "46"
           | _ => false) &&
          (match execTerm ⟨[("%45", .int 8 7)], [], 0, "entry", none⟩ b.term with
           | .jump s' => s'.pc = "234"
           | _ => false) &&
          (match execTerm ⟨[("%45", .int 16 91)], [], 0, "entry", none⟩ b.term with
           | .ub => true
           | _ => false)
      | [] => false
  | none => false

-- The target list carries the default first and every case label, duplicates
-- included — the list `execTerm_switch_jump_targets` quantifies over.
#guard
  match onlyFunction pinnedSwitchSample with
  | some f =>
      match f.blocks with
      | b :: _ =>
          b.term.targets = ["234", "46", "46", "78", "78", "113", "129", "142"]
      | [] => false
  | none => false

-- A register selector bound at another width is refused with both widths.
#guard refusedWith "define i32 @p(i32 %x) {
entry:
  switch i8 %x, label %d [
    i8 1, label %a
  ]
d:
  ret i32 0
a:
  ret i32 1
}
" ["switch in block", "selects on", "i8", "i32"]

-- The pinned second definition's group is the location-less `memory(<effect>)`
-- form; the scan must classify it rather than refuse it.
#guard onlyFunction "define i32 @g() #0 {
entry:
  ret i32 0
}
attributes #0 = { nofree norecurse nounwind sspstrong memory(readwrite, inaccessiblemem: none) uwtable }
" ≠ none

-- A call-site attribute-group reference is resolved against the module's
-- `attributes` lines, and a definition's tail is read the same way.
def attrGroupSample : String :=
"define i32 @g(ptr noundef %x) #0 align 8 {
entry:
  %r = call i32 @f(ptr noundef nonnull readonly align 8 dereferenceable(16) %x) #0
  ret i32 %r
}
attributes #0 = { nounwind }
"

#guard onlyFunction attrGroupSample ≠ none

-- The call's argument keeps only its type and operand: the dropped pointer
-- attributes contribute no operand and no argument.
#guard
  match onlyFunction attrGroupSample with
  | some f =>
      match f.blocks with
      | b :: _ =>
          b.instrs = [ .call "%r" (.int 32) "f" [(.ptr, .reg "%x")] ]
      | [] => false
  | none => false

-- An undeclared group, a group that refers to another, and a `noreturn` member
-- are each refused by name.
#guard refusedWith "define i32 @g() #9 {
entry:
  ret i32 0
}
" ["attribute group", "#9"]

#guard refusedWith "define i32 @g() #0 {
entry:
  ret i32 0
}
attributes #0 = { #1 }
attributes #1 = { nounwind }
" ["nested", "#0"]

#guard refusedWith "define i32 @g() #0 {
entry:
  ret i32 0
}
attributes #0 = { noreturn }
" ["noreturn"]

-- `initializes((lo, hi))` on a definition parameter is a callee promise the model
-- drops, like `writeonly`; a malformed range is refused by name.
#guard
  match onlyFunction "define void @w(ptr noundef writeonly captures(none) initializes((0, 16)) %p) {
entry:
  ret void
}
" with
  | some f => f.params = [("%p", .ptr)]
  | none => false

#guard refusedWith "define void @w(ptr initializes((0)) %p) {
entry:
  ret void
}
" ["initializes", "ranges"]
#guard refusedWith "define i32 @lp(i1 %c) {
entry:
  br i1 %c, label %a, label %b, !tbaa !0
a:
  ret i32 1
b:
  ret i32 0
}
!0 = !{!0}
" ["!tbaa", "terminator"]

/-! ### Non-triviality witnesses for the switch ledger -/

-- L1: a switch on a literal dispatches to the written case label, and that
-- label is a member of the term's own target list.
example :
    execTerm ⟨[], [], 0, "entry", none⟩
      (.switch (.int 8) (.imm (.int 8 7)) "d" [(.int 8 7, "a")]) =
      .jump ⟨[], [], 0, "a", some "entry"⟩ := rfl

example :
    "a" ∈ (Term.switch (.int 8) (.imm (.int 8 7)) "d"
      [(.int 8 7, "a")]).targets := by
  simp [Term.targets]

-- L2: a switch is a jump, and a jump does not carry the predecessor into its
-- result, so `execTerm_setPre` holds on it.
example :
    execTerm ((⟨[], [], 0, "entry", none⟩ : State).setPre (some "p"))
      (.switch (.int 8) (.imm (.int 8 1)) "d" [(.int 8 1, "a")]) =
    (execTerm ⟨[], [], 0, "entry", none⟩
      (.switch (.int 8) (.imm (.int 8 1)) "d" [(.int 8 1, "a")])).setPre (some "p") := rfl

-- L3: a `ret` of a literal is a `ret`, and its value is not the marker.
example :
    step noCalls ⟨"f", .int 32, [],
        [⟨"entry", [], .ret (.int 32) (some (.imm (.int 32 1)))⟩]⟩
      ⟨[], [], 0, "entry", none⟩ =
      .ret (some (.int 32 1)) ⟨[], [], 0, "entry", none⟩ := rfl

example : (.int 32 1 : Value) ≠ .poison := by
  intro h
  cases h

-- L4: `execTerm_ret_mem` at a `ret .void none` keeps the state's memory.
example :
    (⟨[], [], 0, "entry", none⟩ : State).mem =
      (⟨[], [], 0, "entry", none⟩ : State).mem :=
  LeanLLVM.ITree.execTerm_ret_mem _ _ _ _
    (rfl : execTerm ⟨[], [], 0, "entry", none⟩ (.ret .void none) =
      .ret none ⟨[], [], 0, "entry", none⟩)

-- L5: the empty substitution embeds the environment vacuously and leaves the
-- term unchanged, so substitution preserves the switch's execution.
example :
    EnvEmbeds ([("%c", .int 8 1)] : Env) (fun _ => none) := by
  intro x c h
  cases h

example :
    execTerm ⟨[("%c", .int 8 1)], [], 0, "entry", none⟩
      (substTerm (fun _ => none)
        (.switch (.int 8) (.reg "%c") "d" [(.int 8 1, "a")])) =
    execTerm ⟨[("%c", .int 8 1)], [], 0, "entry", none⟩
      (.switch (.int 8) (.reg "%c") "d" [(.int 8 1, "a")]) := rfl

/-- info: 'LeanLLVM.execTerm_switch_jump_targets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.execTerm_switch_jump_targets

/-- info: 'LeanLLVM.step_ret_ne_poison' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.step_ret_ne_poison

/-- info: 'LeanLLVM.ITree.execTerm_ret_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.ITree.execTerm_ret_mem

/-- info: 'LeanLLVM.execTerm_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.execTerm_subst

/-- info: 'LeanLLVM.evalInstr_callVoid_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.evalInstr_callVoid_env
