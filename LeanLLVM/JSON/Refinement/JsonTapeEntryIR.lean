/-
The release entry manifest and its reachable-call inventory.

`probes/install/ir/tape-native-entry.ll` is the release entry module: the
exported symbol `@leanllvm_json_tape_native` and the adapter
`@run_tape_entry` it calls, with the seven declarations the adapter reads.  The
file is composed from two provenances, and its own header records both.  The
wrapper and the declarations are a fresh emission of `kernel/json/tape_abi.c`
with clang 21.1.8 (source sha256
`254f23f795270803546ebd00bfd04d2b7d7a55e18d1568326878acd44ec24ecb`, raw emission
sha256 `3f30c8cec96f651367773f071880e50e7faa97f3e09d04678735cdaea0d8e94e`),
reduced to the reader's accepted surfaces.  The adapter's `define` block is
`probes/install/ir/tape-abi.ll`'s committed text, byte for byte, so the adapter
parsed here is the body `JsonTapeAbiIR.lean` pins.  The delivery wrapper
`@leanllvm_json_tape_native_delivery` is not in the file, so no delivery edge is
part of this manifest.

This module pins the release: three parsed modules (the entry, the flat
staging body and the nopol walk body), the exported symbol, the target triple
and data layout, the twenty-one live call symbols reachable from the export, and
the resolution of each — a parsed definition in one of the three modules, a
named external contract, or a modelled intrinsic.  It records the entry edge
(`leanllvm_json_tape_native` -> `run_tape_entry`) and the call substitution the
adapter implies: its `%4` parameter is `leanllvm_json_tape_flat`, which the
exported wrapper passes as the fifth argument.  `checkRelease` re-parses the
pinned bytes and rejects a module whose digest, byte length, census, call set or
pinned body disagrees with its record, a call with no resolution, a `.parsed`
resolution naming no pinned definition, a substitution the bytes do not witness,
a pin no expansion reaches, a target layout that disagrees, and a contract ABI
that disagrees with the entry module's declaration.

The proof is structural and decidable, and the module says so: no semantic
refinement theorem is claimed here.  The evidence is (a) the parse, digest,
census and call-set guards tying each fixture's bytes to a parsed structure,
(b) `checkManifest` recomputing the reachable symbol set from parsed call sites
and contract targets and comparing it with the declared resolutions, and
(c) the accepting positive control and the rejection controls.  The fixture
parses are elaboration-time `#guard`s; the kernel proofs are `by decide` over
literal data — the inventory's symbol list and a miniature check instance —
because a kernel-time `parseModule` over the 55,919-byte walk fixture is not
viable.

What is not claimed: the staging and walk bodies are pinned in
`JsonTapeStaging/Base.lean` and `JsonTapeWalkIR.lean`, and only their identity,
census and call set are pinned here; only the contracts the entry module
declares carry a checked ABI; the pol and empty walk variants
`leanllvm_json_tape_flat` dispatches to are outside the release pin (this pin is
the nopol lane, `-DFLAT_POLICY=0`); and `leanllvm_json_utf8` is a declared flat
target that the pinned staging callers also name, so it is an inventory key
resolved to its contract.  `free` is called by the staging fixture's refusal arm
and `leanllvm_json_walk` by its walk call; neither has a pinned body in this
tree, so both are contracts.  A contract that records an ABI must be declared by
the entry module with a matching signature; the check rejects one that is not,
and every other contract records no ABI (its call-site types remain visible in
the parsed bodies).  An intrinsic resolution requires both a modelled intrinsic
spelling (the closed `intrinsicNames` list) and a contract record of that name,
so the call environment's reading of each intrinsic spelling is a named
contract.

The measured fixture constants are recorded beside the pins.  `entrySha256`,
`entryDigest` and `entryLength` describe the whole committed entry file; its
whole-file `sha256sum` is recorded beside the pins and verified outside Lean
against the file (the value is not a Lean check).  The file's own
header records the sha256, FNV-1a64 digest and byte length of its module text —
from the `source_filename` line to the end of the file (including the final
newline) — because a file cannot carry its own whole-file hash, and the record
block is excluded from that measurement.
-/
import LeanLLVM.Parser

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanLLVM.JSON.Refinement
namespace TapeEntry

open LeanLLVM

/-! ### Call sites and lookup helpers -/

/-- Every call target a parsed body names, in text order: a valued call and a
`call void` are both calls, because the census is the callee.  An indirect
call's target is its register spelling (`"%4"`). -/
def callTargets (f : Function) : List String :=
  (f.blocks.flatMap (·.instrs)).filterMap fun i =>
    match i with
    | .call _ _ callee _ => some callee
    | .callVoid callee _ => some callee
    | _ => none

/-- Each call site's callee and argument list, in text order. -/
def callSites (f : Function) : List (String × List (Ty × Operand)) :=
  (f.blocks.flatMap (·.instrs)).filterMap fun i =>
    match i with
    | .call _ _ callee args => some (callee, args)
    | .callVoid callee args => some (callee, args)
    | _ => none

/-- The distinct call targets of a parsed module's definitions, in text order. -/
def moduleCalls (m : Module) : List String :=
  (m.functions.flatMap callTargets).eraseDups

/-- The first definition of a module with this name. -/
def functionNamed (m : Module) (name : String) : Option Function :=
  m.functions.find? (fun f => f.name = name)

/-- A successful parse, read through `toOption`; an error is `none`. -/
def parsedModule (src : String) : Option Module :=
  (parseModule src).toOption

/-- The first value stored under `k`, if any. -/
def lookupPair {α : Type} (k : String) : List (String × α) → Option α
  | [] => none
  | (k', v) :: rest => if k' = k then some v else lookupPair k rest

/-- Two string lists are the same set (order- and duplicate-insensitive). -/
def sameSet (a b : List String) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

/-- The first element for which `g` answers. -/
def firstSome {α β : Type} (xs : List α) (g : α → Option β) : Option β :=
  match xs with
  | [] => none
  | x :: rest =>
      match g x with
      | some y => some y
      | none => firstSome rest g

/-- Position of a parameter name in a parameter list. -/
def paramIndex? (name : String) : List (String × Ty) → Option Nat
  | [] => none
  | (n, _) :: rest => if n = name then some 0 else (paramIndex? name rest).map (· + 1)

/-- The parameter an adapter body calls, and that parameter's name: the
`%r = call … %p(…)` form the release adapter has. -/
def indirectParam? (f : Function) : Option (Nat × String) :=
  firstSome (callSites f) fun (c, _) =>
    (paramIndex? c f.params).map fun i => (i, c)

/-- FNV-1a64 over the UTF-8 bytes of the string. -/
def fnv1a64 (s : String) : UInt64 :=
  s.toUTF8.foldl
    (fun h b => (h ^^^ UInt64.ofNat b.toNat) * 0x100000001b3)
    0xcbf29ce484222325

def accepts (r : Except String Unit) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

def rejectsWith (r : Except String Unit) (msg : String) : Bool :=
  match r with
  | .ok _ => false
  | .error m => m == msg

/-- A module text carries this exact line. -/
def hasHeaderLine (src line : String) : Bool :=
  (src.splitOn "\n").any (fun l => l = line)

/-! ### Manifest types -/

/-- Where a live call goes. -/
inductive EntryResolution where
  | parsed (moduleKey function : String)
  | contract (name : String)
  | intrinsic (name : String)
  deriving DecidableEq, Repr

/-- The symbol a resolution names: the definition name for `parsed`, the symbol
for `contract` and `intrinsic`. -/
def EntryResolution.targetName : EntryResolution → String
  | .parsed _ f => f
  | .contract n => n
  | .intrinsic n => n

/-- A call's ABI: its return type and argument types. -/
structure EntryCallAbi where
  retTy : Ty
  params : List Ty
  deriving DecidableEq, Repr

/-- A named external contract: its ABI where the entry module declares it, and
the resolutions its implementation is recorded to reach. -/
structure EntryContract where
  name : String
  abi : Option EntryCallAbi := none
  edges : List EntryResolution := []
  deriving DecidableEq, Repr

/-- One pinned module: its fixture path and bytes, the definition the manifest
names, its release-record sha256, its text digest and byte length, its census,
the call-target set its parsed definitions carry, and, where the body is pinned
here, that body. -/
structure EntryModulePin where
  key : String
  path : String
  source : String
  function : String
  /-- The release-record sha256 of the fixture bytes, carried to downstream
  consumers.  Lean does not recompute SHA-256 here: the kernel-checked pins are
  `fnv1a64`, `length` and the census; the whole-file `sha256sum` is recorded
  beside the pins and verified outside Lean against the file, and the value
  itself is not a check.  Comparing this field with itself is not a check. -/
  sha256 : String
  /-- FNV-1a64 over `source.toUTF8`. -/
  digest : UInt64
  /-- Byte length of `source.toUTF8`. -/
  length : Nat
  functions : List (String × Nat)
  calls : List String
  body : Option Function := none
  deriving DecidableEq, Repr

/-- The release manifest. -/
structure ReleaseManifest where
  exported : String
  targetTriple : String
  dataLayout : String
  entryModule : String
  modules : List EntryModulePin
  calls : List (String × EntryResolution)
  entryEdge : EntryResolution
  substitutions : List (String × EntryResolution)
  contracts : List EntryContract
  deriving DecidableEq, Repr

/-! ### Fixture pins -/

def entrySrc : String := include_str "../../../probes/install/ir/tape-native-entry.ll"
def stagingSrc : String := include_str "../../../probes/install/ir/tape-flat-staging.ll"
def walkSrc : String := include_str "../../../probes/install/ir/tape-flat-walk.ll"
def abiSrc : String := include_str "../../../probes/install/ir/tape-abi.ll"

/-- The release-record sha256 values; each whole-file `sha256sum` is recorded
beside the pins and verified outside Lean against its file. -/
def entrySha256 : String := "ba4da639481760424f9c88b88d18070396fda25a352751d02d07f44d6060ed02"
def stagingSha256 : String := "92b81b17f378a3465b4677f61ddd23eaaae99e08595b038f5ccdee4a30b705a8"
def walkSha256 : String := "136bcda5aef64421d3a76405e4c85f29b40b1b453364a941037b9e2c38d4a874"

/-- FNV-1a64 over each fixture's bytes; measured once, never written as the
call, or the pin's clause would be vacuous. -/
def entryDigest : UInt64 := 0x108fc0e9833c1f20
def stagingDigest : UInt64 := 0xe8035fc9d9fa5788
def walkDigest : UInt64 := 0x0f34292ebd5e5da4

/-- Byte lengths, measured once. -/
def entryLength : Nat := 8377
def stagingLength : Nat := 21427
def walkLength : Nat := 55919

/-- The entry pin's exported body, as parsed. -/
def nativeEntryFunction : Function :=
  { name := "leanllvm_json_tape_native",
    retTy := .ptr,
    params := [("%0", .ptr), ("%1", .int 64), ("%2", .int 64), ("%3", .int 64)],
    blocks :=
      [ { name := "entry",
          instrs :=
            [ .call "%5" .ptr "run_tape_entry"
                [(.ptr, .reg "%0"), (.int 64, .reg "%1"),
                 (.int 64, .reg "%2"), (.int 64, .reg "%3"),
                 (.ptr, .global "@leanllvm_json_tape_flat")] ],
          term := .ret .ptr (some (.reg "%5")) } ] }

/-- Declaration names of the entry module, as a set (order-free). -/
def entryDeclNames : List String :=
  ["lean_alloc_object", "lean_dec_ref_cold",
   "lean_internal_panic_out_of_memory", "lean_notify_assert",
   "leanllvm_json_tape_flat", "llvm.lifetime.end.p0",
   "llvm.lifetime.start.p0"]

/-- The entry module's call-site targets (including the indirect `%4`). -/
def entryCallSet : List String :=
  ["%4", "lean_alloc_object", "lean_dec_ref_cold",
   "lean_internal_panic_out_of_memory", "lean_notify_assert",
   "llvm.lifetime.end.p0", "llvm.lifetime.start.p0", "run_tape_entry"]

def stagingCallSet : List String :=
  ["free", "leanllvm_json_entry_b8", "leanllvm_json_escape_list",
   "leanllvm_json_s1_masks", "leanllvm_json_utf8", "leanllvm_json_walk",
   "llvm.lifetime.end.p0", "llvm.lifetime.start.p0", "llvm.memcpy.p0.p0.i64",
   "llvm.memset.p0.i64", "llvm.umax.i64", "malloc"]

def walkCallSet : List String :=
  ["flat_validate_body", "llvm.cttz.i64", "llvm.lifetime.end.p0",
   "llvm.lifetime.start.p0", "llvm.memset.p0.i64", "od_gap_recover"]

/-- The parsed definition named by a module text, when it parses. -/
def functionNamedOf (src name : String) : Option Function :=
  (parsedModule src).bind fun m => functionNamed m name

/-- The distinct call targets of a module text, when it parses. -/
def moduleCallsOf (src : String) : List String :=
  match parsedModule src with
  | some m => moduleCalls m
  | none => []

/-! ### Mutations and cross-fixture pin -/

/-- The adapter body with one opcode changed (block 21): the body pin and the
adapter-identity pin must both notice. -/
def entrySrcMutated : String :=
  entrySrc.replace "%9 = and i32 %8, -16777216"
               "%9 = or i32 %8, -16777216"

/-- The wrapper with its producer operand renamed: the digest and substitution
clauses must notice while the call set and census stay intact. -/
def entrySrcWrapperMutated : String :=
  entrySrc.replace "@leanllvm_json_tape_flat)" "@leanllvm_json_tape_flat_mut)"

/-- The staging body with one callee renamed: the call-inventory clause must
notice. -/
def stagingSrcMutated : String :=
  stagingSrc.replace "@llvm.umax.i64" "@llvm.umax.i64x"

/-- The entry module's parsed adapter is the parsed `tape-abi.ll` adapter. -/
def entryAdapterEqAbi : Bool :=
  decide (functionNamedOf entrySrc "run_tape_entry" =
          functionNamedOf abiSrc "run_tape_entry")

/-- The same equality on the adapter-mutated source: it must be false. -/
def entryAdapterEqAbiMutated : Bool :=
  decide (functionNamedOf entrySrcMutated "run_tape_entry" =
          functionNamedOf abiSrc "run_tape_entry")

/-! ### Fixture guards -/

#guard decide (functionNamedOf entrySrc "leanllvm_json_tape_native" =
  some nativeEntryFunction)
#guard decide ((parseModule entrySrc).toOption.map (fun m =>
  m.functions.map fun f => (f.name, f.blocks.length)) = some
  [("leanllvm_json_tape_native", 1), ("run_tape_entry", 27)])
#guard decide ((parseModule entrySrc).toOption.map (fun m =>
  sameSet (m.decls.map (·.name)) entryDeclNames) = some true)
#guard decide (sameSet (moduleCallsOf entrySrc) entryCallSet)
#guard decide (sameSet (moduleCallsOf stagingSrc) stagingCallSet)
#guard decide (sameSet (moduleCallsOf walkSrc) walkCallSet)
#guard decide (functionNamedOf stagingSrc "leanllvm_json_tape" ≠ none)
#guard decide (functionNamedOf walkSrc "leanllvm_json_walk_flat_nopol" ≠ none)
#guard decide (entryDigest = fnv1a64 entrySrc)
#guard decide (stagingDigest = fnv1a64 stagingSrc)
#guard decide (walkDigest = fnv1a64 walkSrc)
#guard decide (entryLength = entrySrc.toUTF8.size)
#guard decide (stagingLength = stagingSrc.toUTF8.size)
#guard decide (walkLength = walkSrc.toUTF8.size)
#guard decide (entryAdapterEqAbi = true)
#guard decide (entryAdapterEqAbiMutated = false)

-- A mutated call set is not the recorded one; the detector bites.
#guard decide (!sameSet (moduleCallsOf stagingSrcMutated) stagingCallSet)

/-! ### Contracts and the manifest -/

/-- The modelled intrinsics, closed list. -/
def intrinsicNames : List String :=
  ["llvm.cttz.i64", "llvm.lifetime.end.p0", "llvm.lifetime.start.p0",
   "llvm.memcpy.p0.p0.i64", "llvm.memset.p0.i64", "llvm.umax.i64"]

/-- The resolutions `leanllvm_json_tape_flat`'s implementation is recorded to
reach: the two parsed bodies and the unit, libc and intrinsic calls. -/
def flatEdges : List EntryResolution :=
  [ .parsed "staging" "leanllvm_json_tape",
    .parsed "walk" "leanllvm_json_walk_flat_nopol",
    .contract "leanllvm_json_s1_masks",
    .contract "leanllvm_json_entry_b8",
    .contract "leanllvm_json_escape_list",
    .contract "leanllvm_json_utf8",
    .contract "malloc",
    .intrinsic "llvm.lifetime.start.p0",
    .intrinsic "llvm.lifetime.end.p0",
    .intrinsic "llvm.memset.p0.i64",
    .intrinsic "llvm.memcpy.p0.p0.i64",
    .intrinsic "llvm.umax.i64",
    .intrinsic "llvm.cttz.i64" ]

def releaseContracts : List EntryContract :=
  [ { name := "flat_validate_body" },
    { name := "free" },
    { name := "lean_alloc_object",
      abi := some { retTy := .ptr, params := [.int 64] } },
    { name := "lean_dec_ref_cold",
      abi := some { retTy := .void, params := [.ptr] } },
    { name := "lean_internal_panic_out_of_memory",
      abi := some { retTy := .void, params := [] } },
    { name := "lean_notify_assert",
      abi := some { retTy := .void, params := [.ptr, .int 32, .ptr] } },
    { name := "leanllvm_json_entry_b8" },
    { name := "leanllvm_json_escape_list" },
    { name := "leanllvm_json_s1_masks" },
    { name := "leanllvm_json_walk" },
    { name := "leanllvm_json_tape_flat",
      abi := some { retTy := .int 64,
                    params := [.ptr, .int 64, .int 64, .int 64, .int 64,
                               .ptr, .int 64, .ptr] },
      edges := flatEdges },
    { name := "leanllvm_json_utf8" },
    -- The model's call-environment reading of the intrinsic spelling: the
    -- contract that answers an `.intrinsic` resolution.
    { name := "llvm.cttz.i64" },
    { name := "llvm.lifetime.end.p0" },
    { name := "llvm.lifetime.start.p0" },
    { name := "llvm.memcpy.p0.p0.i64" },
    { name := "llvm.memset.p0.i64" },
    { name := "llvm.umax.i64" },
    { name := "malloc" },
    { name := "od_gap_recover" } ]

/-- The live inventory: every symbol reachable from the export, mapped to a
parsed definition, a named contract or an intrinsic. -/
def releaseCalls : List (String × EntryResolution) :=
  [ ("flat_validate_body", .contract "flat_validate_body"),
    ("lean_alloc_object", .contract "lean_alloc_object"),
    ("lean_dec_ref_cold", .contract "lean_dec_ref_cold"),
    ("lean_internal_panic_out_of_memory", .contract "lean_internal_panic_out_of_memory"),
    ("lean_notify_assert", .contract "lean_notify_assert"),
    ("leanllvm_json_entry_b8", .contract "leanllvm_json_entry_b8"),
    ("leanllvm_json_escape_list", .contract "leanllvm_json_escape_list"),
    ("leanllvm_json_s1_masks", .contract "leanllvm_json_s1_masks"),
    ("leanllvm_json_utf8", .contract "leanllvm_json_utf8"),
    ("leanllvm_json_walk", .contract "leanllvm_json_walk"),
    ("free", .contract "free"),
    ("leanllvm_json_tape_flat", .contract "leanllvm_json_tape_flat"),
    ("malloc", .contract "malloc"),
    ("od_gap_recover", .contract "od_gap_recover"),
    ("llvm.cttz.i64", .intrinsic "llvm.cttz.i64"),
    ("llvm.lifetime.end.p0", .intrinsic "llvm.lifetime.end.p0"),
    ("llvm.lifetime.start.p0", .intrinsic "llvm.lifetime.start.p0"),
    ("llvm.memcpy.p0.p0.i64", .intrinsic "llvm.memcpy.p0.p0.i64"),
    ("llvm.memset.p0.i64", .intrinsic "llvm.memset.p0.i64"),
    ("llvm.umax.i64", .intrinsic "llvm.umax.i64"),
    ("run_tape_entry", .parsed "entry" "run_tape_entry") ]

def releaseManifest : ReleaseManifest :=
  { exported := "leanllvm_json_tape_native",
    targetTriple := "x86_64-unknown-linux-gnu",
    dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    entryModule := "entry",
    modules :=
      [ { key := "entry", path := "probes/install/ir/tape-native-entry.ll",
          source := entrySrc, function := "leanllvm_json_tape_native",
          sha256 := entrySha256, digest := entryDigest, length := entryLength,
          functions := [("leanllvm_json_tape_native", 1),
                        ("run_tape_entry", 27)],
          calls := entryCallSet, body := some nativeEntryFunction },
        { key := "staging", path := "probes/install/ir/tape-flat-staging.ll",
          source := stagingSrc, function := "leanllvm_json_tape",
          sha256 := stagingSha256, digest := stagingDigest,
          length := stagingLength,
          functions := [("leanllvm_json_tape", 36)],
          calls := stagingCallSet },
        { key := "walk", path := "probes/install/ir/tape-flat-walk.ll",
          source := walkSrc, function := "leanllvm_json_walk_flat_nopol",
          sha256 := walkSha256, digest := walkDigest, length := walkLength,
          functions := [("leanllvm_json_walk_flat_nopol", 134)],
          calls := walkCallSet } ],
    calls := releaseCalls,
    entryEdge := .parsed "entry" "run_tape_entry",
    substitutions := [("%4", .contract "leanllvm_json_tape_flat")],
    contracts := releaseContracts }

/-! ### Resolution and reachability -/

/-- The resolution the inventory declares for a name. -/
def declaredResolution (m : ReleaseManifest) (c : String) : Option EntryResolution :=
  lookupPair c m.calls

/-- Whether a resolution names something the manifest pins: a parsed definition
in a pinned module, a contract of the contract table, or a modelled
intrinsic. -/
def resolvesIn (m : ReleaseManifest) (parsed : List (String × Module))
    (r : EntryResolution) : Bool :=
  match r with
  | .parsed k f =>
      match lookupPair k parsed with
      | some mod => (functionNamed mod f).isSome
      | none => false
  | .contract n => (m.contracts.map (·.name)).contains n
  | .intrinsic n =>
      intrinsicNames.contains n && (m.contracts.map (·.name)).contains n

/-- The substitution the exported bytes imply: the adapter's indirect-callee
parameter, and the global the exported symbol passes at that position. -/
def entrySubstitution (m : ReleaseManifest) (parsed : List (String × Module)) :
    Option (String × String) := do
  let entryMod ← lookupPair m.entryModule parsed
  let (k, f) ← match m.entryEdge with
    | .parsed k f => some (k, f)
    | _ => none
  let adapterMod ← lookupPair k parsed
  let adapter ← functionNamed adapterMod f
  let (i, callee) ← indirectParam? adapter
  let wrapper ← functionNamed entryMod m.exported
  let (_, op) ← firstSome (callSites wrapper) fun (c, args) =>
    if c = f then args[i]? else none
  match op with
  | Operand.global g => some (callee, g.drop 1 |>.toString)
  | _ => none

/-- A call site's symbol and the resolution that answers it: the substitution
table first, then the inventory. -/
def resolveCall (m : ReleaseManifest) (c : String) : Option (String × EntryResolution) :=
  match lookupPair c m.substitutions with
  | some r => some (r.targetName, r)
  | none => (declaredResolution m c).map fun r => (r.targetName, r)

/-- Resolve a list of call-site callees, accumulating their resolved names and
their resolutions.  A callee neither substituted nor declared is the walk's
error. -/
def resolveSites (m : ReleaseManifest) : List String → List String →
    List EntryResolution → Except String (List String × List EntryResolution)
  | [], names, work => .ok (names, work)
  | c :: cs, names, work =>
      match resolveCall m c with
      | none => .error s!"live call '{c}' has no resolution"
      | some (n, r) => resolveSites m cs (n :: names) (r :: work)

/-- Expand a worklist of resolutions, collecting the resolved call-site names
and every resolution visited.  Fuel bounds the walk; the caller sizes it from
the manifest. -/
def reachableAux (m : ReleaseManifest) (parsed : List (String × Module)) :
    Nat → List EntryResolution → List String → List EntryResolution →
    Except String (List String × List EntryResolution)
  | 0, _, _, _ => .error "reachability fuel exhausted"
  | _ + 1, [], names, res => .ok (names, res)
  | fuel + 1, r :: rest, names, res =>
      if res.contains r then
        reachableAux m parsed fuel rest names res
      else
        match r with
        | .intrinsic _ => reachableAux m parsed fuel rest names (r :: res)
        | .contract n =>
            match lookupPair n (m.contracts.map fun c => (c.name, c)) with
            | none => .error s!"contract '{n}' edge does not resolve"
            | some c => reachableAux m parsed fuel (c.edges ++ rest) names (r :: res)
        | .parsed k f =>
            match lookupPair k parsed with
            | none => .error s!"parsed resolution '{k}.{f}' does not resolve"
            | some mod =>
                match functionNamed mod f with
                | none => .error s!"parsed resolution '{k}.{f}' does not resolve"
                | some fn =>
                    match resolveSites m (callTargets fn) names rest with
                    | .error e => .error e
                    | .ok (names', work') =>
                        reachableAux m parsed fuel work' names' (r :: res)

/-- The reachable call sites and resolutions from the export: parsed bodies'
call sites (substitution applied, resolved through the table) and contracts'
declared targets, expanded transitively. -/
def reachableCalls (m : ReleaseManifest) (parsed : List (String × Module)) :
    Except String (List String × List EntryResolution) := do
  let entryMod ← match lookupPair m.entryModule parsed with
    | some mod => pure mod
    | none => .error "the exported symbol's body does not call the entry edge"
  let expFn ← match functionNamed entryMod m.exported with
    | some fn => pure fn
    | none => .error "the exported symbol's body does not call the entry edge"
  let (names, work) ← resolveSites m (callTargets expFn) [] []
  reachableAux m parsed
    (1 + (parsed.flatMap (fun (_, m) => m.functions.flatMap callTargets)).length +
      (m.contracts.flatMap (·.edges)).length) work names []

/-! ### The integration check -/

/-- One pin against its parsed module: digest, byte length, census, the named
definition, the call set and, when pinned, the body. -/
def checkPin (parsed : List (String × Module)) (p : EntryModulePin) :
    Except String Unit :=
  match lookupPair p.key parsed with
  | none => .error s!"module pin '{p.key}' did not parse"
  | some mod =>
      if fnv1a64 p.source ≠ p.digest then
        .error s!"module pin '{p.key}' digest disagrees"
      else if p.source.toUTF8.size ≠ p.length then
        .error s!"module pin '{p.key}' length disagrees"
      else if mod.functions.map (fun f => (f.name, f.blocks.length)) ≠ p.functions then
        .error s!"module pin '{p.key}' census disagrees"
      else
        match functionNamed mod p.function with
        | none => .error s!"module pin '{p.key}' does not define '{p.function}'"
        | some fn =>
            if ¬ sameSet (moduleCalls mod) p.calls then
              .error s!"module pin '{p.key}' call inventory differs from the parsed text"
            else
              match p.body with
              | none => .ok ()
              | some b =>
                  if b = fn then .ok ()
                  else .error s!"module pin '{p.key}' body differs from its pin"

/-- The target header lines the parser drops, read from the source text. -/
def checkPinLayout (layout triple : String) (p : EntryModulePin) :
    Except String Unit :=
  let dlLine := s!"target datalayout = \"{layout}\""
  let trLine := s!"target triple = \"{triple}\""
  if hasHeaderLine p.source dlLine && hasHeaderLine p.source trLine then
    .ok ()
  else
    .error s!"module pin '{p.key}' target layout disagrees"

/-- Parse every module pin. -/
def parsePins (m : ReleaseManifest) : Option (List (String × Module)) :=
  m.modules.mapM fun p =>
    (parsedModule p.source).map fun mod => (p.key, mod)

/-- The manifest check, in its fixed clause order: pins, entry edge,
substitution, resolutions, reachability, ABI. -/
def checkManifest (m : ReleaseManifest) (parsed : List (String × Module)) :
    Except String Unit := do
  -- 1. the pins
  for p in m.modules do
    checkPin parsed p
  -- 2. the entry edge
  let (_, ef) ← match m.entryEdge with
    | .parsed k f => pure (k, f)
    | _ => .error "the entry edge is not a parsed definition"
  let entryMod ← match lookupPair m.entryModule parsed with
    | some mod => pure mod
    | none => .error "the exported symbol's body does not call the entry edge"
  let expFn ← match functionNamed entryMod m.exported with
    | some fn => pure fn
    | none => .error "the exported symbol's body does not call the entry edge"
  if ¬ (callTargets expFn).contains ef then
    .error "the exported symbol's body does not call the entry edge"
  -- 3. the substitution the bytes witness
  let _ ← match entrySubstitution m parsed with
    | none =>
        if m.substitutions.isEmpty then pure ()
        else .error "the entry substitution disagrees with the parsed text"
    | some (c, g) =>
        if m.substitutions.length = 1 ∧
            m.substitutions.all (fun (k, r) => k = c ∧ r.targetName = g) then pure ()
        else .error "the entry substitution disagrees with the parsed text"
  -- 4. every resolution resolves
  for (c, r) in m.calls do
    unless resolvesIn m parsed r do
      .error s!"call '{c}' resolution does not resolve"
  for (v, r) in m.substitutions do
    unless resolvesIn m parsed r do
      .error s!"substitution '{v}' does not resolve"
  unless resolvesIn m parsed m.entryEdge do
    .error "entry edge does not resolve"
  for c in m.contracts do
    for e in c.edges do
      unless resolvesIn m parsed e do
        .error s!"contract '{c.name}' edge does not resolve"
  -- 5. reachability, and the inventory is exactly the reachable set
  let (names, resolutions) ← reachableCalls m parsed
  for (c, _) in m.calls do
    unless names.contains c do
      .error s!"call inventory names '{c}', which no reachable call site names"
  for n in names do
    unless (m.calls.map (·.1)).contains n do
      .error s!"live call '{n}' has no resolution"
  for p in m.modules do
    unless p.key = m.entryModule do
      unless resolutions.any (fun r =>
          match r with
          | .parsed k _ => k = p.key
          | _ => false) do
        .error s!"module pin '{p.key}' is not reachable from the exported symbol"
  -- 6. the declared ABIs
  for c in m.contracts do
    match c.abi with
    | none => pure ()
    | some a =>
        match entryMod.decls.find? (fun d => d.name = c.name) with
        | some d =>
            if d.retTy = a.retTy ∧ d.params = a.params then pure ()
            else .error s!"contract '{c.name}' ABI disagrees with the module declaration"
        | none =>
            .error s!"contract '{c.name}' ABI disagrees with the module declaration"

/-- The release check: parse every pin, run the manifest check, then read the
target header lines the parser dropped. -/
def checkRelease (m : ReleaseManifest) : Except String Unit :=
  match parsePins m with
  | none => .error "a module pin did not parse"
  | some parsed => do
      checkManifest m parsed
      for p in m.modules do
        checkPinLayout m.dataLayout m.targetTriple p

/-! ### Helpers the rejection controls use -/

/-- Replace one pinned module's source text. -/
def withModuleSource (m : ReleaseManifest) (key src : String) : ReleaseManifest :=
  { m with modules := m.modules.map fun p =>
      if p.key = key then { p with source := src } else p }

/-- Replace one pinned module's source text, recording its digest and byte
length so only the clauses under test can fire. -/
def withModuleSourceDigestLength (m : ReleaseManifest) (key src : String)
    (d : UInt64) (n : Nat) : ReleaseManifest :=
  { m with modules := m.modules.map fun p =>
      if p.key = key then { p with source := src, digest := d, length := n } else p }

/-! ### Evidence: the release manifest accepts, and each rejection bites -/

#guard decide (accepts (checkManifest releaseManifest
  (parsePins releaseManifest).get!) = true)
#guard decide (accepts (checkRelease releaseManifest) = true)

-- The graph bound leaves fuel exhaustion unreachable through `checkManifest`,
-- so the fuel clause is driven directly with zero fuel.
#guard decide ((match reachableAux releaseManifest (parsePins releaseManifest).get!
    0 [] [] [] with
  | .error e => e == "reachability fuel exhausted"
  | .ok _ => false) = true)

-- negative companion at `checkManifest` on the renamed wrapper operand: the
-- digest is the first clause that fires
#guard decide (rejectsWith
  (checkManifest (withModuleSource releaseManifest "entry" entrySrcWrapperMutated)
    (parsePins (withModuleSource releaseManifest "entry"
      entrySrcWrapperMutated)).get!)
  "module pin 'entry' digest disagrees" = true)

#guard decide (rejectsWith
  (checkRelease (withModuleSource releaseManifest "entry" entrySrcWrapperMutated))
  "module pin 'entry' digest disagrees" = true)

-- the adapter-mutated source is rejected at the digest clause too (the body pin
-- is the second detector for the same bytes)
#guard decide (rejectsWith
  (checkRelease (withModuleSource releaseManifest "entry" entrySrcMutated))
  "module pin 'entry' digest disagrees" = true)

-- (d) a recorded substitution the bytes do not witness: the recorded target is
-- changed to a contract that resolves, so the derivation clause is the first to
-- fire
#guard decide (rejectsWith
  (checkRelease { releaseManifest with
    substitutions := [("%4", .contract "leanllvm_json_s1_masks")] })
  "the entry substitution disagrees with the parsed text" = true)

-- a call-set mismatch on a module without a body pin; the mutated text's digest
-- and byte length are supplied so those clauses do not fire first
#guard decide (rejectsWith
  (checkRelease (withModuleSourceDigestLength releaseManifest "staging"
    stagingSrcMutated (fnv1a64 stagingSrcMutated) stagingSrcMutated.toUTF8.size))
  "module pin 'staging' call inventory differs from the parsed text" = true)

-- (b) a reachable call with no resolution
#guard decide (rejectsWith
  (checkRelease { releaseManifest with
    calls := releaseManifest.calls.filter (fun p => p.1 ≠ "lean_alloc_object") })
  "live call 'lean_alloc_object' has no resolution" = true)

-- (c) a parsed resolution naming a missing definition
#guard decide (rejectsWith
  (checkRelease { releaseManifest with
    calls := ("run_tape_entry", .parsed "entry" "absent") ::
      releaseManifest.calls.filter (fun p => p.1 ≠ "run_tape_entry") })
  "call 'run_tape_entry' resolution does not resolve" = true)

-- target layout mismatch
#guard decide (rejectsWith
  (checkRelease { releaseManifest with dataLayout := "e-m:e-invalid" })
  "module pin 'entry' target layout disagrees" = true)

-- ABI disagreement: the runtime allocator's declared signature is changed
#guard decide (rejectsWith
  (checkRelease { releaseManifest with
    contracts := releaseManifest.contracts.map fun c =>
      if c.name = "lean_alloc_object" then
        { c with abi := some { retTy := .int 32, params := [.int 32] } }
      else c })
  "contract 'lean_alloc_object' ABI disagrees with the module declaration" = true)

-- The intrinsic-contract clause, observed through the call-table clause first:
-- removing the `llvm.cttz.i64` record leaves the inventory's entry for that
-- intrinsic unresolved.
#guard decide (rejectsWith
  (checkRelease { releaseManifest with
    contracts := releaseManifest.contracts.filter (fun c => c.name ≠ "llvm.cttz.i64") })
  "call 'llvm.cttz.i64' resolution does not resolve" = true)

-- The same removal with the inventory key also gone: the flat contract's own
-- edge to that intrinsic is then the clause that fires.
#guard decide (rejectsWith
  (checkRelease { releaseManifest with
    calls := releaseManifest.calls.filter (fun p => p.1 ≠ "llvm.cttz.i64"),
    contracts := releaseManifest.contracts.filter (fun c => c.name ≠ "llvm.cttz.i64") })
  "contract 'leanllvm_json_tape_flat' edge does not resolve" = true)

/-! ### Control instance and axiom-pinned theorems -/

/-- A miniature exported body: it calls `control_adapter` and returns its
result. -/
def controlNative : Function :=
  { name := "control_native", retTy := .ptr, params := [],
    blocks :=
      [ { name := "entry",
          instrs := [ .call "%1" .ptr "control_adapter" [] ],
          term := .ret .ptr (some (.reg "%1")) } ] }

/-- The same body with the result register renamed: the body pin must notice. -/
def controlNativeMutated : Function :=
  { name := "control_native", retTy := .ptr, params := [],
    blocks :=
      [ { name := "entry",
          instrs := [ .call "%2" .ptr "control_adapter" [] ],
          term := .ret .ptr (some (.reg "%2")) } ] }

/-- The miniature adapter: no calls. -/
def controlAdapter : Function :=
  { name := "control_adapter", retTy := .ptr, params := [],
    blocks :=
      [ { name := "entry", instrs := [],
          term := .ret .ptr (some (.imm .null)) } ] }

/-- A manifest over the empty text, whose digest is FNV-1a64 of `""`. -/
def controlManifest : ReleaseManifest :=
  { exported := "control_native",
    targetTriple := "control",
    dataLayout := "control",
    entryModule := "entry",
    modules :=
      [ { key := "entry", path := "", source := "", function := "control_native",
          sha256 := "", digest := 0xcbf29ce484222325, length := 0,
          functions := [("control_native", 1), ("control_adapter", 1)],
          calls := ["control_adapter"], body := some controlNative } ],
    calls := [("control_adapter", .parsed "entry" "control_adapter")],
    entryEdge := .parsed "entry" "control_adapter",
    substitutions := [],
    contracts := [] }

def controlParsed : List (String × Module) :=
  [("entry", ⟨[], [controlNative, controlAdapter]⟩)]

/-- The resolution table's symbols, in the order the manifest declares them. -/
theorem release_inventory_symbols :
    releaseManifest.calls.map (·.1) =
      ["flat_validate_body", "lean_alloc_object", "lean_dec_ref_cold",
       "lean_internal_panic_out_of_memory", "lean_notify_assert",
       "leanllvm_json_entry_b8", "leanllvm_json_escape_list",
       "leanllvm_json_s1_masks", "leanllvm_json_utf8", "leanllvm_json_walk",
       "free", "leanllvm_json_tape_flat", "malloc",
       "od_gap_recover", "llvm.cttz.i64", "llvm.lifetime.end.p0",
       "llvm.lifetime.start.p0", "llvm.memcpy.p0.p0.i64",
       "llvm.memset.p0.i64", "llvm.umax.i64", "run_tape_entry"] := by decide

theorem control_accepts :
    accepts (checkManifest controlManifest controlParsed) = true := by decide

theorem control_rejects_mismatched_body :
    rejectsWith (checkManifest controlManifest
      [("entry", ⟨[], [controlNativeMutated, controlAdapter]⟩)])
      "module pin 'entry' body differs from its pin" = true := by decide

theorem control_rejects_unresolved_call :
    rejectsWith (checkManifest { controlManifest with calls := [] } controlParsed)
      "live call 'control_adapter' has no resolution" = true := by decide

end TapeEntry
end LeanLLVM.JSON.Refinement

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.release_inventory_symbols' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.release_inventory_symbols

/-- info: 'LeanLLVM.JSON.Refinement.TapeEntry.control_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.control_accepts

/--
info: 'LeanLLVM.JSON.Refinement.TapeEntry.control_rejects_mismatched_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.control_rejects_mismatched_body

/--
info: 'LeanLLVM.JSON.Refinement.TapeEntry.control_rejects_unresolved_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.TapeEntry.control_rejects_unresolved_call
