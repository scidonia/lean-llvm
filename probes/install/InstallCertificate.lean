/-
The installation certificate producer.

`probes/install/build.sh` and `probes/install/select.sh` elaborate this module
with

  CERT_UNIT=<baseline|candidate|loop|depth_count|json_scan|noevent> \
    CERT_MANIFEST=<absolute manifest path> \
    CERT_OUT=<absolute output path> lake env lean probes/install/InstallCertificate.lean

from the repository root, after re-elaborating `LeanLLVM/Refinement/CommaMaskIR.lean`
from source and, for the loop unit, `LeanLLVM/Refinement/CommaMaskLoop.lean` too,
for the depth unit `LeanLLVM/Refinement/DepthCountRefine.lean`, for the window
scanner `LeanLLVM/Refinement/JsonScanIR.lean`, and for the no-event unit
`LeanLLVM/Refinement/JsonStage2NoEventIR.lean` (the fixture guard) and then
`LeanLLVM/Refinement/JsonStage2NoEventWalkAssembly.lean` (its body theorem).
The module imports those freshly built proof modules, checks the statement and
axiom footprint of the theorem that covers the requested unit, and writes one
canonical certificate to `CERT_OUT`:

  schema unit unit_object_sha256 unit_fixture_sha256 unit_marker_sha256
  baseline_object_sha256 candidate_object_sha256 baseline_fixture_sha256
  candidate_fixture_sha256 baseline_marker_sha256 candidate_marker_sha256
  theorem axioms contract target_triple data_layout toolchain_revision

One `key=value` line per field, in that order, ASCII, one terminal LF.  The
certificate holds hashes, not paths, so it is data rather than a source of
build inputs; nothing compiles it.

The producer is not a verifier of a supplied certificate.  It derives the
certificate from the environment it was given -- the manifest's object, fixture
and marker paths, which it hashes itself, the target triple and data layout the
manifest records, and the toolchain revision the repository's
`toolchain-id.sh` prints -- and it checks the theorem, the contract-level
theorem and the axiom footprint in the Lean environment it loaded.  An
externally supplied theorem, type, axiom list or contract is never accepted.
The comma-mask units name `commaContract`'s structure and its linking theorem;
the depth unit names the propositional boundary `depthContract` and its witness,
and the producer checks the covering theorem's type against it by definitional
equality rather than by name.  The depth witness is a proof object the
certificate names, so its axiom footprint is checked against the same budget and
unioned into the serialized `axioms` field; a `sorry`-proved witness cannot ride
along with a clean covering theorem.  The window scanner names the §5 record
`jsonScanContract` and the statement `scanWindowStatement`; the covering theorem
must be a theorem of that statement, and as the body stands there is none: the
statement is unproved, and the refutation `scanWindowStatement_false` is about
the body before its stop word was fixed — so a scanner certificate is
refused at the theorem rather than certified from the statement's text.
The unit dispatch is one table (`theoremNameFor`, `contractNameFor`), not a
fall-through: a unit the producer does not know has no covering theorem and no
contract, and `run_cmd` refuses it by name instead of certifying it under the
comma-mask pair.
Before serializing a fixture hash, the producer compares the file with the
`include_str` string the loaded proof module carries, so a stale module whose
guards ran against different fixture text cannot certify the current bytes.
A failed check writes nothing, so the previously published certificate bytes
are left untouched.
-/
import Lean
import LeanLLVM.Refinement.CommaMaskIR
import LeanLLVM.Refinement.CommaMaskLoop
import LeanLLVM.Refinement.DepthCountRefine
import LeanLLVM.JSON.Refinement.JsonScanIR
import LeanLLVM.JSON.Refinement.JsonStage2NoEventWalkAssembly
import Lean.Util.CollectAxioms

open Lean Elab Command

namespace InstallCertificate

/-! ### The installation binding -/

/-- The serialized schema of an installation certificate. -/
def schemaVersion : String := "leanllvm-install-v1"

/-- The theorem the certificate names for the baseline and the candidate. -/
def theoremName : Name := ``LeanLLVM.Refinement.CommaMaskIR.IR_refines

/-- The same name as it is serialized. -/
def theoremText : String := "LeanLLVM.Refinement.CommaMaskIR.IR_refines"

/-- The theorem the loop unit's certificate names: the framed refinement of the
memory-backed loop to the unrolled candidate within the band the loop's own two
allocations cover. -/
def loopTheoremName : Name :=
  ``LeanLLVM.Refinement.CommaMaskLoop.loop_refines_candidate_within

/-- The same name as it is serialized. -/
def loopTheoremText : String :=
  "LeanLLVM.Refinement.CommaMaskLoop.loop_refines_candidate_within"

/-- The theorem the depth unit's certificate names: the refinement of the
emitted `@depth_count` kernel to the depth fold `depthSpec`. -/
def depthTheoremName : Name :=
  ``LeanLLVM.Refinement.DepthCountRefine.depth_count_refines

/-- The same name as it is serialized. -/
def depthTheoremText : String :=
  "LeanLLVM.Refinement.DepthCountRefine.depth_count_refines"

/-- The theorem the window scanner's certificate names: the refinement of the
emitted `@leanllvm_json_scan_window` body to the model's window step, whose
statement is `JsonScanIR.scanWindowStatement`.  The name has no declaration
behind it — the statement is refuted as the body stands, so no theorem of it can
exist — and the producer refuses the unit by that absence rather than lending it
another unit's theorem.  It is written with a single backtick because a resolved
name literal requires the constant to exist when this module elaborates. -/
def scanTheoremName : Name := `LeanLLVM.Refinement.JsonScanIR.scanWindowLLVM_refines

/-- The same name as it is serialized: the field the certificate and the
selection route's manifest carry. -/
def scanTheoremText : String := "LeanLLVM.Refinement.JsonScanIR.scanWindowLLVM_refines"

/-- The theorem the no-event stage-2 unit's certificate names: the walk
obligation `stage2NoEventBody` satisfies at the record's staging, inhabited from
the dispatch's premise tier.  The theorem's type carries the tier (`hrows`) and
the staging hypothesis, so naming it discloses what the certificate's claim
rests on; the `od_gap_recover` model's body faithfulness is
`docs/contract.md` §7.6's trust row, not a proof this certificate carries. -/
def noeventTheoremName : Name :=
  ``LeanLLVM.Refinement.stage2NoEventWalkObligation_of_staging

/-- The same name as it is serialized. -/
def noeventTheoremText : String :=
  "LeanLLVM.Refinement.stage2NoEventWalkObligation_of_staging"

/-- The no-event unit's boundary: the proposition the obligation's post projects
at a returned value.  It is the only ASCII-named boundary statement for the
unit, and `checkNoEventContract` below requires it to be the constant the
record's post actually uses rather than a proposition beside it. -/
def noeventContractName : Name :=
  ``LeanLLVM.Refinement.stage2NoEventBoundary

/-- The same name as it is serialized. -/
def noeventContractText : String :=
  "LeanLLVM.Refinement.stage2NoEventBoundary"

/-- The theorem that covers a unit, or `none` when the producer knows of none.
`baseline` and `candidate` are covered by `IR_refines`, which relates them; the
loop, the depth counter and the window scanner are covered by their own
statements. -/
def theoremNameFor (unit : String) : Option Name :=
  match unit with
  | "baseline" | "candidate" => some theoremName
  | "loop" => some loopTheoremName
  | "depth_count" => some depthTheoremName
  | "json_scan" => some scanTheoremName
  | "noevent" => some noeventTheoremName
  | _ => none

/-- The serialized form of `theoremNameFor`. -/
def theoremTextFor (unit : String) : Option String :=
  match unit with
  | "baseline" | "candidate" => some theoremText
  | "loop" => some loopTheoremText
  | "depth_count" => some depthTheoremText
  | "json_scan" => some scanTheoremText
  | "noevent" => some noeventTheoremText
  | _ => none

/-- The covering theorem and its serialized name, or `none` for a unit that has
neither: there is no default, so an unknown unit cannot be certified under
another unit's theorem. -/
def coveredBy (unit : String) : Option (Name × String) :=
  match theoremNameFor unit, theoremTextFor unit with
  | some name, some text => some (name, text)
  | _, _ => none

/-- The manifest key a unit's theorem is bound under, when it has a field of its
own: `baseline` and `candidate` are covered by the manifest's global `theorem`
field. -/
def theoremKeyFor (unit : String) : Option String :=
  match unit with
  | "loop" => some "loop_theorem"
  | "depth_count" => some "depth_count_theorem"
  | "json_scan" => some "json_scan_theorem"
  | "noevent" => some "noevent_theorem"
  | _ => none

/-- The contract the certificate names for the comma-mask units. -/
def contractName : Name := ``LeanLLVM.Refinement.commaContract

/-- The same name as it is serialized. -/
def contractText : String := "LeanLLVM.Refinement.commaContract"

/-- The depth unit's boundary.  `commaContract` is a pure
`BitVec 64 → BitVec 64` contract and does not describe a kernel that reads a
buffer through an index array and writes two statistics words, so the depth
certificate names the proposition the depth theorem proves instead. -/
def depthContractName : Name :=
  ``LeanLLVM.Refinement.DepthCountRefine.depthContract

/-- The same name as it is serialized. -/
def depthContractText : String :=
  "LeanLLVM.Refinement.DepthCountRefine.depthContract"

/-- The window scanner's boundary: the §5 record `JsonScanABI.jsonScanContract`,
whose extent, footprint, slot-disjointness and lifetime fields are what
`envForScanWindow_spec` states over.  It is a `ScanContract` value rather than a
`LeanLLVM.Refinement.Contract`, which is why `checkContract` checks its type. -/
def scanContractName : Name := ``LeanLLVM.Refinement.JsonScanABI.jsonScanContract

/-- The same name as it is serialized. -/
def scanContractText : String := "LeanLLVM.Refinement.JsonScanABI.jsonScanContract"

/-- The contract name a unit's certificate serializes: the loop and the two mask
units share the comma contract, and the depth counter and the window scanner each
name their own boundary. -/
def contractNameFor (unit : String) : Option Name :=
  match unit with
  | "baseline" | "candidate" | "loop" => some contractName
  | "depth_count" => some depthContractName
  | "json_scan" => some scanContractName
  | "noevent" => some noeventContractName
  | _ => none

/-- The serialized form of `contractNameFor`. -/
def contractTextFor (unit : String) : Option String :=
  match unit with
  | "baseline" | "candidate" | "loop" => some contractText
  | "depth_count" => some depthContractText
  | "json_scan" => some scanContractText
  | "noevent" => some noeventContractText
  | _ => none

/-- The contract and its serialized name, or `none`: refused on the same terms as
`coveredBy`. -/
def coveredContract (unit : String) : Option (Name × String) :=
  match contractNameFor unit, contractTextFor unit with
  | some name, some text => some (name, text)
  | _, _ => none

/-- The manifest key a unit's contract is bound under, when it has a field of its
own. -/
def contractKeyFor (unit : String) : Option String :=
  match unit with
  | "depth_count" => some "depth_contract"
  | "json_scan" => some "json_scan_contract"
  | "noevent" => some "noevent_contract"
  | _ => none

/-! #### The dispatch, checked

The control for the refusal, and for the arms it must not swallow: each known
unit resolves to its own theorem and contract, and a name the producer does not
know — including the near miss `json-scan` — resolves to nothing, so the
fall-through that lent an unknown unit the comma-mask pair cannot happen. -/

example : coveredBy "baseline" = some (theoremName, theoremText) := by decide
example : coveredBy "candidate" = some (theoremName, theoremText) := by decide
example : coveredBy "loop" = some (loopTheoremName, loopTheoremText) := by decide
example : coveredBy "depth_count" = some (depthTheoremName, depthTheoremText) := by
  decide
example : coveredBy "json_scan" = some (scanTheoremName, scanTheoremText) := by decide
example : coveredBy "noevent" = some (noeventTheoremName, noeventTheoremText) := by
  decide
example : (coveredBy "json-scan").isNone = true := by decide
example : (coveredBy "no-event").isNone = true := by decide
example : (coveredBy "").isNone = true := by decide
example : coveredContract "loop" = some (contractName, contractText) := by decide
example : coveredContract "depth_count" =
    some (depthContractName, depthContractText) := by decide
example : coveredContract "json_scan" =
    some (scanContractName, scanContractText) := by decide
example : coveredContract "noevent" =
    some (noeventContractName, noeventContractText) := by decide
example : (coveredContract "json-scan").isNone = true := by decide
example : (coveredContract "no-event").isNone = true := by decide

-- `Name.toString` is not kernel-reducible, so the spellings the certificate
-- carries are checked by compiled evaluation: a renamed constant or a retyped
-- field fails here rather than shipping in a certificate.
#guard scanTheoremName.toString == scanTheoremText
#guard scanContractName.toString == scanContractText
#guard theoremName.toString == theoremText
#guard loopTheoremName.toString == loopTheoremText
#guard depthTheoremName.toString == depthTheoremText
#guard depthContractName.toString == depthContractText
#guard noeventTheoremName.toString == noeventTheoremText
#guard noeventContractName.toString == noeventContractText

/-- The witness that the depth boundary is proved, not merely named. -/
def depthContractWitness : Name :=
  ``LeanLLVM.Refinement.DepthCountRefine.depthContract_holds

/-- The contract-level theorem that links the named contract to the Lean
functions the emitted-IR theorem relates. -/
def contractTheoremName : Name := ``LeanLLVM.Refinement.byteLoop_refines_swar

/-- The permitted axiom footprint, in the canonical serialized order: the
names sorted by their serialized form in byte order.  This is the footprint
pinned in `LeanLLVMTest/Refinement.lean`; any other set is refused rather than
recorded. -/
def axiomFootprint : List String :=
  ["Classical.choice", "Quot.sound", "propext"]

/-! ### Shapes -/

def isLowerHex (c : Char) : Bool :=
  (48 ≤ c.val && c.val ≤ 57) || (97 ≤ c.val && c.val ≤ 102)

/-- The digest prefix of a `sha256sum` line: 64 lowercase hex digits followed
by the separator. -/
def digestOfLine (line : String) : Option String :=
  let cs := line.toList
  let head := cs.take 64
  if head.length == 64 && head.all isLowerHex then
    match cs.drop 64 with
    | ' ' :: _ => some (String.ofList head)
    | _ => none
  else
    none

/-- A `sha256:<64 lowercase hex>` toolchain revision, terminated by one LF. -/
def revisionOf (text : String) : Option String :=
  let cs := text.toList
  let head := cs.take 7
  let rest := cs.drop 7
  if head == ['s', 'h', 'a', '2', '5', '6', ':'] && rest.length == 65 &&
      rest.getLast? == some '\n' && (rest.dropLast).length == 64 &&
      (rest.dropLast).all isLowerHex then
    some (String.ofList (head ++ rest.dropLast))
  else
    none

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

def isTripleChar (c : Char) : Bool := isNameChar c || c == '-'

def isLayoutChar (c : Char) : Bool := isNameChar c || c == '-' || c == ':'

/-- A nonempty value over a closed character set. -/
def shaped (p : Char → Bool) (s : String) : Bool :=
  !s.isEmpty && s.toList.all p

/-! ### The manifest, read as data

The manifest is the build's `key=value` record.  It is read with a closed
split on the first `=`, blank and `#` lines are skipped, a repeated key is
refused, and only the values this producer needs are read.  Nothing here
evaluates the file. -/

structure Manifest where
  path : String
  entries : List (String × String)

def splitAssignment (line : String) : Option (String × String) :=
  let rec go : List Char → List Char → Option (String × String)
    | [], _ => none
    | '=' :: rest, acc => some (String.ofList acc.reverse, String.ofList rest)
    | c :: rest, acc => go rest (c :: acc)
  go line.toList []

def parseManifest (path text : String) : IO Manifest := do
  if text.toList.contains '\r' then
    throw <| IO.userError s!"manifest {path} is not LF-only"
  let mut entries : List (String × String) := []
  let mut keys : List String := []
  for line in text.splitOn "\n" do
    if line.isEmpty then
      continue
    match line.toList with
    | '#' :: _ => continue
    | _ =>
      match splitAssignment line with
      | none =>
        throw <| IO.userError
          s!"manifest {path} has a line without a key/value separator: {line}"
      | some (key, value) =>
        if keys.contains key then
          throw <| IO.userError s!"manifest {path} repeats the key '{key}'"
        keys := key :: keys
        entries := entries ++ [(key, value)]
  pure { path := path, entries := entries }

def Manifest.lookup? (m : Manifest) (key : String) : Option String :=
  (m.entries.find? fun entry => entry.1 == key).map fun entry => entry.2

def Manifest.require (m : Manifest) (key : String) : IO String := do
  match m.lookup? key with
  | none =>
    throw <| IO.userError s!"manifest {m.path} does not bind '{key}'"
  | some value =>
    if value.isEmpty then
      throw <| IO.userError s!"manifest {m.path} binds an empty '{key}'"
    else
      pure value

/-! ### Files and versions -/

def runCommand (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"{cmd} {String.intercalate " " args.toList} failed with status {out.exitCode}: {out.stderr}"
  pure out.stdout

def sha256File (path : String) : IO String := do
  let stdout ← runCommand "sha256sum" #[path]
  match digestOfLine stdout with
  | some digest => pure digest
  | none =>
    throw <| IO.userError s!"sha256sum reported no digest for {path}"

/-- The toolchain revision, measured by the repository's own helper against
the tree this process runs in.  A supplied revision is never accepted. -/
def observedToolchain : IO String := do
  let stdout ← runCommand "bash" #["probes/install/toolchain-id.sh"]
  match revisionOf stdout with
  | some revision => pure revision
  | none =>
    throw <| IO.userError
      s!"probes/install/toolchain-id.sh printed no toolchain revision: {stdout}"

/-- The hashes and inputs the certificate serializes, all measured from the
files the manifest names. -/
structure Inputs where
  unitObject : String
  unitFixture : String
  unitMarker : String
  baselineObject : String
  candidateObject : String
  baselineFixture : String
  candidateFixture : String
  baselineMarker : String
  candidateMarker : String
  targetTriple : String
  dataLayout : String
  toolchainRevision : String

def gather (m : Manifest) (unit triple layout : String) : IO Inputs := do
  let baselineObjectPath ← m.require "baseline"
  let candidateObjectPath ← m.require "candidate"
  let baselineFixturePath ← m.require "baseline_fixture"
  let candidateFixturePath ← m.require "candidate_fixture"
  let baselineMarkerPath ← m.require "baseline_marker"
  let candidateMarkerPath ← m.require "candidate_marker"
  let unitObjectPath ← m.require unit
  let unitFixturePath ← m.require s!"{unit}_fixture"
  let unitMarkerPath ← m.require s!"{unit}_marker"
  -- The parsed fixtures the loaded theorem is about are the `include_str`
  -- strings the proof module carries.  If the module was not elaborated from
  -- the current fixture bytes, it is stale: hashing those bytes would bind the
  -- certificate to text the loaded proof never parsed.  Refuse instead.
  let baselineFixtureText ← IO.FS.readFile baselineFixturePath
  unless baselineFixtureText == LeanLLVM.Refinement.CommaMaskIR.baselineSrc do
    throw <| IO.userError
      s!"the loaded proof module was not elaborated from the current baseline fixture {baselineFixturePath}"
  let candidateFixtureText ← IO.FS.readFile candidateFixturePath
  unless candidateFixtureText == LeanLLVM.Refinement.CommaMaskIR.candidateSrc do
    throw <| IO.userError
      s!"the loaded proof module was not elaborated from the current candidate fixture {candidateFixturePath}"
  -- `CommaMaskLoop` carries the printed loop fixture the same way, so the same
  -- staleness argument applies when the requested unit is the loop.
  if unit == "loop" then
    let loopFixtureText ← IO.FS.readFile unitFixturePath
    unless loopFixtureText == LeanLLVM.Refinement.CommaMaskLoop.loopSrc do
      throw <| IO.userError
        s!"the loaded proof module was not elaborated from the current loop fixture {unitFixturePath}"
  -- The depth kernel's fixture is read through `include_str` by
  -- `DepthCountRefine`, so the same check applies to it.
  if unit == "depth_count" then
    let depthFixtureText ← IO.FS.readFile unitFixturePath
    unless depthFixtureText == LeanLLVM.Refinement.DepthCountRefine.src do
      throw <| IO.userError
        s!"the loaded proof module was not elaborated from the current depth fixture {unitFixturePath}"
  -- `JsonScanIR` pins the scanner's fixture through `include_str` too, so a
  -- scanner certificate is held to the same check.
  if unit == "json_scan" then
    let scanFixtureText ← IO.FS.readFile unitFixturePath
    unless scanFixtureText == LeanLLVM.Refinement.JsonScanIR.scanWindowBodySrc do
      throw <| IO.userError
        s!"the loaded proof module was not elaborated from the current json_scan fixture {unitFixturePath}"
  -- `JsonStage2NoEventIR` pins the no-event emission through `include_str`, so
  -- the certificate's fixture hash is bound to the text the body theorem's
  -- module parsed, not to whatever file the manifest happens to name.
  if unit == "noevent" then
    let noeventFixtureText ← IO.FS.readFile unitFixturePath
    unless noeventFixtureText == LeanLLVM.Refinement.JsonStage2NoEventIR.stage2NoEventSrc do
      throw <| IO.userError
        s!"the loaded proof module was not elaborated from the current noevent fixture {unitFixturePath}"
  pure {
    unitObject := (← sha256File unitObjectPath)
    unitFixture := (← sha256File unitFixturePath)
    unitMarker := (← sha256File unitMarkerPath)
    baselineObject := (← sha256File baselineObjectPath)
    candidateObject := (← sha256File candidateObjectPath)
    baselineFixture := (← sha256File baselineFixturePath)
    candidateFixture := (← sha256File candidateFixturePath)
    baselineMarker := (← sha256File baselineMarkerPath)
    candidateMarker := (← sha256File candidateMarkerPath)
    targetTriple := triple
    dataLayout := layout
    toolchainRevision := (← observedToolchain)
  }

/-! ### The environment checks -/

/-- The proposition the depth unit's certificate relies on, restated here from
the kernel's hypotheses and conclusion.  The producer never accepts a supplied
statement: this is compared with the covering theorem's type and with the named
contract's definition, so a renamed or edited contract does not certify. -/
def depthProposition : TermElabM Lean.Expr := do
  let expected ← Term.elabType (←
    `(∀ (calls : LeanLLVM.Calls) (pbuf pidx pstats : Nat) (m0 : LeanLLVM.Mem)
        (tokens : List UInt8) (idxs : Nat → Nat) (n : Nat)
        (hn : n < 2^63) (hlen : tokens.length = n)
        (hidx : ∀ (k : Nat), k < n →
          LeanLLVM.readBytes m0 (pidx + k * 4) 4 =
            some (LeanLLVM.natToBytes (idxs k) 4))
        (hfit : ∀ (k : Nat), k < n → idxs k < 2^32)
        (hbuf : ∀ (k : Nat) (hk : k < n),
          LeanLLVM.readBytes m0 (pbuf + idxs k) 1 =
            some [tokens.get ⟨k, by rw [hlen]; exact hk⟩]),
        LeanLLVM.runFuel calls (n + 2)
            LeanLLVM.Refinement.DepthCountRefine.depthFunction
            (LeanLLVM.Refinement.DepthCountRefine.start m0 pbuf pidx pstats
              (BitVec.ofNat 64 n))
          = LeanLLVM.Refinement.DepthCountRefine.Result calls m0 pstats tokens))
  -- The quotation's universe and type metavariables must be assigned before the
  -- expression is compared: `isDefEq` on an expression carrying a live level
  -- metavariable fails with an unknown-universe error rather than deciding.
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars expected

/-- The statement the no-event body theorem must have: the walk obligation at
`stage2GapRecover` and the record's staging, from the dispatch's rows at
`Γ_stage2_noevent`'s precondition.  The rows are the premise tier the theorem
assumes; naming the theorem discloses it.  The `gap` is fixed to
`stage2GapRecover`, whose body faithfulness is `docs/contract.md` §7.6's trust
row rather than a proof, and the four staged objects are the hypothesis
`Γ_stage2_noevent.pre` does not carry. -/
def noeventProposition : TermElabM Lean.Expr := do
  let expected ← Term.elabType (←
    `(∀ {stk e c d : Nat},
        (∀ (a12 : List LeanLLVM.Value) (mem : LeanLLVM.Mem) (next : Nat),
          LeanLLVM.Refinement.Γ_stage2_noevent.pre a12 mem next →
          LeanLLVM.Refinement.stage2NoEventStagedPre a12 mem next stk e c d →
          LeanLLVM.Refinement.Stage2NoEventWalkRows
            (LeanLLVM.Refinement.stage2NoEventCalls
              LeanLLVM.Refinement.stage2GapRecover) mem 27) →
        LeanLLVM.Refinement.Stage2NoEventWalkObligation
          LeanLLVM.Refinement.stage2GapRecover stk e c d))
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars expected

/-- The no-event boundary is a proposition parameterised by the call's input,
the pre-state and the returned memory and value.  The named definition must be
that shape, and it must be the constant the unit's post projects — a renamed or
unrelated proposition beside the post does not certify. -/
def checkNoEventContract : TermElabM Unit := do
  let info ← getConstInfo noeventContractName
  match info with
  | ConstantInfo.defnInfo _ => pure ()
  | _ => throwError m!"{noeventContractName} is not a definition"
  let expected ← Term.elabType (←
    `(List LeanLLVM.Value → LeanLLVM.Mem → Nat → LeanLLVM.Mem →
        LeanLLVM.Value → Prop))
  Term.synthesizeSyntheticMVarsNoPostponing
  let typeOk ← Lean.Meta.withNewMCtxDepth do Lean.Meta.isDefEq info.type expected
  unless typeOk do
    throwError m!"{noeventContractName} is not the no-event boundary proposition"
  let postInfo ← getConstInfo ``LeanLLVM.Refinement.stage2NoEventPost
  let postValue ←
    match postInfo with
    | ConstantInfo.defnInfo defn => pure defn.value
    | _ => throwError m!"LeanLLVM.Refinement.stage2NoEventPost is not a definition"
  unless postValue.getUsedConstants.contains noeventContractName do
    throwError m!"{noeventContractName} is not the boundary the no-event post projects"

/-- The theorem that covers `unit` must be a theorem of exactly the statement the
installation relies on: `IR_refines` for the candidate and the baseline, the
framed loop-to-candidate refinement within the loop's own allocations for the
loop, the kernel-to-`depthSpec` statement for the depth counter, and the
scanner's own `scanWindowStatement`.  Each is compared by definitional equality
against a statement this module holds, so a theorem about some other proposition
does not certify however it is named. -/
def checkTheorem (unit : String) (name : Name) : TermElabM Unit := do
  let info ← getConstInfo name
  match info with
  | ConstantInfo.thmInfo _ => pure ()
  | _ => throwError m!"{name} is not a theorem"
  -- The scanner's statement is a proposition definition, so a theorem of it
  -- carries that constant as its type rather than a written-out `∀`; it is
  -- compared with the statement itself, not with a restatement of it.
  let expected ←
    if unit == "depth_count" then
      depthProposition
    else if unit == "json_scan" then
      pure (Lean.mkConst ``LeanLLVM.Refinement.JsonScanIR.scanWindowStatement)
    else if unit == "noevent" then
      noeventProposition
    else
      Term.elabType (←
        if unit == "loop" then
          `(∀ (x : BitVec 64) (o : LeanLLVM.Outcome),
            LeanLLVM.Beh LeanLLVM.noCalls
                LeanLLVM.Refinement.CommaMaskLoop.loopFunction [LeanLLVM.Value.int 64 x] o →
              ∃ o', LeanLLVM.Beh LeanLLVM.noCalls
                  LeanLLVM.Refinement.CommaMaskIR.candidateFunction
                  [LeanLLVM.Value.int 64 x] o' ∧
                o.AgreesOutside (LeanLLVM.Refinement.CommaMaskLoop.loopFrame x) o')
        else
          `(∀ calls, LeanLLVM.Refines calls
            LeanLLVM.Refinement.CommaMaskIR.candidateFunction
            LeanLLVM.Refinement.CommaMaskIR.baselineFunction))
  unless unit == "json_scan" || info.type.isForall do
    throwError m!"{name} is not a universally quantified statement"
  let ok ← Lean.Meta.withNewMCtxDepth do Lean.Meta.isDefEq info.type expected
  unless ok do
    throwError m!"{name} does not state the expected refinement"
  -- The depth unit's certificate names a contract.  The covering theorem must
  -- be that contract's statement definitionally, not merely a proposition that
  -- happens to match a restatement here.
  if unit == "depth_count" then
    let contractOk ← Lean.Meta.withNewMCtxDepth do
      Lean.Meta.isDefEq info.type (Lean.mkConst depthContractName)
    unless contractOk do
      throwError m!"{name} is not definitionally the named depth contract"
  pure ()

/-- The depth boundary is a proposition, not a `Contract` instance: the kernel's
boundary includes the memory hypotheses the pure structure cannot express.  The
named definition must be that proposition (§ its value, not its name), and the
named witness must be a theorem of it, so the certificate's `contract` field
names a proved statement rather than a predicate beside one. -/
def checkDepthContract : TermElabM Unit := do
  let info ← getConstInfo depthContractName
  let value ←
    match info with
    | ConstantInfo.defnInfo defn => pure defn.value
    | _ => throwError m!"{depthContractName} is not a definition"
  let prop ← depthProposition
  let typeOk ← Lean.Meta.withNewMCtxDepth do
    Lean.Meta.isDefEq info.type (Lean.mkSort Lean.Level.zero)
  unless typeOk do
    throwError m!"{depthContractName} is not a proposition"
  let valueOk ← Lean.Meta.withNewMCtxDepth do Lean.Meta.isDefEq value prop
  unless valueOk do
    throwError m!"{depthContractName} is not the depth kernel's boundary"
  let witnessInfo ← getConstInfo depthContractWitness
  match witnessInfo with
  | ConstantInfo.thmInfo _ => pure ()
  | _ => throwError m!"{depthContractWitness} is not a theorem"
  let witnessOk ← Lean.Meta.withNewMCtxDepth do
    Lean.Meta.isDefEq witnessInfo.type prop
  unless witnessOk do
    throwError m!"{depthContractWitness} does not prove {depthContractName}"
  pure ()

/-- The named contract must be the contract structure's value, and the
contract-level theorem must state the relation that links it to the two Lean
functions.  The depth unit's boundary is the proposition `checkDepthContract`
checks instead, and the window scanner's is the §5 record `jsonScanContract`,
whose type is the check. -/
def checkContract (unit : String) (contract : Name) : TermElabM Unit := do
  if unit == "depth_count" then
    checkDepthContract
  else if unit == "noevent" then
    checkNoEventContract
  else if unit == "json_scan" then
    let contractInfo ← getConstInfo contract
    match contractInfo with
    | ConstantInfo.defnInfo _ => pure ()
    | ConstantInfo.opaqueInfo _ => pure ()
    | _ => throwError m!"{contract} is not a definition"
    let contractType ←
      Term.elabType (← `(LeanLLVM.Refinement.JsonScanABI.ScanContract))
    let ok ← Lean.Meta.withNewMCtxDepth do Lean.Meta.isDefEq contractInfo.type contractType
    unless ok do
      throwError m!"{contract} is not a LeanLLVM.Refinement.JsonScanABI.ScanContract"
  else
    let contractInfo ← getConstInfo contract
    match contractInfo with
    | ConstantInfo.defnInfo _ => pure ()
    | ConstantInfo.opaqueInfo _ => pure ()
    | _ => throwError m!"{contractName} is not a definition"
    let contractType ← Term.elabType (← `(LeanLLVM.Refinement.Contract))
    let ok ← Lean.Meta.withNewMCtxDepth do Lean.Meta.isDefEq contractInfo.type contractType
    unless ok do
      throwError m!"{contractName} is not a LeanLLVM.Refinement.Contract"
    let theoremInfo ← getConstInfo contractTheoremName
    match theoremInfo with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError m!"{contractTheoremName} is not a theorem"
    let expected ← Term.elabType (← `(LeanLLVM.Refinement.commaContract ⊢
      LeanLLVM.Refinement.byteLoop ⊑ LeanLLVM.Refinement.swar))
    let ok ← Lean.Meta.withNewMCtxDepth do Lean.Meta.isDefEq theoremInfo.type expected
    unless ok do
      throwError m!"{contractTheoremName} does not state the contract refinement"

/-- The axioms a named declaration relies on, read from the environment rather
than from printed output, with `sorryAx` refused by name. -/
def collectFootprint (name : Name) : CommandElabM (List String) := do
  let axioms ← Lean.collectAxioms name
  let names := axioms.toList.map fun n => n.toString
  if names.contains "sorryAx" then
    throwError m!"{name} depends on sorryAx"
  pure names

/-- The covering theorem's axiom footprint must be exactly the standard pinned
set. -/
def checkAxioms (name : Name) : CommandElabM (List String) := do
  let names ← collectFootprint name
  unless names.length == axiomFootprint.length do
    throwError m!"{name} depends on axioms {names}, not {axiomFootprint}"
  for required in axiomFootprint do
    unless names.contains required do
      throwError m!"{name} does not depend on {required}; footprint {names}"
  pure names

/-- A proof object the certificate names beside the covering theorem — the
depth boundary's witness — is held to the same budget.  It may rely on nothing
outside the pinned set, and `sorryAx` is refused by `collectFootprint`.  Without
this check a `sorry`-proved witness would ride along with a clean covering
theorem, because the certificate names both. -/
def checkWitnessAxioms (witness : Name) : CommandElabM (List String) := do
  let names ← collectFootprint witness
  let outside := names.filter fun n => !axiomFootprint.contains n
  unless outside.isEmpty do
    throwError m!"{witness} depends on axioms {outside}, outside the permitted footprint {axiomFootprint}"
  pure names

/-- The certificate's `axioms` field: the union of the footprints the named
proof objects rely on, in the canonical pinned order.  A name outside that set
cannot appear in the union: the covering theorem's footprint is exactly the
pinned set and `checkWitnessAxioms` refuses anything else. -/
def canonicalAxioms (names : List String) : List String :=
  let unique := names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []
  axiomFootprint.filter (fun n => unique.contains n) ++
    unique.filter (fun n => !axiomFootprint.contains n)

/-! ### Publication -/

def render (unit theoremField contractField : String) (inputs : Inputs)
    (axioms : List String) : String :=
  let lines : List String := [
    s!"schema={schemaVersion}",
    s!"unit={unit}",
    s!"unit_object_sha256={inputs.unitObject}",
    s!"unit_fixture_sha256={inputs.unitFixture}",
    s!"unit_marker_sha256={inputs.unitMarker}",
    s!"baseline_object_sha256={inputs.baselineObject}",
    s!"candidate_object_sha256={inputs.candidateObject}",
    s!"baseline_fixture_sha256={inputs.baselineFixture}",
    s!"candidate_fixture_sha256={inputs.candidateFixture}",
    s!"baseline_marker_sha256={inputs.baselineMarker}",
    s!"candidate_marker_sha256={inputs.candidateMarker}",
    s!"theorem={theoremField}",
    s!"axioms={String.intercalate "," axioms}",
    s!"contract={contractField}",
    s!"target_triple={inputs.targetTriple}",
    s!"data_layout={inputs.dataLayout}",
    s!"toolchain_revision={inputs.toolchainRevision}"
  ]
  String.intercalate "\n" lines ++ "\n"

/-- Publish in one rename, so a reader sees the previous bytes or the whole
new certificate.  The temporary file is removed if publication fails. -/
def publish (path contents : String) : IO Unit := do
  let pid ← IO.Process.getPID
  let tmp := path ++ s!".tmp-{pid}"
  try
    IO.FS.writeFile tmp contents
    IO.FS.rename tmp path
  catch err =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw err

def requireEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | none => throw <| IO.userError s!"{name} is not set"
  | some value =>
    if value.isEmpty then
      throw <| IO.userError s!"{name} is empty"
    else
      pure value

def requireAbsolute (name value : String) : IO Unit := do
  unless (System.FilePath.mk value).isAbsolute do
    throw <| IO.userError s!"{name} must be an absolute path: {value}"

end InstallCertificate

open InstallCertificate

run_cmd do
  let unit ← liftIO (requireEnv "CERT_UNIT")
  -- The unit dispatch is the certificate's own table, not a fall-through: a unit
  -- with no covering theorem or contract is refused before any input is read.
  let some (theoremNm, theoremTxt) := coveredBy unit
    | throwError s!"CERT_UNIT '{unit}' has no covering theorem; refusing to certify it under {theoremText}"
  let some (contractNm, contractTxt) := coveredContract unit
    | throwError s!"CERT_UNIT '{unit}' has no contract; refusing to certify it under {contractText}"
  let manifestPath ← liftIO (requireEnv "CERT_MANIFEST")
  let outPath ← liftIO (requireEnv "CERT_OUT")
  liftIO do
    requireAbsolute "CERT_MANIFEST" manifestPath
    requireAbsolute "CERT_OUT" outPath
  let manifestText ← liftIO (IO.FS.readFile manifestPath)
  let manifest ← liftIO (parseManifest manifestPath manifestText)
  if let some declared := manifest.lookup? "schema" then
    unless declared == schemaVersion do
      throwError s!"manifest {manifestPath} has schema '{declared}', not '{schemaVersion}'"
  -- The manifest's global pair names the comma-mask units' statement for every
  -- request, as it always has; a unit with a field of its own is checked beside
  -- it below.
  let manifestTheorem ← liftIO (manifest.require "theorem")
  unless manifestTheorem == theoremText do
    throwError s!"manifest {manifestPath} names theorem '{manifestTheorem}', not '{theoremText}'"
  let manifestContract ← liftIO (manifest.require "contract")
  unless manifestContract == contractText do
    throwError s!"manifest {manifestPath} names contract '{manifestContract}', not '{contractText}'"
  -- A unit with a theorem or contract field of its own must have it bound, and
  -- bound to its own statement: the loop, the depth counter and the scanner.
  if let some key := theoremKeyFor unit then
    let bound ← liftIO (manifest.require key)
    unless bound == theoremTxt do
      throwError s!"manifest {manifestPath} names {key} '{bound}', not '{theoremTxt}'"
  if let some key := contractKeyFor unit then
    let bound ← liftIO (manifest.require key)
    unless bound == contractTxt do
      throwError s!"manifest {manifestPath} names {key} '{bound}', not '{contractTxt}'"
  let target ← liftIO (manifest.require "target")
  let triple ← liftIO (manifest.require "triple")
  unless target == triple do
    throwError s!"manifest {manifestPath} has target '{target}' but triple '{triple}'"
  unless shaped isTripleChar triple do
    throwError s!"manifest {manifestPath} has a malformed target triple '{triple}'"
  let layout ← liftIO (manifest.require "datalayout")
  unless shaped isLayoutChar layout do
    throwError s!"manifest {manifestPath} has a malformed data layout '{layout}'"
  let inputs ← liftIO (gather manifest unit triple layout)
  liftTermElabM (checkTheorem unit theoremNm)
  liftTermElabM (checkContract unit contractNm)
  let theoremAxioms ← checkAxioms theoremNm
  -- The serialized field is canonical order for every unit, not only the depth
  -- counter: `Lean.collectAxioms` returns an unordered set, so the raw list is
  -- permutation-dependent, while the selector reproduces this file byte for byte
  -- and therefore requires one order.
  let axioms ←
    if unit == "depth_count" then do
      let witnessAxioms ← checkWitnessAxioms depthContractWitness
      pure (canonicalAxioms (theoremAxioms ++ witnessAxioms))
    else
      pure (canonicalAxioms theoremAxioms)
  liftIO (publish outPath (render unit theoremTxt contractTxt inputs axioms))
