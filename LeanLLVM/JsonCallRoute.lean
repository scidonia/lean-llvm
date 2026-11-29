/-
The JSON pipeline's call route: the wrapper's contract, the domain the record
excludes, and the native entry point.

`JsonPipelineContract` states `Γ_pipeline_units` — the record
`pipeline_satisfies_at_stage2_of_exitStage2` proves the pinned body satisfies —
and `JsonPipelineSpec.pipelineSpecPre` states the record's domain: the staging
above, the parser's input bound, and the two limit exclusions.  Both are
statements about `Mem`, the proof layer's association list, and about
`List Value` arguments.  Neither is a caller's contract: a caller has bytes and
buffers, not an association list, and a caller that hands the pipeline a
document it has not staged is outside the record without being told so.

This module states the wrapper's contract in the pipeline's own vocabulary:

* `RouteLayout` and `stagedStore` are what the wrapper *builds* — the padded
  document window with its three zero-prefix bytes and thirty-two byte
  read-past tail, the POS8 table, the four scratch objects, the two escape-list
  objects, the arena and the event stream, and the five cursor slots;
* `routePre` is what the wrapper *requires* of its caller: a document `admission`
  admits, a base with room for the prefix, the capacities the four growing
  buffers need, the two cursors' 64-bit room, and the pairwise separation of the
  staged regions;
* `routeStaging` proves that the built staging *is* `pipelineStaging` at the
  route's arguments — so a route that establishes `routePre` discharges
  `Γ_pipeline_units`'s precondition by construction rather than by assertion;
* `routePost` is `pipelineUnitsPost` read at those arguments, and
  `routePost_observe` is its caller-visible projection: the verdict word, the
  four cursor values, the refusal offset, the entry stream, the escape list,
  the arena and the event stream.

# The document decision, and what answers outside the domain

The document side is the kernel's own decision, not a second reading of the
record's limits.  `admission` (`LeanLLVM/JsonKernelDomain.lean`) is the certified
predicate, its clauses are separate checkers with separate certificates
(`LeanLLVM/JsonKernelCertificate.lean`), and `documentDecision` turns it into the
route's three outcomes:

* `admitted` — the pipeline answers the document: an accepted value, or its
  refusal, read off `RouteResult`;
* `refused` — outside the domain, and the scalar reference parser refuses it, so
  the route reports the reference's own `ParseError` and position;
* `fallback` — outside the domain, and the reference parser accepts it, so the
  reference's tape is the answer and `decodeTape` its value.

The last two are the fallback: the reference parser is *the* implementation for
a document `admission` does not admit, and it is consulted nowhere else.  It is
not a pre-filter on the fast path — a document the predicate admits is never
handed to it.  The domain is therefore exactly what the certified checkers
decide, and the four classes the record excludes are the clauses that narrow it:

* **the empty document** — `pipelineStaging` carries `0 < bs.length` because
  `Γ_utf8.pre` and its post both require it;
* **the input bound** — `Limits.default.maxInput`;
* **depth and token exhaustion** — the ABI carries no depth or token limit, so
  `pipelineSpecPre` excludes documents the reference refuses with
  `.depthExceeded` or `.outOfCapacity`;
* **the reference's character policy** — RFC 7493 §2.1's restrictions on
  surrogates and noncharacters, which the ABI has no slot for.

`layoutRefusal` names the caller-side layout failures the record's staging reads
(prefix room, reserved arm bits, the four capacities, the two cursors' room, the
32-bit document bound, separation).  `checkRoute` is the pair: the document
decision first, and the layout only when the document is admitted and the
pipeline will be called.  `routePre` is what the shell accepts, and
`routeSpecPre` derives `pipelineSpecPre` from it through
`admitted_documentDomain`, the certificate read at the shell's decision — no
clause is asserted without a proof.

# The executable route, and what it observed

`probes/json/route/` is the route: `RouteMain.lean` imports `admission` and
`parseBytes` from the library (one shell, not two), stages the document in this
module's shape, and prints the outcome; `shim.c` is the adapter, and `build.sh`
compiles the kernel, links the object and asserts the symbol is imported.
`check.sh` compares the Lean route's output with a C driver on every admitted
default-profile corpus row, asserts each fallback answer against the manifest,
measures the depth boundary on both sides of the reference's 128 and the native
walk's 520, and pins the fourteen policy rows with the reference's reason and
byte.  The cuts that redden each of those assertions are recorded in the probe's
README and in `docs/json-route-evidence.md`.

# The native entry point, and what is missing for a Lean program to call it

`pipeline.h`'s symbol is `leanllvm_json_pipeline`, and `nativePipeline` below
declares it at the ABI's address level.  That declaration is not a route: a
Lean program cannot obtain the address of a `ByteArray`'s bytes, because the
only accessor is the runtime's C API (`lean_sarray_cptr`), and no term in
`Init` or `Std` exposes it.  `nativeAdapterSymbol` names the adapter the route's Lean caller uses — a C shim
taking `ByteArray` arguments, extracting their data pointers, staging them, and
returning the output bytes; `probes/json/route/shim.c` is that adapter, and
`kernel/json/README.md` states the other half: "`lake` does not build the
kernel: it is a C unit of the identity, route and bench scripts, not of the
Lean library."  What remains outside the proofs is named rather than assumed, in
`missingBridgePieces`, and the caller's side of the adapter's bytes is stated:
`decodeRouteCall` reads the ten-word header, the arena at its used extent and the
event stream at its reported cursor, `decodeRecords` reads that stream back into
the trace, and `routeView_decodes` states what a caller gets at the proved
relation.

The executable route lives in `probes/json/route/` as a probe: a Lean module
that imports the library's decision and parser (the kernel is outside Lake, so
the route cannot be a `lake` target) plus the C adapter, built with `lake env
lean -c`, `leanc` and `clang` through the flake, exactly as `probes/app/` drives
the comma-mask seam.  Its `check.sh` asserts that the route's output equals a C
driver's on every admitted default-profile corpus row, that each fallback answer
agrees with the manifest, and that the empty, over-bound, depth-129+ and
fourteen policy documents fall back with the reference's own answers.  The
probe's decision is the two-phase equivalent: the native phase-one verdict
(delimiter lanes, bounds), then the probe's native policy scan
(`probes/json/route/policy.c`) when a quote-or-backslash candidate exists;
the library's `policyRefusal` and `admission` are both retained as the
suite's oracles, and `check.sh` asserts agreement.  The fallback's answer is
`parseBytes`'s.  What the probe does not establish is
the step from the semantics to the object; see `missingBridgePieces`, the
docstring of `nativePipeline`, and the artifact boundary recorded in
`docs/json-route-artifact-boundaries.md`.
-/
import LeanLLVM.JSON.Refinement.JsonPipelineSpec
import LeanLLVM.JSON.Refinement.JsonStage2TokenCorrespondence
import LeanLLVM.JsonKernelCertificate

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonEntryIR (pos8Table pos8Table_length)
open LeanLLVM.Refinement.JsonS1MasksIR (carrySlot)

/-! ### A staged byte store

The wrapper builds a memory by writing the bytes it stages at the addresses the
caller's layout names.  `StagedRegion` is one such write; `store` is the memory
it builds; `extents` is the list of `(address, length)` pairs the record's
separation and read sets are stated over. -/
structure StagedRegion where
  /-- The base address the bytes are written at. -/
  addr : Nat
  /-- The bytes the wrapper stages there; its length is the region's extent. -/
  bytes : List UInt8
deriving Repr, DecidableEq

namespace StagedRegion

/-- The memory a list of staged writes builds.  The fold's order does not
matter at separated addresses; the lemmas below only use that the region they
read is one of the writes and every other write is disjoint from it. -/
def store (rs : List StagedRegion) (m : Mem) : Mem :=
  rs.foldr (fun r m => writeBytes m r.addr r.bytes) m

/-- One staged region's `(address, length)` pair. -/
def extent (r : StagedRegion) : Nat × Nat := (r.addr, r.bytes.length)

/-- The staged regions' extents, in order. -/
def extents (rs : List StagedRegion) : List (Nat × Nat) := rs.map extent

/-- The separation `DisjointRegions` states, at two staged regions. -/
def sep (r s : StagedRegion) : Prop :=
  r.addr + r.bytes.length ≤ s.addr ∨ s.addr + s.bytes.length ≤ r.addr

theorem sep_comm {r s : StagedRegion} (h : sep r s) : sep s r := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

end StagedRegion

/-! ### Reads through a store

Two facts carry every read the staging's clauses need: a write at `start` leaves
a range outside `[start, start + bs.length)` alone, and a read inside a written
range returns the written bytes from the requested offset. -/

/-- A write leaves a read whose range is entirely below or above it unchanged. -/
theorem readBytes_writeBytes_outside (m : Mem) (bs : List UInt8) :
    ∀ {start a k : Nat}, start + bs.length ≤ a ∨ a + k ≤ start →
      readBytes (writeBytes m start bs) a k = readBytes m a k
  | start, a, 0, _ => by simp only [readBytes]
  | start, a, k + 1, h => by
      have ha : a < start ∨ start + bs.length ≤ a := by
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl (by omega)
      simp only [readBytes]
      rw [readByte_writeBytes_outside m bs ha]
      cases hr : readByte m a with
      | none => rfl
      | some b =>
          have h' : start + bs.length ≤ a + 1 ∨ (a + 1) + k ≤ start := by
            rcases h with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          rw [readBytes_writeBytes_outside m bs (start := start) (a := a + 1) (k := k) h']

/-- A read inside a written range returns the written bytes from the requested
offset.  This is the byte-level content of a staged region: the write is the
last one applied at its own address, so the bytes below it shadow whatever the
memory held. -/
theorem readBytes_writeBytes_from (m : Mem) (bs : List UInt8) (a j k : Nat)
    (h : j + k ≤ bs.length) :
    readBytes (writeBytes m a bs) (a + j) k = some ((bs.drop j).take k) := by
  have hsame : readBytes (writeBytes m a bs) a bs.length = some bs :=
    readBytes_writeBytes_same m bs
  have hsplit : bs.length = j + (bs.length - j) := by omega
  rw [hsplit] at hsame
  obtain ⟨-, h2⟩ := readBytes_split (writeBytes m a bs) a j (bs.length - j) hsame
  have hk : bs.length - j = k + (bs.length - j - k) := by omega
  rw [hk] at h2
  obtain ⟨h3, -⟩ :=
    readBytes_split (writeBytes m a bs) (a + j) k (bs.length - j - k) h2
  exact h3

/-- Every write in the list is outside the read's range, so the read is the
underlying memory's. -/
theorem readBytes_store_outside {rs : List StagedRegion} {m : Mem} {a k : Nat}
    (h : ∀ r ∈ rs, r.addr + r.bytes.length ≤ a ∨ a + k ≤ r.addr) :
    readBytes (StagedRegion.store rs m) a k = readBytes m a k := by
  induction rs generalizing m with
  | nil => simp only [StagedRegion.store, List.foldr_nil]
  | cons r rest ih =>
      show readBytes (writeBytes (StagedRegion.store rest m) r.addr r.bytes) a k =
        readBytes m a k
      rw [readBytes_writeBytes_outside (StagedRegion.store rest m) r.bytes
        (start := r.addr) (a := a) (k := k) (h r (List.mem_cons_self ..))]
      exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- A read of a region's own bytes through the store: the region is one of the
writes, and the write's bytes are the last thing at its own address, so the read
inside it returns them. -/
theorem readBytes_store_at {rs : List StagedRegion} {m : Mem} {r : StagedRegion}
    (hmem : r ∈ rs) (hsep : DisjointRegions (StagedRegion.extents rs))
    (j k : Nat) (hjk : j + k ≤ r.bytes.length) :
    readBytes (StagedRegion.store rs m) (r.addr + j) k =
      some ((r.bytes.drop j).take k) := by
  induction rs generalizing m with
  | nil => simp at hmem
  | cons s rest ih =>
      show readBytes (writeBytes (StagedRegion.store rest m) s.addr s.bytes)
        (r.addr + j) k = some ((r.bytes.drop j).take k)
      simp only [DisjointRegions, StagedRegion.extents, List.map_cons,
        List.pairwise_cons] at hsep
      obtain ⟨hsx, hsrest⟩ := hsep
      by_cases hsr : s = r
      · subst hsr
        exact readBytes_writeBytes_from (StagedRegion.store rest m) s.bytes s.addr j k hjk
      · have hmem' : r ∈ rest := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm hsr
          · exact h
        have hsep_sr : s.addr + s.bytes.length ≤ r.addr ∨
            r.addr + r.bytes.length ≤ s.addr := by
          have := hsx (StagedRegion.extent r) (List.mem_map_of_mem hmem')
          simpa only [StagedRegion.extent] using this
        rw [readBytes_writeBytes_outside (StagedRegion.store rest m) s.bytes
          (start := s.addr) (a := r.addr + j) (k := k) ?_]
        · exact ih hmem' hsrest
        · rcases hsep_sr with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)

/-- The region's own extent is present: a read of any prefix length returns the
staged bytes' prefix. -/
theorem hasBytes_store_of_mem {rs : List StagedRegion} {m : Mem} {r : StagedRegion}
    (hmem : r ∈ rs) (hsep : DisjointRegions (StagedRegion.extents rs))
    (k : Nat) (hk : k ≤ r.bytes.length) :
    HasBytes (StagedRegion.store rs m) r.addr k :=
  ⟨(r.bytes.take k), by
    have := readBytes_store_at (m := m) hmem hsep 0 k (by omega)
    simpa using this⟩

/-- A store read of a region's whole staged bytes. -/
theorem store_read_full {rs : List StagedRegion} {m : Mem} {r : StagedRegion}
    (hmem : r ∈ rs) (hsep : DisjointRegions (StagedRegion.extents rs)) :
    readBytes (StagedRegion.store rs m) r.addr r.bytes.length = some r.bytes := by
  have h := readBytes_store_at (m := m) hmem hsep 0 r.bytes.length (by omega)
  rw [Nat.add_zero, List.drop_zero, List.take_length] at h
  exact h

/-! ### The route's layout and the staging it builds

Addresses and capacities are the caller's; the bytes are the wrapper's. -/
structure RouteLayout where
  base : Nat
  tab : Nat
  sc : Nat
  mkSlot : Nat
  entw : Nat
  ep : Nat
  nk : Nat
  xp : Nat
  nxp : Nat
  xcarry : Nat
  dst : Nat
  ndst : Nat
  ev : Nat
  nev : Nat
  err : Nat
  epcap : Nat
  xpcap : Nat
  dstcap : Nat
  evcap : Nat
  arm : Nat
  nxp0 : Nat
  ndst0 : Nat
  nev0 : Nat
deriving Repr, DecidableEq

/-- The padded document window's block count, in bytes: the document's
`pipelineBlocks` blocks of sixty-four bytes. -/
def routeBlocks (doc : List UInt8) : Nat := 64 * pipelineBlocks doc.length

/-- The document's padded window: the three zero bytes `Γ_utf8.pre` reads below
the base, the document, and the zero padding the mask unit's last block reads. -/
def windowBytes (doc : List UInt8) : List UInt8 :=
  List.replicate 3 0 ++ doc ++ List.replicate (routeBlocks doc - doc.length) 0

/-- The caller's sixteen staged objects, exactly the `pipelineRegions` names, at
the extents it names.  The document's window and its read-past tail are two
writes because they are two regions; the tail is presence only, which is why it
is zeros. -/
def routeStore (l : RouteLayout) (doc : List UInt8) : List StagedRegion :=
  [ { addr := l.base - 3, bytes := windowBytes doc },
    { addr := l.base + routeBlocks doc, bytes := List.replicate 32 0 },
    { addr := l.tab, bytes := pos8Table },
    { addr := l.sc, bytes := carrySlot false false false },
    { addr := l.mkSlot, bytes := List.replicate 48 0 },
    { addr := l.entw, bytes := List.replicate 8 0 },
    { addr := l.ep, bytes := List.replicate (4 * (routeBlocks doc + 9)) 0 },
    { addr := l.nk, bytes := wordBytes 8 0 },
    { addr := l.xp, bytes := List.replicate (4 * (l.nxp0 + routeBlocks doc + 8)) 0 },
    { addr := l.nxp, bytes := wordBytes 8 l.nxp0 },
    { addr := l.xcarry, bytes := List.replicate 16 0 },
    { addr := l.dst, bytes := List.replicate l.dstcap 0 },
    { addr := l.ndst, bytes := wordBytes 8 l.ndst0 },
    { addr := l.ev, bytes := List.replicate l.evcap 0 },
    { addr := l.nev, bytes := wordBytes 8 l.nev0 },
    { addr := l.err, bytes := List.replicate 8 0 } ]

/-- The stage-2 work space as zero-byte writes, at the extents
`stage2WorkExtents` names: the eight objects the flattened stage-2 body's stack
frame occupies.  They sit above the POS8 table, so the staging separates them
from the caller's objects through `DisjointRegions` like every other staged
object, and a consumer reads them at the same addresses the callee's frame
names. -/
def stage2WorkStore (tab : Nat) : List StagedRegion :=
  (stage2WorkExtents tab).map fun r => { addr := r.1, bytes := List.replicate r.2 0 }

/-- The staged regions: the caller's sixteen objects and the stage-2 work space. -/
def stagedStore (l : RouteLayout) (doc : List UInt8) : List StagedRegion :=
  routeStore l doc ++ stage2WorkStore l.tab

/-- The memory the wrapper stages. -/
def stagedMem (l : RouteLayout) (doc : List UInt8) : Mem :=
  StagedRegion.store (stagedStore l doc) []

/-- The staged extents, which is what `routePre` separates. -/
def stagedExtents (l : RouteLayout) (doc : List UInt8) : List (Nat × Nat) :=
  StagedRegion.extents (stagedStore l doc)

/-- The pipeline's twenty-argument ABI at the route's layout (`pipeline.h`'s
`leanllvm_json_pipeline`). -/
def routeArgs (l : RouteLayout) (doc : List UInt8) : List Value :=
  [.ptr l.base, .int 64 (BitVec.ofNat 64 doc.length), .ptr l.sc, .ptr l.mkSlot,
   .ptr l.entw, .ptr l.ep, .int 64 (BitVec.ofNat 64 l.epcap), .ptr l.nk,
   .ptr l.xp, .int 64 (BitVec.ofNat 64 l.xpcap), .ptr l.nxp, .ptr l.xcarry,
   .ptr l.dst, .int 64 (BitVec.ofNat 64 l.dstcap), .ptr l.ndst, .ptr l.ev,
   .int 64 (BitVec.ofNat 64 l.evcap), .ptr l.nev, .ptr l.err,
   .int 64 (BitVec.ofNat 64 l.arm)]

/-! ### The route's precondition

The document sign is the reference parser's own: the two limit exclusions the
ABI does not carry, and the character policy the reference enforces on top of
RFC 8259.  The layout sign is read from the record's own staging.  Every clause
is named here so a caller can check it before any call. -/

/-- What the route does with a document.  Three outcomes, and they are distinct
claims rather than three encodings of one:

* `admitted` — `admission` admits the document, so the native pipeline answers
  it: an accepted value, or the pipeline's refusal, read off its result;
* `refused` — `admission` does not admit it and the scalar reference parser
  refuses it, so the route reports the reference's own refusal and position;
* `fallback` — `admission` does not admit it and the scalar reference parser
  accepts it, so the reference parser's tape is the answer and `decodeTape` its
  value.

The last two are the fallback: the scalar parser is the implementation for every
document `admission` does not admit, and it is consulted nowhere else.  The
domain is exactly what the certified checkers decide; the fallback is the
totality mechanism, not a pre-filter on the fast path. -/
inductive DocumentDecision where
  | admitted
  | refused (error : ParseError)
  | fallback (tape : Tape)
deriving DecidableEq, Repr

/-- The document's disposition.  `admission` is the decision procedure; when it
admits, the pipeline answers; when it does not, the reference parser answers,
exactly once. -/
def documentDecision (doc : List UInt8) : DocumentDecision :=
  if admitted (ByteString.literal doc) then .admitted
  else
    match parseBytes Limits.default (ByteString.literal doc) with
    | .ok t => .fallback t
    | .error e => .refused e

/-- The reference parser's character policy: the two `Reject` reasons whose input
is still an RFC 8259 text.  RFC 8259 admits a lone surrogate escape and every
noncharacter; RFC 7493 §2.1's character restriction is the reference's own,
stronger policy, and `parseBytes` reports which restriction refused the text and
at which byte. -/
def PolicyRefusal (e : ParseError) : Prop :=
  ∃ k, e = .invalid (.unpairedSurrogate k) ∨ e = .invalid (.noncharacter k)

/-- `routePre` is what the wrapper requires of its caller.

The document clause is `admission`'s decision, not a second reading of the
record's limits: a caller establishes it by running the certified checkers, and
`admitted_documentDomain` turns the decision into the document clauses
`pipelineSpecPre` asks for.  The layout clauses are the ones the record's
staging reads off the caller's buffers. -/
def routePre (l : RouteLayout) (doc : List UInt8) : Prop :=
  -- the document is inside the certified domain, as `admission` decides it
  documentDecision doc = .admitted ∧
  -- the base has room for the UTF-8 stage's three prefix bytes, and both the
  -- document's base and the entry stream's address are 64-bit words
  3 ≤ l.base ∧ l.base < 2 ^ 64 ∧ l.ep < 2 ^ 64 ∧
  -- the capacities, at 64-bit widths
  l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
  l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64 ∧
  64 * pipelineBlocks doc.length + 9 ≤ l.epcap ∧
  -- the arena and the event stream: the reached extent and the write room
  l.ndst0 + doc.length + 64 ≤ l.dstcap ∧
  l.nev0 + 13 * doc.length ≤ l.evcap ∧
  -- **the three staged addresses are 64-bit words, and the event cursor is
  -- a signed index.**  `l.dst`, `l.ev` and `l.err` are the objects the record's
  -- tail hands its sub-calls, appends to and stores its refusal through, and the
  -- log's words naming the first two are eight-byte residues; `if.then328.i`
  -- forms its record pointers from a signed index, so the cursor's worst case
  -- `nev0 + 13 * n` is below `2 ^ 63`.  These are the caller's numbers, not the
  -- staging's: `HasBytes` at the objects bounds the staged bytes and never the
  -- address in them.
  l.dst < 2 ^ 64 ∧ l.ev < 2 ^ 64 ∧ l.nev0 + 13 * doc.length < 2 ^ 63 ∧
  -- the two growing cursors' room, and the 32-bit document bound
  cursorRoom 0 (pipelineBlocks doc.length) 9 ∧
  cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 ∧
  64 * pipelineBlocks doc.length + 63 < 2 ^ 32 ∧
  -- the arm selector's reserved bits
  l.arm < 8 ∧
  -- every staged object is separate
  DisjointRegions (stagedExtents l doc) ∧
  -- **the refusal slot's address is a 64-bit word.**  Stage 2's record asks it
  -- of its caller (`stage2Pre`'s `err < 2 ^ 64`), and the wrapper passes this
  -- layout's `err` at the ABI's thirteenth slot; the object staged there is
  -- eight bytes, and a value at or above `2 ^ 64` would be read as its residue.
  l.err < 2 ^ 64 ∧
  -- **the stage-2 workspace's refusal record is a 64-bit word.**  The eight
  -- appended staging objects sit at fixed offsets above the POS8 table
  -- (`stage2WorkExtents`), and the workspace's `%e` is what the entry stores into
  -- the cursor record's error word; a table address that put it at or above
  -- `2 ^ 64` is one the adapter cannot stage.  The adapter's predicate asks it
  -- (`stage2StagedPre`'s `e < 2 ^ 64`).
  stage2WorkE l.tab < 2 ^ 64

/-- **The domain decision is the admission predicate.**  `documentDecision` is
`admitted` exactly when `admission` accepts the document's bytes, so the shell's
fast-path decision and the certificate speak about one predicate. -/
theorem documentDecision_admitted {doc : List UInt8} :
    documentDecision doc = .admitted ↔
      (admission (ByteString.literal doc)).isOk = true := by
  unfold documentDecision admitted
  by_cases h : (admission (ByteString.literal doc)).isOk = true
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]
    cases parseBytes Limits.default (ByteString.literal doc) <;> simp_all

/-- The policy reasons are the certificate's `isPolicyError`; the two are one
claim at the parser's own vocabulary. -/
theorem isPolicyError_of_policyRefusal {e : ParseError} (h : PolicyRefusal e) :
    isPolicyError e = true := by
  obtain ⟨k, hk | hk⟩ := h
  · rw [hk]; rfl
  · rw [hk]; rfl

/-- **An admitted document has the record's document clauses.**  This is the
bridge from the shell's decision to the certificate: the non-empty document, the
input bound, and the parser's three exclusions, each from the admission clause
that established it. -/
theorem admitted_documentDomain {doc : List UInt8}
    (h : documentDecision doc = .admitted) :
    0 < doc.length ∧ doc.length ≤ Limits.default.maxInput ∧
    (∀ e : ParseError,
      parseBytes Limits.default (ByteString.literal doc) = .error e →
        e ≠ .depthExceeded ∧ e ≠ .outOfCapacity ∧ ¬ PolicyRefusal e) := by
  have hadm : (admission (ByteString.literal doc)).isOk = true :=
    documentDecision_admitted.mp h
  obtain ⟨hpos, hlen, hdom⟩ := admission_documentDomain _ hadm
  refine ⟨by simpa using hpos, by simpa using hlen, ?_⟩
  intro e he
  obtain ⟨hd, hc, hp⟩ := hdom e he
  exact ⟨hd, hc, fun hpr => hp (isPolicyError_of_policyRefusal hpr)⟩

/-! ### Reads at the route's regions

The four facts below are the regions the record reads by name, at the bytes the
wrapper stages.  Each is `readBytes_store_at` or `hasBytes_store_of_mem` at one
member of `stagedStore`. -/

theorem mem_window (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.base - 3, bytes := windowBytes doc } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_self ..

theorem mem_tail (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.base + routeBlocks doc, bytes := List.replicate 32 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem mem_table (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.tab, bytes := pos8Table } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem mem_sc (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.sc, bytes := carrySlot false false false } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem mem_mkSlot (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.mkSlot, bytes := List.replicate 48 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem mem_entw (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.entw, bytes := List.replicate 8 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

theorem mem_ep (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.ep, bytes := List.replicate (4 * (routeBlocks doc + 9)) 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

theorem mem_nk (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.nk, bytes := wordBytes 8 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))

theorem mem_xp (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.xp, bytes := List.replicate (4 * (l.nxp0 + routeBlocks doc + 8)) 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))

theorem mem_nxp (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.nxp, bytes := wordBytes 8 l.nxp0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))

theorem mem_xcarry (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.xcarry, bytes := List.replicate 16 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))

theorem mem_dst (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.dst, bytes := List.replicate l.dstcap 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))

theorem mem_ndst (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.ndst, bytes := wordBytes 8 l.ndst0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))

theorem mem_ev (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.ev, bytes := List.replicate l.evcap 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))))

theorem mem_nev (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.nev, bytes := wordBytes 8 l.nev0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))))

theorem mem_err (l : RouteLayout) (doc : List UInt8) :
    ({ addr := l.err, bytes := List.replicate 8 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, routeStore, List.mem_append]
  left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))))))

/-- The stage-2 work space's extents are the extents of its zero-byte writes. -/
theorem stage2WorkStore_extents (tab : Nat) :
    (stage2WorkStore tab).map StagedRegion.extent = stage2WorkExtents tab := by
  simp only [stage2WorkStore, StagedRegion.extent, List.map_map, Function.comp_def,
    List.length_replicate]
  exact List.map_id _

/-- A workspace extent is a staged region. -/
theorem mem_stage2Work (l : RouteLayout) (doc : List UInt8) {r : Nat × Nat}
    (hr : r ∈ stage2WorkExtents l.tab) :
    ({ addr := r.1, bytes := List.replicate r.2 0 } : StagedRegion) ∈ stagedStore l doc := by
  simp only [stagedStore, List.mem_append]
  right
  exact List.mem_map_of_mem hr

/-- Every workspace extent is present in the staged memory. -/
theorem stagedWork_hasBytes (l : RouteLayout) (doc : List UInt8)
    (hsep : DisjointRegions (stagedExtents l doc)) :
    ∀ r ∈ stage2WorkExtents l.tab, HasBytes (stagedMem l doc) r.1 r.2 := by
  intro r hr
  have hmem := mem_stage2Work l doc hr
  simpa only [stagedMem] using
    hasBytes_store_of_mem (m := []) hmem hsep r.2 (by simp)

/-- The document is at most its block count's bytes: a corner of every window
arithmetic below. -/
theorem length_le_routeBlocks (doc : List UInt8) : doc.length ≤ routeBlocks doc := by
  have h := Nat.div_add_mod (doc.length + 63) 64
  have hr := Nat.mod_lt (doc.length + 63) (by decide : 0 < 64)
  have : doc.length ≤ 64 * ((doc.length + 63) / 64) := by omega
  simpa only [routeBlocks, pipelineBlocks] using this

/-- The staged window's bytes have the window's length. -/
theorem windowBytes_length (doc : List UInt8) :
    (windowBytes doc).length = 3 + routeBlocks doc := by
  simp only [windowBytes, List.length_append, List.length_replicate]
  have := length_le_routeBlocks doc
  omega

/-- The window's document read: the padded window from the caller's base. -/
theorem windowBytes_drop (doc : List UInt8) :
    (windowBytes doc).drop 3 =
      doc ++ List.replicate (routeBlocks doc - doc.length) 0 := by
  rw [windowBytes, List.append_assoc]
  exact List.drop_left' (by simp)

/-- The window's three prefix bytes. -/
theorem windowBytes_take (doc : List UInt8) :
    (windowBytes doc).take 3 = List.replicate 3 0 := by
  rw [windowBytes, List.append_assoc]
  exact List.take_left' (by simp)

/-- A rounded block count covers the document. -/
theorem routeBlocks_eq (doc : List UInt8) :
    routeBlocks doc = 64 * pipelineBlocks doc.length := rfl

/-- The table's bytes have the table's length. -/
theorem pos8Table_extent : pos8Table.length = 8192 := pos8Table_length

/-! ### The route's discharge of the record's precondition -/

/-- `(BitVec.ofNat 64 x).toNat = x` below the width. -/
theorem bitVecOfNat_toNat {x : Nat} (h : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The document window the record reads, from the staged store. -/
theorem stagedWindow_read (l : RouteLayout) (doc : List UInt8)
    (hsep : DisjointRegions (stagedExtents l doc)) (hb3 : 3 ≤ l.base) :
    readBytes (stagedMem l doc) l.base (routeBlocks doc) =
      some (doc ++ List.replicate (routeBlocks doc - doc.length) 0) := by
  have h := readBytes_store_at (m := []) (mem_window l doc) hsep 3 (routeBlocks doc)
    (by rw [windowBytes_length])
  have hbase : l.base - 3 + 3 = l.base := by omega
  have hlen : (doc ++ List.replicate (routeBlocks doc - doc.length) 0).length =
      routeBlocks doc := by
    have := length_le_routeBlocks doc
    simp only [List.length_append, List.length_replicate]
    omega
  have htake : ((windowBytes doc).drop 3).take (routeBlocks doc) =
      doc ++ List.replicate (routeBlocks doc - doc.length) 0 := by
    rw [windowBytes_drop]
    exact List.take_of_length_le (by simp [hlen])
  have h' : readBytes (stagedMem l doc) (l.base - 3 + 3) (routeBlocks doc) =
      some (((windowBytes doc).drop 3).take (routeBlocks doc)) := h
  rw [hbase, htake] at h'
  exact h'

/-- The three prefix bytes the UTF-8 stage reads below the base. -/
theorem stagedPrefix_read (l : RouteLayout) (doc : List UInt8)
    (hsep : DisjointRegions (stagedExtents l doc)) :
    readBytes (stagedMem l doc) (l.base - 3) 3 = some (List.replicate 3 0) := by
  have h := readBytes_store_at (m := []) (mem_window l doc) hsep 0 3
    (by rw [windowBytes_length]; omega)
  have htake : (windowBytes doc).take 3 = List.replicate 3 0 := windowBytes_take doc
  rw [show l.base - 3 + 0 = l.base - 3 from by omega, List.drop_zero, htake] at h
  exact h

/-- The record's region list, extended by the stage-2 work space, is the store's
extents: the wrapper stages exactly the sixteen objects `pipelineRegions` names,
at the extents it names, and then the eight the stage-2 body's frame occupies. -/
theorem pipelineRegions_eq_stagedExtents (l : RouteLayout) (doc : List UInt8)
    (h : doc.length < 2 ^ 64) (hdst : l.dstcap < 2 ^ 64) (hev : l.evcap < 2 ^ 64) :
    pipelineRegions l.base l.tab 0 l.nxp0 (routeArgs l doc) ++ stage2WorkExtents l.tab =
      stagedExtents l doc := by
  rw [stagedExtents, stagedStore, StagedRegion.extents, List.map_append,
    stage2WorkStore_extents, List.append_cancel_right_eq]
  simp only [pipelineRegions, routeArgs, routeStore,
    StagedRegion.extents, routeBlocks, bitVecOfNat_toNat h,
    bitVecOfNat_toNat hdst, bitVecOfNat_toNat hev, Nat.zero_add,
    List.map_cons, List.map_nil, StagedRegion.extent, List.length_replicate,
    pos8Table_length, windowBytes_length, wordBytes, natToBytes_length]
  have hcarry : (carrySlot false false false).length = 24 := by
    simp [carrySlot, flagBytes, natToBytes_length]
  simpa only [hcarry]

/-- The record's read set, at the route's arguments, is the thirteen staged
objects it names. -/
theorem pipelineReads_eq (l : RouteLayout) (doc : List UInt8)
    (h : doc.length < 2 ^ 64) :
    pipelineReads l.base l.tab 0 l.nxp0 (routeArgs l doc) =
      [ (l.base - 3, 3 + routeBlocks doc), (l.tab, 8192), (l.sc, 24),
        (l.mkSlot, 48), (l.entw, 8), (l.ep, 4 * (routeBlocks doc + 9)),
        (l.nk, 8), (l.xp, 4 * (l.nxp0 + routeBlocks doc + 8)), (l.nxp, 8),
        (l.xcarry, 16), (l.ndst, 8), (l.nev, 8), (l.err, 8) ] := by
  simp only [pipelineReads, routeArgs, routeBlocks, bitVecOfNat_toNat h, Nat.zero_add]

/-- Every region the record's read set names is present at the staged extent. -/
theorem stagedReads_hasBytes (l : RouteLayout) (doc : List UInt8)
    (h : doc.length < 2 ^ 64) (hsep : DisjointRegions (stagedExtents l doc)) :
    ∀ r ∈ pipelineReads l.base l.tab 0 l.nxp0 (routeArgs l doc),
      HasBytes (stagedMem l doc) r.1 r.2 := by
  intro r hr
  rw [pipelineReads_eq l doc h] at hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;> subst h1
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_window l doc) hsep (3 + routeBlocks doc)
        (by rw [windowBytes_length])
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_table l doc) hsep 8192 (by rw [pos8Table_extent])
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_sc l doc) hsep 24
        (by simp [carrySlot, flagBytes, natToBytes_length])
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_mkSlot l doc) hsep 48 (by simp)
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_entw l doc) hsep 8 (by simp)
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_ep l doc) hsep (4 * (routeBlocks doc + 9)) (by simp)
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_nk l doc) hsep 8 (by simp [wordBytes, natToBytes_length])
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_xp l doc) hsep
        (4 * (l.nxp0 + routeBlocks doc + 8)) (by simp)
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_nxp l doc) hsep 8 (by simp [wordBytes, natToBytes_length])
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_xcarry l doc) hsep 16 (by simp)
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_ndst l doc) hsep 8 (by simp [wordBytes, natToBytes_length])
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_nev l doc) hsep 8 (by simp [wordBytes, natToBytes_length])
  · simpa only [stagedMem] using
      hasBytes_store_of_mem (mem_err l doc) hsep 8 (by simp)

/-- **The wrapper's contract discharges the record's precondition.**  A caller
that establishes `routePre` and hands the wrapper its document and layout has
staged `pipelineStaging` at the route's own arguments: every clause of the
record's staging is one of the reads, capacities, or separations the wrapper
built.  The proof is the construction, not an assumption. -/
theorem routeStaging (l : RouteLayout) (doc : List UInt8)
    (h : routePre l doc) :
    pipelineStaging l.tab l.base (routeArgs l doc) (stagedMem l doc) := by
  obtain ⟨hadm, hb3, hbLt, hepLt, hep64, hxp64, hdst64, hev64, hepcap, hdst, hev,
    hdstLtR, hevLtR, hnev63R, hroom0, hroomx, h32, harm, hsep, herrLt, hworkLt⟩ := h
  obtain ⟨hpos, hlim, -⟩ := admitted_documentDomain hadm
  have hdoc64 : doc.length < 2 ^ 64 := by
    have : doc.length ≤ 1048576 := by simpa [Limits.default] using hlim
    omega
  have hlen := length_le_routeBlocks doc
  have hblocks : (BitVec.ofNat 64 doc.length).toNat = doc.length :=
    bitVecOfNat_toNat hdoc64
  have hepcap' : (BitVec.ofNat 64 l.epcap).toNat = l.epcap := bitVecOfNat_toNat hep64
  have hxpcap' : (BitVec.ofNat 64 l.xpcap).toNat = l.xpcap := bitVecOfNat_toNat hxp64
  have hdst64' : (BitVec.ofNat 64 l.dstcap).toNat = l.dstcap := bitVecOfNat_toNat hdst64
  have hev64' : (BitVec.ofNat 64 l.evcap).toNat = l.evcap := bitVecOfNat_toNat hev64
  have harm' : (BitVec.ofNat 64 l.arm).toNat = l.arm :=
    bitVecOfNat_toNat (by omega)
  refine ⟨l.sc, l.mkSlot, l.entw, l.ep, l.nk, l.xp, l.nxp, l.xcarry, l.dst, l.ndst,
    l.ev, l.nev, l.err, l.nxp0, l.ndst0, l.nev0, _, _, _, _, _, _, doc,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- n.toNat = bs.length
    simpa only [hblocks]
  · -- the input bound
    exact hlim
  · -- the padded document window
    simpa only [routeBlocks_eq] using stagedWindow_read l doc hsep hb3
  · -- the read-past tail
    exact hasBytes_store_of_mem (mem_tail l doc) hsep 32 (by simp)
  · exact hb3
  · -- the three zero bytes below the base
    exact stagedPrefix_read l doc hsep
  · exact hpos
  · -- the table
    simpa only [stagedMem, pos8Table_extent] using store_read_full (m := []) (mem_table l doc) hsep
  · -- the mask unit's carry slot
    simpa only [stagedMem, show (carrySlot false false false).length = 24 from by
      simp [carrySlot, natToBytes_length]] using
      store_read_full (m := []) (mem_sc l doc) hsep
  · -- the escape list's carry pair
    have hread := store_read_full (m := []) (mem_xcarry l doc) hsep
    have hlen16 : (List.replicate 16 (0 : UInt8)).length = 16 := by simp
    have hflags : List.replicate 16 (0 : UInt8) = flagBytes false ++ flagBytes false := by
      decide
    rw [hlen16, hflags] at hread
    exact ⟨by simpa only [stagedMem] using hread, rfl⟩
  · -- the entry count slot
    simpa only [stagedMem, wordBytes, natToBytes_length] using store_read_full (m := []) (mem_nk l doc) hsep
  · -- the escape count slot
    simpa only [stagedMem, wordBytes, natToBytes_length] using store_read_full (m := []) (mem_nxp l doc) hsep
  · -- the entry stream's capacity
    simpa only [hepcap']
  · -- the escape list's capacity
    simpa only [stagedMem, routeBlocks] using hasBytes_store_of_mem (m := []) (mem_xp l doc) hsep
      (4 * (l.nxp0 + routeBlocks doc + 8)) (by simp)
  · -- the arena's reached extent inside its capacity
    simpa only [hblocks, hdst64'] using hdst
  · -- the arena's presence
    simpa only [stagedMem, hdst64'] using
      hasBytes_store_of_mem (m := []) (mem_dst l doc) hsep l.dstcap (by simp)
  · -- the event stream's presence
    simpa only [stagedMem, hev64'] using
      hasBytes_store_of_mem (m := []) (mem_ev l doc) hsep l.evcap (by simp)
  · -- the event stream's write room
    simpa only [hblocks, hev64'] using hev
  · -- the arena cursor
    simpa only [stagedMem, wordBytes, natToBytes_length] using store_read_full (m := []) (mem_ndst l doc) hsep
  · -- the event cursor
    simpa only [stagedMem, wordBytes, natToBytes_length] using store_read_full (m := []) (mem_nev l doc) hsep
  · simpa only [hblocks] using hroom0
  · simpa only [hblocks] using hroomx
  · simpa only [hblocks] using h32
  · simpa only [harm']
  · -- the read set
    exact stagedReads_hasBytes l doc hdoc64 hsep
  · -- separation: the caller's list is a prefix of the staged extents
    rw [← pipelineRegions_eq_stagedExtents l doc hdoc64 hdst64 hev64] at hsep
    exact List.Pairwise.sublist (List.sublist_append_left _ _) hsep
  · exact hbLt
  · -- the staged boundary's output clauses: `%ep`'s word, the three staged
    -- addresses' words, the workspace's refusal record, and the event cursor's
    -- worst case as a signed index
    exact ⟨hepLt, hdstLtR, hevLtR, herrLt, hworkLt, hnev63R⟩

/-- The document's exact-length read at the caller's base, which is
`pipelineSpecPre`'s input relation and not a clause of `pipelineStaging`. -/
theorem stagedDoc_read (l : RouteLayout) (doc : List UInt8)
    (hsep : DisjointRegions (stagedExtents l doc)) (hb3 : 3 ≤ l.base) :
    readBytes (stagedMem l doc) l.base doc.length = some doc := by
  have hlen := length_le_routeBlocks doc
  have h := readBytes_store_at (m := []) (mem_window l doc) hsep 3 doc.length
    (by rw [windowBytes_length]; omega)
  have hbase : l.base - 3 + 3 = l.base := by omega
  have hdrop : (windowBytes doc).drop 3 =
      doc ++ List.replicate (routeBlocks doc - doc.length) 0 := windowBytes_drop doc
  have htake : ((windowBytes doc).drop 3).take doc.length = doc := by
    rw [hdrop, List.take_left]
  have h' : readBytes (stagedMem l doc) (l.base - 3 + 3) doc.length =
      some (((windowBytes doc).drop 3).take doc.length) := h
  rw [hbase, htake] at h'
  exact h'

/-- **The route's cursor.**  A number above every object the wrapper staged: the
sum of the staged ends, which now includes the stage-2 work space.  It is the
cursor `routeSpecPre` hands the record, and the wrapper's own stand-in for the
allocator cursor a C caller would hold. -/
def routeNext (l : RouteLayout) (doc : List UInt8) : Nat :=
  stagedExtentSum (stagedExtents l doc)

set_option maxHeartbeats 1200000 in
/-- **The wrapper's staging lies below its cursor.**  The record's cursor clause
at `routeNext`: the escape count slot holds the one value the wrapper stored, so
the only number the slot reads as is `l.nxp0`, and every staged object's end is a
summand of the cursor.

The closing rewrite carries `pipelineRegions_eq_stagedExtents`, which costs more
than the file's default budget: `1000000` heartbeats time out deterministically in
`whnf` on the unfolded cursor, and the `1200000` below is the round value tested
above that measurement. -/
theorem routeStagedBelow (l : RouteLayout) (doc : List UInt8)
    (h : routePre l doc) :
    pipelineStagedBelow l.tab l.base (routeArgs l doc) (stagedMem l doc)
      (routeNext l doc) := by
  obtain ⟨hadm, hb3, hbLt, hepLt, hep64, hxp64, hdst64, hev64, hepcap, hdst, hev,
    _hdstLtR, _hevLtR, _hnev63R, hroom0, hroomx, h32, harm, hsep, _, _⟩ := h
  obtain ⟨-, hlim, -⟩ := admitted_documentDomain hadm
  have hdoc64 : doc.length < 2 ^ 64 := by
    have : doc.length ≤ 1048576 := by simpa [Limits.default] using hlim
    omega
  have hnxp0lt : l.nxp0 < 2 ^ 63 :=
    (cursorRoom_bounds hroomx (i := 0) (nblk := pipelineBlocks doc.length)
      (by omega) (by decide)).2
  have hslot : readBytes (stagedMem l doc) l.nxp 8 = some (wordBytes 8 l.nxp0) := by
    simpa only [stagedMem, wordBytes, natToBytes_length] using
      store_read_full (m := []) (mem_nxp l doc) hsep
  intro nxp0 hlt hread
  have hread' : readBytes (stagedMem l doc) l.nxp 8 = some (wordBytes 8 nxp0) := by
    simpa only [pipelineNxpSlot, routeArgs] using hread
  have hEq : nxp0 = l.nxp0 := slotExtent_eq hlt (by omega) hread' hslot
  subst hEq
  intro r hr
  refine le_stagedExtentSum (stagedExtents l doc) r ?_
  rw [← pipelineRegions_eq_stagedExtents l doc hdoc64 hdst64 hev64]
  exact List.mem_append_left _ hr

/-- **The wrapper discharges the specification's precondition.**  `routePre`
establishes `pipelineSpecPre` at the route's arguments: the units staging, the
document's exact-length read, the ABI projections, the event cursor, the parser's
two limit exclusions, and the cursor above the staged objects (`routeStagedBelow`,
at `routeNext`).  A caller that the check accepts can be handed to `Γ_pipeline`'s
domain without a further premise. -/
theorem routeSpecPre (l : RouteLayout) (doc : List UInt8)
    (h : routePre l doc) :
    pipelineSpecPre l.tab l.base (routeArgs l doc) (stagedMem l doc)
      (routeNext l doc) := by
  obtain ⟨hadm, hb3, hbLt, hepLt, hep64, hxp64, hdst64, hev64, hepcap, hdst, hev,
    hdstLtR, hevLtR, hnev63R, hroom0, hroomx, h32, harm, hsep, herrLt, hworkLt⟩ := h
  obtain ⟨hpos, hlim, hdom⟩ := admitted_documentDomain hadm
  have hdoc64 : doc.length < 2 ^ 64 := by
    have : doc.length ≤ 1048576 := by simpa [Limits.default] using hlim
    omega
  have hblocks : (BitVec.ofNat 64 doc.length).toNat = doc.length :=
    bitVecOfNat_toNat hdoc64
  have hev64' : (BitVec.ofNat 64 l.evcap).toNat = l.evcap := bitVecOfNat_toNat hev64
  -- `pipelineSpecPre` states the two limit exclusions; the policy exclusion is
  -- the wrapper's own, and is not a clause of the record's precondition.
  have hdom' : ∀ e : ParseError,
      parseBytes Limits.default (ByteString.literal doc) = .error e →
        e ≠ .depthExceeded ∧ e ≠ .outOfCapacity :=
    fun e he => ⟨(hdom e he).1, (hdom e he).2.1⟩
  -- the stage-2 work space: the eight objects the flattened body's frame
  -- occupies, staged as zero bytes above the POS8 table.  Presence and the
  -- watermark are the staging's own, and the separation is the caller's
  -- `DisjointRegions` at the extended extent list.
  have hwork : pipelineStage2Workspace l.tab l.base (routeArgs l doc)
      (stagedMem l doc) (routeNext l doc) := by
    refine ⟨BitVec.ofNat 64 doc.length, l.sc, l.mkSlot, l.entw, l.ep, l.nk, l.xp,
      l.nxp, l.xcarry, l.dst, l.ndst, l.ev, l.nev, l.err, l.nxp0,
      BitVec.ofNat 64 l.epcap, BitVec.ofNat 64 l.xpcap, BitVec.ofNat 64 l.dstcap,
      BitVec.ofNat 64 l.evcap, BitVec.ofNat 64 l.arm, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact stagedWork_hasBytes l doc hsep
    · rw [pipelineRegions_eq_stagedExtents l doc hdoc64 hdst64 hev64]
      exact hsep
    · intro r hr
      refine le_stagedExtentSum (stagedExtents l doc) r ?_
      rw [← pipelineRegions_eq_stagedExtents l doc hdoc64 hdst64 hev64]
      exact List.mem_append_right _ hr
    · simpa only [stagedMem, wordBytes, natToBytes_length] using
        store_read_full (m := []) (mem_nxp l doc) hsep
    · have := (cursorRoom_bounds hroomx (i := 0) (nblk := pipelineBlocks doc.length)
        (by omega) (by decide)).2
      omega
  refine ⟨routeStaging l doc ⟨hadm, hb3, hbLt, hepLt, hep64, hxp64, hdst64, hev64,
    hepcap, hdst, hev, hdstLtR, hevLtR, hnev63R, hroom0, hroomx, h32, harm, hsep, herrLt, hworkLt⟩,
    routeStagedBelow l doc ⟨hadm, hb3, hbLt, hepLt, hep64, hxp64, hdst64, hev64,
      hepcap, hdst, hev, hdstLtR, hevLtR, hnev63R, hroom0, hroomx, h32, harm, hsep, herrLt, hworkLt⟩,
    hwork,
    doc, l.nev0, l.evcap, l.nev, ?_, ?_, ?_, stagedDoc_read l doc hsep hb3, ?_,
    hdom'⟩
  · simp only [pipelineDocLength, routeArgs, hblocks]
  · simp only [pipelineEvCapacity, routeArgs, hev64']
  · simp only [pipelineNevSlot, routeArgs]
  · have h := store_read_full (m := []) (mem_nev l doc) hsep
    simpa only [stagedMem, wordBytes, natToBytes_length] using h

/-! ### The domain the record excludes, and what answers outside it -/


/-- A caller-side layout failure.  The document's own outcomes are
`DocumentDecision`'s; these are the clauses the record's staging reads off the
caller's buffers, and no document can cause them. -/
inductive RouteRefusal where
  | noPrefixRoom (base : Nat)
  | armReserved (arm : Nat)
  | entryCapacity (required cap : Nat)
  | arenaCapacity (required cap : Nat)
  | eventCapacity (room cap : Nat)
  | capacityWidth (cap : Nat)
  | addressWidth (addr : Nat)
  | cursorRoom (count : Nat)
  | signedCursor (count : Nat)
  | documentBound (required : Nat)
  | overlappingRegions
deriving DecidableEq, Repr

/-- The reason a refused caller sees.  Every refusal names the clause it failed;
none reports a generic error. -/
def RouteRefusal.message : RouteRefusal → String
  | .noPrefixRoom base =>
      s!"no prefix room: the base {base} has fewer than three bytes below it"
  | .armReserved arm =>
      s!"reserved arm bits: the arm word {arm} has a bit at or above three set"
  | .entryCapacity required cap =>
      s!"entry stream capacity {cap} is below the required {required} words"
  | .arenaCapacity required cap =>
      s!"arena capacity {cap} is below the required {required} bytes"
  | .eventCapacity room cap =>
      s!"event stream capacity {cap} is below the required write room {room} bytes"
  | .capacityWidth cap =>
      s!"capacity {cap} does not fit the ABI's 64-bit word"
  | .addressWidth addr =>
      s!"address {addr} does not fit the ABI's 64-bit word"
  | .cursorRoom count =>
      s!"cursor room: a growing cursor at {count} leaves the 64-bit domain"
  | .signedCursor count =>
      s!"event cursor: the worst case {count} does not fit a signed index"
  | .documentBound required =>
      s!"document bound: {required} bytes overflow the 32-bit entry positions"
  | .overlappingRegions =>
      "overlapping staged regions: the record requires pairwise separation"

/-- `cursorRoom` is arithmetic, so its check is decidable. -/
instance cursorRoomDecidable (count blocks reserve : Nat) : Decidable (cursorRoom count blocks reserve) := by
  unfold cursorRoom
  infer_instance

/-- `DisjointRegions` is a pairwise separation, so its check is decidable. -/
instance disjointRegionsDecidable (rs : List (Nat × Nat)) : Decidable (DisjointRegions rs) := by
  unfold DisjointRegions
  infer_instance

/-- The caller-side layout check: the prefix room, the arm's reserved bits, the
four capacities, the two cursors' room, the 32-bit document bound, the 64-bit
width of each capacity, the 64-bit width of the base and of the four staged
addresses `ep`, `dst`, `ev` and `err`, the width of the stage-2 workspace's
refusal record, the event cursor's signed-index bound, and the staged regions'
separation. -/
def layoutRefusal (l : RouteLayout) (doc : List UInt8) : Option RouteRefusal :=
  if l.base < 3 then some (.noPrefixRoom l.base)
  else if 8 ≤ l.arm then some (.armReserved l.arm)
  else if l.epcap < 64 * pipelineBlocks doc.length + 9 then
    some (.entryCapacity (64 * pipelineBlocks doc.length + 9) l.epcap)
  else if l.dstcap < l.ndst0 + doc.length + 64 then
    some (.arenaCapacity (l.ndst0 + doc.length + 64) l.dstcap)
  else if l.evcap < l.nev0 + 13 * doc.length then
    some (.eventCapacity (l.nev0 + 13 * doc.length) l.evcap)
  else if ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 then
    some (.cursorRoom 0)
  else if ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 then
    some (.cursorRoom l.nxp0)
  else if 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 then
    some (.documentBound (64 * pipelineBlocks doc.length + 63))
  else if ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
      l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) then
    some (.capacityWidth (max (max l.epcap l.xpcap) (max l.dstcap l.evcap)))
  else if 2 ^ 64 ≤ l.base then some (.addressWidth l.base)
  else if 2 ^ 64 ≤ l.ep then some (.addressWidth l.ep)
  else if 2 ^ 64 ≤ l.dst then some (.addressWidth l.dst)
  else if 2 ^ 64 ≤ l.ev then some (.addressWidth l.ev)
  else if 2 ^ 64 ≤ l.err then some (.addressWidth l.err)
  else if 2 ^ 64 ≤ stage2WorkE l.tab then some (.addressWidth (stage2WorkE l.tab))
  else if ¬ l.nev0 + 13 * doc.length < 2 ^ 63 then
    some (.signedCursor (l.nev0 + 13 * doc.length))
  else if ¬ DisjointRegions (stagedExtents l doc) then
    some .overlappingRegions
  else none

/-- The route's whole decision: the document first, and — only for a document
the pipeline will actually answer — the caller's layout.  A document the fallback
answers is never staged, so its layout is not read. -/
def checkRoute (l : RouteLayout) (doc : List UInt8) :
    Except RouteRefusal DocumentDecision :=
  match documentDecision doc with
  | .admitted =>
      match layoutRefusal l doc with
      | some r => .error r
      | none => .ok .admitted
  | d => .ok d


/-- **The layout check's clauses.**  A `none` from `layoutRefusal` is every
caller-side clause `routePre` asks for, in the order the check tests them. -/
theorem layoutRefusal_none {l : RouteLayout} {doc : List UInt8}
    (hl : layoutRefusal l doc = none) :
    3 ≤ l.base ∧ l.arm < 8 ∧
    l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
    l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64 ∧
    64 * pipelineBlocks doc.length + 9 ≤ l.epcap ∧
    l.ndst0 + doc.length + 64 ≤ l.dstcap ∧
    l.nev0 + 13 * doc.length ≤ l.evcap ∧
    cursorRoom 0 (pipelineBlocks doc.length) 9 ∧
    cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 ∧
    64 * pipelineBlocks doc.length + 63 < 2 ^ 32 ∧
    DisjointRegions (stagedExtents l doc) ∧
    l.base < 2 ^ 64 ∧ l.ep < 2 ^ 64 ∧
    l.dst < 2 ^ 64 ∧ l.ev < 2 ^ 64 ∧ l.nev0 + 13 * doc.length < 2 ^ 63 ∧
    l.err < 2 ^ 64 ∧ stage2WorkE l.tab < 2 ^ 64 := by
  have hbase : 3 ≤ l.base := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.noPrefixRoom l.base) := by
      simp only [layoutRefusal, if_pos (show l.base < 3 by omega)]
    rw [this] at hl
    cases hl
  have harm : l.arm < 8 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.armReserved l.arm) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_pos (show 8 ≤ l.arm by omega)]
    rw [this] at hl
    cases hl
  have hepcap : 64 * pipelineBlocks doc.length + 9 ≤ l.epcap := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc =
        some (.entryCapacity (64 * pipelineBlocks doc.length + 9) l.epcap) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_pos (show l.epcap < 64 * pipelineBlocks doc.length + 9 by omega)]
    rw [this] at hl
    cases hl
  have hdst : l.ndst0 + doc.length + 64 ≤ l.dstcap := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc =
        some (.arenaCapacity (l.ndst0 + doc.length + 64) l.dstcap) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_pos (show l.dstcap < l.ndst0 + doc.length + 64 by omega)]
    rw [this] at hl
    cases hl
  have hev : l.nev0 + 13 * doc.length ≤ l.evcap := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc =
        some (.eventCapacity (l.nev0 + 13 * doc.length) l.evcap) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_pos (show l.evcap < l.nev0 + 13 * doc.length by omega)]
    rw [this] at hl
    cases hl
  have hroom0 : cursorRoom 0 (pipelineBlocks doc.length) 9 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.cursorRoom 0) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_pos h]
    rw [this] at hl
    cases hl
  have hroomx : cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.cursorRoom l.nxp0) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_pos h]
    rw [this] at hl
    cases hl
  have h32 : 64 * pipelineBlocks doc.length + 63 < 2 ^ 32 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc =
        some (.documentBound (64 * pipelineBlocks doc.length + 63)) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_pos (show 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega)]
    rw [this] at hl
    cases hl
  have hwidths : l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
      l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc =
        some (.capacityWidth (max (max l.epcap l.xpcap) (max l.dstcap l.evcap))) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_pos h]
    rw [this] at hl
    cases hl
  have hbaseLt : l.base < 2 ^ 64 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.addressWidth l.base) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_pos (show 2 ^ 64 ≤ l.base by omega)]
    rw [this] at hl
    cases hl
  have hepLt : l.ep < 2 ^ 64 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.addressWidth l.ep) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_neg (show ¬ 2 ^ 64 ≤ l.base by omega),
        if_pos (show 2 ^ 64 ≤ l.ep by omega)]
    rw [this] at hl
    cases hl
  have hdstLtR : l.dst < 2 ^ 64 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.addressWidth l.dst) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_neg (show ¬ 2 ^ 64 ≤ l.base by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ep by omega),
        if_pos (show 2 ^ 64 ≤ l.dst by omega)]
    rw [this] at hl
    cases hl
  have hevLtR : l.ev < 2 ^ 64 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.addressWidth l.ev) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_neg (show ¬ 2 ^ 64 ≤ l.base by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ep by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.dst by omega),
        if_pos (show 2 ^ 64 ≤ l.ev by omega)]
    rw [this] at hl
    cases hl
  have herrLt : l.err < 2 ^ 64 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.addressWidth l.err) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_neg (show ¬ 2 ^ 64 ≤ l.base by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ep by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.dst by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ev by omega),
        if_pos (show 2 ^ 64 ≤ l.err by omega)]
    rw [this] at hl
    cases hl
  have hworkLt : stage2WorkE l.tab < 2 ^ 64 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some (.addressWidth (stage2WorkE l.tab)) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_neg (show ¬ 2 ^ 64 ≤ l.base by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ep by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.dst by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ev by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.err by omega),
        if_pos (show 2 ^ 64 ≤ stage2WorkE l.tab by omega)]
    rw [this] at hl
    cases hl
  have hnev63R : l.nev0 + 13 * doc.length < 2 ^ 63 := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc =
        some (.signedCursor (l.nev0 + 13 * doc.length)) := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_neg (show ¬ 2 ^ 64 ≤ l.base by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ep by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.dst by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ev by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.err by omega),
        if_neg (show ¬ 2 ^ 64 ≤ stage2WorkE l.tab by omega),
        if_pos (show ¬ l.nev0 + 13 * doc.length < 2 ^ 63 by omega)]
    rw [this] at hl
    cases hl
  have hsep : DisjointRegions (stagedExtents l doc) := by
    apply Classical.byContradiction
    intro h
    have : layoutRefusal l doc = some .overlappingRegions := by
      simp only [layoutRefusal, if_neg (show ¬ l.base < 3 by omega),
        if_neg (show ¬ 8 ≤ l.arm by omega),
        if_neg (show ¬ l.epcap < 64 * pipelineBlocks doc.length + 9 by omega),
        if_neg (show ¬ l.dstcap < l.ndst0 + doc.length + 64 by omega),
        if_neg (show ¬ l.evcap < l.nev0 + 13 * doc.length by omega),
        if_neg (show ¬ ¬ cursorRoom 0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroom0),
        if_neg (show ¬ ¬ cursorRoom l.nxp0 (pipelineBlocks doc.length) 9 by
          intro h; exact h hroomx),
        if_neg (show ¬ 2 ^ 32 ≤ 64 * pipelineBlocks doc.length + 63 by omega),
        if_neg (show ¬ ¬ (l.epcap < 2 ^ 64 ∧ l.xpcap < 2 ^ 64 ∧
          l.dstcap < 2 ^ 64 ∧ l.evcap < 2 ^ 64) by
          intro h; exact h hwidths),
        if_neg (show ¬ 2 ^ 64 ≤ l.base by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ep by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.dst by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.ev by omega),
        if_neg (show ¬ 2 ^ 64 ≤ l.err by omega),
        if_neg (show ¬ 2 ^ 64 ≤ stage2WorkE l.tab by omega),
        if_neg (show ¬ ¬ l.nev0 + 13 * doc.length < 2 ^ 63 by
          intro h; exact h hnev63R),
        if_pos h]
    rw [this] at hl
    cases hl
  exact ⟨hbase, harm, hwidths.1, hwidths.2.1, hwidths.2.2.1, hwidths.2.2.2,
    hepcap, hdst, hev, hroom0, hroomx, h32, hsep, hbaseLt, hepLt, hdstLtR,
    hevLtR, hnev63R, herrLt, hworkLt⟩

/-- **Acceptance implies the record's precondition.**  A `checkRoute` that
accepts has established every clause of `routePre`; this is the bridge a route
uses so that no call reaches the native entry point outside the record's
domain. -/
theorem routePre_of_checkRoute_ok {l : RouteLayout} {doc : List UInt8}
    (h : checkRoute l doc = .ok .admitted) : routePre l doc := by
  unfold checkRoute at h
  cases hd : documentDecision doc with
  | admitted =>
      cases hl : layoutRefusal l doc with
      | some r =>
          rw [hd, hl] at h
          cases h
      | none =>
          obtain ⟨hbase, harm, hep64, hxp64, hdst64, hev64, hepcap, hdst,
            hev, hroom0, hroomx, h32, hsep, hbaseLt, hepLt, hdstLtR, hevLtR,
            hnev63R, herrLt, hworkLt⟩ := layoutRefusal_none hl
          exact ⟨hd, hbase, hbaseLt, hepLt, hep64, hxp64, hdst64, hev64,
            hepcap, hdst, hev, hdstLtR, hevLtR, hnev63R, hroom0, hroomx, h32,
            harm, hsep, herrLt, hworkLt⟩
  | refused e =>
      rw [hd] at h
      cases h
  | fallback t =>
      rw [hd] at h
      cases h

/-- **The route's domain excludes the reference's character policy.**  A document
`routePre` admits is not one the reference parser refuses with
`unpairedSurrogate` or `noncharacter`: the exclusion follows from the admission
clauses, so a call the check accepts is not a document the reference refuses
under its policy. -/
theorem routePre_not_policy {l : RouteLayout} {doc : List UInt8}
    (h : routePre l doc) {e : ParseError}
    (hparse : parseBytes Limits.default (ByteString.literal doc) = .error e) :
    ¬ PolicyRefusal e :=
  ((admitted_documentDomain h.1).2.2 e hparse).2.2

/-- **An admitted document is the reference's policy's too.**  A `checkRoute`
that admits cannot be a document the reference refuses with
`unpairedSurrogate` or `noncharacter`; the class the object accepted and the
reference refused is outside the route's domain, and a caller whose decision is
`admitted` is not in it. -/
theorem checkRoute_ok_not_policy {l : RouteLayout} {doc : List UInt8}
    (h : checkRoute l doc = .ok .admitted) :
    ∀ e : ParseError,
      parseBytes Limits.default (ByteString.literal doc) = .error e →
        ¬ PolicyRefusal e :=
  fun e he => routePre_not_policy (routePre_of_checkRoute_ok h) he

/-! ### The post a caller observes -/

/-- What a caller reads off a returning run: the verdict word and the four
cursor slots' bytes, as the record's post reads them.  The semantic content
(acceptance against the reference parser, the event stream's token relation) is
`Sigma_pipeline`'s and not restated here. -/
structure RouteResult where
  verdict : Nat
  nkWord : List UInt8
  nxpWord : List UInt8
  ndstWord : List UInt8
  nevWord : List UInt8
deriving Repr, DecidableEq

/-- The caller-visible projection of the record's post, at the route's arguments. -/
def routeResult (args : List Value) (o : Outcome) : Option RouteResult :=
  match o with
  | .ret (some (.int 64 v)) m =>
      match args with
      | [.ptr _, .int 64 _, .ptr _, .ptr _, .ptr _, .ptr _, .int 64 _, .ptr nk,
         .ptr _, .int 64 _, .ptr nxp, .ptr _, .ptr _, .int 64 _, .ptr ndst,
         .ptr _, .int 64 _, .ptr nev, .ptr _, .int 64 _] =>
          (readBytes m nk 8).bind fun w1 =>
            (readBytes m nxp 8).bind fun w2 =>
              (readBytes m ndst 8).bind fun w3 =>
                (readBytes m nev 8).map fun w4 =>
                  { verdict := v.toNat, nkWord := w1, nxpWord := w2,
                    ndstWord := w3, nevWord := w4 }
      | _ => none
  | _ => none

/-- The route's post: the recorded pipeline's post at the route's arguments and
the wrapper's staging.  This is the consumer side of `routeStaging`. -/
def routePost (l : RouteLayout) (doc : List UInt8) (next : Nat) (o : Outcome) : Prop :=
  pipelineUnitsPost (routeArgs l doc) (stagedMem l doc) next o

/-- **The post's caller-visible projection.**  A run that returns the ABI's
64-bit verdict satisfies the record's post only if its four cursor slots hold the
words this result reads, and its verdict is the two-valued word.  The projection
is a consequence of the post, not a second statement of it. -/
theorem routePost_result {l : RouteLayout} {doc : List UInt8} {next : Nat}
    {verdict : BitVec 64} {m : Mem}
    (h : routePost l doc next (.ret (some (.int 64 verdict)) m)) :
    ∃ (nk' nxp' ndstU nev' : Nat),
      routeResult (routeArgs l doc) (.ret (some (.int 64 verdict)) m) =
        some { verdict := verdict.toNat, nkWord := wordBytes 8 nk',
               nxpWord := wordBytes 8 nxp', ndstWord := wordBytes 8 ndstU,
               nevWord := wordBytes 8 nev' } ∧
      (verdict.toNat = 0 ∨ verdict.toNat = 1) := by
  simp only [routePost, pipelineUnitsPost, routeArgs] at h
  obtain ⟨hv, nk', nxp', ndstU, ndst', nev', ent, ps, out, evs,
    c, ctype, cst, tok, s, z, e, d, alloc, allocEnd,
    -, hout, hnk, hnxp, -, -, -, -, -, -, -, -⟩ := h
  simp only [pipelineOutputExtents, routeArgs] at hout
  obtain ⟨-, -, hndst, hnev⟩ := hout
  refine ⟨nk', nxp', ndstU, nev', ?_, ?_⟩
  · simp only [routeResult, routeArgs, hnk, hnxp, hndst, hnev,
      Option.bind_some, Option.map_some]
  · rcases hv with hv | hv <;> rw [hv] <;> decide

/-! ### The native entry point, and the bridge that is missing

`pipeline.h`'s symbol is `leanllvm_json_pipeline`; `kernel/json/pipeline.c`
defines it, and `probes/install/ir/json-pipeline.candidate.ll` is the emitted
candidate the pinned body is parsed from.  The declaration below is the symbol at
the ABI's address level — twenty machine words for the twenty arguments, the
pointers as address-sized integers — which is exactly what the object's C
signature passes on this target.  It is **not** a route: a Lean program cannot
supply an address, because `ByteArray`'s data pointer is the runtime's C API
(`lean_sarray_cptr` in `lean.h`) and no term in `Init` or `Std` exposes it. -/
@[extern "leanllvm_json_pipeline"]
opaque nativePipeline (b n sc mk entw ep epcap nk xp xpcap nxp xcarry dst dstcap
  ndst ev evcap nev err arm : USize) : USize

/-- The adapter symbol the route's Lean caller uses.  The C function under this
name — `probes/json/route/shim.c` — takes the caller's `ByteArray`s, extracts
their data pointers with the runtime's own API, stages them into the object's
ABI, calls `leanllvm_json_pipeline`, and returns the output bytes.
`decodeRouteCall` below is the model of the bytes it returns; the adapter itself
is outside Lake, so its link is `probes/json/route/build.sh`. -/
def nativeAdapterSymbol : String := "leanllvm_json_route"

/-- **What is missing between a Lean program and the native object**, each with
the evidence that it is missing.  The executable route in `probes/json/route/`
supplies the adapter and the link step outside `lake`; the semantics-to-object
step remains the documented trust boundary. -/
def missingBridgePieces : List String :=
  [ "an FFI adapter inside `lake`: `ByteArray`'s data pointer is the runtime's C \
API (`lean_sarray_cptr` in `lean.h`), and no Lean term exposes it; the adapter \
that takes the caller's `ByteArray`s and passes their pointers is \
`probes/json/route/shim.c`, outside `lake`",
    "a staging copy: the adapter must copy the wrapper's bytes into the object's \
buffers; a native write into a Lean-owned `ByteArray` is outside Lean's semantics, \
and the compiler may share two equal `ByteArray` literals",
    "a link step: `kernel/json/README.md` states that `lake` does not build the \
kernel, and no `extern_lib`, `moreLinkArgs` or JSON `@[extern]` exists in \
`lakefile.toml`; `probes/json/route/build.sh` is the link step, and it is \
outside `lake`",
    "the table initialisation: the native POS8 emitter reads its own `xl_pos8`, so \
the route must call `leanllvm_json_entry_table`; the record's `tab` region is a \
caller buffer the object never reads, and the two tables' identity is the entry \
route's observed one (`tests/json-entry`), not a theorem of this module",
    "the semantics-to-object step: `pipeline_satisfies_at_stage2_of_exitStage2` \
is about the pinned AST and `Mem`, and nothing connects a run of the linked \
object to `pipelineUnitsPost`; that is the compiler/FFI trust boundary \
(`docs/contract.md` row 9)" ]

/-! ### The caller's decode of the emitted stream

The proofs relate a *trace* — `Stage2Records`, the walk's own `List EventRecord`
— to the parser's tokens, and the post publishes the bytes that trace was written
as.  A caller has the bytes.  `decodeRecords` is the reader that closes that
step: each record's first byte announces its own class and width, so the record
boundaries and payloads are a function of the stream alone, and
`decodeRecords_flatten` proves the reader returns the trace on a stream the
records were written as.  `Stage2EventRel`'s constructors are the same relation
at the byte level, so a caller that decodes this way reads the relation's own
records rather than a second transcript of them. -/

/-- The caller's record reader over the emitted stream: the first byte's value
names the record's class and therefore its width, so a stream of records decodes
without any of the walk's state.  A byte that names no class is not a stream of
records, and a record whose payload is not all there is a truncated stream; both
answer `none`, so a result that lost or gained a byte is refused by the reader
rather than read as some shorter record list. -/
def decodeRecords : List UInt8 → Option (List EventRecord)
  | [] => some []
  | b :: rest =>
      match b.toNat with
      | 1 => (decodeRecords rest).map fun rs => EventRecord.tag 1 :: rs
      | 2 => (decodeRecords rest).map fun rs => EventRecord.tag 2 :: rs
      | 3 => (decodeRecords rest).map fun rs => EventRecord.tag 3 :: rs
      | 4 => (decodeRecords rest).map fun rs => EventRecord.tag 4 :: rs
      | 8 => (decodeRecords rest).map fun rs => EventRecord.tag 8 :: rs
      | 9 => (decodeRecords rest).map fun rs => EventRecord.tag 9 :: rs
      | 10 => (decodeRecords rest).map fun rs => EventRecord.tag 10 :: rs
      | 5 =>
          if rest.length < 12 then none
          else
            let len := bytesToNat (rest.take 4)
            let span := bytesToNat ((rest.drop 4).take 8)
            (decodeRecords (rest.drop 12)).map fun rs => EventRecord.str true len span :: rs
      | 6 =>
          if rest.length < 12 then none
          else
            let len := bytesToNat (rest.take 4)
            let span := bytesToNat ((rest.drop 4).take 8)
            (decodeRecords (rest.drop 12)).map fun rs => EventRecord.str false len span :: rs
      | 7 =>
          if rest.length < 8 then none
          else
            let bits := bytesToNat (rest.take 8)
            (decodeRecords (rest.drop 8)).map fun rs => EventRecord.number bits :: rs
      | _ => none
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    omega

/-- The field widths the emitted records are written at: a tag below a byte, a
number's bits below the 64-bit word, a key's or string's length below the
32-bit field and its span below the 64-bit field. -/
def EventRecord.Bounded : EventRecord → Prop
  | .tag t => t < 256
  | .number bits => bits < 2 ^ 64
  | .str _ len span => len < 2 ^ 32 ∧ span < 2 ^ 64

/-- A word's bytes, taken whole. -/
theorem take_wordBytes (v w : Nat) (rest : List UInt8) :
    (wordBytes w v ++ rest).take w = wordBytes w v := by
  simp [wordBytes, natToBytes_length]

/-- A word's bytes, dropped whole. -/
theorem drop_wordBytes (v w : Nat) (rest : List UInt8) :
    (wordBytes w v ++ rest).drop w = rest := by
  simp [wordBytes, natToBytes_length]

/-- A word's bytes read back as the word, in range. -/
theorem bytesToNat_wordBytes {v w : Nat} (h : v < 256 ^ w) :
    bytesToNat (wordBytes w v) = v := by
  rw [wordBytes, natToBytes_toNat, Nat.mod_eq_of_lt h]

/-- A number record decodes as its payload's bits. -/
theorem decodeRecords_number (bits : Nat) (hbits : bits < 2 ^ 64) (rest : List UInt8) :
    decodeRecords (UInt8.ofNat 7 :: (wordBytes 8 bits ++ rest)) =
      (decodeRecords rest).map (fun rs => EventRecord.number bits :: rs) := by
  have hb : (UInt8.ofNat 7).toNat = 7 := by decide
  simp only [decodeRecords, hb]
  split_ifs with hlen
  · exfalso
    rw [List.length_append, wordBytes, natToBytes_length] at hlen
    omega
  · rw [take_wordBytes, drop_wordBytes,
      bytesToNat_wordBytes (w := 8)
        (by rw [show (256 : Nat) ^ 8 = 2 ^ 64 from by decide]; exact hbits)]

/-- A key's or string's record decodes as its length and span; the tag is the
record's. -/
theorem decodeRecords_str_payload (key : Bool) (tag : Nat) (hkey : tag = if key then 5 else 6)
    (len span : Nat) (hlen : len < 2 ^ 32) (hspan : span < 2 ^ 64)
    (rest : List UInt8) :
    decodeRecords (UInt8.ofNat tag :: (wordBytes 4 len ++ wordBytes 8 span ++ rest)) =
      (decodeRecords rest).map (fun rs => EventRecord.str key len span :: rs) := by
  subst hkey
  have htake4 : (wordBytes 4 len ++ (wordBytes 8 span ++ rest)).take 4 = wordBytes 4 len := by
    rw [List.take_append_of_le_length (by simp [wordBytes, natToBytes_length])]
    exact List.take_of_length_le (by simp [wordBytes, natToBytes_length])
  have hdrop4 : (wordBytes 4 len ++ (wordBytes 8 span ++ rest)).drop 4 =
      wordBytes 8 span ++ rest := by
    rw [List.drop_append_of_le_length (by simp [wordBytes, natToBytes_length]),
      List.drop_eq_nil_of_le (by simp [wordBytes, natToBytes_length])]
    rfl
  have htake8 : ((wordBytes 4 len ++ (wordBytes 8 span ++ rest)).drop 4).take 8 =
      wordBytes 8 span := by
    rw [hdrop4]
    exact take_wordBytes span 8 rest
  have hdrop12 : (wordBytes 4 len ++ (wordBytes 8 span ++ rest)).drop 12 = rest := by
    rw [show (12 : Nat) = 4 + 8 from rfl, ← List.drop_drop (i := 8) (j := 4), hdrop4]
    exact drop_wordBytes span 8 rest
  have hlen4 : bytesToNat (wordBytes 4 len) = len :=
    bytesToNat_wordBytes (w := 4)
      (by rw [show (256 : Nat) ^ 4 = 2 ^ 32 from by decide]; exact hlen)
  have hspan8 : bytesToNat (wordBytes 8 span) = span :=
    bytesToNat_wordBytes (w := 8)
      (by rw [show (256 : Nat) ^ 8 = 2 ^ 64 from by decide]; exact hspan)
  have h5 : (UInt8.ofNat 5).toNat = 5 := by decide
  have h6 : (UInt8.ofNat 6).toNat = 6 := by decide
  cases key with
  | true =>
      simp only [decodeRecords, h5, Bool.true_eq_false, ↓reduceIte]
      split_ifs with hlen
      · exfalso
        simp only [List.length_append, wordBytes, natToBytes_length] at hlen
        omega
      · simp [htake4, htake8, hdrop12, hlen4, hspan8]
  | false =>
      simp only [decodeRecords, h6, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlen
      · exfalso
        simp only [List.length_append, wordBytes, natToBytes_length] at hlen
        omega
      · simp [htake4, htake8, hdrop12, hlen4, hspan8]

/-- **One record's bytes decode as that record.**  Every emitted record's first
byte names its own class and width, so the decoder consumes exactly the record
and leaves the rest of the stream to the induction. -/
theorem decodeRecords_encoded {r : EventRecord} {rest : List UInt8}
    (hb : r.Bounded) (ht : r.Tagged) :
    decodeRecords (r.encodedBytes ++ rest) =
      (decodeRecords rest).map (fun rs => r :: rs) := by
  cases r with
  | tag t =>
      have hlt : t < 256 := hb
      have htag : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 8 ∨ t = 9 ∨ t = 10 := ht
      simp only [EventRecord.encodedBytes, List.cons_append, List.nil_append]
      rcases htag with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [decodeRecords]
  | number bits =>
      have hbits : bits < 2 ^ 64 := hb
      simp only [EventRecord.encodedBytes, numberRecord, List.flatten_cons,
        List.flatten_nil, List.nil_append, List.cons_append]
      exact decodeRecords_number bits hbits rest
  | str key len span =>
      obtain ⟨hlen, hspan⟩ := hb
      simp only [EventRecord.encodedBytes, List.cons_append, List.nil_append]
      exact decodeRecords_str_payload key _ (by cases key <;> rfl) len span hlen hspan rest

/-- **A whole trace's bytes decode as the trace.**  This is the decoder's
correctness on the emitted stream: reading the bytes record by record returns
the records they were written from, with no knowledge of the walk. -/
theorem decodeRecords_flatten {rs : List EventRecord}
    (hb : ∀ r ∈ rs, r.Bounded) (ht : ∀ r ∈ rs, r.Tagged) :
    decodeRecords (rs.map EventRecord.encodedBytes).flatten = some rs := by
  induction rs with
  | nil => simp [decodeRecords]
  | cons r rs ih =>
      have hbr : r.Bounded := hb r (by simp)
      have htr : r.Tagged := ht r (by simp)
      have hb' : ∀ x ∈ rs, x.Bounded := fun x hx => hb x (by simp [hx])
      have ht' : ∀ x ∈ rs, x.Tagged := fun x hx => ht x (by simp [hx])
      simp only [List.map_cons, List.flatten_cons]
      rw [decodeRecords_encoded hbr htr, ih hb' ht']
      rfl

/-! ### The adapter's record, and the caller's view -/

/-- The adapter's header width: ten little-endian 64-bit words (`shim.c`'s
`ROUTE_HEADER_BYTES`). -/
def routeHeaderBytes : Nat := 80

/-- The adapter's header: the ten words `tag detail want got verdict nk nxp
ndst nev err`, each little-endian, in that order. -/
def routeHeader (tag detail want got verdict nk nxp ndst nev err : Nat) : List UInt8 :=
  [tag, detail, want, got, verdict, nk, nxp, ndst, nev, err].flatMap (wordBytes 8)

theorem routeHeader_length (tag detail want got verdict nk nxp ndst nev err : Nat) :
    (routeHeader tag detail want got verdict nk nxp ndst nev err).length = 80 := by
  simp [routeHeader, wordBytes, natToBytes_length]

/-- The `i`-th little-endian 64-bit word of a byte list. -/
def routeWordAt (bs : List UInt8) (i : Nat) : Nat :=
  bytesToNat ((bs.drop (8 * i)).take 8)

/-- A header word reads back as the number it was written from. -/
theorem routeWordAt_header (ws : List Nat) (rest : List UInt8) (i w : Nat)
    (hw : ws[i]? = some w) :
    routeWordAt (ws.flatMap (wordBytes 8) ++ rest) i = w % 256 ^ 8 := by
  induction ws generalizing i with
  | nil => simp at hw
  | cons a ws ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
          subst hw
          unfold routeWordAt
          rw [Nat.mul_zero, List.drop_zero]
          simp only [List.flatMap_cons, List.append_assoc]
          have htake : (wordBytes 8 a ++ (ws.flatMap (wordBytes 8) ++ rest)).take 8 =
              wordBytes 8 a := by
            rw [List.take_append_of_le_length (by simp [wordBytes, natToBytes_length])]
            exact List.take_of_length_le (by simp [wordBytes, natToBytes_length])
          rw [htake, wordBytes, natToBytes_toNat]
      | succ i =>
          simp only [List.getElem?_cons_succ] at hw
          unfold routeWordAt
          simp only [List.flatMap_cons, List.append_assoc]
          rw [show (8 * (i + 1) : Nat) = 8 + 8 * i from by omega,
            ← List.drop_drop (i := 8 * i) (j := 8)]
          have hdrop : (wordBytes 8 a ++ (ws.flatMap (wordBytes 8) ++ rest)).drop 8 =
              ws.flatMap (wordBytes 8) ++ rest := by
            rw [List.drop_append_of_le_length
              (by simp [wordBytes, natToBytes_length] : 8 ≤ (wordBytes 8 a).length),
              List.drop_eq_nil_of_le
                (by simp [wordBytes, natToBytes_length] : (wordBytes 8 a).length ≤ 8)]
            rfl
          rw [hdrop]
          exact ih i hw

/-- One adapter answer: the header's ten numbers and the two payloads the
header's extents name. -/
structure RouteCall where
  tag : Nat
  detail : Nat
  want : Nat
  got : Nat
  verdict : Nat
  nk : Nat
  nxp : Nat
  ndst : Nat
  nev : Nat
  err : Nat
  arena : List UInt8
  events : List UInt8
deriving Repr, DecidableEq

/-- The adapter's bytes: the header, then the arena's used prefix, then the
event stream. -/
def RouteCall.bytes (c : RouteCall) : List UInt8 :=
  routeHeader c.tag c.detail c.want c.got c.verdict c.nk c.nxp c.ndst c.nev c.err
    ++ c.arena ++ c.events

theorem RouteCall.bytes_length (c : RouteCall) :
    c.bytes.length = 80 + c.arena.length + c.events.length := by
  simp only [RouteCall.bytes, List.length_append, routeHeader_length]

/-- The payloads are the extents the header names: `shim.c` copies exactly that
many bytes. -/
def RouteCall.Lengthed (c : RouteCall) : Prop :=
  c.arena.length = c.ndst ∧ c.events.length = c.nev

/-- What the wrapper reads off the adapter's bytes: the verdict, the two extents
and the two payloads, copied out. -/
structure RouteView where
  verdict : Nat
  ndstUsed : Nat
  nev : Nat
  arena : List UInt8
  events : List UInt8
deriving Repr, DecidableEq

/-- The record reader over the adapter's bytes: the header through indexing, the
length consistency check, and the two payloads cut at the header's extents. -/
def decodeRouteCall (bs : List UInt8) : Option RouteView :=
  if 80 ≤ bs.length then
    let ndst := routeWordAt bs 7
    let nev := routeWordAt bs 8
    if bs.length = 80 + ndst + nev then
      some { verdict := routeWordAt bs 4, ndstUsed := ndst, nev := nev,
             arena := (bs.drop 80).take ndst,
             events := (bs.drop (80 + ndst)).take nev }
    else none
  else none

/-- **The caller's decode is the adapter's answer.**  At the layout `shim.c`
writes — ten words, the arena, the event stream — the reader recovers the
verdict, both extents and both payloads exactly, with the arena cut at the used
extent and the events at the reported cursor. -/
theorem decodeRouteCall_bytes (c : RouteCall) (hok : c.Lengthed)
    (hverdict : c.verdict < 2 ^ 64) (hndst : c.ndst < 2 ^ 64) (hnev : c.nev < 2 ^ 64) :
    decodeRouteCall c.bytes =
      some { verdict := c.verdict, ndstUsed := c.ndst, nev := c.nev,
             arena := c.arena, events := c.events } := by
  obtain ⟨harena_len, hevents_len⟩ := hok
  have hw4 : routeWordAt c.bytes 4 = c.verdict := by
    unfold RouteCall.bytes routeHeader
    rw [List.append_assoc]
    have h := routeWordAt_header
      [c.tag, c.detail, c.want, c.got, c.verdict, c.nk, c.nxp, c.ndst, c.nev, c.err]
      (c.arena ++ c.events) 4 c.verdict (by simp)
    rw [h, show 256 ^ 8 = 2 ^ 64 from by decide]
    exact Nat.mod_eq_of_lt hverdict
  have hw7 : routeWordAt c.bytes 7 = c.ndst := by
    unfold RouteCall.bytes routeHeader
    rw [List.append_assoc]
    have h := routeWordAt_header
      [c.tag, c.detail, c.want, c.got, c.verdict, c.nk, c.nxp, c.ndst, c.nev, c.err]
      (c.arena ++ c.events) 7 c.ndst (by simp)
    rw [h, show 256 ^ 8 = 2 ^ 64 from by decide]
    exact Nat.mod_eq_of_lt hndst
  have hw8 : routeWordAt c.bytes 8 = c.nev := by
    unfold RouteCall.bytes routeHeader
    rw [List.append_assoc]
    have h := routeWordAt_header
      [c.tag, c.detail, c.want, c.got, c.verdict, c.nk, c.nxp, c.ndst, c.nev, c.err]
      (c.arena ++ c.events) 8 c.nev (by simp)
    rw [h, show 256 ^ 8 = 2 ^ 64 from by decide]
    exact Nat.mod_eq_of_lt hnev
  have hlen' : c.bytes.length = 80 + c.ndst + c.nev := by
    rw [RouteCall.bytes_length, harena_len, hevents_len]
  have hdrop80 : c.bytes.drop 80 = c.arena ++ c.events := by
    unfold RouteCall.bytes
    rw [List.append_assoc, List.drop_append_of_le_length (by rw [routeHeader_length]),
      List.drop_eq_nil_of_le (by simp [routeHeader_length]), List.nil_append]
  have harena : (c.bytes.drop 80).take c.ndst = c.arena := by
    rw [hdrop80, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdropAll : c.bytes.drop (80 + c.ndst) = c.events := by
    rw [← List.drop_drop (i := c.ndst) (j := 80), hdrop80,
      List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append]
  have hevents : (c.bytes.drop (80 + c.ndst)).take c.nev = c.events := by
    rw [hdropAll, List.take_of_length_le (by omega)]
  simp [decodeRouteCall, hw7, hw8, hw4, hlen', harena, hevents]
  omega


/-- **The post's two payload reads.**  A returning run's post names the arena at
the extent the reported cursor holds (the used prefix) and the event stream at
its own cursor; this is the pair a caller decodes, named rather than left inside
the post's existential. -/
theorem routePost_outputs {l : RouteLayout} {doc : List UInt8} {next : Nat}
    {verdict : BitVec 64} {m : Mem}
    (h : routePost l doc next (.ret (some (.int 64 verdict)) m)) :
    ∃ ndstU ndst' nev' nk' nxp' : Nat, ∃ out evs : List UInt8,
      ndstU ≤ ndst' ∧
      pipelineOutputExtents (routeArgs l doc) (.ret (some (.int 64 verdict)) m)
        ndstU nev' ∧
      readBytes m l.dst ndstU = some out ∧
      readBytes m l.ev nev' = some evs ∧
      readBytes m l.nk 8 = some (wordBytes 8 nk') ∧
      readBytes m l.nxp 8 = some (wordBytes 8 nxp') := by
  simp only [routePost, pipelineUnitsPost, routeArgs] at h
  obtain ⟨-, nk', nxp', ndstU, ndst', nev', ent, ps, out, evs, c, ctype, cst, tok,
    s, z, e, d, alloc, allocEnd, hle, hout, hnk, hnxp, -, -, hdst, hev, -, -, -, -⟩ := h
  exact ⟨ndstU, ndst', nev', nk', nxp', out, evs, hle, hout, hdst, hev, hnk, hnxp⟩

/-- **The route's decode, at the proved relation.**  The adapter's record is the
post's two payloads; the record reader recovers them at the used prefix and the
reported cursor; the event bytes decode to the walk's trace; the trace is the
parser's tokens record for record (`TokenRecord`); and the tape's value is
`decodeTape`'s.  This is the whole of what a caller reads, stated at the relation
rather than at a byte count. -/
theorem routeView_decodes {verdict ndstU nev' : Nat} {out evs bs : List UInt8}
    {t : Tape} {rs : List EventRecord} (c : RouteCall)
    (hc : c.arena = out ∧ c.events = evs ∧ c.ndst = ndstU ∧ c.nev = nev' ∧
      c.verdict = verdict)
    (hok : c.Lengthed)
    (hverdict : c.verdict < 2 ^ 64) (hndst : c.ndst < 2 ^ 64) (hnev : c.nev < 2 ^ 64)
    (hparse : parseBytes Limits.default (ByteString.literal bs) = .ok t)
    (hrel : Stage2Records bs out rs t.tokens)
    (hb : ∀ r ∈ rs, r.Bounded) (ht : ∀ r ∈ rs, r.Tagged)
    (hrecs : evs = (rs.map EventRecord.encodedBytes).flatten) :
    ∃ view : RouteView,
      decodeRouteCall c.bytes = some view ∧
      view.arena = out ∧ view.events = evs ∧
      view.ndstUsed = ndstU ∧ view.nev = nev' ∧ view.verdict = verdict ∧
      decodeRecords view.events = some rs ∧
      List.Forall₂ (TokenRecord bs out) rs (Token.nonSeparators t.tokens) ∧
      Stage2EventRel bs out evs t.tokens ∧
      parseSkeleton view.events = rs.map EventRecord.tagVal ∧
      ∃ pv : LeanLLVM.JSON.Value, decodeTape t = some pv := by
  obtain ⟨harena, hevents, hndst, hnev, hverd⟩ := hc
  subst harena hevents hndst hnev hverd
  refine ⟨_, decodeRouteCall_bytes c hok hverdict hndst hnev, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrecs]; exact decodeRecords_flatten hb ht
  · exact Stage2Records.forall₂ hrel
  · rw [hrecs]; exact stage2EventRel_of_records rfl hrel
  · rw [hrecs]; exact parseSkeleton_trace rs (Stage2Records.tagged hrel)
  · obtain ⟨pv, hdec, -, -⟩ :=
      decodeTape_correct Limits.default (ByteString.literal bs) t hparse
    exact ⟨pv, hdec⟩

/-! ### Axiom footprints

Every declaration is choice-free or carries the same carrier the record's proofs
do; the staging construction adds no axiom of its own.  The depth clause's
measurement is where `Classical.choice` enters — the `max` arithmetic that the
measured nesting bound needs — and it reaches the domain theorems through
`admission_documentDomain`, so the three pins that rest on that theorem carry it
too. -/

/-- info: 'LeanLLVM.Refinement.routeStaging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms routeStaging

/-- info: 'LeanLLVM.Refinement.documentDecision_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms documentDecision_admitted

/-- info: 'LeanLLVM.Refinement.admitted_documentDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_documentDomain

/-- info: 'LeanLLVM.Refinement.routePre_not_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms routePre_not_policy

/-- info: 'LeanLLVM.Refinement.checkRoute_ok_not_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkRoute_ok_not_policy

/-- info: 'LeanLLVM.Refinement.layoutRefusal_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms layoutRefusal_none

/-- info: 'LeanLLVM.Refinement.routePre_of_checkRoute_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms routePre_of_checkRoute_ok

/-- info: 'LeanLLVM.Refinement.routeSpecPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms routeSpecPre

/-- info: 'LeanLLVM.Refinement.routePost_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms routePost_result


/-- info: 'LeanLLVM.Refinement.decodeRecords_flatten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeRecords_flatten

/-- info: 'LeanLLVM.Refinement.decodeRouteCall_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeRouteCall_bytes

/-- info: 'LeanLLVM.Refinement.routeView_decodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms routeView_decodes

/-- info: 'LeanLLVM.Refinement.routePost_outputs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms routePost_outputs

/-- info: 'LeanLLVM.Refinement.nativePipeline' does not depend on any axioms -/
#guard_msgs in
#print axioms nativePipeline

end LeanLLVM.Refinement
