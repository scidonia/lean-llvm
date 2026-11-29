/-
The stage-2 walk's seed run: `entry`, the preheader, and the header's first pass
as control steps.

`walkEntry_denote` (`JsonStage2WalkRun`) states the entry block's fifty-seven
instructions as one `denoteCode` equality.  This module turns that equality and
the two blocks after it into the steps that reach `NodeBlock21`, which is where
`WalkSeedState` (`JsonStage2WalkScope`) is asserted:

* `walkEntry_step` — the entry block's step, in both arms of its own test: the
  terminator is `condbr %cmp.i247.not, if.then492.i, while.body.i.lr.ph`, and the
  test bit is `%nep == 0`, so the zero arm jumps to `if.then492.i` and the
  non-zero arm to the preheader.  The statement is a single `if` on `nep`, so one
  theorem carries both.
* `walkPreheader_denote` — `while.body.i.lr.ph`'s five literal-offset
  `getelementptr`s, at a state's own environment, and `walkPreheader_step` — the
  unconditional edge into `while.body.i`.
* `whileBodyFirst_denote` — `while.body.i`'s leading `phi` run selecting the
  preheader's arm (`%k.0.i249 = 0`, `%sp.i.0248 = 0`), then the lane and document
  loads and the cursor store, and `walkHeader_step` — the edge into
  `NodeBlock21`.

Each step is stated at a `denoteCode` equality the caller supplies, so the run
composes with the block equalities the rest of the tree proves.  `runFuel` forms
(`walkEntry_runFuel`, `walkPreheader_runFuel`, `walkHeader_runFuel`) shift one
fuel unit per step, which is the shape a prefix is composed in.

The state's *memory* at `NodeBlock21` is `walkEntryMem`: the entry run's named
folds plus the header's cursor word.  Its seven log clauses are proved at it
(`walkEntryMem_hash`, `_len`, `_cap`, `_alen`, `_acap`, `_base`, `_dst`), read
through the folds
by their extents.  The environment's clauses are `walkSeedFinalEnv`: the two
`phi` values (zero, zero), `WalkPtrs`' six addresses and `WalkRegs`'
thirty-six, all lookups the run's own cells answer (`%nep`, `%c.i`, `%z`, `%xp`
and `%nxp` are the entry's arguments, carried in the base environment, and `%s`,
`%ndst`, `%nev` and `%err` are the caller's record and base pointers, which no
layer rebinds).  The three rows that
complete `WalkSeedState` are landed here, each with its own proof:

* the frame — `walkEntryMem_frame`: every extent the run writes
  (`walkEntryStores`) is an entry of `walkWide` at the seed, so the segment
  layers compose and the last is widened through that coverage.  Each segment's
  stores are placed in its own extent (`walkSeg2Init_frame`, `walkSeg2_frame`,
  `walkSeg3_frame`, `walkSeg4_frame`, `walkHeader_frame`).
* the staged objects' presence — `walkSeed_staged` — from the caller's and the
  adapter's `HasBytes` clauses, monotone under every store the run makes
  (`walkEntryMem_hasBytes`).
* `WalkIter` — `%7`/`%8` — from the run's two loads: `walkSeed_lane` and
  `walkSeed_docByte` read the entry stream's lane at `G.ep` and the document's
  byte at `G.b + lane` through the frame (the read-side dual of its coverage) and
  tie them to `entryPos G 0`/`entryByte G 0` by `WalkGeom.entries` and
  `WalkGeom.doc`.

`walkSeedState` assembles the nineteen clauses at the run's own two loads, and
`walkSeedState_geometry` derives those loads from the staging, so the seed's
production asks for nothing beyond the geometry, the staging and the initial
state's own bindings — the two container-stack pointers, the cursor, and the four
entry parameters the static carrier names.

The two rows below the seed are the ones `JsonStage2WalkScope`'s census names,
and this module neither lands nor narrows them: the **stack map** (the carried
`Nat → UInt8` for the container stacks, moved by `if.end24_step`, class D's four
container-byte stores and `cleanup478.i`) and the **completion arc** (the
next-link lemma, the well-founded completion, the budget accounting,
`Stage2WalkCompletes` and `Stage2WalkObligation`).
-/
import LeanLLVM.JSON.Refinement.JsonStage2WalkRun
import LeanLLVM.Refinement.BlockSemantics

set_option autoImplicit false

namespace LeanLLVM.Refinement
open LeanLLVM
open LeanLLVM.Refinement.JsonStage2IR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics (denoteCode_lookupName)
open LeanLLVM.Refinement.JsonScanLane

namespace WalkScope

/-! ### The entry block's step -/

/-- The entry block's branch target, at the state its run leaves: `if.then492.i`
when the entry count is zero and the preheader otherwise. -/
def walkEntryJump (s : State) (nep : Nat) : State :=
  { s with
    pc := if nep = 0 then "if.then492.i" else "while.body.i.lr.ph"
    pre := some "entry" }

/-- `BitVec.ofNat 64` is zero exactly when the `Nat` is. -/
theorem walkOfNat64_eq_zero {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have htoNat : (BitVec.ofNat 64 n).toNat = n := walkToNat_ofNat64 hn
    rw [h] at htoNat
    simpa using htoNat.symm
  · intro h
    subst h
    rfl

/-- **The entry block's step**, in both arms of its own test.  `%cmp.i247.not`
is `%nep == 0` (`walkEntryEnv4`), and the terminator branches on it: the zero arm
jumps to the flush arm, the non-zero arm to the preheader. -/
theorem walkEntry_step (s : State) (hpc : s.pc = "entry") {s₁ : State} {nep : Nat}
    (hden : denoteCode (stage2Calls stage2SubCalls) walkEntryInstrs s = some s₁)
    (hne : lookupName s₁.env "%cmp.i247.not" =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 64 nep) (BitVec.ofNat 64 0))))
    (hne64 : nep < 2 ^ 64) (hpc₁ : s₁.pc = s.pc) :
    step (stage2Calls stage2SubCalls) stage2Body s = .jump (walkEntryJump s₁ nep) := by
  have hfind : stage2Body.findBlock s.pc = some walkEntryBlock := by
    rw [hpc]; exact walkEntryBlock_find
  simp only [LeanLLVM.step, hfind, walkEntryBlock, hden]
  dsimp only [execTerm]
  rw [show evalOperand s₁ (Operand.reg "%cmp.i247.not") =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 64 nep) (BitVec.ofNat 64 0))) by
    simp [evalOperand, hne]]
  by_cases h0 : nep = 0
  · have hbit : evalICmp .eq (BitVec.ofNat 64 nep) (BitVec.ofNat 64 0) = 1 :=
      (evalICmp_eq_one_iff _ _).2 (by simpa using (walkOfNat64_eq_zero hne64).2 h0)
    rw [hbit]
    simp [walkEntryJump, h0, hpc, hpc₁]
  · have hnz : (BitVec.ofNat 64 nep) ≠ (0 : BitVec 64) :=
      fun h => h0 ((walkOfNat64_eq_zero hne64).1 h)
    have hbit : evalICmp .eq (BitVec.ofNat 64 nep) (BitVec.ofNat 64 0) = 0 :=
      (evalICmp_eq_zero_iff _ _).2 (by simpa using hnz)
    rw [hbit]
    simp [walkEntryJump, h0, hpc, hpc₁]

/-- **The entry block's one-step prefix.** -/
theorem walkEntry_runFuel (s : State) (hpc : s.pc = "entry") {s₁ : State} {nep : Nat}
    (hden : denoteCode (stage2Calls stage2SubCalls) walkEntryInstrs s = some s₁)
    (hne : lookupName s₁.env "%cmp.i247.not" =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 64 nep) (BitVec.ofNat 64 0))))
    (hne64 : nep < 2 ^ 64) (hpc₁ : s₁.pc = s.pc) (n : Nat) :
    runFuel (stage2Calls stage2SubCalls) (1 + n) stage2Body s =
      runFuel (stage2Calls stage2SubCalls) n stage2Body (walkEntryJump s₁ nep) := by
  have hs := walkEntry_step s hpc hden hne hne64 hpc₁
  rw [show 1 + n = n + 1 from by omega]
  simp only [runFuel, hs]

/-! ### The preheader -/

/-- **`while.body.i.lr.ph`'s run** at a state's own environment: five
literal-offset `getelementptr`s, `%k11.i` first (`%c.i + 32`). -/
theorem walkPreheader_denote {calls : Calls} (s : State)
    {c z tok : Nat}
    (hc : lookupName s.env "%c.i" = some (.ptr c))
    (hz : lookupName s.env "%z" = some (.ptr z))
    (ht : lookupName s.env "%t352.i" = some (.ptr tok)) :
    denoteCode calls walkPreheaderInstrs s =
      some (s.bind "%k11.i" (.ptr (c + 32)) |>.bind "%h1.i.i.i51" (.ptr (z + 24))
        |>.bind "%gap.i" (.ptr (tok + 20)) |>.bind "%end.i" (.ptr (tok + 8))
        |>.bind "%kind404.i" (.ptr (tok + 16))) := by
  simp only [walkPreheaderInstrs]
  rw [walkDenoteCode_gep8_imm (calls := calls) (s := s) (d := "%k11.i") (base := "%c.i")
    (a := c) (c := 32) hc (by decide)]
  rw [walkDenoteCode_gep8_imm (calls := calls)
    (s := s.bind "%k11.i" (.ptr (c + 32))) (d := "%h1.i.i.i51") (base := "%z")
    (a := z) (c := 24)
    (by simp only [State.bind]; repeat rw [lookupName_cons_ne _ _ (by decide)]; exact hz)
    (by decide)]
  rw [walkDenoteCode_gep8_imm (calls := calls)
    (s := s.bind "%k11.i" (.ptr (c + 32)) |>.bind "%h1.i.i.i51" (.ptr (z + 24)))
    (d := "%gap.i") (base := "%t352.i") (a := tok) (c := 20)
    (by simp only [State.bind]; repeat rw [lookupName_cons_ne _ _ (by decide)]; exact ht)
    (by decide)]
  rw [walkDenoteCode_gep8_imm (calls := calls)
    (s := s.bind "%k11.i" (.ptr (c + 32)) |>.bind "%h1.i.i.i51" (.ptr (z + 24))
      |>.bind "%gap.i" (.ptr (tok + 20)))
    (d := "%end.i") (base := "%t352.i") (a := tok) (c := 8)
    (by simp only [State.bind]; repeat rw [lookupName_cons_ne _ _ (by decide)]; exact ht)
    (by decide)]
  rw [walkDenoteCode_gep8_imm (calls := calls)
    (s := s.bind "%k11.i" (.ptr (c + 32)) |>.bind "%h1.i.i.i51" (.ptr (z + 24))
      |>.bind "%gap.i" (.ptr (tok + 20)) |>.bind "%end.i" (.ptr (tok + 8)))
    (d := "%kind404.i") (base := "%t352.i") (a := tok) (c := 16)
    (by simp only [State.bind]; repeat rw [lookupName_cons_ne _ _ (by decide)]; exact ht)
    (by decide)]
  rfl

/-- **The preheader's step**: the unconditional edge into `while.body.i`. -/
theorem walkPreheader_step {s s₁ : State}
    (hpc : s.pc = "while.body.i.lr.ph")
    (hden : denoteCode (stage2Calls stage2SubCalls) walkPreheaderInstrs s = some s₁)
    (hpc₁ : s₁.pc = s.pc) :
    step (stage2Calls stage2SubCalls) stage2Body s =
      .jump { s₁ with pc := "while.body.i", pre := some "while.body.i.lr.ph" } := by
  have hfind : stage2Body.findBlock s.pc = some walkPreheaderBlock := by
    rw [hpc]; exact walkPreheaderBlock_find
  simp only [LeanLLVM.step, hfind, walkPreheaderBlock, hden]
  simp only [execTerm, hpc, hpc₁]

/-- **The preheader's one-step prefix.** -/
theorem walkPreheader_runFuel {s s₁ : State}
    (hpc : s.pc = "while.body.i.lr.ph")
    (hden : denoteCode (stage2Calls stage2SubCalls) walkPreheaderInstrs s = some s₁)
    (hpc₁ : s₁.pc = s.pc) (n : Nat) :
    runFuel (stage2Calls stage2SubCalls) (1 + n) stage2Body s =
      runFuel (stage2Calls stage2SubCalls) n stage2Body
        { s₁ with pc := "while.body.i", pre := some "while.body.i.lr.ph" } := by
  have hs := walkPreheader_step hpc hden hpc₁
  rw [show 1 + n = n + 1 from by omega]
  simp only [runFuel, hs]

/-! ### The header's first pass -/

/-- **`while.body.i`'s first pass**: both `phi`s take the preheader's arm, so the
index and the depth are zero; then the block count into `%inc.i`, the lane at the
first entry position, the document byte that lane selects, and the cursor store.
The header's latch-entered run is `whileBody_denote` (`JsonStage2WalkScope`); the
difference is exactly the `phi` selection, which is why this is the first pass and
not a special case of that theorem's hypotheses. -/
theorem whileBodyFirst_denote {calls : Calls} (env : Env) (s : State)
    {ep b c q : Nat} {bs : List UInt8} {bt : UInt8}
    (h5 : lookupName env "%5" = some (.ptr ep))
    (h3 : lookupName env "%3" = some (.ptr b))
    (hK : lookupName env "%k11.i" = some (.ptr (c + 32)))
    (hpre : s.pre = some "while.body.i.lr.ph")
    (hread : readBytes s.mem ep 4 = some bs) (hbs : bytesToNat bs = q)
    (hdoc : readBytes s.mem (b + q) 1 = some [bt])
    (hq : q < 2 ^ 32) :
    denoteCode calls whileBodyInstrs (stateAt env s) =
      some (stateAt (whileBodyOut env 0 0 b ep c q bt)
        { s with mem := writeBytes s.mem (c + 32) (wordBytes 8 1) }) := by
  simp only [whileBodyInstrs, whileBodyOut]
  walk_eval

/-- **The header's first-pass step**: the edge into `NodeBlock21`. -/
theorem walkHeader_step {s s₁ : State}
    (hpc : s.pc = "while.body.i")
    (hden : denoteCode (stage2Calls stage2SubCalls) whileBodyInstrs s = some s₁)
    (hpc₁ : s₁.pc = s.pc) :
    step (stage2Calls stage2SubCalls) stage2Body s =
      .jump { s₁ with pc := "NodeBlock21", pre := some "while.body.i" } := by
  have hfind : stage2Body.findBlock s.pc = some whileBodyBlock := by
    rw [hpc]; exact whileBody_find
  simp only [LeanLLVM.step, hfind, whileBodyBlock, hden]
  simp only [execTerm, hpc, hpc₁]

/-- **The header's first-pass one-step prefix.** -/
theorem walkHeader_runFuel {s s₁ : State}
    (hpc : s.pc = "while.body.i")
    (hden : denoteCode (stage2Calls stage2SubCalls) whileBodyInstrs s = some s₁)
    (hpc₁ : s₁.pc = s.pc) (n : Nat) :
    runFuel (stage2Calls stage2SubCalls) (1 + n) stage2Body s =
      runFuel (stage2Calls stage2SubCalls) n stage2Body
        { s₁ with pc := "NodeBlock21", pre := some "while.body.i" } := by
  have hs := walkHeader_step hpc hden hpc₁
  rw [show 1 + n = n + 1 from by omega]
  simp only [runFuel, hs]

/-! ### The seed's memory clauses

`walkEntry_denote` leaves the entry run's memory as a nest of named folds; the
header's first pass then writes the cursor word at `%c.i + 32`.  `walkEntryMem`
is that whole memory at the seed's own geometry, and the five clauses
`WalkSeedState` states about the log are read at it: the zeroed hash word at
`%z + 32` and the event cursor, event capacity, arena cursor and arena capacity
at `%z + 8`, `%z + 16`, `%z + 48` and `%z + 56`.

The reads are the entry run's own arithmetic.  The record's staging is a
`stage2WriteStores` fold, so the segment's store list is split at the store the
read names (`readBytes_stage2WriteStores_at`), and the segment's later writes —
the record's memset and its five stores, the two zeroed slots at the call's
cursor, and the header's cursor word — are peeled by their extents: the log's
64 bytes are separate from the cursor record's 1192 (`walkStage_log_sep`, read
off the adapter's `DisjointRegions`) and end at or below the call's cursor
(`WalkStage.sevenEnd`).  The hash word is inside the sixteen-byte `memset` at
`%z + 24`, so its four bytes are a slice of that write
(`walkReadBytes_writeBytes_slice`).

What remains for `WalkSeedState`'s production is then the register half — the
lookups the header's and the preheader's cells bind, which `WalkPtrs` and
`WalkRegs` name — and the two memory claims over the run's write set: the staged
objects' presence and the frame (`UnchangedOutside`).  Those are the next row;
the five reads are here. -/

/-- The entry run's outgoing memory at the seed's own geometry: `s2_init`'s
record, the log's fields and both cursor loads, the cursor record's memset and
five stores, the two zeroed slots, and the header's cursor store. -/
def walkEntryMem {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) : Mem :=
  writeBytes
    (walkSeg4PostMem (G.next0 + 8) (G.next0 + 12)
      (walkSeg3PostMem G.b G.n G.ep G.nep S.e S.c
        (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev G.nev0
          G.evcap
          (walkSeg2InitMem S.s G.b G.ep (BitVec.ofNat 64 G.n)
            ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6) m0))))
    (S.c + 32) (wordBytes 8 1)

/-- Every store the cursor record's staging writes lies in the record's own
extent, `[c, c + 1192)`. -/
theorem walkSeg3Stores_bounds (b n ep nep eAddr cAddr : Nat) :
    ∀ st ∈ walkSeg3Stores b n ep nep eAddr cAddr,
      cAddr ≤ st.1 ∧ st.1 + st.2.length ≤ cAddr + 1192 := by
  intro st hst
  simp only [walkSeg3Stores, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    (simp only [natToBytes_length, List.length_replicate, woff_8, woff_16, woff_24,
      woff_40, woff_1112]
     omega)

/-- A read outside every store the cursor record's staging writes is unchanged by
it. -/
theorem readBytes_walkSeg3PostMem_out {m : Mem} {a len b n ep nep eAddr cAddr : Nat}
    (h : ∀ st ∈ walkSeg3Stores b n ep nep eAddr cAddr,
      a + len ≤ st.1 ∨ st.1 + st.2.length ≤ a) :
    readBytes (walkSeg3PostMem b n ep nep eAddr cAddr m) a len = readBytes m a len := by
  show readBytes (stage2WriteStores m (walkSeg3Stores b n ep nep eAddr cAddr)) a len = _
  exact readBytes_stage2WriteStores_of_all_outside _ h

/-- A read outside the two zeroed slots is unchanged by them. -/
theorem readBytes_walkSeg4PostMem_out {m : Mem} {a len root xj : Nat}
    (h1 : a + len ≤ root ∨ root + 4 ≤ a)
    (h2 : a + len ≤ xj ∨ xj + 8 ≤ a) :
    readBytes (walkSeg4PostMem root xj m) a len = readBytes m a len := by
  simp only [walkSeg4PostMem]
  rw [walkReadBytes_writeBytes_outside (start := xj) (v := natToBytes 0 8) h2,
    walkReadBytes_writeBytes_outside (start := root) (v := natToBytes 0 4) h1]

/-- A read outside the header's cursor store is unchanged by it. -/
theorem readBytes_walkHeaderWrite_out {m : Mem} {a len c : Nat}
    (h : a + len ≤ c + 32 ∨ c + 32 + 8 ≤ a) :
    readBytes (writeBytes m (c + 32) (wordBytes 8 1)) a len = readBytes m a len :=
  walkReadBytes_writeBytes_outside (start := c + 32) (v := wordBytes 8 1) h

/-- **The cursor record and the log are separate**, and the log ends at or below
the call's cursor. -/
theorem walkStage_log_sep {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    (S.z + 64 ≤ S.c ∨ S.c + 1192 ≤ S.z) ∧ S.z + 64 ≤ G.next0 := by
  have hcz : (S.z, stage2LogExtent) ≠ (S.c, stage2CursorExtent) := by
    intro hh
    have h2 := congrArg Prod.snd hh
    simp [stage2LogExtent, stage2CursorExtent] at h2
  have hp := staged_pair (b := G.b) (n := G.n) (ep := G.ep) (nep := G.nep)
    (xp := G.xp) (nxp := G.nxp) (dst := G.dst) (ndst0 := G.ndst0) (ev := G.ev)
    (evcap := G.evcap) (ndst := G.ndst) (nev := G.nev) (err := G.err)
    (c := S.c) (ctype := S.ctype) (cst := S.cst) (tok := S.tok) (sv := S.s)
    (z := S.z) (e := S.e) S.separate
    (by simp [stage2WalkRegions, stage2StagedWrites])
    (by simp [stage2WalkRegions, stage2StagedWrites]) hcz
  refine ⟨by simpa [stage2LogExtent, stage2CursorExtent] using hp, ?_⟩
  simpa [stage2LogExtent] using S.sevenEnd (S.z, stage2LogExtent) (by simp [stage2StagedWrites])

/-- **A read inside the log's extent passes the entry run's later writes.** -/
theorem walkEntryMem_read_out {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    {a len : Nat} (hz0 : S.z ≤ a) (hz1 : a + len ≤ S.z + 64) :
    readBytes (walkEntryMem G S) a len =
      readBytes
        (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev G.nev0
          G.evcap
          (walkSeg2InitMem S.s G.b G.ep (BitVec.ofNat 64 G.n)
            ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6) m0)) a len := by
  obtain ⟨hcz, hzn⟩ := walkStage_log_sep G S
  show readBytes
      (writeBytes
        (walkSeg4PostMem (G.next0 + 8) (G.next0 + 12)
          (walkSeg3PostMem G.b G.n G.ep G.nep S.e S.c
            (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev G.nev0
              G.evcap
              (walkSeg2InitMem S.s G.b G.ep (BitVec.ofNat 64 G.n)
                ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6) m0))))
        (S.c + 32) (wordBytes 8 1)) a len = _
  rw [readBytes_walkHeaderWrite_out (by
    rcases hcz with h | h
    · left; omega
    · right; omega)]
  rw [readBytes_walkSeg4PostMem_out (root := G.next0 + 8) (xj := G.next0 + 12)
    (by left; omega) (by left; omega)]
  rw [readBytes_walkSeg3PostMem_out (b := G.b) (n := G.n) (ep := G.ep) (nep := G.nep)
    (eAddr := S.e) (cAddr := S.c) ?_]
  intro st hst
  obtain ⟨hlo, hhi⟩ := walkSeg3Stores_bounds G.b G.n G.ep G.nep S.e S.c st hst
  rcases hcz with h | h <;> omega



/-- A read at a store of the second segment's store list, through the list's
tail. -/
theorem walkSeg2PostMem_read_at {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64}
    {pre post : List (Nat × List UInt8)} {a len : Nat} {bs : List UInt8}
    (hstores : walkSeg2Stores sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap =
      pre ++ (a, bs) :: post)
    (hlen : bs.length = len)
    (hpost : ∀ st ∈ post, a + bs.length ≤ st.1 ∨ st.1 + st.2.length ≤ a) :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) a len = some bs := by
  rw [walkSeg2PostMem_eq, hstores]
  subst hlen
  exact readBytes_stage2WriteStores_at (walkSeg2InitMem sAddr b ep n nb m) pre post a bs hpost

/-- **The log's event cursor survives the second segment.** -/
theorem walkSeg2PostMem_len {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64} :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) (zAddr + woff 8) 8 = some (wordBytes 8 v2) := by
  refine walkSeg2PostMem_read_at (pre := walkSeg2Ws1 sAddr zAddr nep xp nxp dst ++
      walkSeg2Ws2 zAddr v1 dstcap ev) (post := [(zAddr + woff 16, wordBytes 8 evcap)])
    (a := zAddr + woff 8) (bs := wordBytes 8 v2) ?_ (by rw [wordBytes, natToBytes_length]) ?_
  · simp [walkSeg2Stores, walkSeg2Ws3, List.append_assoc]
  · intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    simp only [wordBytes, natToBytes_length, woff_8, woff_16]
    omega

/-- **The log's event capacity survives the second segment.** -/
theorem walkSeg2PostMem_cap {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64} :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) (zAddr + woff 16) 8 = some (wordBytes 8 evcap) := by
  refine walkSeg2PostMem_read_at (pre := walkSeg2Ws1 sAddr zAddr nep xp nxp dst ++
      walkSeg2Ws2 zAddr v1 dstcap ev ++ [(zAddr + woff 8, wordBytes 8 v2)])
    (post := []) (a := zAddr + woff 16) (bs := wordBytes 8 evcap)
    ?_ (by rw [wordBytes, natToBytes_length]) ?_
  · simp [walkSeg2Stores, walkSeg2Ws3, List.append_assoc]
  · intro st hst; simp at hst

/-- **The log's arena cursor survives the second segment.** -/
theorem walkSeg2PostMem_alen {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64} :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) (zAddr + woff 48) 8 = some (wordBytes 8 v1) := by
  refine walkSeg2PostMem_read_at (pre := walkSeg2Ws1 sAddr zAddr nep xp nxp dst)
    (post := [(zAddr + woff 56, wordBytes 8 dstcap), (zAddr, natToBytes ev 8)] ++
      walkSeg2Ws3 zAddr v2 evcap)
    (a := zAddr + woff 48) (bs := wordBytes 8 v1)
    ?_ (by rw [wordBytes, natToBytes_length]) ?_
  · simp [walkSeg2Stores, walkSeg2Ws2, List.append_assoc]
  · intro st hst
    simp only [List.mem_append, walkSeg2Ws3, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with (rfl | rfl) | (rfl | rfl)
    all_goals
      (simp only [wordBytes, natToBytes_length, woff_8, woff_16, woff_48, woff_56]
       omega)

/-- **The log's arena capacity survives the second segment.** -/
theorem walkSeg2PostMem_acap {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64} :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) (zAddr + woff 56) 8 =
      some (wordBytes 8 dstcap) := by
  refine walkSeg2PostMem_read_at (pre := walkSeg2Ws1 sAddr zAddr nep xp nxp dst ++
      [(zAddr + woff 48, wordBytes 8 v1)])
    (post := [(zAddr, natToBytes ev 8)] ++ walkSeg2Ws3 zAddr v2 evcap)
    (a := zAddr + woff 56) (bs := wordBytes 8 dstcap)
    ?_ (by rw [wordBytes, natToBytes_length]) ?_
  · simp [walkSeg2Stores, walkSeg2Ws2, List.append_assoc]
  · intro st hst
    simp only [List.mem_append, walkSeg2Ws3, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl | (rfl | rfl)
    all_goals
      (simp only [wordBytes, natToBytes_length, woff_8, woff_16, woff_56]
       omega)

/-- `natToBytes` of zero is a run of zero bytes. -/
theorem walkNatToBytes_zero_four : natToBytes 0 4 = List.replicate 4 0 := by decide

/-- The stage-2 record's stores split at a write: the stores before it are
written first, then it, then the rest. -/
theorem stage2WriteStores_split {m : Mem} (pre post : List (Nat × List UInt8))
    (a : Nat) (bs : List UInt8) :
    stage2WriteStores m (pre ++ (a, bs) :: post) =
      stage2WriteStores (writeBytes (stage2WriteStores m pre) a bs) post := by
  rw [stage2WriteStores_append]
  rfl

/-- A read of a written run, from any interior offset: the bytes are the run's
own, sliced. -/
theorem walkReadBytes_writeBytes_slice {m : Mem} (start : Nat) (bs : List UInt8) :
    ∀ {j n : Nat}, j + n ≤ bs.length →
      readBytes (writeBytes m start bs) (start + j) n = some ((bs.drop j).take n) := by
  intro j n h
  have hsame : readBytes (writeBytes m start bs) start bs.length = some bs :=
    readBytes_writeBytes_same m bs
  obtain ⟨-, h1⟩ := readBytes_split (writeBytes m start bs) start j (bs.length - j)
    (by rwa [show j + (bs.length - j) = bs.length from by omega])
  have h2 : readBytes (writeBytes m start bs) (start + j) (bs.length - j) =
      some (bs.drop j) := h1
  obtain ⟨h3, -⟩ := readBytes_split (writeBytes m start bs) (start + j) n
    (bs.length - j - n) (by rwa [show n + (bs.length - j - n) = bs.length - j from by omega])
  exact h3

/-- **The log's zeroed hash word survives the second segment.**  The `memset` at
`z + 24` covers sixteen bytes, so the four at `z + 32` are inside its write. -/
theorem walkSeg2PostMem_hash {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64} :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) (zAddr + woff 32) 4 =
      some (natToBytes 0 4) := by
  rw [walkSeg2PostMem_eq]
  rw [show walkSeg2Stores sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap =
      [(sAddr + woff 56, wordBytes 8 nep), (sAddr + woff 72, natToBytes xp 8),
       (sAddr + woff 80, wordBytes 8 nxp)] ++
        (zAddr + woff 24, List.replicate 16 0) ::
          ((zAddr + woff 40, natToBytes dst 8) ::
            ([(zAddr + woff 48, wordBytes 8 v1), (zAddr + woff 56, wordBytes 8 dstcap),
              (zAddr, natToBytes ev 8)] ++
             [(zAddr + woff 8, wordBytes 8 v2), (zAddr + woff 16, wordBytes 8 evcap)]))
      from by
        simp only [walkSeg2Stores, walkSeg2Ws1, walkSeg2Ws2, walkSeg2Ws3,
          seg2MemsetCount, List.append_assoc]
        rfl]
  rw [stage2WriteStores_split]
  rw [readBytes_stage2WriteStores_of_all_outside _ ?_]
  · have hslice := walkReadBytes_writeBytes_slice
      (m := stage2WriteStores (walkSeg2InitMem sAddr b ep n nb m)
        [(sAddr + woff 56, wordBytes 8 nep), (sAddr + woff 72, natToBytes xp 8),
         (sAddr + woff 80, wordBytes 8 nxp)])
      (start := zAddr + woff 24) (bs := List.replicate 16 0) (j := 8) (n := 4)
      (by simp)
    rw [show zAddr + woff 24 + 8 = zAddr + woff 32 from by rw [woff_24, woff_32]]
      at hslice
    rw [hslice, walkNatToBytes_zero_four]
    simp [List.drop_replicate, List.take_replicate]
  · intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hst
    rcases hst with rfl | ((rfl | rfl | rfl) | rfl | rfl)
    all_goals
      (simp only [natToBytes_length, wordBytes, woff_8, woff_16, woff_24, woff_32,
        woff_40, woff_48, woff_56, List.length_replicate]
       omega)


/-- **The log's arena-base word survives the second segment.**  The initialisation
stores the staging's `%dst` at `z + 40`, and the later stores of the run begin at
`z + 48`. -/
theorem walkSeg2PostMem_dst {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64} :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) (zAddr + woff 40) 8 = some (wordBytes 8 dst) := by
  refine walkSeg2PostMem_read_at (pre := [(sAddr + woff 56, wordBytes 8 nep),
      (sAddr + woff 72, natToBytes xp 8), (sAddr + woff 80, wordBytes 8 nxp),
      (zAddr + woff 24, List.replicate (BitVec.ofNat 64 16).toNat 0)])
    (post := walkSeg2Ws2 zAddr v1 dstcap ev ++ walkSeg2Ws3 zAddr v2 evcap)
    (a := zAddr + woff 40) (bs := natToBytes dst 8) ?_ (by simp [natToBytes]) ?_
  · simp [walkSeg2Stores, walkSeg2Ws1]
  · intro st hst
    simp only [List.mem_append, walkSeg2Ws2, walkSeg2Ws3, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with (rfl | rfl | rfl) | (rfl | rfl)
    all_goals
      (simp only [natToBytes_length, wordBytes, woff_8, woff_16, woff_40, woff_48, woff_56]
       omega)

/-- **The log's base word survives the second segment.**  The staging's `%ev` is
stored at `z` last, and the stores that follow it begin at `z + 8`. -/
theorem walkSeg2PostMem_base {m : Mem}
    {sAddr b ep zAddr nep xp nxp dst v1 dstcap ev v2 evcap : Nat} {n nb : BitVec 64} :
    readBytes (walkSeg2PostMem sAddr zAddr nep xp nxp dst v1 dstcap ev v2 evcap
        (walkSeg2InitMem sAddr b ep n nb m)) zAddr 8 = some (wordBytes 8 ev) := by
  refine walkSeg2PostMem_read_at (pre := walkSeg2Ws1 sAddr zAddr nep xp nxp dst ++
      [(zAddr + woff 48, wordBytes 8 v1), (zAddr + woff 56, wordBytes 8 dstcap)])
    (post := walkSeg2Ws3 zAddr v2 evcap) (a := zAddr) (bs := natToBytes ev 8)
    ?_ (by simp [natToBytes]) ?_
  · simp [walkSeg2Stores, walkSeg2Ws2, List.append_assoc]
  · intro st hst
    simp only [walkSeg2Ws3, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    all_goals
      (simp only [natToBytes_length, wordBytes, woff_8, woff_16] ; omega)

/-- **The seed's memory clauses, read at the entry run's own fold.** -/
theorem walkEntryMem_len {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    readBytes (walkEntryMem G S) (S.z + 8) 8 = some (wordBytes 8 G.nev0) := by
  have hw : woff 8 = 8 := woff_8
  rw [show S.z + 8 = S.z + woff 8 from by rw [woff_8]]
  rw [walkEntryMem_read_out G S (a := S.z + woff 8) (len := 8) (by omega) (by omega)]
  exact walkSeg2PostMem_len

theorem walkEntryMem_cap {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    readBytes (walkEntryMem G S) (S.z + 16) 8 = some (wordBytes 8 G.evcap) := by
  have hw : woff 16 = 16 := woff_16
  rw [show S.z + 16 = S.z + woff 16 from by rw [woff_16]]
  rw [walkEntryMem_read_out G S (a := S.z + woff 16) (len := 8) (by omega) (by omega)]
  exact walkSeg2PostMem_cap

theorem walkEntryMem_alen {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    readBytes (walkEntryMem G S) (S.z + 48) 8 = some (wordBytes 8 G.ndst0) := by
  have hw : woff 48 = 48 := woff_48
  rw [show S.z + 48 = S.z + woff 48 from by rw [woff_48]]
  rw [walkEntryMem_read_out G S (a := S.z + woff 48) (len := 8) (by omega) (by omega)]
  exact walkSeg2PostMem_alen

theorem walkEntryMem_acap {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    readBytes (walkEntryMem G S) (S.z + 56) 8 = some (wordBytes 8 G.dstcap) := by
  have hw : woff 56 = 56 := woff_56
  rw [show S.z + 56 = S.z + woff 56 from by rw [woff_56]]
  rw [walkEntryMem_read_out G S (a := S.z + woff 56) (len := 8) (by omega) (by omega)]
  exact walkSeg2PostMem_acap

theorem walkEntryMem_hash {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    readBytes (walkEntryMem G S) (S.z + 32) 4 = some (natToBytes 0 4) := by
  have hw : woff 32 = 32 := woff_32
  rw [show S.z + 32 = S.z + woff 32 from by rw [woff_32]]
  rw [walkEntryMem_read_out G S (a := S.z + woff 32) (len := 4) (by omega) (by omega)]
  exact walkSeg2PostMem_hash

/-- **The log's base word at the seed's memory**: the initialisation's `%z ← %ev`
store, `walkSeg2PostMem_base` at the run's own fold. -/
theorem walkEntryMem_base {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    readBytes (walkEntryMem G S) S.z 8 = some (wordBytes 8 G.ev) := by
  rw [walkEntryMem_read_out G S (a := S.z) (len := 8) (by omega) (by omega)]
  exact walkSeg2PostMem_base

/-- **The log's arena-base word at the seed's memory**: the initialisation's
`%ar ← %dst` store, `walkSeg2PostMem_dst` at the run's own fold. -/
theorem walkEntryMem_dst {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    readBytes (walkEntryMem G S) (S.z + 40) 8 = some (wordBytes 8 G.dst) := by
  have hw : woff 40 = 40 := woff_40
  rw [show S.z + 40 = S.z + woff 40 from by rw [woff_40]]
  rw [walkEntryMem_read_out G S (a := S.z + woff 40) (len := 8) (by omega) (by omega)]
  exact walkSeg2PostMem_dst

/-- info: 'LeanLLVM.Refinement.WalkScope.stage2WriteStores_split' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.stage2WriteStores_split

/-- info: 'LeanLLVM.Refinement.WalkScope.walkNatToBytes_zero_four' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkNatToBytes_zero_four

/-- info: 'LeanLLVM.Refinement.WalkScope.walkReadBytes_writeBytes_slice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkReadBytes_writeBytes_slice

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_read_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_read_at

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_len

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_hash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_hash

/-- info: 'LeanLLVM.Refinement.WalkScope.walkStage_log_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkStage_log_sep

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg3Stores_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg3Stores_bounds

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryMem_read_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryMem_read_out

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryMem_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryMem_len

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryMem_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryMem_hash

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_base

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_dst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg2PostMem_dst

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryMem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryMem_base

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryMem_dst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryMem_dst

/-! ### The seed's register clauses

`walkSeedFinalEnv` is the environment at `NodeBlock21` after the three runs: the
entry run's cells (`walkEntryEnv1` through `walkEntryEnv4`), the preheader's five
literal-offset binds, and the header's eight (`whileBodyOut` at the first pass).
The two `phi` values are the preheader's arm — the index and the depth are zero —
and the remaining clauses `WalkSeedState` states about the environment are
lookups in it: `WalkPtrs`' six addresses, `WalkRegs`' twenty-four, which are the
entry run's own cells, and the two `phi` registers.

The proof is a peel to the binding and an exact match: the environment is a cons
chain once the builders are unfolded, so `walk_final_lk` walks it and closes at
the cell.  `WalkRegs`' list is a literal (`walkStaticRegs`), so its thirty-six
members are its thirty-six cells; the three stack objects are at the call's
cursor, which the caller states as `s.next = G.next0`, and the five parameters
no layer rebinds — `%nep`, `%c.i`, `%z`, `%xp` and `%nxp` — are the entry
environment's, which the caller states as its own lookups.

`WalkIter` — `%7`, `%8` and `%arrayidx10.i`, the entry stream's lane, the document
byte and the token's position address — is
the remaining environment clause, and it reads the entry stream at `G.ep` through
the entry run's folds; that peel is the next row. -/

/-- The environment at `NodeBlock21` after the three runs: the entry run's cells,
then the preheader's five, then the header's eight. -/
def walkSeedFinalEnv {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) (q : Nat) (bt : UInt8) : Env :=
  let e1 := walkEntryEnv1 env s.next G.n
  let e2 := walkEntryEnv2 e1 S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.nev0 G.ev
  let e3 := walkEntryEnv3 e2 G.b G.n G.ep S.s S.c
  let e4 := walkEntryEnv4 e3 G.b G.nep
  let p1 : Env := ("%k11.i", .ptr (S.c + 32)) :: e4
  let p2 : Env := ("%h1.i.i.i51", .ptr (S.z + 24)) :: p1
  let p3 : Env := ("%gap.i", .ptr (S.tok + 20)) :: p2
  let p4 : Env := ("%end.i", .ptr (S.tok + 8)) :: p3
  let p5 : Env := ("%kind404.i", .ptr (S.tok + 16)) :: p4
  whileBodyOut p5 0 0 G.b G.ep S.c q bt

/-- Peel the seed's environment to a binding and match it exactly. -/
macro "walk_final_lk" : tactic => `(tactic|
  (simp only [walkSeedFinalEnv, whileBodyOut, walkEntryEnv4, walkEntryEnv3,
     walkEntryEnv2, walkEntryEnv1, cells, State.bind]
   simp only [woff_4, woff_8, woff_16, woff_24, woff_32, woff_40, woff_48, woff_56,
     woff_64, woff_72, woff_80, woff_1112, woff_1192]
   repeat rw [lookupName_cons_ne _ _ (by decide)]
   first
   | (rw [lookupName_cons_self]; rfl)
   | rfl))

theorem walkSeedFinalEnv_k {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) (q : Nat) (bt : UInt8) :
    lookupName (walkSeedFinalEnv G S env s q bt) "%k.0.i249" = some (.int 64 0) := by
  walk_final_lk

theorem walkSeedFinalEnv_sp {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) (q : Nat) (bt : UInt8) :
    lookupName (walkSeedFinalEnv G S env s q bt) "%sp.i.0248" = some (.int 32 0) := by
  walk_final_lk

/-- **The seed's `%inc.i`.**  The header's first pass is the environment's last
layer, so the register is `%k.0.i249 + 1` at the seed's zero index. -/
theorem walkSeedFinalEnv_inc {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) (q : Nat) (bt : UInt8) :
    lookupName (walkSeedFinalEnv G S env s q bt) "%inc.i" =
      some (.int 64 (BitVec.ofNat 64 (0 + 1))) := by
  walk_final_lk

/-- **The seed's `%idxprom.i`.**  The header's second instruction zero-extends the
lane it just loaded, so the register holds the first entry's position. -/
theorem walkSeedFinalEnv_idx {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) (q : Nat) (bt : UInt8) :
    lookupName (walkSeedFinalEnv G S env s q bt) "%idxprom.i" =
      some (.int 64 (BitVec.ofNat 64 q)) := by
  walk_final_lk

theorem walkSeedFinalEnv_ptrs {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) (q : Nat) (bt : UInt8)
    (hct : lookupName env "%ctype.i" = some (.ptr S.ctype))
    (hcs : lookupName env "%cst.i" = some (.ptr S.cst)) :
    WalkPtrs G (walkSeed G S) (walkSeedFinalEnv G S env s q bt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · walk_final_lk
  · walk_final_lk
  · walk_final_lk
  · simp only [walkSeedFinalEnv, whileBodyOut, walkEntryEnv4, walkEntryEnv3,
      walkEntryEnv2, walkEntryEnv1, cells, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hct
  · simp only [walkSeedFinalEnv, whileBodyOut, walkEntryEnv4, walkEntryEnv3,
      walkEntryEnv2, walkEntryEnv1, cells, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hcs
  · walk_final_lk

theorem walkSeedFinalEnv_regs {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) (q : Nat) (bt : UInt8) (hnext : s.next = G.next0)
    (hnep : lookupName env "%nep" = some (.int 64 (BitVec.ofNat 64 G.nep)))
    (hc : lookupName env "%c.i" = some (.ptr S.c))
    (hz : lookupName env "%z" = some (.ptr S.z))
    (hxp : lookupName env "%xp" = some (.ptr G.xp))
    (hnxp : lookupName env "%nxp" = some (.int 64 (BitVec.ofNat 64 G.nxp)))
    (htok : lookupName env "%t352.i" = some (.ptr S.tok))
    (he : lookupName env "%e" = some (.ptr S.e))
    (hs : lookupName env "%s" = some (.ptr S.s))
    (hnd : lookupName env "%ndst" = some (.ptr G.ndst))
    (hnv : lookupName env "%nev" = some (.ptr G.nev))
    (her : lookupName env "%err" = some (.ptr G.err)) :
    WalkRegs G (walkSeed G S) (walkSeedFinalEnv G S env s q bt) := by
  intro p hp
  simp only [walkStaticRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  all_goals first
    | walk_final_lk
    | (simp only [walkSeedFinalEnv, whileBodyOut, walkEntryEnv4, walkEntryEnv3,
        walkEntryEnv2, walkEntryEnv1, cells, State.bind]
       repeat rw [lookupName_cons_ne _ _ (by decide)]
       rw [lookupName_cons_self, hnext])
    | (simp only [walkSeedFinalEnv, whileBodyOut, walkEntryEnv4, walkEntryEnv3,
        walkEntryEnv2, walkEntryEnv1, cells]
       repeat rw [lookupName_cons_ne _ _ (by decide)]
       exact htok)
    | (simp only [walkSeedFinalEnv, whileBodyOut, walkEntryEnv4, walkEntryEnv3,
        walkEntryEnv2, walkEntryEnv1, cells]
       repeat rw [lookupName_cons_ne _ _ (by decide)]
       exact he)
    | exact hnep
    | exact hc
    | exact hz
    | exact hxp
    | exact hnxp
    | exact hs
    | exact hnd
    | exact hnv
    | exact her

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_k' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_k

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_sp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_sp

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_ptrs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_ptrs

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_regs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_regs


/-! ### The seed's last three rows

`WalkSeedState` asks, beyond the register and log clauses read at the run's own
cells, for three claims: the per-iteration carrier `WalkIter`, the staged
objects' presence, and the frame.  This section produces all three at the run's
memory `walkEntryMem` and its environment `walkSeedFinalEnv`, and assembles
`walkSeedState`.

The frame is the arithmetic of the run's store set.  Each segment's stores lie in
a named extent — `s2InitStores` in the `%s` record, `walkSeg2Stores` in `%s + 56`
and the log `%z`, `walkSeg3Stores` in the cursor record `%c.i`, the two zeroed
slots at `%s`'s successor cursor, and the header's word at `%c.i + 32` — and every
one of those extents is an entry of `walkWide` at the seed.  `walkEntryStores` is
that list, and `walkEntryMem_frame` is the frame at it.

Presence is monotonicity over the same store set: a store replaces a cell or
adds one, so a range the caller staged is still there after every write
(`HasBytes.stage2WriteStores`).

The carrier's read side is the dual of the frame's coverage.  The entry stream's
lane and the document's byte at that lane lie outside `walkWide`, so the frame
transports both reads from `m0`, and `WalkGeom.entries` fixes the lane at index
zero (`readLanes32_nth`) while `WalkGeom.doc` fixes the byte.  It is these two
that make `%7`/`%8` the carrier's values rather than two arbitrary reads. -/

/-- The extents the entry run's stores lie in, as one list: the `%s` record, the
log, the cursor record, and the four stack objects at the call's cursor. -/
def walkEntryStores {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) : List (Nat × Nat) :=
  [(S.s, stage2StateExtent), (S.z, stage2LogExtent), (S.c, stage2CursorExtent)] ++
    stage2AllocaWrites G.next0

theorem walkEntryStores_s {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    (S.s, stage2StateExtent) ∈ walkEntryStores G S := by
  simp [walkEntryStores]

theorem walkEntryStores_z {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    (S.z, stage2LogExtent) ∈ walkEntryStores G S := by
  simp [walkEntryStores]

theorem walkEntryStores_c {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    (S.c, stage2CursorExtent) ∈ walkEntryStores G S := by
  simp [walkEntryStores]

/-- **The same bound at the window the four `alloca`s occupy.**  `walkEntryStores`
carries `stage2AllocaWrites`' five slots, whose last is the *first helper call's*
`%ei` — a cursor the entry run never reaches.  The seed's frame is stated at the
seed's own cursor (`walkWideAt` at `stage2BootstrapExtent`), and the interval entry
covers the four slots the `alloca`s create, so the entry run's stores are bounded
by this list at the seed and by `walkEntryStores` only where a caller has already
called a helper. -/
def walkEntryStoresAt {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) : List (Nat × Nat) :=
  [(S.s, stage2StateExtent), (S.z, stage2LogExtent), (S.c, stage2CursorExtent)] ++
    [(G.next0, stage2BootstrapExtent)]

theorem walkEntryStoresAt_s {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    (S.s, stage2StateExtent) ∈ walkEntryStoresAt G S := by
  simp [walkEntryStoresAt]

theorem walkEntryStoresAt_z {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    (S.z, stage2LogExtent) ∈ walkEntryStoresAt G S := by
  simp [walkEntryStoresAt]

theorem walkEntryStoresAt_c {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    (S.c, stage2CursorExtent) ∈ walkEntryStoresAt G S := by
  simp [walkEntryStoresAt]

theorem walkEntryStoresAt_window {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    (G.next0, stage2BootstrapExtent) ∈ walkEntryStoresAt G S := by
  simp [walkEntryStoresAt]

/-- The window's entry covers the first zeroed slot. -/
theorem walkEntryStoresAt_slot8 {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    ∃ r ∈ walkEntryStoresAt G S,
      r.1 ≤ G.next0 + 8 ∧ G.next0 + 8 + 4 ≤ r.1 + r.2 :=
  ⟨(G.next0, stage2BootstrapExtent), walkEntryStoresAt_window,
    by omega, by simp only [stage2BootstrapExtent]; omega⟩

/-- The window's entry covers the second zeroed slot. -/
theorem walkEntryStoresAt_slot12 {m0 : Mem} {G : WalkGeom m0} {S : WalkStage G} :
    ∃ r ∈ walkEntryStoresAt G S,
      r.1 ≤ G.next0 + 12 ∧ G.next0 + 12 + 8 ≤ r.1 + r.2 :=
  ⟨(G.next0, stage2BootstrapExtent), walkEntryStoresAt_window,
    by omega, by simp only [stage2BootstrapExtent]; omega⟩

/-- **`s2_init`'s fifteen stores lie inside the `%s` record's extent.** -/
theorem walkS2InitStores_bounds (sv b n nb ep : Nat) :
    ∀ p ∈ s2InitStores sv b n nb ep,
      sv ≤ p.1 ∧ p.1 + p.2.length ≤ sv + stage2StateExtent := by
  intro p hp
  simp only [s2InitStores, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals
    (simp only [wordBytes, natToBytes_length, stage2StateExtent]
     omega)

/-- **The initialisation leaves the frame.**  Its fifteen stores are the record's
own fields.  The list is the caller's: the seed's chain reads the same stores
against `walkEntryStoresAt`, which is the same three objects and a narrower window. -/
theorem walkSeg2Init_frame_gen {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    {R : List (Nat × Nat)} (hS : (S.s, stage2StateExtent) ∈ R) (n nb : BitVec 64) :
    UnchangedOutside m0 (walkSeg2InitMem S.s G.b G.ep n nb m0) R := by
  rw [walkSeg2InitMem]
  refine stage2WriteStores_frame ?_
  intro p hp
  obtain ⟨h1, h2⟩ := walkS2InitStores_bounds S.s G.b _ _ G.ep p hp
  exact ⟨(S.s, stage2StateExtent), hS, by omega, by omega⟩

theorem walkSeg2Init_frame {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    (n nb : BitVec 64) :
    UnchangedOutside m0 (walkSeg2InitMem S.s G.b G.ep n nb m0) (walkEntryStores G S) :=
  walkSeg2Init_frame_gen G S walkEntryStores_s n nb

/-- **The second segment leaves the frame.**  Its stores are the record's three
cursor fields and the log's extent. -/
theorem walkSeg2_frame_gen {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    {R : List (Nat × Nat)} (hS : (S.s, stage2StateExtent) ∈ R)
    (hZ : (S.z, stage2LogExtent) ∈ R)
    (h : UnchangedOutside m0 m R) :
    UnchangedOutside m0
      (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev G.nev0
        G.evcap m) R := by
  rw [walkSeg2PostMem_eq]
  refine h.trans' (stage2WriteStores_frame ?_)
  intro p hp
  rcases walkSeg2StoreWindow S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev
    G.nev0 G.evcap p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(S.s, stage2StateExtent), hS,
      by omega,
      by simp only [stage2StateExtent]; omega⟩
  · exact ⟨(S.z, stage2LogExtent), hZ,
      by omega,
      by simp only [stage2LogExtent]; omega⟩

theorem walkSeg2_frame {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    (h : UnchangedOutside m0 m (walkEntryStores G S)) :
    UnchangedOutside m0
      (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev G.nev0
        G.evcap m) (walkEntryStores G S) :=
  walkSeg2_frame_gen walkEntryStores_s walkEntryStores_z h

/-- **The third segment leaves the frame.**  Its stores are the cursor record's
memset and five fields, inside `[%c.i, %c.i + 1192)`. -/
theorem walkSeg3_frame_gen {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    {R : List (Nat × Nat)} (hC : (S.c, stage2CursorExtent) ∈ R)
    (h : UnchangedOutside m0 m R) :
    UnchangedOutside m0 (walkSeg3PostMem G.b G.n G.ep G.nep S.e S.c m) R := by
  rw [walkSeg3PostMem]
  refine h.trans' (stage2WriteStores_frame ?_)
  intro p hp
  obtain ⟨h1, h2⟩ := walkSeg3Stores_bounds G.b G.n G.ep G.nep S.e S.c p hp
  exact ⟨(S.c, stage2CursorExtent), hC,
    by omega, by simp only [stage2CursorExtent]; omega⟩

theorem walkSeg3_frame {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    (h : UnchangedOutside m0 m (walkEntryStores G S)) :
    UnchangedOutside m0 (walkSeg3PostMem G.b G.n G.ep G.nep S.e S.c m)
      (walkEntryStores G S) :=
  walkSeg3_frame_gen walkEntryStores_c h

/-- **The fourth segment's two zeroed slots leave the frame.**  They are two of
the four objects the body allocates at the call's cursor. -/
theorem walkSeg4_frame_gen {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    {R : List (Nat × Nat)}
    (h8 : ∃ r ∈ R, r.1 ≤ G.next0 + 8 ∧ G.next0 + 8 + 4 ≤ r.1 + r.2)
    (h12 : ∃ r ∈ R, r.1 ≤ G.next0 + 12 ∧ G.next0 + 12 + 8 ≤ r.1 + r.2)
    (h : UnchangedOutside m0 m R) :
    UnchangedOutside m0 (walkSeg4PostMem (G.next0 + 8) (G.next0 + 12) m) R := by
  rw [walkSeg4PostMem]
  have hroot : UnchangedOutside m0 (writeBytes m (G.next0 + 8) (natToBytes 0 4)) R :=
    h.write_le (w := 4) h8 (bs := natToBytes 0 4) (by simp [natToBytes_length])
  exact hroot.write_le (w := 8) h12
    (bs := natToBytes 0 8) (by simp [natToBytes_length])

theorem walkSeg4_frame {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    (h : UnchangedOutside m0 m (walkEntryStores G S)) :
    UnchangedOutside m0 (walkSeg4PostMem (G.next0 + 8) (G.next0 + 12) m)
      (walkEntryStores G S) :=
  walkSeg4_frame_gen (S := S)
    ⟨(G.next0 + 8, 4), by simp [walkEntryStores, stage2AllocaWrites], le_rfl, by omega⟩
    ⟨(G.next0 + 12, 8), by simp [walkEntryStores, stage2AllocaWrites], le_rfl, by omega⟩
    h

/-- **The header's cursor word leaves the frame.**  It is `%c.i`'s `k` field. -/
theorem walkHeader_frame_gen {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    {R : List (Nat × Nat)} (hC : (S.c, stage2CursorExtent) ∈ R)
    (h : UnchangedOutside m0 m R) :
    UnchangedOutside m0 (writeBytes m (S.c + 32) (wordBytes 8 1)) R :=
  h.write_le (w := 8) ⟨(S.c, stage2CursorExtent), hC,
    by omega,
    by simp only [stage2CursorExtent]; omega⟩
    (bs := wordBytes 8 1) (by simp [wordBytes, natToBytes_length])

theorem walkHeader_frame {m0 m : Mem} {G : WalkGeom m0} {S : WalkStage G}
    (h : UnchangedOutside m0 m (walkEntryStores G S)) :
    UnchangedOutside m0 (writeBytes m (S.c + 32) (wordBytes 8 1)) (walkEntryStores G S) :=
  walkHeader_frame_gen walkEntryStores_c h

/-- **Every extent the entry run writes is an entry of the seed's frame.**  The
three named extents are entries of `stage2ReportScratch`, which `walkWide` carries
beside the two cursor prefixes; the four stack slots are `walkWide`'s tail. -/
theorem walkEntryStores_covered {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    ∀ r ∈ walkEntryStores G S,
      ∃ q ∈ walkWide G (walkSeed G S), q.1 ≤ r.1 ∧ r.1 + r.2 ≤ q.1 + q.2 := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨(S.s, stage2StateExtent), by
        simp [walkWide, walkPresent, walkSeed, stage2ReportScratch, stage2StagedWrites],
        le_rfl, le_rfl⟩
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · exact ⟨(S.z, stage2LogExtent), by
          simp [walkWide, walkPresent, walkSeed, stage2ReportScratch, stage2StagedWrites],
          le_rfl, le_rfl⟩
      · rcases List.mem_cons.mp hr'' with rfl | hnil
        · exact ⟨(S.c, stage2CursorExtent), by
            simp [walkWide, walkPresent, walkSeed, stage2ReportScratch, stage2StagedWrites],
            le_rfl, le_rfl⟩
        · exact absurd hnil (by simp)
  · exact ⟨r, by simp [walkWide, walkPresent, walkSeed, hr], le_rfl, le_rfl⟩

/-- **The frame at the seed's memory**: the entry run writes only inside
`walkWide`.  The four segment layers compose, and the last one is widened to
`walkWide` through `walkEntryStores_covered`. -/
theorem walkEntryMem_frame {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    UnchangedOutside m0 (walkEntryMem G S) (walkWide G (walkSeed G S)) := by
  have h0 := walkSeg2Init_frame G S (BitVec.ofNat 64 G.n)
    ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6)
  have h1 := walkSeg2_frame h0
  have h2 := walkSeg3_frame h1
  have h3 := walkSeg4_frame h2
  have h4 := walkHeader_frame h3
  exact UnchangedOutside.of_covered (by simpa only [walkEntryMem] using h4)
    (walkEntryStores_covered G S)

/-- **Every extent the entry run writes is in the seed's own frame.**  The same
three objects, and the window the four `alloca`s occupy as the interval
`walkWideAt` carries at the seed's cursor — the fifth slot `stage2AllocaWrites`
names is the first helper call's and lies past it. -/
theorem walkEntryStoresAt_covered {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    ∀ r ∈ walkEntryStoresAt G S,
      ∃ q ∈ walkWideAt G (walkSeed G S) stage2BootstrapExtent,
        q.1 ≤ r.1 ∧ r.1 + r.2 ≤ q.1 + q.2 := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨(S.s, stage2StateExtent), mem_walkWideAt_present (by
        simp [walkPresent, walkSeed, stage2ReportScratch, stage2StagedWrites]),
        le_rfl, le_rfl⟩
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · exact ⟨(S.z, stage2LogExtent), mem_walkWideAt_present (by
          simp [walkPresent, walkSeed, stage2ReportScratch, stage2StagedWrites]),
          le_rfl, le_rfl⟩
      · rcases List.mem_cons.mp hr'' with rfl | hnil
        · exact ⟨(S.c, stage2CursorExtent), mem_walkWideAt_present (by
            simp [walkPresent, walkSeed, stage2ReportScratch, stage2StagedWrites]),
            le_rfl, le_rfl⟩
        · exact absurd hnil (by simp)
  · rcases List.mem_cons.mp hr with rfl | hnil
    · exact ⟨(G.next0, stage2BootstrapExtent), mem_walkWideAt_interval, le_rfl, le_rfl⟩
    · exact absurd hnil (by simp)

/-- **The frame at the seed's memory, at the seed's cursor.**  The same four
segment layers, composed against `walkEntryStoresAt` and widened to the interval
`walkWideAt` at `stage2BootstrapExtent` — the cursor the initialisation leaves. -/
theorem walkEntryMem_frame_at {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    UnchangedOutside m0 (walkEntryMem G S)
      (walkWideAt G (walkSeed G S) stage2BootstrapExtent) := by
  have h0 := walkSeg2Init_frame_gen G S walkEntryStoresAt_s (BitVec.ofNat 64 G.n)
    ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6)
  have h1 := walkSeg2_frame_gen walkEntryStoresAt_s walkEntryStoresAt_z h0
  have h2 := walkSeg3_frame_gen walkEntryStoresAt_c h1
  have h3 := walkSeg4_frame_gen (S := S) walkEntryStoresAt_slot8 walkEntryStoresAt_slot12 h2
  have h4 := walkHeader_frame_gen walkEntryStoresAt_c h3
  exact UnchangedOutside.of_covered (by simpa only [walkEntryMem] using h4)
    (walkEntryStoresAt_covered G S)


/-- Presence is monotone under a store list: a store replaces a cell or adds
one. -/
theorem hasBytes_stage2WriteStores {m : Mem} {a n : Nat} (h : HasBytes m a n)
    (ws : List (Nat × List UInt8)) : HasBytes (stage2WriteStores m ws) a n := by
  induction ws generalizing m with
  | nil => exact h
  | cons p rest ih =>
      obtain ⟨addr, bs⟩ := p
      exact ih (m := writeBytes m addr bs) (hasBytes_writeBytes h)

/-- A shorter range of a present range is present: presence is per location, so a
prefix of a present range is present. -/
theorem walkHasBytes_short {m : Mem} {a n n' : Nat} (h : HasBytes m a n) (hn : n' ≤ n) :
    HasBytes m a n' :=
  (hasBytes_iff m a n').mpr (LeanLLVM.HasBytes.mono ((hasBytes_iff m a n).mp h) hn)

/-- **A range present before the run is present at its memory.**  Every segment is
a store fold or a pair of stores, and presence is what a store only adds. -/
theorem walkEntryMem_hasBytes {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    {a n : Nat} (h : HasBytes m0 a n) : HasBytes (walkEntryMem G S) a n := by
  rw [walkEntryMem]
  have h1 : HasBytes (walkSeg2InitMem S.s G.b G.ep (BitVec.ofNat 64 G.n)
      ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6) m0) a n := by
    rw [walkSeg2InitMem]
    exact hasBytes_stage2WriteStores h _
  have h2 : HasBytes (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap
      G.ev G.nev0 G.evcap (walkSeg2InitMem S.s G.b G.ep (BitVec.ofNat 64 G.n)
        ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6) m0)) a n := by
    rw [walkSeg2PostMem_eq]
    exact hasBytes_stage2WriteStores h1 _
  have h3 : HasBytes (walkSeg3PostMem G.b G.n G.ep G.nep S.e S.c
      (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev G.nev0
        G.evcap (walkSeg2InitMem S.s G.b G.ep (BitVec.ofNat 64 G.n)
          ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6) m0))) a n := by
    rw [walkSeg3PostMem]
    exact hasBytes_stage2WriteStores h2 _
  have h4 : HasBytes (walkSeg4PostMem (G.next0 + 8) (G.next0 + 12)
      (walkSeg3PostMem G.b G.n G.ep G.nep S.e S.c
        (walkSeg2PostMem S.s S.z G.nep G.xp G.nxp G.dst G.ndst0 G.dstcap G.ev G.nev0
          G.evcap (walkSeg2InitMem S.s G.b G.ep (BitVec.ofNat 64 G.n)
            ((BitVec.ofNat 64 G.n + BitVec.ofNat 64 63) >>> 6) m0)))) a n := by
    rw [walkSeg4PostMem]
    exact hasBytes_writeBytes (start := G.next0 + 12) (bs := natToBytes 0 8)
      (hasBytes_writeBytes (start := G.next0 + 8) (bs := natToBytes 0 4) h3)
  exact hasBytes_writeBytes (start := S.c + 32) (bs := wordBytes 8 1) h4

/-- **The staged objects' presence at the seed's memory.**  The five ABI extents
are the caller's staging (`G.arenaCap`, the two cursor words, `G.evCap`,
`G.errBytes`), the seven appended objects and `%d.i` are the adapter's
(`WalkStage.present`, `WalkStage.dPresent`), and presence survives the run. -/
theorem walkSeed_staged {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    ∀ r ∈ walkStaged G (walkSeed G S), HasBytes (walkEntryMem G S) r.1 r.2 := by
  intro r hr
  refine walkEntryMem_hasBytes G S ?_
  simp only [walkStaged, walkSeed, stage2ReportScratch] at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr'
    · exact walkHasBytes_short G.arenaCap G.arenaRoom
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · exact ⟨wordBytes 8 G.ndst0, G.ndstRead⟩
      · rcases List.mem_cons.mp hr'' with rfl | hr'''
        · exact G.evCap
        · rcases List.mem_cons.mp hr''' with rfl | hr''''
          · exact ⟨wordBytes 8 G.nev0, G.nevRead⟩
          · rcases List.mem_cons.mp hr'''' with rfl | hnil
            · exact G.errBytes
            · exact absurd hnil (by simp)
  · rcases List.mem_append.mp hr with hr | hr
    · exact S.present r hr
    · rcases List.mem_cons.mp hr with rfl | hnil
      · exact S.dPresent
      · exact absurd hnil (by simp)

/-- **A byte outside the seed's frame.**  At the seed the frame's two cursor
prefixes are the staged cursors, so the arena's and event stream's prefixes are
excluded by the staging's separation too; the seven appended objects and `%d.i`
are excluded the same way, and the four stack slots by the watermark. -/
theorem walkSeedWide_outside {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) {a m : Nat}
    (hArena : a + m ≤ G.dst ∨ G.dst + G.ndst0 ≤ a)
    (hEv : a + m ≤ G.ev ∨ G.ev + G.nev0 ≤ a)
    (hSeven : ∀ r ∈ stage2StagedWrites S.c S.ctype S.cst S.tok S.s S.z S.e,
      r.1 + r.2 ≤ a ∨ a + m ≤ r.1)
    (hD : S.d + 8 ≤ a ∨ a + m ≤ S.d)
    (hwm : a + m ≤ G.next0) {e : Nat} (ha : a ≤ e) (he : e < a + m) :
    ¬ inRegions (walkWide G (walkSeed G S)) e := by
  rintro ⟨r, hr, hlo, hhi⟩
  simp only [walkWide, walkPresent, walkSeed, stage2ReportScratch] at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr'
      · rcases hArena with h' | h' <;> omega
      · rcases List.mem_cons.mp hr' with rfl | hnil
        · rcases hEv with h' | h' <;> omega
        · exact absurd hnil (by simp)
    · rcases List.mem_append.mp hr with hr | hr
      · rcases hSeven r hr with h' | h' <;> omega
      · rcases List.mem_cons.mp hr with rfl | hnil
        · rcases hD with h' | h' <;> omega
        · exact absurd hnil (by simp)
  · exact not_walkAlloca_of_lt (by omega) ⟨r, hr, hlo, hhi⟩

/-- The staged event cursor is inside the event stream's capacity: the stream has
room for one record per input byte. -/
theorem walkGeom_nev_le {m0 : Mem} (G : WalkGeom m0) : G.nev0 ≤ G.evcap := by
  have h := G.evRoom
  simp only [stage2RecordBytes] at h
  omega

/-- **The entry stream's bytes are outside the seed's frame**, which is the
read-side dual of the frame's coverage. -/
theorem walkSeed_entry_out {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    (hn : 0 < G.nep) {e : Nat} (ha : G.ep ≤ e) (he : e < G.ep + 4) :
    ¬ inRegions (walkWide G (walkSeed G S)) e := by
  have hsep := disjointRegions_staged_prefix S.separate
  have h13 := stage2Regions_sep hsep (i := 1) (j := 3)
    (by simp [stage2Regions]) (by simp [stage2Regions]) (by decide)
  have h14 := stage2Regions_sep hsep (i := 1) (j := 4)
    (by simp [stage2Regions]) (by simp [stage2Regions]) (by decide)
  simp only [stage2Regions, List.getElem_cons_zero, List.getElem_cons_succ] at h13 h14
  have hn4 : 4 ≤ 4 * G.nep := by
    simpa using Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hn)
  have hnev : G.nev0 ≤ G.evcap := walkGeom_nev_le G
  refine walkSeedWide_outside G S (a := G.ep) (m := 4) ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
  · omega
  · omega
  · intro r hr
    rcases stage2StagedWrites_against (a := G.ep) (m := 4 * G.nep)
      S.separate (by simp [stage2Regions]) r hr with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by omega)
  · rcases S.dSep (G.ep, 4 * G.nep) (by simp [stage2WalkRegions, stage2Regions]) with hd | hd
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · have hwm := G.watermark (G.ep, 4 * G.nep) (by simp [stage2Regions])
    omega

/-- **The document's bytes are outside the seed's frame.** -/
theorem walkSeed_doc_out {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    {e : Nat} (ha : G.b ≤ e) (he : e < G.b + G.n) :
    ¬ inRegions (walkWide G (walkSeed G S)) e := by
  have hsep := disjointRegions_staged_prefix S.separate
  have h03 := stage2Regions_sep hsep (i := 0) (j := 3)
    (by simp [stage2Regions]) (by simp [stage2Regions]) (by decide)
  have h04 := stage2Regions_sep hsep (i := 0) (j := 4)
    (by simp [stage2Regions]) (by simp [stage2Regions]) (by decide)
  simp only [stage2Regions, List.getElem_cons_zero, List.getElem_cons_succ] at h03 h04
  have hnev : G.nev0 ≤ G.evcap := walkGeom_nev_le G
  refine walkSeedWide_outside G S (a := G.b) (m := G.n) ?_ ?_ ?_ ?_ ?_ ha he
  · omega
  · omega
  · intro r hr
    rcases stage2StagedWrites_against (a := G.b) (m := G.n + stage2ReadTail)
      S.separate (by simp [stage2Regions]) r hr with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by omega)
  · rcases S.dSep (G.b, G.n + stage2ReadTail)
      (by simp [stage2WalkRegions, stage2Regions]) with hd | hd
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · have hwm := G.watermark (G.b, G.n + stage2ReadTail) (by simp [stage2Regions])
    omega

/-- **The entry stream's first lane passes the entry run.**  The stream is staged
outside every extent the run writes, so the frame transports the read from `m0`. -/
theorem walkSeed_entry_read {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    (hn : 0 < G.nep) :
    readBytes (walkEntryMem G S) G.ep 4 = readBytes m0 G.ep 4 :=
  readBytes_eq_of_UnchangedOn (unchangedOutside_iff_inRegions.mp (walkEntryMem_frame G S))
    (fun k hk => walkSeed_entry_out (G := G) (S := S) hn (e := G.ep + k)
      (by omega) (by omega))

/-- **The lane the run read is the entry stream's position at index zero.** -/
theorem walkSeed_lane {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (hn : 0 < G.nep)
    {bs : List UInt8} (hread : readBytes (walkEntryMem G S) G.ep 4 = some bs) :
    bytesToNat bs = entryPos G 0 := by
  have hread0 : readBytes m0 G.ep 4 = some bs := by
    rw [← walkSeed_entry_read G S hn]
    exact hread
  obtain ⟨-, hget⟩ := readLanes32_nth (m := m0) (addr := G.ep) (n := G.nep)
    (l := G.ent) G.entries
  obtain ⟨q0, bs0, hmem, hread1, hval⟩ := hget 0 hn
  rw [show G.ep + 4 * 0 = G.ep from by omega] at hread1
  rw [hread0] at hread1
  have hbs : bs = bs0 := Option.some.inj hread1
  have hpos : q0 = entryPos G 0 := by
    cases h : G.ent with
    | nil => rw [h] at hmem; simp at hmem
    | cons x xs =>
        rw [h] at hmem
        have hx : x = q0 := by simpa using hmem
        simpa [entryPos, h] using hx.symm
  rw [hbs, hval, hpos]

/-- **The document byte the run read is the one the lane selects.**  The document
is staged outside every extent the run writes, so the frame transports its byte
too, and `WalkGeom.doc` says what that byte is. -/
theorem walkSeed_docByte {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (hn : 0 < G.nep)
    {bs : List UInt8} (hread : readBytes (walkEntryMem G S) G.ep 4 = some bs)
    {bt : UInt8} (hdoc : readBytes (walkEntryMem G S) (G.b + bytesToNat bs) 1 = some [bt]) :
    bt = entryByte G 0 := by
  have hq : bytesToNat bs = entryPos G 0 := walkSeed_lane G S hn hread
  obtain ⟨-, hget⟩ := readLanes32_nth (m := m0) (addr := G.ep) (n := G.nep)
    (l := G.ent) G.entries
  obtain ⟨q0, bs0, hmem, -, hval⟩ := hget 0 hn
  have hqin : bytesToNat bs ∈ G.ent := by
    rw [hq]
    have hpos : q0 = entryPos G 0 := by
      cases h : G.ent with
      | nil => rw [h] at hmem; simp at hmem
      | cons x xs =>
          rw [h] at hmem
          have hx : x = q0 := by simpa using hmem
          simpa [entryPos, h] using hx.symm
    rw [← hpos]
    rw [List.mem_iff_getElem?]
    exact ⟨0, hmem⟩
  have hqn : bytesToNat bs < G.n := G.inside _ hqin
  have hb0 : readByte m0 (G.b + bytesToNat bs) = some (G.bs.getD (bytesToNat bs) 0) :=
    readByte_of_readBytes G.doc hqn
  have hb1 : readBytes m0 (G.b + bytesToNat bs) 1 = some [G.bs.getD (bytesToNat bs) 0] :=
    walkReadBytes_one_of_readByte hb0
  have hout : readBytes (walkEntryMem G S) (G.b + bytesToNat bs) 1 =
      readBytes m0 (G.b + bytesToNat bs) 1 :=
    readBytes_eq_of_UnchangedOn (unchangedOutside_iff_inRegions.mp (walkEntryMem_frame G S))
      (fun k hk => walkSeed_doc_out (G := G) (S := S) (e := G.b + bytesToNat bs + k)
        (by omega) (by omega))
  rw [hout, hb1] at hdoc
  have hbt : bt = G.bs.getD (bytesToNat bs) 0 := by simpa using hdoc.symm
  rw [hbt, hq]
  rfl

/-- **The seed's per-iteration carrier.**  `%7`, `%8` and `%arrayidx10.i` are the
header's first pass, so the carrier's values are the lane, the document byte and
the position address the read provides; `walkSeed_lane`/`walkSeed_docByte` tie the
first two to the geometry. -/
theorem walkSeedFinalEnv_iter {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (env : Env)
    (s : State) {q : Nat} {bt : UInt8} (hq : q = entryPos G 0)
    (hbt : bt = entryByte G 0) :
    WalkIter G (walkSeed G S).k (walkSeedFinalEnv G S env s q bt) := by
  subst hq
  subst hbt
  have hk : (walkSeed G S).k = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hk]; walk_final_lk
  · rw [hk]; walk_final_lk
  · rw [hk]; walk_final_lk

/-- The state the initialisation hands the loop, at the run's own memory and
environment: `NodeBlock21`, entered from the header's first pass. -/
def walkSeedFinalState {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (s : State)
    (q : Nat) (bt : UInt8) : State :=
  { s with
    env := walkSeedFinalEnv G S s.env s q bt
    mem := walkEntryMem G S
    pc := "NodeBlock21"
    pre := some "while.body.i"
    -- The entry block's four `alloca`s advance the cursor by `28`
    -- (`stage2AllocaWrites` at `s.next`), and the environment above is read at
    -- the *pre*-allocation cursor, which is where those four objects land.  The
    -- final state is the run's, so its cursor is the advanced one; keeping
    -- `s.next` here would make the state differ from the run's in a field the
    -- next block's allocations read.
    next := s.next + 28 }

theorem walkSeedFinalState_env {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    (s : State) (q : Nat) (bt : UInt8) :
    (walkSeedFinalState G S s q bt).env = walkSeedFinalEnv G S s.env s q bt := by
  simp only [walkSeedFinalState]

theorem walkSeedFinalState_mem {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    (s : State) (q : Nat) (bt : UInt8) :
    (walkSeedFinalState G S s q bt).mem = walkEntryMem G S := by
  simp only [walkSeedFinalState]

theorem walkSeedFinalState_pc {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    (s : State) (q : Nat) (bt : UInt8) :
    (walkSeedFinalState G S s q bt).pc = "NodeBlock21" := by
  simp only [walkSeedFinalState]

/-- **The root-done slot is present at the seed.**  Segment 4's first store writes
it — `entry`'s zero at `%root_done.i` — and the two later writes miss it: `%xj.i`
starts four bytes above the slot, and the header's cursor store is inside `%c.i`'s
record, which the adapter staged at or below the call's cursor. -/
theorem walkEntryMem_root {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) :
    HasBytes (walkEntryMem G S) (G.next0 + 8) 4 := by
  have hc : S.c + stage2CursorExtent ≤ G.next0 :=
    S.sevenEnd (S.c, stage2CursorExtent) (by simp [stage2StagedWrites])
  refine ⟨natToBytes 0 4, ?_⟩
  rw [walkEntryMem]
  rw [walkReadBytes_writeBytes_outside (start := S.c + 32) (v := wordBytes 8 1)
    (addr := G.next0 + 8) (n := 4) (Or.inr ?_)]
  · show readBytes (walkSeg4PostMem (G.next0 + 8) (G.next0 + 12) _) (G.next0 + 8) 4 =
      some (natToBytes 0 4)
    rw [walkSeg4PostMem]
    rw [walkReadBytes_writeBytes_outside (start := G.next0 + 12) (v := natToBytes 0 8)
      (addr := G.next0 + 8) (n := 4) (Or.inl (by omega))]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same _ (natToBytes 0 4) (addr := G.next0 + 8)
  · simp only [wordBytes, natToBytes_length, stage2CursorExtent] at hc ⊢
    omega

/-- **The seed's producer.**  The state the entry run leaves at `NodeBlock21` is a
`WalkSeedState`: its block, its two loop-head `phi`s, the three register carriers,
the seven log clauses, the staged objects' presence and the frame.  The two read
facts are the header's own loads — the entry stream's lane at `G.ep` and the
document's byte at that lane — read at the run's memory; `walkSeed_lane` and
`walkSeed_docByte` turn them into the carrier's values. -/
theorem walkSeedState {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (s : State)
    {bs : List UInt8} {bt : UInt8} (hn : 0 < G.nep)
    (hct : lookupName s.env "%ctype.i" = some (.ptr S.ctype))
    (hcs : lookupName s.env "%cst.i" = some (.ptr S.cst))
    (hc : lookupName s.env "%c.i" = some (.ptr S.c))
    (hz : lookupName s.env "%z" = some (.ptr S.z))
    (hxp : lookupName s.env "%xp" = some (.ptr G.xp))
    (hnxp : lookupName s.env "%nxp" = some (.int 64 (BitVec.ofNat 64 G.nxp)))
    (htok : lookupName s.env "%t352.i" = some (.ptr S.tok))
    (he : lookupName s.env "%e" = some (.ptr S.e))
    (hs : lookupName s.env "%s" = some (.ptr S.s))
    (hnd : lookupName s.env "%ndst" = some (.ptr G.ndst))
    (hnv : lookupName s.env "%nev" = some (.ptr G.nev))
    (her : lookupName s.env "%err" = some (.ptr G.err))
    (hnext : s.next = G.next0)
    (hnepe : lookupName s.env "%nep" = some (.int 64 (BitVec.ofNat 64 G.nep)))
    (hread : readBytes (walkEntryMem G S) G.ep 4 = some bs)
    (hdoc : readBytes (walkEntryMem G S) (G.b + bytesToNat bs) 1 = some [bt]) :
    WalkSeedState G S (walkSeedFinalState G S s (bytesToNat bs) bt) := by
  have hq := walkSeed_lane G S hn hread
  have hbt := walkSeed_docByte G S hn hread hdoc
  refine ⟨walkSeedFinalState_pc G S s (bytesToNat bs) bt, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [walkSeedFinalState_env]
    exact walkSeedFinalEnv_k (G := G) (S := S) (env := s.env) (s := s)
      (q := bytesToNat bs) (bt := bt)
  · rw [walkSeedFinalState_env]
    exact walkSeedFinalEnv_sp (G := G) (S := S) (env := s.env) (s := s)
      (q := bytesToNat bs) (bt := bt)
  · rw [walkSeedFinalState_env]
    exact walkSeedFinalEnv_inc (G := G) (S := S) (env := s.env) (s := s)
      (q := bytesToNat bs) (bt := bt)
  · rw [walkSeedFinalState_env]
    exact walkSeedFinalEnv_ptrs (G := G) (S := S) (env := s.env) (s := s)
      (q := bytesToNat bs) (bt := bt) hct hcs
  · rw [walkSeedFinalState_env]
    exact walkSeedFinalEnv_regs (G := G) (S := S) (env := s.env) (s := s)
      (q := bytesToNat bs) (bt := bt) hnext hnepe hc hz hxp hnxp htok he hs hnd hnv her
  · rw [walkSeedFinalState_env]
    exact walkSeedFinalEnv_iter (G := G) (S := S) (env := s.env) (s := s) hq hbt
  · rw [walkSeedFinalState_env]; exact hc
  · rw [walkSeedFinalState_env]; exact hz
  · rw [walkSeedFinalState_env]; exact hxp
  · rw [walkSeedFinalState_env]; exact hnxp
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_hash G S
  · rw [walkSeedFinalState_mem]
    exact walkSeed_staged G S
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_root G S
  · -- the cursor is the initialisation's: the four `alloca`s' twenty-eight
    show G.next0 + stage2BootstrapExtent ≤
      (walkSeedFinalState G S s (bytesToNat bs) bt).next
    rw [show (walkSeedFinalState G S s (bytesToNat bs) bt).next = s.next + 28 from rfl,
      hnext]
    exact Nat.le_refl _
  · -- the frame at that cursor
    rw [walkSeedFinalState_mem]
    have hn : (walkSeedFinalState G S s (bytesToNat bs) bt).next - G.next0 =
        stage2BootstrapExtent := by
      show s.next + 28 - G.next0 = 28
      rw [hnext]; omega
    rw [hn]
    exact walkEntryMem_frame_at G S
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_len G S
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_cap G S
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_alen G S
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_acap G S
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_base G S
  · rw [walkSeedFinalState_mem]
    exact walkEntryMem_dst G S
  · rw [walkSeedFinalState_env, ← hq]
    exact walkSeedFinalEnv_idx (G := G) (S := S) (env := s.env) (s := s)
      (q := bytesToNat bs) (bt := bt)



/-- **The seed from the staging alone.**  The two loads `walkSeedState` takes are
the header's, and the frame transports both from `m0`; `WalkGeom.entries` fixes
the lane at index zero and `WalkGeom.doc` the byte it selects.  So the state is
the one `while.body.i` leaves after its first pass, with no read hypothesis
beside the staging. -/
theorem walkSeedState_geometry {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G) (s : State)
    (hn : 0 < G.nep)
    (hct : lookupName s.env "%ctype.i" = some (.ptr S.ctype))
    (hcs : lookupName s.env "%cst.i" = some (.ptr S.cst))
    (hc : lookupName s.env "%c.i" = some (.ptr S.c))
    (hz : lookupName s.env "%z" = some (.ptr S.z))
    (hxp : lookupName s.env "%xp" = some (.ptr G.xp))
    (hnxp : lookupName s.env "%nxp" = some (.int 64 (BitVec.ofNat 64 G.nxp)))
    (htok : lookupName s.env "%t352.i" = some (.ptr S.tok))
    (he : lookupName s.env "%e" = some (.ptr S.e))
    (hs : lookupName s.env "%s" = some (.ptr S.s))
    (hnd : lookupName s.env "%ndst" = some (.ptr G.ndst))
    (hnv : lookupName s.env "%nev" = some (.ptr G.nev))
    (her : lookupName s.env "%err" = some (.ptr G.err))
    (hnext : s.next = G.next0)
    (hnepe : lookupName s.env "%nep" = some (.int 64 (BitVec.ofNat 64 G.nep))) :
    WalkSeedState G S (walkSeedFinalState G S s (entryPos G 0) (entryByte G 0)) := by
  obtain ⟨-, hget⟩ := readLanes32_nth (m := m0) (addr := G.ep) (n := G.nep)
    (l := G.ent) G.entries
  obtain ⟨q0, bs0, hmem, hread0, hval⟩ := hget 0 hn
  rw [show G.ep + 4 * 0 = G.ep from by omega] at hread0
  have hpos : q0 = entryPos G 0 := by
    cases h : G.ent with
    | nil => rw [h] at hmem; simp at hmem
    | cons x xs =>
        rw [h] at hmem
        have hx : x = q0 := by simpa using hmem
        simpa [entryPos, h] using hx.symm
  have hread : readBytes (walkEntryMem G S) G.ep 4 = some bs0 := by
    rw [walkSeed_entry_read G S hn]
    exact hread0
  have hq : bytesToNat bs0 = entryPos G 0 := walkSeed_lane G S hn hread
  have hqin : entryPos G 0 ∈ G.ent := by
    rw [← hpos]
    rw [List.mem_iff_getElem?]
    exact ⟨0, hmem⟩
  have hqn : entryPos G 0 < G.n := G.inside _ hqin
  have hbyte : readBytes (walkEntryMem G S) (G.b + entryPos G 0) 1 =
      some [G.bs.getD (entryPos G 0) 0] := by
    rw [readBytes_eq_of_UnchangedOn (unchangedOutside_iff_inRegions.mp (walkEntryMem_frame G S))
      (fun k hk => walkSeed_doc_out (G := G) (S := S) (e := G.b + entryPos G 0 + k)
        (by omega) (by omega))]
    exact walkReadBytes_one_of_readByte (readByte_of_readBytes G.doc hqn)
  have hdoc : readBytes (walkEntryMem G S) (G.b + bytesToNat bs0) 1 =
      some [G.bs.getD (entryPos G 0) 0] := by
    rw [hq]
    exact hbyte
  have hbt0 : G.bs.getD (entryPos G 0) 0 = entryByte G 0 := rfl
  have hseed := walkSeedState (G := G) (S := S) (s := s) (bs := bs0)
    (bt := G.bs.getD (entryPos G 0) 0) hn hct hcs hc hz hxp hnxp htok he hs hnd hnv her
    hnext hnepe hread hdoc
  rw [hq, hbt0] at hseed
  exact hseed

/-- **The seed's run as one prefix.**  The entry block, the preheader and the
header's first pass compose: three steps from the entry state reach the loop head
and leave it exactly, for every further fuel.  The three block equalities are the
caller's — this is the `hprefix` premise of `walkCompletes_of_prefix_chain`, at
the blocks whose steps the three theorems above state. -/
theorem walkSeedPrefix_runFuel {s s₁ s₂ s₃ : State} {nep : Nat} (n : Nat)
    (hpc : s.pc = "entry")
    (hden₁ : denoteCode (stage2Calls stage2SubCalls) walkEntryInstrs s = some s₁)
    (hne : lookupName s₁.env "%cmp.i247.not" =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 64 nep) (BitVec.ofNat 64 0))))
    (hne64 : nep < 2 ^ 64) (hne0 : nep ≠ 0) (hpc₁ : s₁.pc = s.pc)
    (hden₂ : denoteCode (stage2Calls stage2SubCalls) walkPreheaderInstrs
      (walkEntryJump s₁ nep) = some s₂)
    (hpc₂ : s₂.pc = (walkEntryJump s₁ nep).pc)
    (hden₃ : denoteCode (stage2Calls stage2SubCalls) whileBodyInstrs
      { s₂ with pc := "while.body.i", pre := some "while.body.i.lr.ph" } = some s₃)
    (hpc₃ : s₃.pc = "while.body.i") :
    runFuel (stage2Calls stage2SubCalls) (3 + n) stage2Body s =
      runFuel (stage2Calls stage2SubCalls) n stage2Body
        { s₃ with pc := "NodeBlock21", pre := some "while.body.i" } := by
  have hj : (walkEntryJump s₁ nep).pc = "while.body.i.lr.ph" := by
    simp [walkEntryJump, hne0]
  rw [show 3 + n = 1 + (1 + (1 + n)) from by omega]
  rw [walkEntry_runFuel s hpc hden₁ hne hne64 hpc₁ (1 + (1 + n))]
  rw [walkPreheader_runFuel (s := walkEntryJump s₁ nep) hj hden₂ hpc₂ (1 + n)]
  exact walkHeader_runFuel rfl hden₃ hpc₃ n

/-- **The invariant at the loop head from the staging alone.**  The seed's state
is `walkSeedState_geometry`'s, and `walkSeed_invariant` reads every clause of
`WalkInv` at it: the entry run's handoff is no longer a hypothesis of the loop. -/
theorem walkSeedInvariant_geometry {m0 : Mem} (G : WalkGeom m0) (S : WalkStage G)
    (s : State) (hn : 0 < G.nep)
    (hct : lookupName s.env "%ctype.i" = some (.ptr S.ctype))
    (hcs : lookupName s.env "%cst.i" = some (.ptr S.cst))
    (hc : lookupName s.env "%c.i" = some (.ptr S.c))
    (hz : lookupName s.env "%z" = some (.ptr S.z))
    (hxp : lookupName s.env "%xp" = some (.ptr G.xp))
    (hnxp : lookupName s.env "%nxp" = some (.int 64 (BitVec.ofNat 64 G.nxp)))
    (htok : lookupName s.env "%t352.i" = some (.ptr S.tok))
    (he : lookupName s.env "%e" = some (.ptr S.e))
    (hs : lookupName s.env "%s" = some (.ptr S.s))
    (hnd : lookupName s.env "%ndst" = some (.ptr G.ndst))
    (hnv : lookupName s.env "%nev" = some (.ptr G.nev))
    (her : lookupName s.env "%err" = some (.ptr G.err))
    (hnext : s.next = G.next0)
    (hnepe : lookupName s.env "%nep" = some (.int 64 (BitVec.ofNat 64 G.nep))) :
    WalkInv G (walkSeed G S)
      (walkSeedFinalState G S s (entryPos G 0) (entryByte G 0)) :=
  walkSeed_invariant G S
    (walkSeedState_geometry G S s hn hct hcs hc hz hxp hnxp htok he hs hnd hnv her hnext
      hnepe) hn

/-! ### Axiom footprints for the seed's last rows -/

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryStores_s' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryStores_s

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryStores_z' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryStores_z

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryStores_c' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryStores_c

/-- info: 'LeanLLVM.Refinement.WalkScope.walkS2InitStores_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkS2InitStores_bounds

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg2Init_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg2Init_frame

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg2_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg2_frame

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg3_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg3_frame

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeg4_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeg4_frame

/-- info: 'LeanLLVM.Refinement.WalkScope.walkHeader_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkHeader_frame

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryStores_covered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryStores_covered

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryMem_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryMem_frame

/-- info: 'LeanLLVM.Refinement.WalkScope.hasBytes_stage2WriteStores' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.hasBytes_stage2WriteStores

/-- info: 'LeanLLVM.Refinement.WalkScope.walkHasBytes_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkHasBytes_short

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntryMem_hasBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntryMem_hasBytes

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeed_staged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeed_staged

/-- info: 'LeanLLVM.Refinement.WalkScope.walkGeom_nev_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkGeom_nev_le

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedWide_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedWide_outside

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeed_entry_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeed_entry_out

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeed_doc_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeed_doc_out

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeed_entry_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeed_entry_read

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeed_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeed_lane

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeed_docByte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeed_docByte

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_iter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalEnv_iter

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalState_env' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalState_env

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalState_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalState_mem

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedFinalState_pc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedFinalState_pc

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedState

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedState_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedState_geometry

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedPrefix_runFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedPrefix_runFuel

/-- info: 'LeanLLVM.Refinement.WalkScope.walkSeedInvariant_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkSeedInvariant_geometry

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntry_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntry_step

/-- info: 'LeanLLVM.Refinement.WalkScope.walkEntry_runFuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkEntry_runFuel

/-- info: 'LeanLLVM.Refinement.WalkScope.walkPreheader_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkPreheader_denote

/-- info: 'LeanLLVM.Refinement.WalkScope.walkPreheader_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkPreheader_step

/-- info: 'LeanLLVM.Refinement.WalkScope.whileBodyFirst_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.whileBodyFirst_denote

/-- info: 'LeanLLVM.Refinement.WalkScope.walkHeader_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.WalkScope.walkHeader_step

end WalkScope
end LeanLLVM.Refinement
