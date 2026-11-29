/-
# The stage-1 exit at `[1]`: the seed's one block, taken

`evbSeed` (`JsonPipelineEntryResult`) reaches the `for.body.us.us` head with the
split invariant.  Its endpoint is *before* the single iteration that writes the
entry indices, so the verdict's stage-1 half is not yet a statement about the
memory the loop leaves.  This module spends that iteration and hands on its exit.

The iteration is the pinned body's `for.body.us.us`, run at the concrete staged
window: the mask unit's six words at `[1]`'s sixty-four-byte block, and the POS8
emitter at the entry word those words name.  At `[1]` (`[`, `1`, `]` padded with
zeroes) the entry word is `0b111`: three positions, `[0, 1, 2]`, and the count
`3`.  The exiting edge's test fires on a one-block document, so the successor is
`for.cond.cleanup`.

`EvbStage1Exit` states what a stage-2 caller consumes and nothing it would have
to reconstruct:

* the reached exit state, with the program counter and the exiting predecessor;
* the memory the iteration produced, named as the POS8 call's own outcome;
* the emitted entry indices, `[0, 1, 2]`, read at that memory;
* both stage-1 counts — the entry count `3` (the exiting edge's word and the
  carried record's field) and the escape count `0` — at that memory;
* the caller's staging preserved outside the loop's write extent.

Every conclusion is stated at the exit memory, never at the seed's.  The
accepting run, the tail's final reads and the stage-2 evidence do not occur among
the hypotheses; the one contract the iteration consumes is the pipeline's unit
bundle (`PipelineUnits`), which the pipeline's own refinement supplies.

There is no `sorry`, `admit` or `native_decide`.
-/
import LeanLLVM.JSON.Refinement.JsonPipelineEntryResult
import LeanLLVM.JSON.Refinement.PipelineBodyStep
import LeanLLVM.JSON.Refinement.JsonEscapeCallFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option exponentiation.threshold 4096

namespace LeanLLVM.Refinement
namespace WalkScope

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonStage2IR
open LeanLLVM.Refinement.JsonPipelineIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonPipelineBlockEval
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.PipelineBodyFacts
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The exit interface -/

/-- **What one stage-1 iteration leaves.**  The fields are the reached state, the
memory it was reached at, the emitted indices, both stage-1 counts, and the
caller's staging preserved. -/
structure EvbStage1Exit where
  /-- The reached exit state. -/
  e : State
  /-- The record the loop carries at that state. -/
  S : PipelineLoopCarried
  /-- The memory the iteration produced: the POS8 emitter's outcome. -/
  mem : Mem
  /-- The exit state's memory is that outcome, not the seed's. -/
  mem_eq : e.mem = mem
  /-- The exiting block's successor. -/
  pc : e.pc = "for.cond.cleanup"
  /-- The predecessor whose `phi` the exit block reads. -/
  pre : e.pre = some "for.body.us.us"
  /-- The emitted entry indices, as the carried stream. -/
  entries : readLanes32 mem evbLayout.ep S.k = some S.ent
  /-- The stream is `[0, 1, 2]` at `[1]`. -/
  ent_eq : S.ent = [0, 1, 2]
  /-- The entry count after the iteration. -/
  entry_count : S.k = 3
  /-- The exit edge's count word, the value the tail stores in `%nk`. -/
  count_cell : lookupName e.env "%call21.us.us" = some (.int 64 3)
  /-- The escape count after the iteration. -/
  escape_count : S.xn = 0
  /-- The escape count's slot at the exit memory. -/
  escape_slot : readBytes mem evbLayout.nxp 8 = some (wordBytes 8 0)
  /-- Every byte the caller staged outside the loop's write extent is intact. -/
  staged : UnchangedOutside evbMem mem (pipelineLoopWrites S)

/-! ### The slot's inside word

`carrySlot_flags` reads the run-open and run-parity words; the third word is the
in-string flag, and `[1]`'s staged slot is all zeroes, so the iteration starts
outside a string. -/

/-- **A carry slot's third word decides its in-string flag.** -/
theorem carrySlot_inside {a b c a' b' c' : Bool}
    (h : carrySlot a b c = carrySlot a' b' c') : c = c' := by
  have h' : flagBytes a ++ (flagBytes b ++ natToBytes
        (if c then 0xFFFFFFFFFFFFFFFF else 0) 8) =
      flagBytes a' ++ (flagBytes b' ++ natToBytes
        (if c' then 0xFFFFFFFFFFFFFFFF else 0) 8) := h
  have hlen : (flagBytes a).length = (flagBytes a').length := by
    simp [flagBytes, natToBytes_length]
  obtain ⟨-, hrest⟩ := List.append_inj h' hlen
  have hlen2 : (flagBytes b).length = (flagBytes b').length := by
    simp [flagBytes, natToBytes_length]
  obtain ⟨-, h3⟩ := List.append_inj hrest hlen2
  have hv := natToBytes8_inj (x := if c then 0xFFFFFFFFFFFFFFFF else 0)
    (y := if c' then 0xFFFFFFFFFFFFFFFF else 0) (by split <;> omega)
    (by split <;> omega) h3
  by_cases hc : c <;> by_cases hc' : c' <;> simp_all

/-! ### The concrete words at `[1]`

The staged window is `[`, `1`, `]` and sixty-one zeroes.  The masks at the
classifier state `⟨false, false⟩` are therefore: no unescaped quote, the two structural
bytes (`[` and `]`) as delimiters, nothing inside a string, and no whitespace.
The entry word joins the quotes, the delimiters outside strings and the scalar run
starts, clamped to the document's three lanes, so it is `0b111`. -/

/-- No unescaped quote in `[1]`'s block. -/
theorem evbQuoteWord :
    specQuote64 (blockLo evbBlock evbBlock_length) (blockHi evbBlock evbBlock_length)
      (⟨false, false⟩ : ClassState) = (0 : BitVec 64) := by
  decide

/-- The two structural bytes are `[1]`'s delimiters. -/
theorem evbDelimWord :
    specDelimiter64 (blockLo evbBlock evbBlock_length) (blockHi evbBlock evbBlock_length)
      (⟨false, false⟩ : ClassState) = (5 : BitVec 64) := by
  decide

/-- `[1]` opens no string. -/
theorem evbInStringWord :
    specInString64 (blockLo evbBlock evbBlock_length) (blockHi evbBlock evbBlock_length)
      (⟨false, false⟩ : ClassState) = (0 : BitVec 64) := by
  decide

/-- `[1]`'s block has no whitespace. -/
theorem evbSpaceWord :
    specSpace64 (blockLo evbBlock evbBlock_length) (blockHi evbBlock evbBlock_length)
      (⟨false, false⟩ : ClassState) = (0 : BitVec 64) := by
  decide

/-- The entry word at `[1]`: three lanes, `0b111`. -/
theorem evbEntryWord :
    vent (BitVec.ofNat 64 3) (0 : BitVec 64) (0 : BitVec 64) (5 : BitVec 64)
      (0 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64) = (7 : BitVec 64) := by
  decide

/-- The block's positions at the entry word: `[0, 1, 2]`. -/
theorem evbStreamPrefix :
    streamPrefix [(7 : BitVec 64)] 0 1 = [0, 1, 2] := by
  decide

/-! ### The iteration -/

/-- **`evbSeed`'s endpoint, spent through its one block.**  From the seed's three
control steps, one `for.body.us.us` iteration at the staged window reaches
`for.cond.cleanup` and yields `EvbStage1Exit`: the emitted indices `[0, 1, 2]`,
the entry count `3`, the escape count `0` and the preserved staging, all at the
memory the mask and emitter calls produced.  The full exit predicate
`pipelineLoopExitAt` holds there as well, so the tail's caller reads the same
record the conclusions name. -/
theorem evb_stage1_exit {s2 : Calls} {Γ2 : MemContract} {next : Nat}
    (units : PipelineUnits evbLayout.tab evbLayout.base s2 Γ2)
    (hpreRoute : routePre evbLayout evbDoc)
    (hst : pipelineStaging evbLayout.tab evbLayout.base evbArgs evbMem)
    (hbelow : pipelineStagedBelow evbLayout.tab evbLayout.base evbArgs evbMem next)
    (hwork : pipelineStage2Workspace evbLayout.tab evbLayout.base evbArgs evbMem next) :
    ∃ L : EvbStage1Exit,
      pipelineLoopExitAt evbMem evbArgs evbLayout.tab L.S L.e := by
  obtain ⟨-, hb3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := hpreRoute
  obtain ⟨e0, hpc0, hmem0, hnext0, hpre0, hInv, _hrun0⟩ :=
    evbSeed (tab := evbLayout.tab) (base := evbLayout.base) (s2 := s2) (next := next)
      hst hbelow hwork
  obtain ⟨S, hpcS, hpreS, hi0, hsw, hiblk, hshr, hiw, hagree, hb, hwin, hsc, hodd,
    hdelim, hinS, hwsS, hbsS, hctl, htabEq, htab, hkw, hcnt, hxpExt, hkgrow, hxngrow,
    hblocks, hstream, hord, hbnd, hcarry, hflags, hroomk, hroomxn, hhas, hdisj, htail,
    hframe, hexitArgs, hnxpTie, hxn0lt, hcaps⟩ := hInv
  have harm : S.arm = .pos8NoGate := by
    revert hpc0
    rw [hpcS]
    cases S.arm <;> simp [PipelineBodyArm.head]
  rw [harm] at hpcS hpreS hagree hcarry hflags
  have hiw0 : S.iw = 0 := by rw [hiw, hi0]; decide
  have hilt : S.i < 1 := by omega
  have hsepS : StagedSep S 1 := stagedSep hdisj
  have hcap : 64 * 1 + 63 < 2 ^ 32 := by decide
  -- the carried record's fields are the argument list's
  have hexitArgs' := hexitArgs
  simp only [exitArgs, evbArgs, routeArgs, evbLayout, evbDoc] at hexitArgs'
  obtain ⟨hbS, hnS, hscS, hmkS, hewS, hepS, _hnkS, _hxpS, hnxpS, _hxcS, _hdstS,
    _hdcapS, _hndstS, _hevS, _hecapS, _hnevS, _herrS⟩ := hexitArgs'
  have hSb : S.b = evbLayout.base := hbS.symm
  have hSn : S.n = BitVec.ofNat 64 3 := hnS.symm
  have hSsc : S.sc = evbLayout.sc := hscS.symm
  have hSep : S.ep = evbLayout.ep := hepS.symm
  have hSnxp : S.nxp = evbLayout.nxp := hnxpS.symm
  have hSk : S.k = 0 := by have h := hkgrow; omega
  -- the staged window and the carry slot, at the concrete bytes
  have hwindow : readBytes evbMem evbLayout.base 64 = some evbBlock :=
    evbWindow_read hsep hb3
  have hwindow0 : readBytes e0.mem evbLayout.base 64 = some evbBlock := by
    simpa [hmem0] using hwindow
  have hdoc : S.doc.length = 64 * 1 := by
    have := readBytes_len hwin
    simpa using this
  obtain ⟨lo, hi, hblk0⟩ := blockRead_of_window (mem := e0.mem) (b := S.b)
    (blocks := 1) (bs := S.doc) (pad := []) (m := S.i)
    (by simpa using hwin) (by simpa using hdoc) hilt
  have hcarryM : readBytes e0.mem evbLayout.sc 24 =
      some (carrySlot false false false) := by
    simpa [hmem0] using evbCarry_read hsep
  have hflagsS : carrySlot S.opened S.ppar S.inside = carrySlot false false false := by
    have hsc' := hsc
    rw [hSsc] at hsc'
    rw [hsc'] at hcarryM
    exact Option.some.inj hcarryM
  have hopen : S.opened = false := (carrySlot_flags hflagsS).1
  have hppar : S.ppar = false := (carrySlot_flags hflagsS).2
  have hinside : S.inside = false := carrySlot_inside hflagsS
  -- the mask call, and the halves and carry its post names
  have haddr : S.b + (BitVec.signExtend 64 (sh6 S.iw)).toNat = S.b + 64 * S.i := by
    rw [hiw, sh6_ofNat_toNat (by omega)]
  have hpreM : Γ_masks.pre [.ptr (S.b + 64 * S.i), .ptr S.sc, .ptr S.maskSlot]
      e0.mem e0.next :=
    masksPre_of_carrySlot (st := ⟨S.inside, S.opened && S.ppar⟩) hblk0 hsc rfl
      (by simpa [hi0] using hsepS.win_sc)
      (by simpa [hi0] using hsepS.win_mk)
      hsepS.sc_mk
  obtain ⟨r1, hcall1, hpost1, -⟩ := units.masks _ e0.mem e0.next hpreM
  have hpostM : masksPost [.ptr (S.b + 64 * S.i), .ptr S.sc, .ptr S.maskSlot]
      e0.mem r1.mem := hpost1
  obtain ⟨_p, _c, _o, lo', hi', st, opened, ppar, hargsM, hblkIn, hcarryIn, hoddIn,
    hw1, hw2, hw3, hw4, _hw5, _hw6, _hcarryOut, hframeM⟩ := hpostM
  simp only [List.cons.injEq, and_true, Value.ptr.injEq] at hargsM
  obtain ⟨rfl, rfl, rfl⟩ := hargsM
  -- the post's halves are the staged block's, and its carry state is zero
  have hblkEq : block64 lo' hi' = evbBlock := by
    have h1 : readBytes e0.mem (S.b + 64 * S.i) 64 = some (block64 lo' hi') := hblkIn
    have haddrEq : S.b + 64 * S.i = evbLayout.base := by rw [hSb, hi0]; omega
    rw [haddrEq] at h1
    exact Option.some.inj (h1.symm.trans hwindow0)
  have hloEq : lo' = blockLo evbBlock evbBlock_length :=
    (block64_inj (by rw [hblkEq, block64_split])).1
  have hhiEq : hi' = blockHi evbBlock evbBlock_length :=
    (block64_inj (by rw [hblkEq, block64_split])).2
  have hflagsIn : carrySlot opened ppar st.inside = carrySlot S.opened S.ppar S.inside :=
    Option.some.inj (hcarryIn.symm.trans hsc)
  have hflagsIn' : carrySlot opened ppar st.inside = carrySlot false false false := by
    rw [hflagsIn, hflagsS]
  have hopenF : opened = false := (carrySlot_flags hflagsIn').1
  have hpparF : ppar = false := (carrySlot_flags hflagsIn').2
  have hinsideF : st.inside = false := carrySlot_inside hflagsIn'
  have hoddF : st.oddRun = false := by rw [hoddIn, hopenF, hpparF]; rfl
  have hstEq : st = (⟨false, false⟩ : ClassState) := by
    cases st with
    | mk ins odd => simp_all
  -- the mask words at the concrete block
  have hw1' : readBytes r1.mem S.maskSlot 8 =
      some (natToBytes (0 : BitVec 64).toNat 8) := by
    rw [hloEq, hhiEq, hstEq] at hw1
    rw [evbQuoteWord] at hw1
    exact hw1
  have hw2' : readBytes r1.mem S.delim 8 =
      some (natToBytes (5 : BitVec 64).toNat 8) := by
    rw [hloEq, hhiEq, hstEq] at hw2
    rw [evbDelimWord] at hw2
    rw [← hdelim] at hw2
    exact hw2
  have hw3' : readBytes r1.mem S.inString 8 =
      some (natToBytes (0 : BitVec 64).toNat 8) := by
    rw [hloEq, hhiEq, hstEq] at hw3
    rw [evbInStringWord] at hw3
    rw [← hinS] at hw3
    exact hw3
  have hw4' : readBytes r1.mem S.ws 8 =
      some (natToBytes (0 : BitVec 64).toNat 8) := by
    rw [hloEq, hhiEq, hstEq] at hw4
    rw [evbSpaceWord] at hw4
    rw [← hwsS] at hw4
    exact hw4
  -- the stored entry word
  have hwordConcrete : vent S.n S.iw (specQuote64 lo' hi' st)
      (specDelimiter64 lo' hi' st) (specInString64 lo' hi' st)
      (specSpace64 lo' hi' st) S.sw = (7 : BitVec 64) := by
    rw [hloEq, hhiEq, hstEq, evbQuoteWord, evbDelimWord, evbInStringWord,
      evbSpaceWord, hSn, hiw0, hsw]
    exact evbEntryWord
  have hbslen : (natToBytes (vent S.n S.iw (specQuote64 lo' hi' st)
      (specDelimiter64 lo' hi' st) (specInString64 lo' hi' st)
      (specSpace64 lo' hi' st) S.sw).toNat 8).length = 8 := natToBytes_length ..
  have hstored : readBytes (writeBytes r1.mem S.entw (natToBytes
      (vent S.n S.iw (specQuote64 lo' hi' st) (specDelimiter64 lo' hi' st)
        (specInString64 lo' hi' st) (specSpace64 lo' hi' st) S.sw).toNat 8))
      S.entw 8 = some (natToBytes (vent S.n S.iw (specQuote64 lo' hi' st)
        (specDelimiter64 lo' hi' st) (specInString64 lo' hi' st)
        (specSpace64 lo' hi' st) S.sw).toNat 8) := by
    have h := readBytes_writeBytes_same r1.mem
      (natToBytes (vent S.n S.iw (specQuote64 lo' hi' st) (specDelimiter64 lo' hi' st)
        (specInString64 lo' hi' st) (specSpace64 lo' hi' st) S.sw).toNat 8)
      (addr := S.entw)
    rw [hbslen] at h
    exact h
  have htab' : readBytes (writeBytes r1.mem S.entw (natToBytes
      (vent S.n S.iw (specQuote64 lo' hi' st) (specDelimiter64 lo' hi' st)
        (specInString64 lo' hi' st) (specSpace64 lo' hi' st) S.sw).toNat 8))
      S.tab 8192 = some pos8Table := by
    have htabS : readBytes e0.mem S.tab 8192 = some pos8Table := htab
    have hew : S.tab + 8192 ≤ S.entw ∨
        S.entw + (natToBytes (vent S.n S.iw (specQuote64 lo' hi' st)
          (specDelimiter64 lo' hi' st) (specInString64 lo' hi' st)
          (specSpace64 lo' hi' st) S.sw).toNat 8).length ≤ S.tab := by
      rcases hsepS.tab_ent with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hbslen]; exact h)
    refine Eq.trans ?_ htabS
    exact readBytes_of_readByte_eq (fun k hk => by
      rw [readByte_writeBytes_outside r1.mem _ (by
            rcases hew with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)),
        hframeM _ (not_inside_of_disjoint hsepS.tab_sc hk)
          (not_inside_of_disjoint hsepS.tab_mk hk)])
  -- the POS8 call, from the stored word
  have hsepWord : S.entw + 8 ≤ S.ep ∨ S.ep + 4 * (S.k + 64 + 8) ≤ S.entw := by
    rcases hsepS.ent_ep with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hsepTab : S.tab + 8192 ≤ S.ep ∨ S.ep + 4 * (S.k + 64 + 8) ≤ S.tab := by
    rcases hsepS.tab_ep with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hroom : S.k + 64 + 9 < 2 ^ 63 := by
    have h := hroomk
    unfold cursorRoom at h
    omega
  have hk64 : S.k < 2 ^ 64 := by omega
  obtain ⟨r2, k', _o, w, hcall2, hret2, hreadNew, hentFrame, _ho, hkbase, hk'le, hwEq⟩ :=
    pos8Call_at evbLayout.tab evbLayout.base s2 Γ2 units (S := S) (r1 := r1)
      (blocks := 1) (lo := lo') (hi := hi') (st := st) htabEq hstored htab' hiw
      (by omega) hcap hkw hk64 hsepWord hsepTab hroom
  -- the entry word is `0b111`, so the block appended three positions
  have hreadL : readLanes32 r2.mem S.ep k' = some (streamPrefix [w] S.i 1) := by
    simpa [hSk] using hreadNew
  have hw7 : w = (7 : BitVec 64) := by
    rw [hwEq]
    exact hwordConcrete
  have hstreamConcrete : streamPrefix [w] 0 1 = [0, 1, 2] := by
    rw [hw7]
    exact evbStreamPrefix
  have hk'eq : k' = 3 := by
    have hlen := step_readLanes32_length r2.mem S.ep k' hreadL
    rw [hi0, hstreamConcrete] at hlen
    simpa using hlen.symm
  have hret3 : r2.ret = .int 64 (3 : BitVec 64) := by
    rw [hret2, hk'eq]
    rfl
  have hSent0 : S.ent = [] := by
    have h := hstream
    rw [hSk] at h
    simp only [readLanes32, Option.some.injEq] at h
    exact h.symm
  have hnxpZero : S.xn0 = 0 := by
    have h1 : readBytes evbMem evbLayout.nxp 8 = some (wordBytes 8 0) :=
      evb_stage_nxp hsep
    have h2 : readBytes evbMem evbLayout.nxp 8 = some (wordBytes 8 S.xn0) := by
      rw [← hSnxp]; exact hnxpTie
    have hw : wordBytes 8 S.xn0 = wordBytes 8 0 := Option.some.inj (h2.symm.trans h1)
    exact wordBytes_eq_of_lt (by omega) (by decide) hw
  have hxnZero : S.xn = 0 := by omega
  -- the trace and the exiting step
  have hcall1' : pipelineCalls evbLayout.tab evbLayout.base s2
      "leanllvm_json_s1_masks"
      [.ptr (S.b + (BitVec.signExtend 64 (sh6 (0 : BitVec 64))).toNat), .ptr S.sc,
       .ptr S.maskSlot] e0.mem e0.next = some r1 := by
    rw [← hiw0, haddr]
    exact hcall1
  have hcall2' : pipelineCalls evbLayout.tab evbLayout.base s2
      "leanllvm_json_entry_pos8"
      [.ptr S.entw, .int 64 0, .int 64 1, .ptr S.ep, .int 64 S.kw]
      (writeBytes r1.mem S.entw (natToBytes (vent S.n 0 (0 : BitVec 64)
        (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64) 0).toNat 8))
      r1.next = some r2 := by
    simpa only [entryPos8Sym, hiw0, hsw, hloEq, hhiEq, hstEq, evbQuoteWord,
      evbDelimWord, evbInStringWord, evbSpaceWord] using hcall2
  have hcode :=
    usUs_split_denote (pipelineCalls evbLayout.tab evbLayout.base s2) e0.env e0
      S.n S.b S.sc S.maskSlot S.delim S.inString S.ws S.entw S.ep S.kw S.shr
      (0 : BitVec 64) (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64)
      r1 r2 hpre0 hw1' hw2' hw3' hw4' hcall1' hcall2'
  have hvexit : vexit (0 : BitVec 64) S.shr = 1 := by
    rw [hshr]
    exact (vexit_zero_at_ofNat (b := 1) (by decide)).mpr rfl
  obtain ⟨e, je, hje, hpcE, hmemE, hpreE, hagE, hcntE, _hrunE⟩ :=
    usUs_split_step_at_exit (pipelineCalls evbLayout.tab evbLayout.base s2) e0.env e0
      S.n S.b S.sc S.maskSlot S.delim S.inString S.ws S.entw S.ep
      S.kw S.shr (0 : BitVec 64) (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64)
      r2 r2 hpc0 hagree hcode hvexit
  -- the successor's carried record
  let S' : PipelineLoopCarried :=
    usUsSucc S (carry64 lo' hi' st).inside (IsBackslashB (hi' ⟨31, by decide⟩))
      (carry64 lo' hi' st).oddRun k' (vshr13 (0 : BitVec 64) (5 : BitVec 64)
        (0 : BitVec 64) (0 : BitVec 64)) w
  have hnextE : e.next = e0.next := by
    have h1 : r1.next = e0.next := pipelineCalls_next (by decide) hcall1'
    have h2 : r2.next = r1.next := pipelineCalls_next (by decide) hcall2'
    have he' : e.next = r2.next := hagE.2.1.symm
    omega
  have hbslen' : (natToBytes (vent S.n 0 (0 : BitVec 64) (5 : BitVec 64)
      (0 : BitVec 64) (0 : BitVec 64) 0).toNat 8).length = 8 := natToBytes_length ..
  have hextK : k' + 8 ≤ 64 * 1 + 9 := by omega
  have hentFrame' : ∀ x, x < S.ep + 4 * S.k ∨ S.ep + 4 * (k' + 8) ≤ x →
      readByte r2.mem x = readByte (writeBytes r1.mem S.entw (natToBytes
        (vent S.n 0 (0 : BitVec 64) (5 : BitVec 64) (0 : BitVec 64)
          (0 : BitVec 64) 0).toNat 8)) x := by
    have h := hentFrame
    rw [hiw0, hsw, hloEq, hhiEq, hstEq, evbQuoteWord, evbDelimWord,
      evbInStringWord, evbSpaceWord] at h
    exact h
  -- the successor's stream and its positions
  have hsuccStream :
      readLanes32 e.mem S.ep k' = some (S.ent ++ streamPrefix [w] S.i 1) ∧
      (S.ent ++ streamPrefix [w] S.i 1).Pairwise (· < ·) ∧
      (∀ q ∈ S.ent ++ streamPrefix [w] S.i 1, q < 64 * (S.i + 1)) := by
    rw [hmemE]
    exact streamSucc hkbase
      (readLanes32_arm_frame (S := S) (s := e0.mem) (r1 := r1.mem) (r2 := r2.mem)
        (ext := k' + 8) (bs := natToBytes (vent S.n 0 (0 : BitVec 64)
          (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64) 0).toNat 8)
        hsepS hbslen' (by omega) hframeM hentFrame' hstream)
      hreadNew hord hbnd
  have hwEq' : w = vent S.n S.iw (0 : BitVec 64) (5 : BitVec 64)
      (0 : BitVec 64) (0 : BitVec 64) S.sw := by
    rw [hwEq, hloEq, hhiEq, hstEq, evbQuoteWord, evbDelimWord, evbInStringWord,
      evbSpaceWord]
  have hsuccDoc : ∀ q ∈ S.ent ++ streamPrefix [w] S.i 1, q < S.n.toNat :=
    streamDocSucc (S := S) (w := w) (w1 := (0 : BitVec 64)) (w2 := (5 : BitVec 64))
      (w3 := (0 : BitVec 64)) (w4 := (0 : BitVec 64)) (s13 := S.sw)
      hiw hwEq' hbnd (blockBase_lt_two64 hcap hilt)
      (Nat.le_of_lt (blockBase_lt_doc hblocks hilt))
  have hpreE' : e.pre = some "for.body.us.us" := by rw [hpreE, hpc0]
  have htailE : tailCells S' e.env := by
    refine tailCells_of_agree ?_ (AgreeOn_tailRegs hagE)
    simp only [usUsSplitOut]
    refine tailCells_builder (AgreeOn_tailRegs hagree) (by
      simpa only [S', tailCells, usUsSucc, harm, PipelineBodyArm.hasEscape] using htail) ?_
    tail_cells_absent
  -- the exit predicate, at the successor and the iteration's memory
  have hexitAt : pipelineLoopExitAt evbMem evbArgs evbLayout.tab S' e := by
    refine ⟨hpcE, exitArgs_usUsSucc hexitArgs, hsuccStream.1, hsuccStream.2.1,
      hsuccDoc, hsuccStream.2.2, hpreE', htailE, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hnxpTie, hxn0lt, ?_, htabEq⟩
    · refine ⟨rfl, ?_⟩
      show lookupName e.env "%call21.us.us" = some (.int 64 (BitVec.ofNat 64 k'))
      rw [hcntE, hret2]
    · rw [hmemE]
      exact usUsSucc_count (S := S) (blocks := 1) (s := e0.mem) (r1 := r1.mem)
        (r2 := r2.mem) (ext := k' + 8) (bs := natToBytes (vent S.n 0
          (0 : BitVec 64) (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64) 0).toNat 8)
        hsepS hbslen' hextK hframeM (frame_loose hentFrame') hcnt
    · show S.xn ≤ S.xn0 + 64 * (S.i + 1)
      omega
    · show readBytes e.mem S.b (64 * pipelineBlocks S.n.toNat) = some S.doc
      rw [hmemE, ← hblocks]
      exact usUsSucc_window (S := S) (blocks := 1) (s := e0.mem) (r1 := r1.mem)
        (r2 := r2.mem) (ext := k' + 8) (bs := natToBytes (vent S.n 0
          (0 : BitVec 64) (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64) 0).toNat 8)
        hsepS hbslen' hextK hframeM (frame_loose hentFrame') hwin
    · rw [hmemE]
      exact hasBytes_of_le (usUsSucc_capacity (S := S) (blocks := 1) (s := e0.mem)
        (r1 := r1.mem) (r2 := r2.mem) (ext := k' + 8) (bs := natToBytes (vent S.n 0
          (0 : BitVec 64) (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64) 0).toNat 8)
        hsepS hbslen' hextK hframeM (frame_loose hentFrame')
        hhas) (by show 4 * S.xn ≤ 4 * S.xpExtent; omega)
    · rw [hmemE]
      exact usUsSucc_frame hframe hframeM hentFrame' hbslen' hkbase (Nat.le_refl _)
    · show S.i + 1 ≤ pipelineBlocks S.n.toNat
      omega
    · exact stage2StagedCaps_mono (by rfl) (by omega) hcaps
  -- the interface's fields
  have hentries : readLanes32 r2.mem evbLayout.ep S'.k = some S'.ent := by
    rw [← hSep]
    show readLanes32 r2.mem S.ep k' = some (S.ent ++ streamPrefix [w] S.i 1)
    rw [← hmemE]
    exact hsuccStream.1
  have hentEq : S'.ent = [0, 1, 2] := by
    show S.ent ++ streamPrefix [w] S.i 1 = [0, 1, 2]
    rw [hSent0, hi0, hstreamConcrete]
    rfl
  have hcountCell : lookupName e.env "%call21.us.us" = some (.int 64 3) := by
    rw [hcntE, hret3]
  have hentriesEsc : readBytes r2.mem evbLayout.nxp 8 = some (wordBytes 8 0) := by
    rw [← hSnxp]
    have h := usUsSucc_count (S := S) (blocks := 1) (s := e0.mem) (r1 := r1.mem)
      (r2 := r2.mem) (ext := k' + 8) (bs := natToBytes (vent S.n 0
        (0 : BitVec 64) (5 : BitVec 64) (0 : BitVec 64) (0 : BitVec 64) 0).toNat 8)
      hsepS hbslen' hextK hframeM (frame_loose hentFrame') hcnt
    rw [h, hxnZero]
  have hstaged' : UnchangedOutside evbMem r2.mem (pipelineLoopWrites S') :=
    usUsSucc_frame hframe hframeM hentFrame' hbslen' hkbase (Nat.le_refl _)
  let L : EvbStage1Exit :=
    { e := e, S := S', mem := r2.mem, mem_eq := hmemE, pc := hpcE,
      pre := hpreE', entries := hentries, ent_eq := hentEq, entry_count := hk'eq,
      count_cell := hcountCell, escape_count := hxnZero, escape_slot := hentriesEsc,
      staged := hstaged' }
  exact ⟨L, hexitAt⟩

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.WalkScope.carrySlot_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms carrySlot_inside

/-- info: 'LeanLLVM.Refinement.WalkScope.evbQuoteWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evbQuoteWord

/-- info: 'LeanLLVM.Refinement.WalkScope.evbDelimWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evbDelimWord

/-- info: 'LeanLLVM.Refinement.WalkScope.evbInStringWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evbInStringWord

/-- info: 'LeanLLVM.Refinement.WalkScope.evbSpaceWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evbSpaceWord

/-- info: 'LeanLLVM.Refinement.WalkScope.evbEntryWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evbEntryWord

/-- info: 'LeanLLVM.Refinement.WalkScope.evbStreamPrefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms evbStreamPrefix

/-- info: 'LeanLLVM.Refinement.WalkScope.evb_stage1_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evb_stage1_exit

end WalkScope
end LeanLLVM.Refinement
