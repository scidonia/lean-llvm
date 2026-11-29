/-
`num_fast_el1`'s three out-of-line callees and the hardened copy, answered, and
the two tables staged.

`JsonStage2NumFastArm` states the conversion arm's boundary as an environment's
gap: `s2HelperCalls` answers none of `num_d8_el1`, `num_el_el1`, `stk_mul_u64`,
so at each of their sites the body's step is `ub`.  This module supplies the
environment and the staging that boundary names.

**The callee models.**  `kernel/json/measured/numf_el1.h` carries
`num_d8_el1` (eight ASCII digits at a pointer, into a `uint32`), `numel_el.h`
carries `num_el_el1` (the deferred Eisel-Lemire kernel over the `EPOW` table),
and `kernel/json/stage2.c` carries `stk_mul_u64` (a `StkBn` multiplied in place
by a `uint64`).  Each is modelled here from that text:

* `numD8Answer` reads eight bytes, tests each against `'0' … '9'`, and on
  success writes the `uint32` the two SIMD multiplies compute — the decimal
  value of the eight digits — and returns one; otherwise it returns zero and
  writes nothing;
* `numElAnswer` is `num_el_el1`'s control flow: the range gate, the zero
  mantissa's `0.0`, the table lookup, the normalised product's high half, the
  three-value guard window, `el_pack`/`el_exact`'s rounding and the range
  refusal.  Its table is a parameter, `epow : Int → Option EPow`, because the
  kernel reads a `static const` array that is data, not code: a model that
  invented the 91 rows would be asserting the table rather than reading it.
  A missing row is a refusal, which is the staging's default and not the
  kernel's own range test.  The model also carries the window arm's diagnostic
  counter: the emitted `if.then18` increments `@g_el_window` before it calls
  `el_exact`, and the other arms leave the cell alone.  `numElWindow` names that
  arm, `numElWindowMem` is the memory it leaves, and `numElAnswerAt` writes the
  counter at a staging address (`numElWindowAddr` at the fixture's staging);
  `numElAnswerAt_frame` bounds the answer's write set to `out` and that cell.
  The counter's address is the staging's, like the tables', and the model's
  `numElWindowAddr` is the one `JsonStage2NumFastCalleeEl.numElGlobals` elects;
* `numStkMulAnswer` reads a `StkBn` (96 `uint64` limbs and the `int` count at
  offset 768), multiplies it by the second argument with `stk_mul_add`'s
  carry chain, and writes the count and limbs back;
* `numMemcpyChkAnswer` is `__memcpy_chk`, which is not a symbol of the measured
  C at all: the compiler line's hardening turns `stk_copy`'s variable-length
  `memcpy` into it, with the destination's own extent as the fourth argument.
  The model is the library function's contract — copy `n` bytes when they fit
  that extent and the source reads — and its firing arm is `none`, the answer
  `llvm.trap` gets, because the real arm aborts.  The module does not claim the
  arm is unreachable; `numMemcpyChkAnswer_copy` carries the fit as a hypothesis
  and `numMemcpyChkAnswer_fires_at_98` shows the arm is inhabited at the
  comparator's own `776`-byte destination.

**The environment.**  `numFastCalls base epow` answers those four symbols and
delegates every other symbol to `base`; `stage2NumFastCalls` is the composition
with the walk's `s2HelperCalls`, so the lifetime markers, `memset` and the trap
keep their answers and only the conversion's callees change.

**The tables.**  `NumFastTables` fixes the two tables' addresses through the
environment and their contents through the memory.  `numFastTableEnv` and
`numFastTableMem` are a concrete staging: twenty `NUMF_EL1_P10` rows
(`10 ^ i` as a little-endian `uint64`) and twenty-three `NUMF_EL1_POW10` rows
(`10 ^ i` as binary64).  `numFastTables_holds` is the predicate at that staging.

What this does *not* do is prove `NumFastBodyArm` at the environment.  The arm
is a statement about the whole conversion path — the inlined scan, the inlined
tier-1 arithmetic, the inlined fallback — and its conclusion is `strtodSpec`'s
eight bytes.  Supplying the environment removes the obstruction the arm names
(the `calls` parameter), and the arm is still open; `JsonStage2NumFastArm`'s
header carries the remaining obligations.

**The approximation boundary, precisely.**  The arm's conclusion is *not* an
unconditional equality this tree can assert, because one of the body's three
branches is an approximation whose exactness is the tree's obligation rather
than a fact these definitions establish:

* **tier 1** (`digitCount ≤ 15`, `|eff| ≤ 22`) is a single IEEE multiply or
  divide of exact operands, and `LeanLLVM.StrtodTier1.emittedRefinesOn_tier1`
  proves its binary64 encoding is `strtodSpec`'s at the model;
* **tier 2** is `numElEl1`'s Eisel-Lemire decision.  Outside the guard window
  `hp ∈ [hh - 2, hh]` it rounds from the high 64 bits of `W * hi` alone, without
  forming the exact rational and without the low half of the product.  The
  window's decision *is* proved to be `roundMag`'s for the kernel as
  `LeanLLVM.ElGuardRefine` writes it: `elGuardRefinesOn` states and proves
  `elTier2Code w q = some c → roundMag (valueTicks w q) = .fin c` for
  `0 < w < 2 ^ 64`, with `not_elGuardRefinesUnbounded` showing the word bound is
  load-bearing, and `JsonStage2Body.numTier2Binary_eq_strtodSpec` composes it at
  the model.  The correspondence from this file's `numElEl1 epow` to
  `elTier2Code` is `JsonStage2NumFastTier2.NumFastElAgrees`, proved there on
  the kernel's `w < 2 ^ 64` domain (`numFastElAgrees`), with
  `not_numFastElUnbounded` recording that the bound is load-bearing — the model
  and the guard's wrapped window test separate at `(43 · 2 ^ 64, -45)`.  Writing
  that correspondence found a defect in this file's model rather than only a
  missing lemma: `elExact`'s `Rlo`/`Rhi` are `uint64_t` adds in the emitted code,
  and the model was reading them as unreduced naturals.  The wrap is now in the
  model (`elExact`'s docstring carries the input that exposes it), so a
  body-level arm at `stage2NumFastCalls` inherits the proved bridge rather than a
  mismatched callee;
* **tier 3** (the fallback) is reached whenever the kernel refuses, and its
  obligation is the bracketing argument `LeanLLVM.StrtodTier3` states and
  partly proves.

So the boundary this module and `JsonStage2NumFastArm` leave is: the environment
is supplied, the three sites are reachable, and tier 2's model is the guard's
decision; the conversion's *run* — the scan's carries, the inlined tier-1
arithmetic, tier 3's traversal — is what remains.
-/
import LeanLLVM.JSON.Refinement.JsonStage2NumFastArm
import LeanLLVM.Binary64
import LeanLLVM.Refinement.BlockSemantics

set_option autoImplicit false
set_option maxRecDepth 20000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.Refinement.BlockSemantics
open LeanLLVM.Refinement.BlockEval

/-! ### `num_d8_el1`: eight ASCII digits into a `uint32`

`numf_el1.h`'s reader subtracts `'0'` from each of the eight bytes and accepts
when every difference is at most nine, then computes the eight digits' decimal
number by the two `madd` instructions.  `d8Value` is that number, `none` at a
non-digit. -/

/-- One ASCII digit's value, or `none` when the byte is outside `'0' … '9'`.
The C's `(uint8_t)(b - '0') <= 9` is this test in `UInt8` arithmetic. -/
def asciiDigit (b : UInt8) : Option Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then some (b.toNat - 0x30) else none

/-- The eight digits' decimal value: `d8Value [d0,…,d7]` is
`d0 * 10^7 + … + d7`, and `none` when a byte is not a digit. -/
def d8Value : List UInt8 → Option Nat
  | [] => some 0
  | b :: rest =>
      match asciiDigit b, d8Value rest with
      | some d, some v => some (d * 10 ^ rest.length + v)
      | _, _ => none

/-- The reader's answer: a successful read writes the `uint32` value and
returns one; a non-digit or an absent byte writes nothing and returns zero. -/
def numD8Answer (args : List Value) (mem : Mem) (next : Nat) : Option CallOutcome :=
  match args with
  | [.ptr p, .ptr v] =>
      match readBytes mem p 8 with
      | some bs =>
          match d8Value bs with
          | some w =>
              some { ret := .int 32 1, mem := writeBytes mem v (natToBytes w 4),
                     next := next }
          | none => some { ret := .int 32 0, mem := mem, next := next }
      | none => some { ret := .int 32 0, mem := mem, next := next }
  | _ => none

/-- The reader's success answer, at the exact read. -/
theorem numD8Answer_read {p v w : Nat} {bs : List UInt8} {mem : Mem} {next : Nat}
    (hread : readBytes mem p 8 = some bs) (hval : d8Value bs = some w) :
    numD8Answer [.ptr p, .ptr v] mem next =
      some { ret := .int 32 1, mem := writeBytes mem v (natToBytes w 4), next := next } := by
  simp only [numD8Answer, hread, hval]

/-- The reader's refusal answer, at the exact read. -/
theorem numD8Answer_refuse {p v : Nat} {bs : List UInt8} {mem : Mem} {next : Nat}
    (hread : readBytes mem p 8 = some bs) (hval : d8Value bs = none) :
    numD8Answer [.ptr p, .ptr v] mem next =
      some { ret := .int 32 0, mem := mem, next := next } := by
  simp only [numD8Answer, hread, hval]

/-! ### `stk_mul_u64`: a `StkBn` multiplied in place

`stage2.c`'s `StkBn` is `uint64_t w[96]` followed by `int n`, so the count's
cell is at offset `96 * 8 = 768`.  `stk_mul_add(a, m, 0)` folds the carry over
the live limbs and then extends while a carry remains, which is `stkMulWords`.
The model reads the count and the limbs, multiplies, and writes the new count
and limbs back. -/

/-- The limb count's offset in `StkBn`: `96` limbs precede the `int`. -/
def stkCountOffset : Nat := 768

/-- `k` limbs from `a`, little-endian, as their `uint64` values. -/
def stkLimbs (mem : Mem) (a : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | k + 1 =>
      match stkLimbs mem a k, readBytes mem (a + 8 * k) 8 with
      | some ws, some bs => some (ws ++ [bytesToNat bs])
      | _, _ => none

/-- The limb count the struct holds, as the `int`'s four bytes read. -/
def stkCount (mem : Mem) (a : Nat) : Option Nat :=
  (readBytes mem (a + stkCountOffset) 4).map bytesToNat

/-- `stk_mul_add`'s fold: each limb times the multiplier plus the carry, the low
`64` bits kept and the carry carried.  The second component is the final carry. -/
def stkMulFold : List Nat → Nat → Nat → List Nat × Nat
  | [], _, c => ([], c)
  | w :: ws, m, c =>
      let t := w * m + c
      let rest := stkMulFold ws m (t / 2 ^ 64)
      (t % 2 ^ 64 :: rest.1, rest.2)

/-- The carry's limbs, low first, while it is nonzero. -/
def stkCarryLimbs : Nat → List Nat
  | 0 => []
  | c + 1 => (c + 1) % 2 ^ 64 :: stkCarryLimbs ((c + 1) / 2 ^ 64)

/-- `a <- a * m`, the limbs the C's `stk_mul_add(a, m, 0)` leaves. -/
def stkMulWords (ws : List Nat) (m : Nat) : List Nat :=
  let r := stkMulFold ws m 0
  r.1 ++ stkCarryLimbs r.2

/-- The limbs written back at `a`, eight bytes each. -/
def stkWriteLimbs (mem : Mem) (a : Nat) : List Nat → Mem
  | [] => mem
  | w :: ws => stkWriteLimbs (writeBytes mem a (natToBytes (w % 2 ^ 64) 8)) (a + 8) ws

/-- The multiply's answer: the count is read, the limbs are multiplied, and the
new count and limbs are written.  The `ret` is the caller's discarded value. -/
def numStkMulAnswer (args : List Value) (mem : Mem) (next : Nat) : Option CallOutcome :=
  match args with
  | [.ptr a, .int 64 m] =>
      match stkCount mem a with
      | some n =>
          match stkLimbs mem a n with
          | some ws =>
              let ws' := stkMulWords ws m.toNat
              some { ret := .int 1 0,
                     mem := writeBytes (stkWriteLimbs mem a ws') (a + stkCountOffset)
                       (natToBytes ws'.length 4),
                     next := next }
          | none => some { ret := .int 1 0, mem := mem, next := next }
      | none => some { ret := .int 1 0, mem := mem, next := next }
  | _ => none

/-! ### `__memcpy_chk`: the fortified copy

`stk_copy` copies `(size_t)s->n * sizeof s->w[0]` bytes; at the measured compiler
line the hardening replaces the library `memcpy` with `__memcpy_chk(dst, src, n,
destlen)`, whose fourth argument is the destination's own declared extent — `776`
for the comparator's local `StkBn`.  The model is the library function's
contract: when `n` fits `destlen` and the source range reads, it copies `n` bytes
and returns `dst`; the copy allocates nothing.

**The check's arm.**  When `n` does not fit, `__memcpy_chk` calls `__chk_fail`,
which aborts.  This semantics has no abort outcome — `llvm.trap` answers `none`
for exactly that reason — so the firing arm is `none`: no value, no memory, no
allocator state.  The model is therefore total, and it does *not* claim the check
cannot fire.  Whether it can is the caller's obligation, and it is a hypothesis
of `numMemcpyChkAnswer_copy`, the arm every caller uses.  `numMemcpyChkAnswer_fires`
pins the other arm so the hypothesis is not vacuous. -/

/-- `__memcpy_chk(dst, src, n, destlen)`: copy `n` bytes from `src` to `dst` when
they fit the destination's declared extent, returning `dst`; the source range
must read.  The firing arm — `n` over the extent — is `none`, the same answer
`llvm.trap` gets: the real function aborts, and an abort is not a value here. -/
def numMemcpyChkAnswer (args : List Value) (mem : Mem) (next : Nat) : Option CallOutcome :=
  match args with
  | [.ptr dst, .ptr src, .int 64 n, .int 64 destlen] =>
      if n.toNat ≤ destlen.toNat then
        match readBytes mem src n.toNat with
        | some bs => some { ret := .ptr dst, mem := writeBytes mem dst bs, next := next }
        | none => none
      else none
  | _ => none

/-- **The copy's contract.**  At a length that fits the destination and a source
range that reads, the answer copies exactly `n` bytes and returns the
destination.  This is the arm every caller of the symbol uses;
`numMemcpyChkAnswer_fires` is the arm this theorem does not cover. -/
theorem numMemcpyChkAnswer_copy {dst src : Nat} {n destlen : BitVec 64} {mem : Mem}
    {next : Nat} {bs : List UInt8}
    (hfit : n.toNat ≤ destlen.toNat) (hread : readBytes mem src n.toNat = some bs) :
    numMemcpyChkAnswer [.ptr dst, .ptr src, .int 64 n, .int 64 destlen] mem next =
      some { ret := .ptr dst, mem := writeBytes mem dst bs, next := next } := by
  simp [numMemcpyChkAnswer, hfit, hread]

/-- **The check fires.**  A length over the destination's extent has no answer:
`__memcpy_chk`'s `__chk_fail`.  The model answers `none` there rather than a
copy, so a caller that cannot show its length fits has a run that stops, not one
that copies out of bounds. -/
theorem numMemcpyChkAnswer_fires {dst src : Nat} {n destlen : BitVec 64} {mem : Mem}
    {next : Nat} (hfire : destlen.toNat < n.toNat) :
    numMemcpyChkAnswer [.ptr dst, .ptr src, .int 64 n, .int 64 destlen] mem next = none := by
  simp only [numMemcpyChkAnswer]
  rw [if_neg (by omega)]

/-- **The check's arm is inhabited, not defensive.**  At the comparator's own
destination extent (`776`) a count of `98` limbs — one more than `StkBn` holds —
is a length of `784` bytes, and the model answers nothing.  So the non-firing
hypothesis of `numMemcpyChkAnswer_copy` is a real obligation on the caller: the
count that fits the object is what rules the arm out, and nothing in the
`StkBn` layout forces it. -/
theorem numMemcpyChkAnswer_fires_at_98 :
    numMemcpyChkAnswer
      [.ptr 0, .ptr 0, .int 64 (BitVec.ofNat 64 (8 * 98)), .int 64 (BitVec.ofNat 64 776)]
      [] 0 = none := by
  refine numMemcpyChkAnswer_fires (n := BitVec.ofNat 64 (8 * 98))
    (destlen := BitVec.ofNat 64 776) ?_
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 776 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 8 * 98 < 2 ^ 64)]
  omega

/-! ### `num_el_el1`: the deferred Eisel-Lemire kernel

The kernel's table row: `hi` and `lo` of the normalised significand and its
binary exponent.  `epow_table.h` supplies the 91 rows; the model takes the
lookup as a parameter, so the table is the staging's data rather than a literal
the proof would be asserting. -/

/-- One `EPOW` row: `10 ^ q = (hi * 2 ^ 64 + lo) * 2 ^ e`. -/
structure EPow where
  hi : Nat
  lo : Nat
  e : Int

/-- `EL_HALF(ub)`: half of the guard slice. -/
def elHalf (ub : Nat) : Nat := 2 ^ (9 + ub)

/-- `el_pack`: the 53-bit significand, the round-up bit and the carry decide the
binary64 pattern, or `none` when the exponent leaves the normal range. -/
def elPack (m up ub : Nat) (t : EPow) (lz : Nat) : Option Nat :=
  let mm := m + up
  let ov := mm / 2 ^ 53
  let sh := 10 + ub + ov
  let eu : Int := 180 + (sh : Int) + t.e - (lz : Int)
  if eu > 1023 ∨ eu < -1022 then none
  else some ((eu + 1023).toNat * 2 ^ 52 + mm % 2 ^ 52)

/-- `el_exact`: both halves of the product, the exact rounding decision, and the
`q < 0` refusals the C's `undec` test makes.

The low word `Rlo` and the high word `Rhi` are the emitted `uint64_t` adds: the
carry out of `Alo + c` is `Rlo < Alo` on the *wrapped* sum, and `Rhi` carries it
into a 64-bit word.  The wrap is load-bearing, not a convenience: at
`(w, q) = (34, -36)` the unwrapped sum is `18870555535664931523 ≥ 2 ^ 64`, and
the unwrapped reading decides `511` against the emitted `512` — the emitted
kernel's `el_exact` rounds up there.  `ElGuardRefine.elTier2Code` is the guard's
own decision and reduces both words modulo `2 ^ 64`; this model now does too. -/
def elExact (W lz : Nat) (t : EPow) (q : Int) : Option Nat :=
  let A := W * t.hi
  let B := W * t.lo
  let Alo := A % 2 ^ 64
  let Ahi := A / 2 ^ 64
  let L := B % 2 ^ 64
  let c := B / 2 ^ 64
  let Rlo := (Alo + c) % 2 ^ 64
  let Rhi := (Ahi + (if Rlo < Alo then 1 else 0)) % 2 ^ 64
  let ub := Rhi / 2 ^ 63
  let sh := 10 + ub
  let m := Rhi / 2 ^ sh
  let hp := Rhi % 2 ^ (10 + ub)
  let hh := elHalf ub
  let tie := hp = hh
  let close := hp = hh - 1
  let undec := (tie ∧ Rlo ||| L = 0) ∨ (close ∧ Rlo = 2 ^ 64 - 1)
  if undec ∧ q < 0 then none
  else
    let tieUp : Nat := if tie ∧ (Rlo ||| L ≠ 0 ∨ m % 2 = 1) then 1 else 0
    let up : Nat := (if hp > hh then 1 else 0) + tieUp
    elPack m up ub t lz

/-- The kernel: the range gate, the zero mantissa, then the two-multiply guard
window or the single-multiply fast path.  `none` is the C's `return 0` (the
caller's slow path); `some bits` is the accepted binary64. -/
def numElEl1 (epow : Int → Option EPow) (w : Nat) (q : Int) : Option Nat :=
  if q < -45 ∨ 45 < q then none
  else if w = 0 then some 0
  else
    match epow q with
    | none => none
    | some t =>
        let lz := 64 - Nat.size w
        let W := w * 2 ^ lz
        let Ahi := (W * t.hi) / 2 ^ 64
        let ub := Ahi / 2 ^ 63
        let hp := Ahi % 2 ^ (10 + ub)
        let hh := elHalf ub
        if hh ≤ hp + 2 ∧ hp ≤ hh then elExact W lz t q
        else elPack (Ahi / 2 ^ (10 + ub)) (if hp > hh then 1 else 0) ub t lz

/-! ### The window counter

The emitted `if.then18` is the one arm of the body that touches a global besides
`out`: it loads `@g_el_window`, adds one, stores it back, and only then calls
`el_exact`.  The other arms leave the cell alone.  The model carries that write,
so its answer is the body's on every arm: `numElWindow` names the arm,
`numElWindowMem` is the memory the counter leaves, and `numElAnswerAt` writes it
at a staging address.  `numElWindowAddr` is the address the fixture's staging
elects (`JsonStage2NumFastCalleeEl.numElGlobals`); `numElAnswerAt` takes any
address and `numElAnswerAt_frame` bounds the write set to `out` and that cell. -/

/-- The staging's address for `@g_el_window`, as `numElGlobals` elects it. -/
def numElWindowAddr : Nat := 0x200000

/-- The kernel's window arm, `some (W, lz, t)` exactly when the emitted
`if.then18` is taken: the normalised word and the row it hands `el_exact`.  The
range gate, the zero mantissa and the table miss are `none`.  This is
`numElEl1`'s branch written out; `numElEl1_window` states that the two agree, so
a drift between them fails the build rather than the model. -/
def numElWindow (epow : Int → Option EPow) (w : Nat) (q : Int) :
    Option (Nat × Nat × EPow) :=
  if q < -45 ∨ 45 < q then none
  else if w = 0 then none
  else
    match epow q with
    | none => none
    | some t =>
        let lz := 64 - Nat.size w
        let W := w * 2 ^ lz
        let Ahi := (W * t.hi) / 2 ^ 64
        let ub := Ahi / 2 ^ 63
        let hp := Ahi % 2 ^ (10 + ub)
        let hh := elHalf ub
        if hh ≤ hp + 2 ∧ hp ≤ hh then some (W, lz, t) else none

/-- The counter's cell after the window arm: its word plus one, wrapped.  An
absent cell reads as zero — the convention `numD8Answer` uses for an absent
byte — and `numElCounterMem_read` is the reading at a staged cell. -/
def numElCounterMem (mem : Mem) (win : Nat) : Mem :=
  writeBytes mem win
    (natToBytes ((bytesToNat ((readBytes mem win 8).getD []) + 1) % 2 ^ 64) 8)

/-- The memory the kernel leaves at the counter: the next word on the window
arm, the caller's memory on the other arms. -/
def numElWindowMem (mem : Mem) (win : Nat) (o : Option (Nat × Nat × EPow)) : Mem :=
  match o with
  | some _ => numElCounterMem mem win
  | none => mem

/-- The memory the kernel leaves at a site's two arguments: the counter's arm's
memory at `numElWindow`'s decision on those words. -/
def numElWindowMemAt (epow : Int → Option EPow) (mem : Mem) (a b : BitVec 64) : Mem :=
  numElWindowMem mem numElWindowAddr (numElWindow epow a.toNat b.toInt)

/-- The kernel's answer at the counter's address `win`: `numElEl1`'s bits, the
window arm's counter write, and `out`'s eight bytes on an acceptance; a decline
returns zero. -/
def numElAnswerAt (win : Nat) (epow : Int → Option EPow) (args : List Value)
    (mem : Mem) (next : Nat) : Option CallOutcome :=
  match args with
  | [.int 64 w, .int 64 q, .ptr out] =>
      let mem' := numElWindowMem mem win (numElWindow epow w.toNat q.toInt)
      match numElEl1 epow w.toNat q.toInt with
      | some bits =>
          some { ret := .int 32 1, mem := writeBytes mem' out (natToBytes bits 8),
                 next := next }
      | none => some { ret := .int 32 0, mem := mem', next := next }
  | _ => none

/-- The kernel's answer, at the staging's address for `@g_el_window`. -/
def numElAnswer (epow : Int → Option EPow) (args : List Value) (mem : Mem)
    (next : Nat) : Option CallOutcome :=
  numElAnswerAt numElWindowAddr epow args mem next

/-- **The window arm is `numElEl1`'s `el_exact` branch.**  `numElWindow` is
`numElEl1`'s own branch written out, so on it the kernel's decision is
`elExact`'s. -/
theorem numElEl1_window {epow : Int → Option EPow} {w : Nat} {q : Int} {W lz : Nat}
    {t : EPow} (h : numElWindow epow w q = some (W, lz, t)) :
    numElEl1 epow w q = elExact W lz t q := by
  unfold numElWindow at h
  unfold numElEl1
  by_cases hq : q < -45 ∨ 45 < q
  · rw [if_pos hq] at h
    cases h
  · rw [if_neg hq] at h
    rw [if_neg hq]
    by_cases hw : w = 0
    · rw [if_pos hw] at h
      cases h
    · rw [if_neg hw] at h
      rw [if_neg hw]
      cases hep : epow q with
      | none =>
          rw [hep] at h
          cases h
      | some t' =>
          rw [hep] at h
          dsimp only at h ⊢
          split at h
          · rename_i hcond
            cases h
            rw [if_pos hcond]
          · cases h

/-- The counter's cell holds its next word after the window arm. -/
theorem numElCounterMem_read (mem : Mem) (win k : Nat) (hk : k < 2 ^ 64)
    (h : readBytes mem win 8 = some (natToBytes k 8)) :
    readBytes (numElCounterMem mem win) win 8 = some (natToBytes ((k + 1) % 2 ^ 64) 8) := by
  have hb : bytesToNat ((readBytes mem win 8).getD []) = k := by
    rw [h]
    simp only [Option.getD_some, natToBytes_toNat,
      show (256 : Nat) ^ 8 = 2 ^ 64 from by decide, Nat.mod_eq_of_lt hk]
  unfold numElCounterMem
  rw [hb]
  show readBytes (writeBytes mem win (natToBytes ((k + 1) % 2 ^ 64) 8)) win
      (natToBytes ((k + 1) % 2 ^ 64) 8).length = _
  rw [readBytes_writeBytes_same]

/-- A read outside a write's span is unaffected by it. -/
theorem readBytes_writeBytes_span (m : Mem) (bs : List UInt8) (start p n : Nat)
    (h : p + n ≤ start ∨ start + bs.length ≤ p) :
    readBytes (writeBytes m start bs) p n = readBytes m p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      have h' : p < start ∨ start + bs.length ≤ p := by
        rcases h with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      simp only [readBytes]
      rw [readByte_writeBytes_outside m bs h']
      cases hr : readByte m p with
      | none => rfl
      | some b =>
          rw [ih (p + 1) (by
            rcases h with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))]

/-- A read outside the counter's cell is unaffected by the counter's arm. -/
theorem readBytes_numElWindowMem_outside (mem : Mem) (win : Nat)
    (o : Option (Nat × Nat × EPow)) {p n : Nat}
    (h : p + n ≤ win ∨ win + 8 ≤ p) :
    readBytes (numElWindowMem mem win o) p n = readBytes mem p n := by
  unfold numElWindowMem
  cases o with
  | none => rfl
  | some x =>
      unfold numElCounterMem
      exact readBytes_writeBytes_span mem _ win p n
        (by
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [natToBytes_length]; exact h))

/-- The counter's arm leaves every byte outside its cell alone. -/
theorem numElWindowMem_frame (mem : Mem) (win : Nat) (o : Option (Nat × Nat × EPow)) :
    UnchangedOutside mem (numElWindowMem mem win o) [(win, 8)] := by
  unfold numElWindowMem
  cases o with
  | none => exact UnchangedOutside.refl' mem [(win, 8)]
  | some x =>
      unfold numElCounterMem
      exact (UnchangedOutside.refl' mem [(win, 8)]).write_le
        (a := win) (w := 8)
        (bs := natToBytes ((bytesToNat ((readBytes mem win 8).getD []) + 1) % 2 ^ 64) 8)
        ⟨(win, 8), by simp, le_rfl, by omega⟩ (by rw [natToBytes_length])

/-- **The model's frame.**  Every answer writes only the eight bytes at `out`
and, on the window arm, the counter's cell at `win`. -/
theorem numElAnswerAt_frame (win : Nat) (epow : Int → Option EPow) (w q : BitVec 64)
    (out : Nat) (mem : Mem) (next : Nat) {r : CallOutcome}
    (h : numElAnswerAt win epow [.int 64 w, .int 64 q, .ptr out] mem next = some r) :
    ∀ a n, a + n ≤ out ∨ out + 8 ≤ a →
      a + n ≤ win ∨ win + 8 ≤ a → readBytes r.mem a n = readBytes mem a n := by
  intro a n hout hwin
  unfold numElAnswerAt at h
  dsimp only at h
  cases hdec : numElEl1 epow w.toNat q.toInt with
  | none =>
      simp only [hdec] at h
      cases h
      dsimp only
      exact readBytes_numElWindowMem_outside mem win _ hwin
  | some bits =>
      simp only [hdec] at h
      cases h
      dsimp only
      rw [readBytes_writeBytes_span (numElWindowMem mem win _) (natToBytes bits 8) out a n
        (by
          rcases hout with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [natToBytes_length]; exact h))]
      exact readBytes_numElWindowMem_outside mem win _ hwin

/-- **The counter write is real.**  At a staged counter the window arm's answer
leaves the cell holding the next word, so the answer is not the caller's memory
inside that cell. -/
theorem numElAnswer_counter_written {epow : Int → Option EPow} {w q : BitVec 64}
    {out : Nat} {mem : Mem} {next k : Nat}
    (hwin : numElWindow epow w.toNat q.toInt ≠ none)
    (hread : readBytes mem numElWindowAddr 8 = some (natToBytes k 8))
    (hk : k < 2 ^ 64) (hout : out + 8 ≤ numElWindowAddr) :
    ∀ r, numElAnswer epow [.int 64 w, .int 64 q, .ptr out] mem next = some r →
      readBytes r.mem numElWindowAddr 8 =
        some (natToBytes ((k + 1) % 2 ^ 64) 8) := by
  intro r h
  unfold numElAnswer numElAnswerAt at h
  dsimp only at h
  cases hw : numElWindow epow w.toNat q.toInt with
  | none => exact absurd hw hwin
  | some x =>
      cases hdec : numElEl1 epow w.toNat q.toInt with
      | none =>
          simp only [hw, hdec, numElWindowMem, Option.some.injEq] at h
          obtain rfl := h
          exact numElCounterMem_read mem numElWindowAddr k hk hread
      | some bits =>
          simp only [hw, hdec, numElWindowMem, Option.some.injEq] at h
          obtain rfl := h
          rw [readBytes_writeBytes_span (numElCounterMem mem numElWindowAddr)
            (natToBytes bits 8) out numElWindowAddr 8 (Or.inr hout)]
          exact numElCounterMem_read mem numElWindowAddr k hk hread

/-! ### The environment

`numFastCalls` answers the three conversion symbols and the fortified copy, and
delegates everything else, so composing it with `s2HelperCalls` keeps the
lifetime markers, `memset` and the trap. -/

/-- The conversion's callees answered — `num_d8_el1`, `num_el_el1`,
`stk_mul_u64` and the fortified copy the hardened `stk_copy` calls — and every
other symbol to `base`. -/
def numFastCalls (base : Calls) (epow : Int → Option EPow) : Calls :=
  fun callee args mem next =>
    if callee = "num_d8_el1" then numD8Answer args mem next
    else if callee = "num_el_el1" then numElAnswer epow args mem next
    else if callee = "stk_mul_u64" then numStkMulAnswer args mem next
    else if callee = "__memcpy_chk" then numMemcpyChkAnswer args mem next
    else base callee args mem next

/-- The walk's environment with the conversion's callees answered. -/
def stage2NumFastCalls (epow : Int → Option EPow) : Calls :=
  numFastCalls s2HelperCalls epow

/-- The eight-digit reader is answered. -/
theorem stage2NumFastCalls_num_d8 (epow : Int → Option EPow) (args : List Value)
    (mem : Mem) (next : Nat) :
    stage2NumFastCalls epow "num_d8_el1" args mem next = numD8Answer args mem next := by
  simp only [stage2NumFastCalls, numFastCalls, if_true]

/-- The kernel is answered. -/
theorem stage2NumFastCalls_num_el (epow : Int → Option EPow) (args : List Value)
    (mem : Mem) (next : Nat) :
    stage2NumFastCalls epow "num_el_el1" args mem next =
      numElAnswer epow args mem next := by
  simp only [stage2NumFastCalls, numFastCalls,
    if_neg (by decide : ¬ ("num_el_el1" = "num_d8_el1")), if_true]

/-- The big multiply is answered. -/
theorem stage2NumFastCalls_stk_mul (epow : Int → Option EPow) (args : List Value)
    (mem : Mem) (next : Nat) :
    stage2NumFastCalls epow "stk_mul_u64" args mem next =
      numStkMulAnswer args mem next := by
  simp only [stage2NumFastCalls, numFastCalls,
    if_neg (by decide : ¬ ("stk_mul_u64" = "num_d8_el1")),
    if_neg (by decide : ¬ ("stk_mul_u64" = "num_el_el1")), if_true]

/-- The fortified copy is answered, by the library model. -/
theorem stage2NumFastCalls_memcpy_chk (epow : Int → Option EPow) (args : List Value)
    (mem : Mem) (next : Nat) :
    stage2NumFastCalls epow "__memcpy_chk" args mem next =
      numMemcpyChkAnswer args mem next := by
  simp only [stage2NumFastCalls, numFastCalls,
    if_neg (by decide : ¬ ("__memcpy_chk" = "num_d8_el1")),
    if_neg (by decide : ¬ ("__memcpy_chk" = "num_el_el1")),
    if_neg (by decide : ¬ ("__memcpy_chk" = "stk_mul_u64")), if_true]

/-- The lifetime marker keeps the walk's answer. -/
theorem stage2NumFastCalls_lifetime (epow : Int → Option EPow) (args : List Value)
    (mem : Mem) (next : Nat) :
    stage2NumFastCalls epow "llvm.lifetime.start.p0" args mem next =
      some { ret := .int 1 0, mem := mem, next := next } := by
  simp only [stage2NumFastCalls, numFastCalls,
    if_neg (by decide : ¬ ("llvm.lifetime.start.p0" = "num_d8_el1")),
    if_neg (by decide : ¬ ("llvm.lifetime.start.p0" = "num_el_el1")),
    if_neg (by decide : ¬ ("llvm.lifetime.start.p0" = "stk_mul_u64")),
    if_neg (by decide : ¬ ("llvm.lifetime.start.p0" = "__memcpy_chk")),
    s2HelperCalls_lifetime_start]

/-! ### A `call` the environment answers

The `some` counterpart of the arm's `denoteCode_call_none`: the chain continues
at the callee's outcome, binding its return value under the destination. -/

/-- A `call` whose answer the environment has continues the chain at the
callee's return, memory and allocator state. -/
theorem denoteCode_call_some (calls : Calls) (env : Env) (s : State) (d : String)
    (ty : Ty) (callee : String) (args : List (Ty × Operand)) (vs : List Value)
    (r : CallOutcome)
    (hargs : evalOperands (stateAt env s) args = some vs)
    (hsome : calls callee vs s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.call d ty callee args :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr]
  rw [hargs]
  dsimp only [stateAt]
  rw [hsome]

/-! ### The two tables, staged

`NumFastTables` fixes the two addresses through the environment and the rows
through the memory.  The staging below is concrete: `NUMF_EL1_P10` at `10000`
with twenty `10 ^ i` rows, `NUMF_EL1_POW10` at `20000` with twenty-three, and
the two symbol bindings.  `bytesAt` is the memory a byte list occupies from an
address, so `readBytes` at a row's address is the row. -/

/-- The memory a byte list occupies from `a`, one cell per byte. -/
def bytesAt : Nat → List UInt8 → Mem
  | _, [] => []
  | a, b :: bs => (a, b) :: bytesAt (a + 1) bs

/-- The table's first address. -/
def p10Base : Nat := 10000

/-- The second table's address. -/
def pdBase : Nat := 20000

/-- `NUMF_EL1_P10`'s rows: `10 ^ i` little-endian, eight bytes each. -/
def p10Rows : List UInt8 :=
  (List.range 20).flatMap (fun i => natToBytes ((10 : Nat) ^ i) 8)

/-- `NUMF_EL1_POW10`'s rows: the binary64 `10 ^ i`, eight bytes each. -/
def pdRows : List UInt8 :=
  (List.range 23).flatMap (fun i => natToBytes (uitofpBits ((10 : Nat) ^ i)).toNat 8)

/-- The two tables, as the staging's memory. -/
def numFastTableMem : Mem := bytesAt p10Base p10Rows ++ bytesAt pdBase pdRows

/-- The staging's environment: the two symbols' addresses. -/
def numFastTableEnv : Env :=
  [("@NUMF_EL1_P10", .ptr p10Base), ("@NUMF_EL1_POW10", .ptr pdBase)]

/-- `NUMF_EL1_P10`'s twenty rows read back at their addresses.  The finitary
form is the `decide`; the row lemma reads it at each index. -/
theorem p10_row_all :
    ((List.range 20).all (fun i => decide
      (readBytes numFastTableMem (p10Base + 8 * i) 8 =
        some (natToBytes ((10 : Nat) ^ i) 8)))) = true := by
  decide

/-- Each `P10` row. -/
theorem p10_row (i : Nat) (hi : i < 20) :
    readBytes numFastTableMem (p10Base + 8 * i) 8 =
      some (natToBytes ((10 : Nat) ^ i) 8) := by
  have h := p10_row_all
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h i (List.mem_range.mpr hi))

/-- `NUMF_EL1_POW10`'s twenty-three rows read back at their addresses. -/
theorem pd_row_all :
    ((List.range 23).all (fun i => decide
      (readBytes numFastTableMem (pdBase + 8 * i) 8 =
        some (natToBytes (uitofpBits ((10 : Nat) ^ i)).toNat 8)))) = true := by
  decide

/-- Each `POW10` row. -/
theorem pd_row (i : Nat) (hi : i < 23) :
    readBytes numFastTableMem (pdBase + 8 * i) 8 =
      some (natToBytes (uitofpBits ((10 : Nat) ^ i)).toNat 8) := by
  have h := pd_row_all
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h i (List.mem_range.mpr hi))

/-- The two symbol bindings. -/
theorem numFastTableEnv_p10 :
    lookupName numFastTableEnv "@NUMF_EL1_P10" = some (.ptr p10Base) := by decide

theorem numFastTableEnv_pd :
    lookupName numFastTableEnv "@NUMF_EL1_POW10" = some (.ptr pdBase) := by decide

/-- **The staging satisfies `NumFastTables`.**  The two addresses are the
staging's, and the rows are the emitted initialisers'. -/
theorem numFastTables_holds : NumFastTables numFastTableEnv numFastTableMem := by
  refine ⟨p10Base, pdBase, numFastTableEnv_p10, numFastTableEnv_pd, ?_, ?_⟩
  · intro i hi
    exact p10_row i hi
  · intro i hi
    exact pd_row i hi

/-! ### An `icmp` against an immediate, at any width -/

/-- `%d = icmp eq iN %a, <c>`: the comparison's bit, at the width the operands
carry.  `evalInstr_icmp` is already width-generic; this is its reading at a
register and an immediate. -/
theorem step_icmp_eq_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.icmp d .eq w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  simpa only [stateAt, State.bind] using
    LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp
      (calls := calls) (s := stateAt env s)
      (ha := evalOperand_reg_of env s a (.int w x) ha)
      (hb := evalOperand_lit_of (stateAt env s) w c)

/-- The index's own chain step, with the table symbol as the base: a
`getelementptr i64` adds eight bytes per step.  The body reads `@NUMF_EL1_P10`
as a `global` operand, which `evalOperand` resolves under the symbol's spelling
exactly as a register is; the address is the staging's. -/
theorem denoteCode_gep_i64_global (calls : Calls) (env : Env) (s : State)
    (d base off : String) {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 64) (.global base) (.reg off) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .ptr (a + (idx.signExtend 64).toNat * (Ty.int 64).sizeBytes)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr, evalOperand, stateAt, hb, ho, hpos, ite_true, State.bind]

/-- A `condbr` at a state that holds its condition is a jump: one of the two
targets, whichever the bit selects. -/
theorem execTerm_condbr_reg_jump (s : State) (c t f : String) {bit : BitVec 1}
    (hc : lookupName s.env c = some (.int 1 bit)) :
    ∃ t' : State, execTerm s (.condbr (.reg c) t f) = .jump t' := by
  simp only [execTerm, evalOperand, hc]
  rcases bitVec1_eq_zero_or_one bit with h | h
  · exact ⟨{ s with pc := f, pre := some s.pc }, by simp [h]⟩
  · exact ⟨{ s with pc := t, pre := some s.pc }, by simp [h]⟩

/-! ### The three sites, answered

The `some` counterparts of the arm's `_none` theorems, at the same pinned
instruction lists.  Because the callees' answers are `some` at every argument
shape they accept, the block's chain is defined and its control step is a jump.
Each proof reads the callee's outcome explicitly — accepted or declined — so the
bit the block computes is the kernel's or the reader's own return test. -/

/-! ### The site's two answers, as their own statements

The block's chain at a given callee outcome, then the two outcomes the kernel
admits.  Naming them separately is what lets a caller read the block's bit — and
the memory the acceptance writes — off the model's decision rather than off an
existential. -/

/-- The block's chain at a callee outcome: the marker, the kernel, the decision's
bit. -/
theorem numFast_ifEnd268_denote_answer (epow : Int → Option EPow) {env : Env}
    {s : State} {a b : BitVec 64} {q : Nat} {r : CallOutcome} {x : BitVec 32}
    (ha : lookupName env "%add244" = some (.int 64 a))
    (hb : lookupName env "%sub231" = some (.int 64 b))
    (hd : lookupName env "%d269" = some (.ptr q))
    (hx : r.ret = .int 32 x)
    (hsome : stage2NumFastCalls epow "num_el_el1"
      [.int 64 a, .int 64 b, .ptr q] s.mem s.next = some r) :
    denoteCode (stage2NumFastCalls epow) numFastIfEnd268Instrs (stateAt env s) =
      some (stateAt
        (("%tobool271.not", .int 1 (evalICmp .eq x 0)) ::
         ("%call270", .int 32 x) :: env)
        { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env { s with mem := s.mem, next := s.next })
      [((Ty.int 64), (Operand.reg "%add244")),
       ((Ty.int 64), (Operand.reg "%sub231")),
       (Ty.ptr, (Operand.reg "%d269"))]
      = some [.int 64 a, .int 64 b, .ptr q] := by
    simp only [evalOperands, evalOperand, stateAt, ha, hb, hd]
  unfold numFastIfEnd268Instrs
  rw [denoteCode_callVoid_some _ _ _ _ _ _ _
    (evalOperands_lifetimeMark (s := s) hd) (stage2NumFastCalls_lifetime _ _ _ _) _]
  rw [denoteCode_call_some _ _ _ _ _ _ _ _ r hargs hsome _]
  simp only [hx]
  rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_eq_imm_w (stage2NumFastCalls epow)
    (("%call270", .int 32 x) :: env) { s with mem := r.mem, next := r.next }
    "%tobool271.not" "%call270" 32
    (lookupName_cons_self "%call270" (.int 32 x) env))]
  rw [denoteCode_nil]
  rfl

/-- The kernel's refusal: the block binds zero and the decision's bit is one, and
the memory is the counter's (the caller's unless the window arm was taken, where
the block's counter write stands even though `el_exact` declined). -/
theorem numFast_ifEnd268_denote_refused (epow : Int → Option EPow) {env : Env}
    {s : State} {a b : BitVec 64} {q : Nat}
    (ha : lookupName env "%add244" = some (.int 64 a))
    (hb : lookupName env "%sub231" = some (.int 64 b))
    (hd : lookupName env "%d269" = some (.ptr q))
    (hdec : numElEl1 epow a.toNat b.toInt = none) :
    denoteCode (stage2NumFastCalls epow) numFastIfEnd268Instrs (stateAt env s) =
      some (stateAt
        (("%tobool271.not", .int 1 1) ::
         ("%call270", .int 32 0) :: env)
        { s with
          mem := numElWindowMem s.mem numElWindowAddr (numElWindow epow a.toNat b.toInt),
          next := s.next }) := by
  refine numFast_ifEnd268_denote_answer epow ha hb hd
    (r := { ret := .int 32 0,
            mem := numElWindowMem s.mem numElWindowAddr
              (numElWindow epow a.toNat b.toInt),
            next := s.next }) (x := 0) rfl ?_
  rw [stage2NumFastCalls_num_el]
  simp only [numElAnswer, numElAnswerAt, hdec]

/-- The kernel's acceptance: the block binds one, the decision's bit is zero, and
the answer's eight bytes are written at the output, over the counter's arm's
memory. -/
theorem numFast_ifEnd268_denote_accepted (epow : Int → Option EPow) {env : Env}
    {s : State} {a b : BitVec 64} {q bits : Nat}
    (ha : lookupName env "%add244" = some (.int 64 a))
    (hb : lookupName env "%sub231" = some (.int 64 b))
    (hd : lookupName env "%d269" = some (.ptr q))
    (hdec : numElEl1 epow a.toNat b.toInt = some bits) :
    denoteCode (stage2NumFastCalls epow) numFastIfEnd268Instrs (stateAt env s) =
      some (stateAt
        (("%tobool271.not", .int 1 0) ::
         ("%call270", .int 32 1) :: env)
        { s with
          mem := writeBytes
            (numElWindowMem s.mem numElWindowAddr
              (numElWindow epow a.toNat b.toInt)) q (natToBytes bits 8),
          next := s.next }) := by
  refine numFast_ifEnd268_denote_answer epow ha hb hd
    (r := { ret := .int 32 1,
            mem := writeBytes
              (numElWindowMem s.mem numElWindowAddr
                (numElWindow epow a.toNat b.toInt)) q (natToBytes bits 8),
            next := s.next }) (x := 1) rfl ?_
  rw [stage2NumFastCalls_num_el]
  simp only [numElAnswer, numElAnswerAt, hdec]

/-- **The window arm's acceptance at the walk's site.**  On the window arm the
site's accepted answer leaves the kernel's counter cell written, so the block's
memory is the counter's and `out`'s bytes — not the caller's with only `out`
written. -/
theorem numFast_ifEnd268_denote_accepted_window (epow : Int → Option EPow)
    {env : Env} {s : State} {a b : BitVec 64} {q bits : Nat}
    (ha : lookupName env "%add244" = some (.int 64 a))
    (hb : lookupName env "%sub231" = some (.int 64 b))
    (hd : lookupName env "%d269" = some (.ptr q))
    (hdec : numElEl1 epow a.toNat b.toInt = some bits)
    (hwin : numElWindow epow a.toNat b.toInt ≠ none) :
    denoteCode (stage2NumFastCalls epow) numFastIfEnd268Instrs (stateAt env s) =
      some (stateAt
        (("%tobool271.not", .int 1 0) ::
         ("%call270", .int 32 1) :: env)
        { s with
          mem := writeBytes (numElCounterMem s.mem numElWindowAddr) q (natToBytes bits 8),
          next := s.next }) := by
  cases hw : numElWindow epow a.toNat b.toInt with
  | none => exact absurd hw hwin
  | some x =>
      simpa only [hw, numElWindowMem] using
        numFast_ifEnd268_denote_accepted (s := s) epow ha hb hd hdec

/-- **The walk's counter cell holds the next word.**  A read at `numElWindowAddr`
after the window arm's acceptance is the counter's successor: the fact the walk's
acceptance shape has to name. -/
theorem numFast_ifEnd268_accept_counter_read (epow : Int → Option EPow) {env : Env}
    {s : State} {a b : BitVec 64} {q bits k : Nat}
    (hdec : numElEl1 epow a.toNat b.toInt = some bits)
    (hwin : numElWindow epow a.toNat b.toInt ≠ none)
    (hread : readBytes s.mem numElWindowAddr 8 = some (natToBytes k 8)) (hk : k < 2 ^ 64)
    (hq : q + 8 ≤ numElWindowAddr ∨ numElWindowAddr + 8 ≤ q) :
    readBytes (writeBytes (numElCounterMem s.mem numElWindowAddr) q (natToBytes bits 8))
      numElWindowAddr 8 = some (natToBytes ((k + 1) % 2 ^ 64) 8) := by
  rw [readBytes_writeBytes_span (numElCounterMem s.mem numElWindowAddr) (natToBytes bits 8)
    q numElWindowAddr 8 (by
      rw [natToBytes_length]
      rcases hq with h | h
      · exact Or.inr h
      · exact Or.inl h)]
  exact numElCounterMem_read s.mem numElWindowAddr k hk hread

/-- `if.end268`'s run: the marker, the kernel, the decision's bit. -/
theorem numFast_ifEnd268_denote_some (epow : Int → Option EPow) {env : Env}
    {s : State} {a b : BitVec 64} {q : Nat}
    (ha : lookupName env "%add244" = some (.int 64 a))
    (hb : lookupName env "%sub231" = some (.int 64 b))
    (hd : lookupName env "%d269" = some (.ptr q)) :
    ∃ (r : CallOutcome) (x : BitVec 32), r.ret = .int 32 x ∧
      denoteCode (stage2NumFastCalls epow) numFastIfEnd268Instrs (stateAt env s) =
        some (stateAt
          (("%tobool271.not", .int 1 (evalICmp .eq x 0)) ::
           ("%call270", .int 32 x) :: env)
          { s with mem := r.mem, next := r.next }) := by
  cases hdec : numElEl1 epow a.toNat b.toInt with
  | none =>
      exact ⟨{ ret := .int 32 0,
                mem := numElWindowMem s.mem numElWindowAddr
                  (numElWindow epow a.toNat b.toInt), next := s.next }, 0, rfl,
        numFast_ifEnd268_denote_refused epow ha hb hd hdec⟩
  | some bits =>
      exact ⟨{ ret := .int 32 1,
                mem := writeBytes
                  (numElWindowMem s.mem numElWindowAddr
                    (numElWindow epow a.toNat b.toInt)) q (natToBytes bits 8),
                next := s.next },
        1, rfl, numFast_ifEnd268_denote_accepted epow ha hb hd hdec⟩

/-- The tier-2 site's control step, at the answered environment: a jump. -/
theorem numFast_step_ifEnd268_jump (epow : Int → Option EPow) {env : Env} {s : State}
    {a b : BitVec 64} {q : Nat} (hpc : s.pc = "if.end268")
    (ha : lookupName env "%add244" = some (.int 64 a))
    (hb : lookupName env "%sub231" = some (.int 64 b))
    (hd : lookupName env "%d269" = some (.ptr q)) :
    ∃ t : State, step (stage2NumFastCalls epow) numFastBody (stateAt env s) = .jump t := by
  obtain ⟨r, x, hx, hcode⟩ := numFast_ifEnd268_denote_some (s := s) epow ha hb hd
  have hfind : numFastBody.findBlock (stateAt env s).pc =
      some ⟨"if.end268", numFastIfEnd268Instrs,
        Term.condbr (Operand.reg "%tobool271.not") "cleanup282.thread462" "cleanup282"⟩ := by
    rw [show (stateAt env s).pc = "if.end268" from hpc]
    exact numFast_findBlock_if_end268_named
  have hbit : lookupName
      (stateAt (("%tobool271.not", .int 1 (evalICmp .eq x 0)) ::
        ("%call270", .int 32 x) :: env) { s with mem := r.mem, next := r.next }).env
      "%tobool271.not" = some (.int 1 (evalICmp .eq x 0)) := by
    simp only [stateAt, lookupName_cons_self]
  obtain ⟨t, ht⟩ := execTerm_condbr_reg_jump
    (stateAt (("%tobool271.not", .int 1 (evalICmp .eq x 0)) ::
      ("%call270", .int 32 x) :: env) { s with mem := r.mem, next := r.next })
    "%tobool271.not" "cleanup282.thread462" "cleanup282" hbit
  exact ⟨t, by simp only [step, hfind, hcode, ht]⟩

/-- `while.body.preheader`'s run: the marker, the address, the reader, the
decision's bit. -/
theorem numFast_whileBodyPreheader_denote_some (epow : Int → Option EPow)
    {env : Env} {s : State} {a v8a : Nat} {idx : BitVec 64}
    (hp : lookupName env "%p" = some (.ptr a))
    (ho : lookupName env "%inc26" = some (.int 64 idx))
    (hv8 : lookupName env "%v8" = some (.ptr v8a))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) :
    ∃ (r : CallOutcome) (x : BitVec 32), r.ret = .int 32 x ∧
      denoteCode (stage2NumFastCalls epow) numFastWhileBodyPreheaderInstrs
        (stateAt env s) =
        some (stateAt
          (("%tobool.not932", .int 1 (evalICmp .eq x 0)) ::
           ("%call931", .int 32 x) ::
           ("%add.ptr930", .ptr (a + (idx.signExtend 64).toNat)) :: env)
          { s with mem := r.mem, next := r.next }) := by
  have hstep : ∀ (r : CallOutcome) (x : BitVec 32), r.ret = .int 32 x →
      stage2NumFastCalls epow "num_d8_el1"
        [.ptr (a + (idx.signExtend 64).toNat), .ptr v8a] s.mem s.next = some r →
      denoteCode (stage2NumFastCalls epow) numFastWhileBodyPreheaderInstrs
        (stateAt env s) =
        some (stateAt
          (("%tobool.not932", .int 1 (evalICmp .eq x 0)) ::
           ("%call931", .int 32 x) ::
           ("%add.ptr930", .ptr (a + (idx.signExtend 64).toNat)) :: env)
          { s with mem := r.mem, next := r.next }) := by
    intro r x hx hsome
    unfold numFastWhileBodyPreheaderInstrs
    rw [denoteCode_callVoid_some _ _ _ "llvm.lifetime.start.p0"
      [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
       (Ty.ptr, (Operand.reg "%v8"))]
      [.int 64 0x0000000000000004#64, .ptr v8a]
      { ret := .int 1 0, mem := s.mem, next := s.next }
      (evalOperands_lifetimeMark (s := s) hv8) (stage2NumFastCalls_lifetime _ _ _ _) _]
    rw [denoteCode_gep8_reg _ _ _ "%add.ptr930" "%p" "%inc26" hp ho hpos _]
    rw [denoteCode_call_some _ _ _ _ _ _ _ _ r
      (by
        have h1 := lookupName_cons_self "%add.ptr930"
          (.ptr (a + (idx.signExtend 64).toNat)) env
        have h2 := lookupName_cons_tail (k := "%add.ptr930")
          (v := .ptr (a + (idx.signExtend 64).toNat)) (by decide) hv8
        simp only [evalOperands, evalOperand, stateAt, h1, h2])
      hsome _]
    simp only [hx]
    rw [denoteCode_cons_of _ _ _ _ _ (step_icmp_eq_imm_w (stage2NumFastCalls epow)
      (("%call931", .int 32 x) ::
       ("%add.ptr930", .ptr (a + (idx.signExtend 64).toNat)) :: env)
      { s with mem := r.mem, next := r.next }
      "%tobool.not932" "%call931" 32
      (lookupName_cons_self "%call931" (.int 32 x)
        (("%add.ptr930", .ptr (a + (idx.signExtend 64).toNat)) :: env)))]
    rw [denoteCode_nil]
    rfl
  -- the reader's two outcomes
  cases hread : readBytes s.mem (a + (idx.signExtend 64).toNat) 8 with
  | none =>
      refine ⟨{ ret := .int 32 0, mem := s.mem, next := s.next }, 0, rfl, ?_⟩
      exact hstep _ 0 rfl (by rw [stage2NumFastCalls_num_d8]; simp only [numD8Answer, hread])
  | some bs =>
      cases hval : d8Value bs with
      | none =>
          refine ⟨{ ret := .int 32 0, mem := s.mem, next := s.next }, 0, rfl, ?_⟩
          exact hstep _ 0 rfl (by rw [stage2NumFastCalls_num_d8]; simp only [numD8Answer, hread, hval])
      | some w =>
          refine ⟨{ ret := .int 32 1, mem := writeBytes s.mem v8a (natToBytes w 4),
                    next := s.next }, 1, rfl, ?_⟩
          exact hstep _ 1 rfl (by rw [stage2NumFastCalls_num_d8]; simp only [numD8Answer, hread, hval])

/-- The fast path's reader's control step, at the answered environment: a jump. -/
theorem numFast_step_whileBodyPreheader_jump (epow : Int → Option EPow)
    {env : Env} {s : State} {a v8a : Nat} {idx : BitVec 64}
    (hpc : s.pc = "while.body.preheader")
    (hp : lookupName env "%p" = some (.ptr a))
    (ho : lookupName env "%inc26" = some (.int 64 idx))
    (hv8 : lookupName env "%v8" = some (.ptr v8a))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) :
    ∃ t : State, step (stage2NumFastCalls epow) numFastBody (stateAt env s) = .jump t := by
  obtain ⟨r, x, hx, hcode⟩ := numFast_whileBodyPreheader_denote_some (s := s) epow hp ho hv8 hpos
  have hfind : numFastBody.findBlock (stateAt env s).pc =
      some ⟨"while.body.preheader", numFastWhileBodyPreheaderInstrs,
        Term.condbr (Operand.reg "%tobool.not932") "cleanup.thread" "cleanup"⟩ := by
    rw [show (stateAt env s).pc = "while.body.preheader" from hpc]
    exact numFast_findBlock_while_body_preheader_named
  have hbit : lookupName
      (stateAt (("%tobool.not932", .int 1 (evalICmp .eq x 0)) ::
        ("%call931", .int 32 x) ::
        ("%add.ptr930", .ptr (a + (idx.signExtend 64).toNat)) :: env)
        { s with mem := r.mem, next := r.next }).env
      "%tobool.not932" = some (.int 1 (evalICmp .eq x 0)) := by
    simp only [stateAt, lookupName_cons_self]
  obtain ⟨t, ht⟩ := execTerm_condbr_reg_jump
    (stateAt (("%tobool.not932", .int 1 (evalICmp .eq x 0)) ::
      ("%call931", .int 32 x) ::
      ("%add.ptr930", .ptr (a + (idx.signExtend 64).toNat)) :: env)
      { s with mem := r.mem, next := r.next })
    "%tobool.not932" "cleanup.thread" "cleanup" hbit
  exact ⟨t, by simp only [step, hfind, hcode, ht]⟩

/-- `if.then178.i.i`'s run: the `phi`, the table address, the load, the big
multiply. -/
theorem numFast_ifThen178_denote_some (epow : Int → Option EPow) {env : Env}
    {s : State} {p10 pow : Nat} {k v : BitVec 64}
    (hpre : s.pre = some "while.end176.i.i")
    (hk : lookupName env "%sub175.i.i" = some (.int 64 k))
    (hg : lookupName env "@NUMF_EL1_P10" = some (.ptr p10))
    (hpos : (k.signExtend 64).toNat < 2 ^ 63)
    (hread : readBytes s.mem (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes) 8
      = some (natToBytes v.toNat 8))
    (hpow : lookupName env "%pow.i.i" = some (.ptr pow)) :
    ∃ s' : State,
      denoteCode (stage2NumFastCalls epow) numFastIfThen178Instrs
        (stateAt env s) = some s' := by
  have hbase : lookupName (("%k168.0.lcssa829.i.i", .int 64 k) :: env) "@NUMF_EL1_P10"
      = some (.ptr p10) :=
    lookupName_cons_tail (k := "%k168.0.lcssa829.i.i") (v := .int 64 k) (by decide) hg
  have hidx : lookupName (("%k168.0.lcssa829.i.i", .int 64 k) :: env) "%k168.0.lcssa829.i.i"
      = some (.int 64 k) :=
    lookupName_cons_self "%k168.0.lcssa829.i.i" (.int 64 k) env
  have hargs : evalOperands
      (stateAt (("%107", .int 64 v) ::
        ("%arrayidx180.i.i", .ptr (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes)) ::
        ("%k168.0.lcssa829.i.i", .int 64 k) :: env) s)
      [(Ty.ptr, (Operand.reg "%pow.i.i")), ((Ty.int 64), (Operand.reg "%107"))]
      = some [.ptr pow, .int 64 v] := by
    have h107 : lookupName
        (("%107", .int 64 v) ::
          ("%arrayidx180.i.i", .ptr (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes)) ::
          ("%k168.0.lcssa829.i.i", .int 64 k) :: env) "%107" = some (.int 64 v) :=
      lookupName_cons_self "%107" (.int 64 v)
        (("%arrayidx180.i.i", .ptr (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes)) ::
          ("%k168.0.lcssa829.i.i", .int 64 k) :: env)
    have hpow' : lookupName
        (("%107", .int 64 v) ::
          ("%arrayidx180.i.i", .ptr (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes)) ::
          ("%k168.0.lcssa829.i.i", .int 64 k) :: env) "%pow.i.i" = some (.ptr pow) :=
      lookupName_cons_tail (k := "%107") (v := .int 64 v) (by decide)
        (lookupName_cons_tail (k := "%arrayidx180.i.i")
          (v := .ptr (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes)) (by decide)
          (lookupName_cons_tail (k := "%k168.0.lcssa829.i.i") (v := .int 64 k) (by decide)
            hpow))
    simp only [evalOperands, evalOperand, stateAt, h107, hpow']
  have hstep : ∀ (r : CallOutcome),
      stage2NumFastCalls epow "stk_mul_u64" [.ptr pow, .int 64 v] s.mem s.next = some r →
      ∃ s', denoteCode (stage2NumFastCalls epow) numFastIfThen178Instrs
        (stateAt env s) = some s' := by
    intro r hsome
    unfold numFastIfThen178Instrs
    rw [denoteCode_phi _ _ _ "%k168.0.lcssa829.i.i" (Ty.int 64)
      _ (p := "while.end176.i.i") (op := Operand.reg "%sub175.i.i") (v := .int 64 k)
      hpre numFast_ifThen178_phiIncoming
      (by simp only [evalOperand, stateAt, hk]) _ (by simp only [startsWithPhi])]
    rw [denoteCode_gep_i64_global _ _ _ "%arrayidx180.i.i" "@NUMF_EL1_P10" "%k168.0.lcssa829.i.i"
      hbase hidx hpos _]
    rw [denoteCode_load64 _ _ _ "%107" "%arrayidx180.i.i"
      (lookupName_cons_self "%arrayidx180.i.i"
        (.ptr (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes))
        (("%k168.0.lcssa829.i.i", .int 64 k) :: env))
      (by simpa only [stateAt] using hread) _]
    rw [denoteCode_callVoid_some _ _ _ "stk_mul_u64"
      [(Ty.ptr, (Operand.reg "%pow.i.i")), ((Ty.int 64), (Operand.reg "%107"))]
      [.ptr pow, .int 64 v] r hargs hsome _]
    exact ⟨_, by rw [denoteCode_nil]⟩
  -- the multiply's answer at the three read shapes
  cases hc : stkCount s.mem pow with
  | none =>
      have hr : stage2NumFastCalls epow "stk_mul_u64" [.ptr pow, .int 64 v] s.mem s.next
          = some { ret := .int 1 0, mem := s.mem, next := s.next } := by
        rw [stage2NumFastCalls_stk_mul]
        simp only [numStkMulAnswer, hc]
      exact hstep _ hr
  | some n =>
      cases hl : stkLimbs s.mem pow n with
      | none =>
          have hr : stage2NumFastCalls epow "stk_mul_u64" [.ptr pow, .int 64 v] s.mem s.next
              = some { ret := .int 1 0, mem := s.mem, next := s.next } := by
            rw [stage2NumFastCalls_stk_mul]
            simp only [numStkMulAnswer, hc, hl]
          exact hstep _ hr
      | some ws =>
          have hr : stage2NumFastCalls epow "stk_mul_u64" [.ptr pow, .int 64 v] s.mem s.next
              = some { ret := .int 1 0,
                       mem := writeBytes (stkWriteLimbs s.mem pow (stkMulWords ws v.toNat))
                         (pow + stkCountOffset) (natToBytes (stkMulWords ws v.toNat).length 4),
                       next := s.next } := by
            rw [stage2NumFastCalls_stk_mul]
            simp only [numStkMulAnswer, hc, hl]
          exact hstep _ hr

/-- The fallback's big multiply's control step, at the answered environment: the
block continues to `if.end198.i.i`. -/
theorem numFast_step_ifThen178_jump (epow : Int → Option EPow) {env : Env} {s : State}
    {p10 pow : Nat} {k v : BitVec 64}
    (hpc : s.pc = "if.then178.i.i")
    (hpre : s.pre = some "while.end176.i.i")
    (hk : lookupName env "%sub175.i.i" = some (.int 64 k))
    (hg : lookupName env "@NUMF_EL1_P10" = some (.ptr p10))
    (hpos : (k.signExtend 64).toNat < 2 ^ 63)
    (hread : readBytes s.mem (p10 + (k.signExtend 64).toNat * (Ty.int 64).sizeBytes) 8
      = some (natToBytes v.toNat 8))
    (hpow : lookupName env "%pow.i.i" = some (.ptr pow)) :
    ∃ t : State, step (stage2NumFastCalls epow) numFastBody (stateAt env s) = .jump t := by
  obtain ⟨s', hcode⟩ := numFast_ifThen178_denote_some (s := s) epow hpre hk hg hpos hread hpow
  have hfind : numFastBody.findBlock (stateAt env s).pc =
      some ⟨"if.then178.i.i", numFastIfThen178Instrs, Term.br "if.end198.i.i"⟩ := by
    rw [show (stateAt env s).pc = "if.then178.i.i" from hpc]
    exact numFast_findBlock_if_then178_named
  exact ⟨{ s' with pc := "if.end198.i.i", pre := some s'.pc },
    by simp only [step, hfind, hcode, execTerm]⟩

/-! ### Axiom footprints

The staging and the three sites, pinned with `#guard_msgs` so the build checks
the footprint.  `#print axioms` prints `sorryAx` for a `sorry`-backed
declaration, which is the control the other modules in this tree record. -/

/-- info: 'LeanLLVM.Refinement.numFastTables_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numFastTables_holds

/-- info: 'LeanLLVM.Refinement.numD8Answer_read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms numD8Answer_read

/-- info: 'LeanLLVM.Refinement.numFast_ifEnd268_denote_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numFast_ifEnd268_denote_some

/-- info: 'LeanLLVM.Refinement.numFast_step_ifEnd268_jump' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numFast_step_ifEnd268_jump

/-- info: 'LeanLLVM.Refinement.numFast_whileBodyPreheader_denote_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numFast_whileBodyPreheader_denote_some

/-- info: 'LeanLLVM.Refinement.numFast_ifThen178_denote_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms numFast_ifThen178_denote_some

/-- info: 'LeanLLVM.Refinement.numElEl1_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numElEl1_window

/-- info: 'LeanLLVM.Refinement.numElCounterMem_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numElCounterMem_read

/-- info: 'LeanLLVM.Refinement.numElAnswerAt_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numElAnswerAt_frame

/-- info: 'LeanLLVM.Refinement.numElAnswer_counter_written' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numElAnswer_counter_written

/-- info: 'LeanLLVM.Refinement.numFast_ifEnd268_denote_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numFast_ifEnd268_denote_accepted

/-- info: 'LeanLLVM.Refinement.numFast_ifEnd268_denote_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numFast_ifEnd268_denote_refused

/-- info: 'LeanLLVM.Refinement.numElWindowMem_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numElWindowMem_frame

end LeanLLVM.Refinement
