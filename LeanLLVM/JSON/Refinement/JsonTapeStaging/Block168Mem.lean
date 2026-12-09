/-
Block 168's memory effect: the `loads_limits` words, the `TapeWriter`'s five
words, and the twenty-four bytes zeroed at its tail.

Block `168` is the staging slice's writer block.  After its two phis
(`Utf8Success`'s `block168_phi_run`) it ends three lifetimes and makes nine
writes; this module states those writes as one pure `Mem` equality and reads
the result back.

The addresses are the fixture's own.  `%11` is the `loads_limits` slot at
`fr.alloc + 80`, `%10` is the `TapeWriter` at `fr.tw = fr.alloc + 8`:

* `%11`, `%11 + 8`, `%11 + 16` take `%2`, `%3`, `%4` — the three limits;
* `%10`, `%10 + 8`, `%10 + 16`, `%10 + 24`, `%10 + 32` take `%5`, `%6`, the zero
  literal, `%0`, `%1` — the receiving stream, the capacity, the zero word, the
  input pointer and the document length;
* the `memset` zeroes `%10 + 40` for twenty-four bytes — the words at offsets
  `40`, `48` and `56`.

A store leaves the operand's bytes, so an `i64` register contributes
`natToBytes x.toNat 8` and a pointer `natToBytes a 8`.  `limitBytes` is the
three limits in the order the block stores them, `writerFields` the five writer
words, and `writerBytes` adds the zeroed tail.  `block168_mem` is the
reassociation: the nine writes in instruction order are the two segments, and
the segments are `block168Mem`.

**The eight bytes block 168 does not write.**  The `TapeWriter` is seventy-two
bytes (`.struct "TapeWriter" 72`).  Its `any_hi` word is block `202`'s `i32` at
`%10 + 64`, so `[%10 + 64, %10 + 68)` is written by block `202` (`Dispatch`'s
`stage202Mem1`) after this block, and the four bytes at `%10 + 68 … %10 + 72`
are padding that no block writes.  Block 168 writes neither, so what those eight
bytes hold is the caller's memory and nothing here determines it.
`block168Mem_tw` is the closed sixty-four-byte read the block itself fixes;
`block168Mem_tw_anyHi` and `block168Mem_tw72` carry those eight bytes for a
memory that holds them.

**Axiom expectations.**  The theorems are pinned at the end of the module; the
observed lines are at or below `[propext, Classical.choice, Quot.sound]`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonSeam

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.JsonS1MasksIR

/-! ### The bytes the block leaves -/

/-- The three `loads_limits` words, in the order block `168` stores them. -/
def limitBytes (l : Limits) : List UInt8 :=
  natToBytes (BitVec.ofNat 64 l.maxInput).toNat 8 ++
    natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8 ++
      natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8

/-- The `TapeWriter`'s five written words: the receiving stream, the capacity,
the zero word, the input pointer and the document length. -/
def writerFields {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : List UInt8 :=
  natToBytes fr.recv 8 ++ natToBytes (BitVec.ofNat 64 fr.cap).toNat 8 ++
    natToBytes (BitVec.ofInt 64 0).toNat 8 ++ natToBytes fr.data 8 ++
      natToBytes (BitVec.ofNat 64 bs.length).toNat 8

/-- The `TapeWriter`'s sixty-four written bytes: the five words and the
twenty-four zeroed bytes at `%10 + 40`. -/
def writerBytes {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : List UInt8 :=
  writerFields fr ++ List.replicate 24 0

@[simp] theorem limitBytes_length (l : Limits) : (limitBytes l).length = 24 := by
  simp [limitBytes, natToBytes_length]

@[simp] theorem writerFields_length {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) : (writerFields fr).length = 40 := by
  simp [writerFields, natToBytes_length]

@[simp] theorem writerBytes_length {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) : (writerBytes fr).length = 64 := by
  simp [writerBytes]

/-! ### The memory -/

/-- The writer memory after the block's eight stores: the limits above the
`TapeWriter`'s five words. -/
def block168MemPre {l : Limits} {bs : List UInt8} (mem : Mem)
    (fr : StageFrame l bs) : Mem :=
  writeBytes (writeBytes mem (fr.alloc + 80) (limitBytes l)) fr.tw (writerFields fr)

/-- The writer memory after the block's eight stores and its `memset`. -/
def block168Mem {l : Limits} {bs : List UInt8} (mem : Mem)
    (fr : StageFrame l bs) : Mem :=
  writeBytes (block168MemPre mem fr) (fr.tw + 40) (List.replicate 24 0)

/-- **Block 168's memory effect.**  The nine writes the block makes, at the
addresses and with the bytes the instructions carry, are the two segments
`block168Mem` names. -/
theorem block168_mem {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes
      (writeBytes (writeBytes mem (fr.alloc + 80)
        (natToBytes (BitVec.ofNat 64 l.maxInput).toNat 8))
        ((fr.alloc + 80) + 8) (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8))
        ((fr.alloc + 80) + 16) (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8))
        fr.tw (natToBytes fr.recv 8))
        (fr.tw + 8) (natToBytes (BitVec.ofNat 64 fr.cap).toNat 8))
        (fr.tw + 16) (natToBytes (BitVec.ofInt 64 0).toNat 8))
        (fr.tw + 24) (natToBytes fr.data 8))
        (fr.tw + 32) (natToBytes (BitVec.ofNat 64 bs.length).toNat 8))
        (fr.tw + 40) (List.replicate 24 0) = block168Mem mem fr := by
  rw [block168Mem, block168MemPre, limitBytes, writerFields]
  -- split each segment back into its stores: the limits' three words and the
  -- writer's five, at the addresses the writes carry
  repeat' rw [JsonSeam.writeBytes_append]
  rfl

/-! ### Reading the memory back -/

/-- The sixty-four bytes block 168 fixes at the `TapeWriter`. -/
theorem block168Mem_tw {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    readBytes (block168Mem mem fr) fr.tw 64 = some (writerBytes fr) := by
  have hfields : readBytes (block168Mem mem fr) fr.tw 40 = some (writerFields fr) := by
    rw [block168Mem]
    rw [readBytes_writeBytes_below (block168MemPre mem fr) (List.replicate 24 0) 40 fr.tw
      (fr.tw + 40) (le_refl _)]
    rw [block168MemPre]
    rw [JsonEntrySteps.readBytes_writeBytes_seg _ (writerFields fr) fr.tw fr.tw 40
      (le_refl _) (by simp)]
    simp [List.take_of_length_le]
  have hzeros : readBytes (block168Mem mem fr) (fr.tw + 40) 24 =
      some (List.replicate 24 0) := by
    rw [block168Mem]
    exact readBytes_writeBytes_same (block168MemPre mem fr) (List.replicate 24 0)
  have hsplit := JsonEntrySteps.readBytes_append (block168Mem mem fr) 40 fr.tw
    (writerFields fr) 24 (List.replicate 24 0) hfields hzeros
  rw [show (64 : Nat) = 40 + 24 from rfl, hsplit]
  rfl

/-- The twenty-four `loads_limits` bytes the block writes above the writer. -/
theorem block168Mem_limits {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) :
    readBytes (block168Mem mem fr) (fr.alloc + 80) 24 = some (limitBytes l) := by
  have htw : fr.tw = fr.alloc + 8 := rfl
  rw [block168Mem, block168MemPre]
  rw [JsonEntrySteps.readBytes_writeBytes_above _ (List.replicate 24 0) 24 (fr.alloc + 80)
    (fr.tw + 40) (by simp; omega)]
  rw [JsonEntrySteps.readBytes_writeBytes_above _ (writerFields fr) 24 (fr.alloc + 80)
    fr.tw (by simp; omega)]
  rw [JsonEntrySteps.readBytes_writeBytes_seg mem (limitBytes l) (fr.alloc + 80)
    (fr.alloc + 80) 24 (le_refl _) (by simp)]
  simp [List.take_of_length_le]

/-- The eight bytes at `%10 + 64` — `any_hi` and its four padding bytes, none of
them written by block 168 — survive the block. -/
theorem block168Mem_tw_anyHi {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) {t : List UInt8} (ht : readBytes mem (fr.tw + 64) 8 = some t) :
    readBytes (block168Mem mem fr) (fr.tw + 64) 8 = some t := by
  have htw : fr.tw = fr.alloc + 8 := rfl
  rw [block168Mem, block168MemPre]
  rw [JsonEntrySteps.readBytes_writeBytes_above _ (List.replicate 24 0) 8 (fr.tw + 64)
    (fr.tw + 40) (by simp)]
  rw [JsonEntrySteps.readBytes_writeBytes_above _ (writerFields fr) 8 (fr.tw + 64)
    fr.tw (by simp)]
  rw [readBytes_writeBytes_below mem (limitBytes l) 8 (fr.tw + 64) (fr.alloc + 80)
    (by simp; omega)]
  exact ht

/-- The whole `TapeWriter` read: the sixty-four written bytes and the eight
bytes at `%10 + 64` — `any_hi` and its padding — the memory already holds. -/
theorem block168Mem_tw72 {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) {t : List UInt8} (ht : readBytes mem (fr.tw + 64) 8 = some t) :
    readBytes (block168Mem mem fr) fr.tw 72 = some (writerBytes fr ++ t) := by
  have hsplit := JsonEntrySteps.readBytes_append (block168Mem mem fr) 64 fr.tw
    (writerBytes fr) 8 t (block168Mem_tw fr mem)
    (block168Mem_tw_anyHi fr mem ht)
  rw [show (72 : Nat) = 64 + 8 from rfl, hsplit]

#print axioms block168_mem -- expected: [propext, Classical.choice, Quot.sound]
#print axioms block168Mem_tw -- expected: [propext, Classical.choice, Quot.sound]
#print axioms block168Mem_limits -- expected: [propext, Classical.choice, Quot.sound]
#print axioms block168Mem_tw_anyHi -- expected: [propext, Classical.choice, Quot.sound]
#print axioms block168Mem_tw72 -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
