/-
Write/read strategy probe.  The generated C says what the store is; the timing
here is an indicative strategy choice on the same host, not the acceptance table.
-/
namespace WriteProbe

@[noinline] def fill8 (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  let mut i := 0
  while i < n do
    let w : UInt64 := (i.toUInt64) * 2654435761
    b := b.push w.toUInt8
    b := b.push (w >>> 8).toUInt8
    b := b.push (w >>> 16).toUInt8
    b := b.push (w >>> 24).toUInt8
    b := b.push (w >>> 32).toUInt8
    b := b.push (w >>> 40).toUInt8
    b := b.push (w >>> 48).toUInt8
    b := b.push (w >>> 56).toUInt8
    i := i + 1
  return b

@[noinline] def fill8cap (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n * 8)
  let mut i := 0
  while i < n do
    let w : UInt64 := (i.toUInt64) * 2654435761
    b := b.push w.toUInt8
    b := b.push (w >>> 8).toUInt8
    b := b.push (w >>> 16).toUInt8
    b := b.push (w >>> 24).toUInt8
    b := b.push (w >>> 32).toUInt8
    b := b.push (w >>> 40).toUInt8
    b := b.push (w >>> 48).toUInt8
    b := b.push (w >>> 56).toUInt8
    i := i + 1
  return b

@[noinline] def fillArr (n : Nat) : Array UInt64 := Id.run do
  let mut a : Array UInt64 := #[]
  let mut i := 0
  while i < n do
    a := a.push ((i.toUInt64) * 2654435761)
    i := i + 1
  return a

@[noinline] def fillFloat (n : Nat) : FloatArray := Id.run do
  let mut a : FloatArray := .empty
  let mut i := 0
  while i < n do
    a := a.push (Float.ofBits ((i.toUInt64) * 2654435761))
    i := i + 1
  return a

@[noinline] def read8 (b : ByteArray) : UInt64 := Id.run do
  let n := b.size / 8
  let mut h : UInt64 := 0
  let mut k := 0
  while k < n do
    let i := k * 8
    let byte (j : Nat) : UInt64 := (b.get! (i + j)).toUInt64
    let w := byte 0 ||| (byte 1 <<< 8) ||| (byte 2 <<< 16) ||| (byte 3 <<< 24) |||
      (byte 4 <<< 32) ||| (byte 5 <<< 40) ||| (byte 6 <<< 48) ||| (byte 7 <<< 56)
    h := h ^^^ w
    k := k + 1
  return h

@[noinline] def readArr (a : Array UInt64) : UInt64 := Id.run do
  let mut h : UInt64 := 0
  let mut i := 0
  while i < a.size do
    h := h ^^^ a[i]!
    i := i + 1
  return h

@[noinline] def readFloat (a : FloatArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0
  let mut i := 0
  while i < a.size do
    h := h ^^^ (a.get! i).toBits
    i := i + 1
  return h

@[noinline] def timeUnit (f : Nat → α) (r : α → UInt64) (n : Nat) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let v := r (f n)
  let t1 ← IO.monoNanosNow
  if v == 0xDEADBEEF then IO.println "impossible"
  pure (t1 - t0)

def perMille (ns n : Nat) : String :=
  let f := (ns.toFloat / n.toFloat) * 1000.0
  let u := f.toUInt64.toNat
  s!"{u / 1000}.{u % 1000}"

end WriteProbe

open WriteProbe in
def main : IO Unit := do
  let n := 1000000
  IO.println s!"records={n} (ns/record, min of 5)"
  let r8 ← (List.range 5).mapM (fun _ => timeUnit fill8 read8 n)
  let rc ← (List.range 5).mapM (fun _ => timeUnit fill8cap read8 n)
  let ra ← (List.range 5).mapM (fun _ => timeUnit fillArr readArr n)
  let rf ← (List.range 5).mapM (fun _ => timeUnit fillFloat readFloat n)
  let pick (xs : List Nat) := xs.foldl min 1000000000
  IO.println s!"write+read bytearray8      = {perMille (pick r8) n}"
  IO.println s!"write+read bytearray8+cap  = {perMille (pick rc) n}"
  IO.println s!"write+read array-uint64    = {perMille (pick ra) n}"
  IO.println s!"write+read floatarray-bits = {perMille (pick rf) n}"
  let szB (x : ByteArray) : UInt64 := x.size.toUInt64
  let szA (x : Array UInt64) : UInt64 := x.size.toUInt64
  let szF (x : FloatArray) : UInt64 := x.size.toUInt64
  let w8 ← (List.range 5).mapM (fun _ => timeUnit fill8 szB n)
  let wc ← (List.range 5).mapM (fun _ => timeUnit fill8cap szB n)
  let wa ← (List.range 5).mapM (fun _ => timeUnit fillArr szA n)
  let wf ← (List.range 5).mapM (fun _ => timeUnit fillFloat szF n)
  IO.println s!"write bytearray8           = {perMille (pick w8) n}"
  IO.println s!"write bytearray8+cap       = {perMille (pick wc) n}"
  IO.println s!"write array-uint64         = {perMille (pick wa) n}"
  IO.println s!"write floatarray-bits      = {perMille (pick wf) n}"
