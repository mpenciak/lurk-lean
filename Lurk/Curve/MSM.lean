module

public import Lurk.Curve.Pasta

/-!
# Parallel Signed-Bucket Pippenger Multi-Scalar Multiplication (MSM)

Implements multi-scalar multiplication `∑_{i=0}^{n-1} s_i · P_i` for native `Pallas` and `Vesta`
curves (docs/decisions.md D43, D45):
- **Signed-digit window recoding**: recodes each 255-bit scalar into `numWindows = (255 + c) / c`
  signed digits in `[-(2^(c-1) - 1), 2^(c-1)]` with zero final carry (`s < 2^255`). Using point
  negation (`-y`, one field negation) halves bucket count and bucket-reduction work from `2^c - 1`
  to `2^(c-1)`.
- **Zero-allocation independent window digits**: `carryIntoWindow` computes each window's incoming
  carry in O(1) amortized time directly from `Limbs4`, allowing every window to execute
  independently without allocating a recoded digit matrix.
- **Mixed Jacobian+Affine bucket accumulation** (`madd-2007-bl`) + triangular bucket reduction.
- **Window-level parallelism** via Lean's built-in `Task.spawn` (zero external dependencies, D4).
-/

@[expose] public section

namespace Lurk.MSM

/-! ## Signed-digit window recoding over `Limbs4` -/

/-- Select limb `0..3` of a `Limbs4` value (returns `0` for indices `≥ 4`). -/
@[inline] def getLimb (s : Limbs4) : Nat → UInt64
  | 0 => s.l0
  | 1 => s.l1
  | 2 => s.l2
  | 3 => s.l3
  | _ => 0

/-- Extract the `c`-bit unsigned window `w` (bits `[w * c, (w + 1) * c)`) from `s : Limbs4`.
Requires `1 ≤ c ≤ 64`. -/
@[inline] def extractWindow (s : Limbs4) (c w : Nat) : Nat :=
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOff := bitPos % 64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let lo := getLimb s limbIdx >>> bitOff.toUInt64
  let raw :=
    if bitOff + c <= 64 then lo &&& mask
    else
      let hi := getLimb s (limbIdx + 1) <<< (64 - bitOff).toUInt64
      (lo ||| hi) &&& mask
  raw.toNat

/-- Incoming carry (`0` or `1`) into signed-digit window `w` of width `c` (`c ≥ 2`).
Amortized O(1): only recurses when the previous window equals `2^(c - 1)` (probability `2^(-c)`). -/
def carryIntoWindow (s : Limbs4) (c : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 =>
    let raw := extractWindow s c w
    let half := 1 <<< (c - 1)
    if raw > half then 1
    else if raw < half then 0
    else carryIntoWindow s c w

/-- Compute the signed digit `(isNeg, mag)` for window `w` of width `c` (`c ≥ 2`), where
`mag ∈ [0, 2^(c-1)]` and `digit = if isNeg then -(mag : Int) else (mag : Int)`. -/
@[inline] def signedWindowDigit (s : Limbs4) (c w : Nat) : Bool × Nat :=
  let raw := extractWindow s c w
  let carry := carryIntoWindow s c w
  let val := raw + carry
  let half := 1 <<< (c - 1)
  if val <= half then
    (false, val)
  else
    let full := 1 <<< c
    (true, full - val)

/-- Number of width-`c` signed windows covering any 255-bit scalar (`< 2^255`) with guaranteed
zero carry out of the top window (`numWindows * c ≥ 256`). -/
@[inline] def numWindows (c : Nat) : Nat :=
  (255 + c) / c

/-- Clamp a caller-supplied window width into the safe range `[2, 18]`. -/
@[inline] def clampWindowBits (c : Nat) : Nat :=
  if c < 2 then 2 else if c > 18 then 18 else c

/-- Heuristic window bit-width `c` for signed-bucket Pippenger on `n` points.
Balances `n` mixed additions against `2^(c - 1)` bucket reductions per window. -/
def optimalWindowBits (n : Nat) : Nat :=
  if n < 32 then 4
  else if n < 128 then 6
  else if n < 512 then 8
  else if n < 2048 then 10
  else if n < 8192 then 12
  else if n < 32768 then 13
  else if n < 131072 then 14
  else if n < 524288 then 15
  else 16

end Lurk.MSM

namespace Lurk.Pallas

open Lurk.MSM

/-- Naive reference MSM `∑ i, scalars[i] · bases[i]` (used as differential test oracle). -/
def msmNaive (bases : Array Affine) (scalars : Array VestaFp) : Jacobian := Id.run do
  let n := min bases.size scalars.size
  let mut acc := Jacobian.inf
  for i in [:n] do
    acc := acc.add (bases[i]!.scalarMul scalars[i]!)
  return acc

/-- Accumulate and reduce a single signed-bucket Pippenger window `w` of width `c` on Pallas. -/
def msmWindow (bases : Array Affine) (scalarLimbs : Array Limbs4) (n c w : Nat) : Jacobian :=
  Id.run do
    let numBuckets := 1 <<< (c - 1)
    let mut buckets : Array Jacobian := Array.replicate numBuckets Jacobian.inf
    for i in [:n] do
      let base := bases[i]!
      if !base.isInf then
        let (isNeg, mag) := signedWindowDigit scalarLimbs[i]! c w
        if mag != 0 then
          let idx := mag - 1
          let pt := if isNeg then base.neg else base
          let cur := buckets[idx]!
          buckets := buckets.set! idx (cur.addMixed pt)
    let mut running := Jacobian.inf
    let mut windowSum := Jacobian.inf
    for k in [:numBuckets] do
      let idx := numBuckets - 1 - k
      let bkt := buckets[idx]!
      if !bkt.isInf then
        running := running.add bkt
      if !running.isInf then
        windowSum := windowSum.add running
    return windowSum

/-- Combine window sums `windowSums[0 .. numWindows-1]` via Horner's rule (`2^c` doublings). -/
def combineWindows (windowSums : Array Jacobian) (c : Nat) : Jacobian := Id.run do
  let nw := windowSums.size
  if nw == 0 then return Jacobian.inf
  let mut acc := windowSums[nw - 1]!
  for k in [1:nw] do
    let w := nw - 1 - k
    for _ in [:c] do
      acc := acc.double
    acc := acc.add windowSums[w]!
  return acc

/-- Sequential signed-bucket Pippenger MSM on Pallas with explicit window width `c`. -/
def msmSeqWithWindow (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) : Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let scalarLimbs := scalars.extract 0 n |>.map (·.toLimbs4)
    let mut sums : Array Jacobian := Array.mkEmpty nw
    for w in [:nw] do
      sums := sums.push (msmWindow bases scalarLimbs n c w)
    return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Pallas with explicit window width `c`,
spawning one `Task` per independent scalar window via `Task.spawn`. -/
def msmWithWindow (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) : Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let scalarLimbs := scalars.extract 0 n |>.map (·.toLimbs4)
    let mut tasks : Array (Task Jacobian) := Array.mkEmpty nw
    for w in [:nw] do
      tasks := tasks.push (Task.spawn fun _ => msmWindow bases scalarLimbs n c w)
    let sums := tasks.map Task.get
    return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Pallas with automatic window-width selection.
Uses sequential execution for tiny inputs (`n < 64`) to avoid task-scheduling overhead. -/
def msm (bases : Array Affine) (scalars : Array VestaFp) : Jacobian :=
  let n := min bases.size scalars.size
  let c := optimalWindowBits n
  if n < 64 then msmSeqWithWindow c bases scalars
  else msmWithWindow c bases scalars

end Lurk.Pallas

namespace Lurk.Vesta

open Lurk.MSM

/-- Naive reference MSM `∑ i, scalars[i] · bases[i]` (used as differential test oracle). -/
def msmNaive (bases : Array Affine) (scalars : Array PallasFp) : Jacobian := Id.run do
  let n := min bases.size scalars.size
  let mut acc := Jacobian.inf
  for i in [:n] do
    acc := acc.add (bases[i]!.scalarMul scalars[i]!)
  return acc

/-- Accumulate and reduce a single signed-bucket Pippenger window `w` of width `c` on Vesta. -/
def msmWindow (bases : Array Affine) (scalarLimbs : Array Limbs4) (n c w : Nat) : Jacobian :=
  Id.run do
    let numBuckets := 1 <<< (c - 1)
    let mut buckets : Array Jacobian := Array.replicate numBuckets Jacobian.inf
    for i in [:n] do
      let base := bases[i]!
      if !base.isInf then
        let (isNeg, mag) := signedWindowDigit scalarLimbs[i]! c w
        if mag != 0 then
          let idx := mag - 1
          let pt := if isNeg then base.neg else base
          let cur := buckets[idx]!
          buckets := buckets.set! idx (cur.addMixed pt)
    let mut running := Jacobian.inf
    let mut windowSum := Jacobian.inf
    for k in [:numBuckets] do
      let idx := numBuckets - 1 - k
      let bkt := buckets[idx]!
      if !bkt.isInf then
        running := running.add bkt
      if !running.isInf then
        windowSum := windowSum.add running
    return windowSum

/-- Combine window sums `windowSums[0 .. numWindows-1]` via Horner's rule (`2^c` doublings). -/
def combineWindows (windowSums : Array Jacobian) (c : Nat) : Jacobian := Id.run do
  let nw := windowSums.size
  if nw == 0 then return Jacobian.inf
  let mut acc := windowSums[nw - 1]!
  for k in [1:nw] do
    let w := nw - 1 - k
    for _ in [:c] do
      acc := acc.double
    acc := acc.add windowSums[w]!
  return acc

/-- Sequential signed-bucket Pippenger MSM on Vesta with explicit window width `c`. -/
def msmSeqWithWindow (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) : Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let scalarLimbs := scalars.extract 0 n |>.map (·.toLimbs4)
    let mut sums : Array Jacobian := Array.mkEmpty nw
    for w in [:nw] do
      sums := sums.push (msmWindow bases scalarLimbs n c w)
    return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Vesta with explicit window width `c`,
spawning one `Task` per independent scalar window via `Task.spawn`. -/
def msmWithWindow (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) : Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let scalarLimbs := scalars.extract 0 n |>.map (·.toLimbs4)
    let mut tasks : Array (Task Jacobian) := Array.mkEmpty nw
    for w in [:nw] do
      tasks := tasks.push (Task.spawn fun _ => msmWindow bases scalarLimbs n c w)
    let sums := tasks.map Task.get
    return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Vesta with automatic window-width selection.
Uses sequential execution for tiny inputs (`n < 64`) to avoid task-scheduling overhead. -/
def msm (bases : Array Affine) (scalars : Array PallasFp) : Jacobian :=
  let n := min bases.size scalars.size
  let c := optimalWindowBits n
  if n < 64 then msmSeqWithWindow c bases scalars
  else msmWithWindow c bases scalars

end Lurk.Vesta
