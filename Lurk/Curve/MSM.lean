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
- **Zero-RC flat `ByteArray` chunks**: packs affine bases (`64 B/pt`, all-zero encoding `𝒪` since
  `(0, 0)` is not on `y² = x³ + 5`) and canonical `Limbs4` scalars (`32 B/scalar`) in parallel
  chunks of flat read-only `ByteArray`s read via `USize` `ByteArray.uget` (fused into single `movq`
  loads by Clang `-O3`), eliminating cross-thread atomic `LOCK XADD` RC contention and inner-loop
  `Limbs4` boxing.
- **Flat XYZZ buckets with in-place `Array.modify` (`ResetReuse`)**: each window maintains a
  thread-private array of 16-`UInt64` scalar-only `FlatXYZZ` buckets updated via `Array.modify`
  passing unboxed `UInt64` affine coordinates so Lean's `ResetReuse` mutates buckets in-place
  (`madd-2008-s`: 7M + 2S, `add-2008-s`: 12M + 2S, `dbl-2008-s-1`: 6M + 3S) with zero heap
  allocations per point in the inner loop.
- **Window-level parallelism** via Lean's built-in `Task.spawn` (zero external dependencies, D4).
-/

@[expose] public section

namespace Lurk.MSM

/-! ## Unboxed little-endian `ByteArray` packing & `USize` reading -/

/-- Append a `UInt64` in little-endian byte order to a `ByteArray`. -/
@[inline] def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  ba.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 56).toUInt8

/-- Append a `Limbs4` (32 bytes) in little-endian order to a `ByteArray`. -/
@[inline] def pushLimbs4LE (ba : ByteArray) (v : Limbs4) : ByteArray :=
  pushU64LE (pushU64LE (pushU64LE (pushU64LE ba v.l0) v.l1) v.l2) v.l3

theorem usize_add_toNat {off : USize} {k : Nat} (h : off.toNat + k < USize.size) :
    (off + USize.ofNat k).toNat = off.toNat + k := by
  have hkS : k < USize.size := by omega
  have h1 : (USize.ofNat k).toNat = k := USize.toNat_ofNat_of_lt hkS
  rw [USize.toNat_add, h1]
  exact Nat.mod_eq_of_lt (by simpa [USize.size] using h)

theorem usize_add_lt {off : USize} {k n : Nat}
    (hk : k < 8) (h1 : off.toNat + 8 ≤ n) (h2 : off.toNat + 8 < USize.size) :
    (off + USize.ofNat k).toNat < n := by
  rw [usize_add_toNat (by omega)]
  omega

/-- Read a little-endian `UInt64` at `USize` byte offset `off` with zero runtime bounds checks and
zero `Nat` arithmetic (Clang `-O3` fuses the 8 `lean_byte_array_uget` loads into a single `movq`). -/
@[inline] def ugetU64LE (ba : ByteArray) (off : USize)
    (h1 : off.toNat + 8 ≤ ba.size) (h2 : off.toNat + 8 < USize.size) : UInt64 :=
  let b0 := (ba.uget off (by omega)).toUInt64
  let b1 := (ba.uget (off + 1) (usize_add_lt (k := 1) (by omega) h1 h2)).toUInt64
  let b2 := (ba.uget (off + 2) (usize_add_lt (k := 2) (by omega) h1 h2)).toUInt64
  let b3 := (ba.uget (off + 3) (usize_add_lt (k := 3) (by omega) h1 h2)).toUInt64
  let b4 := (ba.uget (off + 4) (usize_add_lt (k := 4) (by omega) h1 h2)).toUInt64
  let b5 := (ba.uget (off + 5) (usize_add_lt (k := 5) (by omega) h1 h2)).toUInt64
  let b6 := (ba.uget (off + 6) (usize_add_lt (k := 6) (by omega) h1 h2)).toUInt64
  let b7 := (ba.uget (off + 7) (usize_add_lt (k := 7) (by omega) h1 h2)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

/-! ## Unboxed signed-digit window recoding -/

/-- Select limb `0..3` from 4 unboxed `UInt64` limbs (returns `0` for indices `≥ 4`). -/
@[inline] def selectLimb4 (s0 s1 s2 s3 : UInt64) : Nat → UInt64
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | _ => 0

/-- Extract the `c`-bit unsigned window at precomputed `(limbIdx, bitOff, mask)` from 4 unboxed
`UInt64` limbs. Requires `1 ≤ c ≤ 63` (since `(1 : UInt64) <<< 64` wraps modulo 64). -/
@[inline] def extractWindowPre (s0 s1 s2 s3 : UInt64)
    (limbIdx : Nat) (bitOff : UInt64) (spans : Bool) (hiShift : UInt64) (mask : UInt64) : UInt64 :=
  let lo := selectLimb4 s0 s1 s2 s3 limbIdx >>> bitOff
  if !spans then lo &&& mask
  else
    let hi := selectLimb4 s0 s1 s2 s3 (limbIdx + 1) <<< hiShift
    (lo ||| hi) &&& mask

/-- Extract the `c`-bit unsigned window `w` from 4 unboxed `UInt64` limbs.
Requires `1 ≤ c ≤ 63` (returns `0` if `c == 0` or `c > 63`, since `(1 : UInt64) <<< 64` wraps
modulo 64). -/
@[inline] def extractWindow4 (s0 s1 s2 s3 : UInt64) (c w : Nat) : UInt64 :=
  if c == 0 || c > 63 then 0
  else
    let bitPos := w * c
    let limbIdx := bitPos / 64
    let bitOff := bitPos % 64
    let mask : UInt64 := (1 <<< c.toUInt64) - 1
    let lo := selectLimb4 s0 s1 s2 s3 limbIdx >>> bitOff.toUInt64
    if bitOff + c <= 64 then lo &&& mask
    else
      let hi := selectLimb4 s0 s1 s2 s3 (limbIdx + 1) <<< (64 - bitOff).toUInt64
      (lo ||| hi) &&& mask

/-- Incoming carry (`0` or `1`) into signed-digit window `w` of width `c` (`2 ≤ c ≤ 63`) from 4
unboxed `UInt64` limbs. Amortized O(1): only recurses when the previous window equals `2^(c - 1)`. -/
def carryIntoWindow4 (s0 s1 s2 s3 : UInt64) (c : Nat) (half : UInt64) : Nat → UInt64
  | 0 => 0
  | w + 1 =>
    let raw := extractWindow4 s0 s1 s2 s3 c w
    if raw > half then 1
    else if raw < half then 0
    else carryIntoWindow4 s0 s1 s2 s3 c half w

/-- Extract the `c`-bit unsigned window `w` (bits `[w * c, (w + 1) * c)`) from `s : Limbs4`.
Requires `1 ≤ c ≤ 63` (returns `0` if `c == 0` or `c > 63`, since `(1 : UInt64) <<< 64` wraps
modulo 64). -/
@[inline] def extractWindow (s : Limbs4) (c w : Nat) : Nat :=
  (extractWindow4 s.l0 s.l1 s.l2 s.l3 c w).toNat

/-- Incoming carry (`0` or `1`) into signed-digit window `w` of width `c` (`c ≥ 2`). -/
@[inline] def carryIntoWindow (s : Limbs4) (c w : Nat) : Nat :=
  (carryIntoWindow4 s.l0 s.l1 s.l2 s.l3 c (1 <<< (c - 1).toUInt64) w).toNat

/-- Compute the signed digit `(isNeg, mag)` for window `w` of width `c` (`c ≥ 2`), where
`mag ∈ [0, 2^(c-1)]` and `digit = if isNeg then -(mag : Int) else (mag : Int)`. -/
@[inline] def signedWindowDigit (s : Limbs4) (c w : Nat) : Bool × Nat :=
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let raw := extractWindow4 s.l0 s.l1 s.l2 s.l3 c w
  let carry := carryIntoWindow4 s.l0 s.l1 s.l2 s.l3 c half w
  let val := raw + carry
  if val <= half then (false, val.toNat)
  else (true, (full - val).toNat)

/-- Number of width-`c` signed windows covering any 255-bit scalar (`< 2^255`) with guaranteed
zero carry out of the top window (`numWindows * c ≥ 256`). -/
@[inline] def numWindows (c : Nat) : Nat :=
  (255 + c) / c

/-- Clamp a caller-supplied window width into the safe range `[2, 18]`. -/
@[inline] def clampWindowBits (c : Nat) : Nat :=
  if c < 2 then 2 else if c > 18 then 18 else c

/-- Heuristic window bit-width `c` for signed-bucket Pippenger on `n` points.
Balances `n` mixed additions against `2^(c - 1)` bucket reductions per window while keeping
per-thread XYZZ bucket tables L2-cache-friendly on modern CPUs. -/
def optimalWindowBits (n : Nat) : Nat :=
  if n < 32 then 4
  else if n < 128 then 6
  else if n < 512 then 8
  else if n < 2048 then 10
  else if n < 32768 then 12
  else if n < 131072 then 13
  else if n < 524288 then 14
  else 15

/-- A packed read-only chunk of `len` affine bases (`len * 64` bytes) and `len` canonical
`Limbs4` scalars (`len * 32` bytes). -/
structure PackedChunk where
  baseBytes : ByteArray
  scalarBytes : ByteArray
  len : Nat

/-- A packed read-only chunk of `len` canonical `Limbs4` scalars (`len * 32` bytes) referencing
pre-packed bases starting at point index `baseStart`. -/
structure ScalarChunk where
  scalarBytes : ByteArray
  baseStart : Nat
  len : Nat

end Lurk.MSM

/-! ## Pallas Flat XYZZ Buckets & Parallel Pippenger MSM -/

namespace Lurk.Pallas

open Lurk.MSM

/-- Flat 16-`UInt64` XYZZ projective point `(X, Y, ZZ, ZZZ)` on Pallas representing
`(X / ZZ, Y / ZZZ)` with `ZZ = Z²`, `ZZZ = Z³` (infinity when `ZZ = 0`). Compiles to a single
136-byte scalar-only heap block (0 object fields) so `Array.modify` mutates buckets in-place via
Lean's `ResetReuse` with zero inner-loop heap allocations. -/
structure FlatXYZZ where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  y0 : UInt64
  y1 : UInt64
  y2 : UInt64
  y3 : UInt64
  zz0 : UInt64
  zz1 : UInt64
  zz2 : UInt64
  zz3 : UInt64
  zzz0 : UInt64
  zzz1 : UInt64
  zzz2 : UInt64
  zzz3 : UInt64

namespace FlatXYZZ

@[inline] def inf : FlatXYZZ :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Inhabited FlatXYZZ := ⟨inf⟩

@[inline] def isInf (p : FlatXYZZ) : Bool :=
  (p.zz0 ||| p.zz1 ||| p.zz2 ||| p.zz3) == 0

@[inline] def fAdd (a b : Limbs4) : Limbs4 := Limbs4.addMod Pasta.pLimbs a b
@[inline] def fSub (a b : Limbs4) : Limbs4 := Limbs4.subMod Pasta.pLimbs a b
@[inline] def fMul (a b : Limbs4) : Limbs4 := Limbs4.montMul Pasta.pLimbs Pasta.pNegInv a b
@[inline] def fSqr (a : Limbs4) : Limbs4 := Limbs4.montSqr Pasta.pLimbs Pasta.pNegInv a
@[inline] def fDbl (a : Limbs4) : Limbs4 := Limbs4.addMod Pasta.pLimbs a a
@[inline] def fIsZero (a : Limbs4) : Bool := (a.l0 ||| a.l1 ||| a.l2 ||| a.l3) == 0

/-- `a = 0` XYZZ doubling (`dbl-2008-s-1`, 6M + 3S). Rare edge case when `P = Q` in a bucket. -/
def double : FlatXYZZ → FlatXYZZ
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩ =>
    if (zz0 ||| zz1 ||| zz2 ||| zz3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0 then inf
    else
      let x1L : Limbs4 := ⟨x0, x1, x2, x3⟩
      let y1L : Limbs4 := ⟨y0, y1, y2, y3⟩
      let zz1L : Limbs4 := ⟨zz0, zz1, zz2, zz3⟩
      let zzz1L : Limbs4 := ⟨zzz0, zzz1, zzz2, zzz3⟩
      let u := fDbl y1L
      let v := fSqr u
      let w := fMul u v
      let s := fMul x1L v
      let xSq := fSqr x1L
      let m := fAdd (fDbl xSq) xSq
      let x3L := fSub (fSqr m) (fDbl s)
      let y3L := fSub (fMul m (fSub s x3L)) (fMul w y1L)
      let zz3L := fMul v zz1L
      let zzz3L := fMul w zzz1L
      ⟨x3L.l0, x3L.l1, x3L.l2, x3L.l3,
       y3L.l0, y3L.l1, y3L.l2, y3L.l3,
       zz3L.l0, zz3L.l1, zz3L.l2, zz3L.l3,
       zzz3L.l0, zzz3L.l1, zzz3L.l2, zzz3L.l3⟩

/-- Fast mixed XYZZ + finite Affine addition (`madd-2008-s`, 7M + 2S) taking unboxed `UInt64`
coordinates and `isNeg` flag so the caller allocates zero `Limbs4` boxes. Destructures `p` for
in-place `ResetReuse` when called via `Array.modify`. -/
def addMixed (p : FlatXYZZ)
    (qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 : UInt64) (isNeg : Bool) : FlatXYZZ :=
  let qyRaw : Limbs4 := ⟨qy0, qy1, qy2, qy3⟩
  let qy : Limbs4 := if isNeg then Limbs4.negMod Pasta.pLimbs qyRaw else qyRaw
  match p with
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩ =>
    if (zz0 ||| zz1 ||| zz2 ||| zz3) == 0 then
      let one := Pasta.pRMod
      ⟨qx0, qx1, qx2, qx3,
       qy.l0, qy.l1, qy.l2, qy.l3,
       one.l0, one.l1, one.l2, one.l3,
       one.l0, one.l1, one.l2, one.l3⟩
    else
      let qx : Limbs4 := ⟨qx0, qx1, qx2, qx3⟩
      let x1L : Limbs4 := ⟨x0, x1, x2, x3⟩
      let y1L : Limbs4 := ⟨y0, y1, y2, y3⟩
      let zz1L : Limbs4 := ⟨zz0, zz1, zz2, zz3⟩
      let zzz1L : Limbs4 := ⟨zzz0, zzz1, zzz2, zzz3⟩
      let u2 := fMul qx zz1L
      let s2 := fMul qy zzz1L
      let pL := fSub u2 x1L
      let rL := fSub s2 y1L
      if fIsZero pL then
        if fIsZero rL then
          double ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩
        else inf
      else
        let pp := fSqr pL
        let ppp := fMul pL pp
        let qL := fMul x1L pp
        let x3L := fSub (fSub (fSqr rL) ppp) (fDbl qL)
        let y3L := fSub (fMul rL (fSub qL x3L)) (fMul y1L ppp)
        let zz3L := fMul zz1L pp
        let zzz3L := fMul zzz1L ppp
        ⟨x3L.l0, x3L.l1, x3L.l2, x3L.l3,
         y3L.l0, y3L.l1, y3L.l2, y3L.l3,
         zz3L.l0, zz3L.l1, zz3L.l2, zz3L.l3,
         zzz3L.l0, zzz3L.l1, zzz3L.l2, zzz3L.l3⟩

set_option maxRecDepth 8000 in
/-- Fast XYZZ + XYZZ addition (`add-2008-s`, 12M + 2S) for bucket reduction.
Destructures `p` for in-place `ResetReuse`. -/
def add (p q : FlatXYZZ) : FlatXYZZ :=
  if q.isInf then p
  else
    match p with
    | ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩ =>
      if (zz0 ||| zz1 ||| zz2 ||| zz3) == 0 then q
      else
        let x1L : Limbs4 := ⟨x0, x1, x2, x3⟩
        let y1L : Limbs4 := ⟨y0, y1, y2, y3⟩
        let zz1L : Limbs4 := ⟨zz0, zz1, zz2, zz3⟩
        let zzz1L : Limbs4 := ⟨zzz0, zzz1, zzz2, zzz3⟩
        let x2L : Limbs4 := ⟨q.x0, q.x1, q.x2, q.x3⟩
        let y2L : Limbs4 := ⟨q.y0, q.y1, q.y2, q.y3⟩
        let zz2L : Limbs4 := ⟨q.zz0, q.zz1, q.zz2, q.zz3⟩
        let zzz2L : Limbs4 := ⟨q.zzz0, q.zzz1, q.zzz2, q.zzz3⟩
        let u1 := fMul x1L zz2L
        let u2 := fMul x2L zz1L
        let s1 := fMul y1L zzz2L
        let s2 := fMul y2L zzz1L
        let pL := fSub u2 u1
        let rL := fSub s2 s1
        if fIsZero pL then
          if fIsZero rL then
            double ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩
          else inf
        else
          let pp := fSqr pL
          let ppp := fMul pL pp
          let qL := fMul u1 pp
          let x3L := fSub (fSub (fSqr rL) ppp) (fDbl qL)
          let y3L := fSub (fMul rL (fSub qL x3L)) (fMul s1 ppp)
          let zz3L := fMul (fMul zz1L zz2L) pp
          let zzz3L := fMul (fMul zzz1L zzz2L) ppp
          ⟨x3L.l0, x3L.l1, x3L.l2, x3L.l3,
           y3L.l0, y3L.l1, y3L.l2, y3L.l3,
           zz3L.l0, zz3L.l1, zz3L.l2, zz3L.l3,
           zzz3L.l0, zzz3L.l1, zzz3L.l2, zzz3L.l3⟩

/-- Convert a `FlatXYZZ` point `(X, Y, ZZ, ZZZ)` to canonical `Pallas.Jacobian` `(X·ZZ², Y·ZZZ², ZZZ)`
once per window (zero field inversions). -/
def toJacobian (p : FlatXYZZ) : Jacobian :=
  if p.isInf then Jacobian.inf
  else
    let xL : Limbs4 := ⟨p.x0, p.x1, p.x2, p.x3⟩
    let yL : Limbs4 := ⟨p.y0, p.y1, p.y2, p.y3⟩
    let zzL : Limbs4 := ⟨p.zz0, p.zz1, p.zz2, p.zz3⟩
    let zzzL : Limbs4 := ⟨p.zzz0, p.zzz1, p.zzz2, p.zzz3⟩
    let zz2 := fSqr zzL
    let zzz2 := fSqr zzzL
    let xJ := fMul xL zz2
    let yJ := fMul yL zzz2
    let xFp : PallasFp :=
      if h : Limbs4.lt xJ Pasta.pLimbs then ⟨xJ, Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff xJ Pasta.pLimbs).mp h⟩
      else PallasFp.ofNat xJ.toNat
    let yFp : PallasFp :=
      if h : Limbs4.lt yJ Pasta.pLimbs then ⟨yJ, Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff yJ Pasta.pLimbs).mp h⟩
      else PallasFp.ofNat yJ.toNat
    let zFp : PallasFp :=
      if h : Limbs4.lt zzzL Pasta.pLimbs then ⟨zzzL, Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff zzzL Pasta.pLimbs).mp h⟩
      else PallasFp.ofNat zzzL.toNat
    Jacobian.mkFp xFp yFp zFp

end FlatXYZZ

/-- Pack range `[lo, hi)` of Pallas affine bases and `VestaFp` scalars into a `PackedChunk`. -/
def packChunk (bases : Array Affine) (scalars : Array VestaFp) (lo hi : Nat) : PackedChunk :=
  Id.run do
    let len := hi - lo
    let mut bBa := ByteArray.emptyWithCapacity (len * 64)
    let mut sBa := ByteArray.emptyWithCapacity (len * 32)
    for idx in [lo:hi] do
      let p := bases[idx]!
      if p.isInf then
        bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
      else
        bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
      sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
    return ⟨bBa, sBa, len⟩

/-- Pack `n` Pallas bases and scalars into `numChunks` parallel chunks (when `n ≥ 2048`) to
amortize packing overhead across cores and enable sub-window task splitting. -/
def packChunksPar (bases : Array Affine) (scalars : Array VestaFp) (n : Nat)
    (numChunks : Nat := 16) : Array PackedChunk :=
  if n < 2048 then
    #[packChunk bases scalars 0 n]
  else
    Id.run do
      let kMax := min numChunks n
      let step := (n + kMax - 1) / kMax
      let mut tasks : Array (Task PackedChunk) := Array.mkEmpty kMax
      for k in [:kMax] do
        let lo := k * step
        if lo < n then
          let hi := min (lo + step) n
          tasks := tasks.push (Task.spawn fun _ => packChunk bases scalars lo hi)
      return tasks.map Task.get

/-- Naive reference MSM `∑ i, scalars[i] · bases[i]` (used as differential test oracle). -/
def msmNaive (bases : Array Affine) (scalars : Array VestaFp) : Jacobian := Id.run do
  let n := min bases.size scalars.size
  let mut acc := Jacobian.inf
  for i in [:n] do
    acc := acc.add (bases[i]!.scalarMul scalars[i]!)
  return acc

/-- Accumulate a single `PackedChunk` into `buckets` for window `w` of width `c` with zero heap
allocations per point (`USize` `ByteArray.uget` + unboxed `UInt64` `FlatXYZZ.addMixed`). -/
def accumChunkPallas (buckets : Array FlatXYZZ) (chunk : PackedChunk)
    (c w limbIdx : Nat) (bitOff : UInt64) (spans : Bool) (hiShift mask half full : UInt64) :
    Array FlatXYZZ := Id.run do
  let baseBytes := chunk.baseBytes
  let scalarBytes := chunk.scalarBytes
  let len := chunk.len
  let mut bkts := buckets
  if hBound : len * 64 ≤ baseBytes.size ∧ len * 32 ≤ scalarBytes.size ∧
      len * 64 < USize.size then
    for hi : i in [:len] do
      let hiLt : i < len := hi.2.1
      let sOffN := i * 32
      let bOffN := i * 64
      have hsUS : sOffN + 32 < USize.size := by omega
      have hbUS : bOffN + 64 < USize.size := by omega
      let sOff : USize := USize.ofNat sOffN
      have hsOff : sOff.toNat = sOffN := USize.toNat_ofNat_of_lt (by omega)
      have hsOff8 : (sOff + 8).toNat = sOffN + 8 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 8) (by omega)
      have hsOff16 : (sOff + 16).toNat = sOffN + 16 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 16) (by omega)
      have hsOff24 : (sOff + 24).toNat = sOffN + 24 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 24) (by omega)
      let s0 := ugetU64LE scalarBytes sOff (by omega) (by omega)
      let s1 := ugetU64LE scalarBytes (sOff + 8) (by omega) (by omega)
      let s2 := ugetU64LE scalarBytes (sOff + 16) (by omega) (by omega)
      let s3 := ugetU64LE scalarBytes (sOff + 24) (by omega) (by omega)
      let raw := extractWindowPre s0 s1 s2 s3 limbIdx bitOff spans hiShift mask
      let carry := carryIntoWindow4 s0 s1 s2 s3 c half w
      let val := raw + carry
      let isNeg := val > half
      let mag := if isNeg then full - val else val
      if mag != 0 then
        let bOff : USize := USize.ofNat bOffN
        have hbOff : bOff.toNat = bOffN := USize.toNat_ofNat_of_lt (by omega)
        have hbOff8 : (bOff + 8).toNat = bOffN + 8 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 8) (by omega)
        have hbOff16 : (bOff + 16).toNat = bOffN + 16 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 16) (by omega)
        have hbOff24 : (bOff + 24).toNat = bOffN + 24 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 24) (by omega)
        have hbOff32 : (bOff + 32).toNat = bOffN + 32 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 32) (by omega)
        have hbOff40 : (bOff + 40).toNat = bOffN + 40 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 40) (by omega)
        have hbOff48 : (bOff + 48).toNat = bOffN + 48 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 48) (by omega)
        have hbOff56 : (bOff + 56).toNat = bOffN + 56 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 56) (by omega)
        let qx0 := ugetU64LE baseBytes bOff (by omega) (by omega)
        let qx1 := ugetU64LE baseBytes (bOff + 8) (by omega) (by omega)
        let qx2 := ugetU64LE baseBytes (bOff + 16) (by omega) (by omega)
        let qx3 := ugetU64LE baseBytes (bOff + 24) (by omega) (by omega)
        let qy0 := ugetU64LE baseBytes (bOff + 32) (by omega) (by omega)
        let qy1 := ugetU64LE baseBytes (bOff + 40) (by omega) (by omega)
        let qy2 := ugetU64LE baseBytes (bOff + 48) (by omega) (by omega)
        let qy3 := ugetU64LE baseBytes (bOff + 56) (by omega) (by omega)
        if (qx0 ||| qx1 ||| qx2 ||| qx3 ||| qy0 ||| qy1 ||| qy2 ||| qy3) != 0 then
          let idx := (mag - 1).toNat
          bkts := bkts.modify idx fun cur =>
            cur.addMixed qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 isNeg
  return bkts

/-- Accumulate and reduce a single signed-bucket Pippenger window `w` of width `c` on Pallas
over packed read-only chunks using in-place `FlatXYZZ` buckets via `Array.modify`. -/
def msmWindowChunks (chunks : Array PackedChunk) (c w : Nat) : Jacobian := Id.run do
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
  for chunk in chunks do
    buckets := accumChunkPallas buckets chunk c w limbIdx bitOff spans hiShift mask half full
  let mut running := FlatXYZZ.inf
  let mut windowSum := FlatXYZZ.inf
  for k in [:numBuckets] do
    let idx := numBuckets - 1 - k
    let bkt := buckets[idx]!
    if !bkt.isInf then
      running := running.add bkt
    if !running.isInf then
      windowSum := windowSum.add running
  return windowSum.toJacobian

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

/-- Sequential signed-bucket Pippenger MSM on Pallas with explicit window width `c`.
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`
(or use `msmSeqWithWindowChecked` to reject trailing scalars, AUD-21). -/
def msmSeqWithWindow (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) : Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let chunks := #[packChunk bases scalars 0 n]
    let mut sums : Array Jacobian := Array.mkEmpty nw
    for w in [:nw] do
      sums := sums.push (msmWindowChunks chunks c w)
    return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Pallas with explicit window width `c` and `splits`
point-range sub-tasks per window (each sub-task processes a disjoint slice of packed chunks).
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`. -/
def msmWithWindowSplits (c splits : Nat) (bases : Array Affine) (scalars : Array VestaFp) :
    Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let s := if splits ≤ 1 || n < 2048 then 1 else splits
    let numChunks := max 16 s
    let chunks := packChunksPar bases scalars n numChunks
    if s == 1 then
      let mut tasks : Array (Task Jacobian) := Array.mkEmpty nw
      for w in [:nw] do
        tasks := tasks.push (Task.spawn fun _ => msmWindowChunks chunks c w)
      let sums := tasks.map Task.get
      return combineWindows sums c
    else
      let nc := chunks.size
      let mut tasks : Array (Task Jacobian) := Array.mkEmpty (nw * s)
      for w in [:nw] do
        for j in [:s] do
          let lo := j * nc / s
          let hi := (j + 1) * nc / s
          if lo < hi then
            let sub := chunks.extract lo hi
            tasks := tasks.push (Task.spawn fun _ => msmWindowChunks sub c w)
      let partials := tasks.map Task.get
      let mut sums : Array Jacobian := Array.mkEmpty nw
      let mut idx := 0
      for _ in [:nw] do
        let mut acc := Jacobian.inf
        for j in [:s] do
          let lo := j * nc / s
          let hi := (j + 1) * nc / s
          if lo < hi then
            acc := acc.add partials[idx]!
            idx := idx + 1
        sums := sums.push acc
      return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Pallas with explicit window width `c`,
spawning independent tasks per window (and sub-window slices for large `n`) via `Task.spawn`.
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`
(or use `msmWithWindowChecked`, AUD-21). -/
def msmWithWindow (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) : Jacobian :=
  let n := min bases.size scalars.size
  let splits := if n >= 32768 then 3 else 1
  msmWithWindowSplits c splits bases scalars

/-- Parallel signed-bucket Pippenger MSM on Pallas with automatic window-width selection.
Uses sequential execution for tiny inputs (`n < 64`) to avoid task-scheduling overhead.
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`
(or use `msmChecked` to reject silent truncation, AUD-21). -/
def msm (bases : Array Affine) (scalars : Array VestaFp) : Jacobian :=
  let n := min bases.size scalars.size
  let c := optimalWindowBits n
  if n < 64 then msmSeqWithWindow c bases scalars
  else msmWithWindow c bases scalars

/-- Checked sequential signed-bucket Pippenger MSM on Pallas rejecting `scalars.size > bases.size`
instead of silently truncating trailing scalars (AUD-21). -/
def msmSeqWithWindowChecked (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) :
    Except String Jacobian := do
  if scalars.size > bases.size then
    throw s!"Pallas.msmSeqWithWindowChecked: scalar count ({scalars.size}) exceeds base count ({bases.size})"
  pure (msmSeqWithWindow c bases scalars)

/-- Checked parallel signed-bucket Pippenger MSM on Pallas with explicit window width `c`,
rejecting `scalars.size > bases.size` (AUD-21). -/
def msmWithWindowChecked (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) :
    Except String Jacobian := do
  if scalars.size > bases.size then
    throw s!"Pallas.msmWithWindowChecked: scalar count ({scalars.size}) exceeds base count ({bases.size})"
  pure (msmWithWindow c bases scalars)

/-- Checked parallel signed-bucket Pippenger MSM on Pallas rejecting `scalars.size > bases.size`
instead of silently truncating trailing scalars (AUD-21). -/
def msmChecked (bases : Array Affine) (scalars : Array VestaFp) : Except String Jacobian := do
  if scalars.size > bases.size then
    throw s!"Pallas.msmChecked: scalar count ({scalars.size}) exceeds base count ({bases.size})"
  pure (msm bases scalars)

/-- Pack an array of Pallas affine bases into a contiguous `64 * bases.size`-byte `ByteArray`
(little-endian Montgomery limbs `(x, y)`, with `(0, 0)` encoding infinity) for reuse across
Pedersen commitments (`msmPrepacked`). -/
def packBases (bases : Array Affine) : ByteArray := Id.run do
  let n := bases.size
  let mut bBa := ByteArray.emptyWithCapacity (n * 64)
  for p in bases do
    if p.isInf then
      bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
    else
      bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
  return bBa

/-- Pack range `[lo, hi)` of `VestaFp` scalars into a `ScalarChunk` referencing pre-packed bases. -/
def packScalarsChunk (scalars : Array VestaFp) (lo hi : Nat) : ScalarChunk := Id.run do
  let len := hi - lo
  let mut sBa := ByteArray.emptyWithCapacity (len * 32)
  for idx in [lo:hi] do
    sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
  return ⟨sBa, lo, len⟩

/-- Pack `n` `VestaFp` scalars into `numChunks` parallel `ScalarChunk`s (when `n ≥ 2048`). -/
def packScalarsPar (scalars : Array VestaFp) (n : Nat) (numChunks : Nat := 16) :
    Array ScalarChunk :=
  if n < 2048 then
    #[packScalarsChunk scalars 0 n]
  else
    Id.run do
      let kMax := min numChunks n
      let step := (n + kMax - 1) / kMax
      let mut tasks : Array (Task ScalarChunk) := Array.mkEmpty kMax
      for k in [:kMax] do
        let lo := k * step
        if lo < n then
          let hi := min (lo + step) n
          tasks := tasks.push (Task.spawn fun _ => packScalarsChunk scalars lo hi)
      return tasks.map Task.get

/-- Accumulate a single `ScalarChunk` against a shared pre-packed Pallas `baseBytes` buffer. -/
def accumPrepackedChunkPallas (buckets : Array FlatXYZZ) (baseBytes : ByteArray)
    (chunk : ScalarChunk) (c w limbIdx : Nat) (bitOff : UInt64) (spans : Bool)
    (hiShift mask half full : UInt64) : Array FlatXYZZ := Id.run do
  let scalarBytes := chunk.scalarBytes
  let baseStart := chunk.baseStart
  let len := chunk.len
  let mut bkts := buckets
  if hBound : (baseStart + len) * 64 ≤ baseBytes.size ∧ len * 32 ≤ scalarBytes.size ∧
      (baseStart + len) * 64 < USize.size then
    for hi : i in [:len] do
      let hiLt : i < len := hi.2.1
      let sOffN := i * 32
      let bOffN := (baseStart + i) * 64
      have hsUS : sOffN + 32 < USize.size := by omega
      have hbUS : bOffN + 64 < USize.size := by omega
      let sOff : USize := USize.ofNat sOffN
      have hsOff : sOff.toNat = sOffN := USize.toNat_ofNat_of_lt (by omega)
      have hsOff8 : (sOff + 8).toNat = sOffN + 8 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 8) (by omega)
      have hsOff16 : (sOff + 16).toNat = sOffN + 16 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 16) (by omega)
      have hsOff24 : (sOff + 24).toNat = sOffN + 24 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 24) (by omega)
      let s0 := ugetU64LE scalarBytes sOff (by omega) (by omega)
      let s1 := ugetU64LE scalarBytes (sOff + 8) (by omega) (by omega)
      let s2 := ugetU64LE scalarBytes (sOff + 16) (by omega) (by omega)
      let s3 := ugetU64LE scalarBytes (sOff + 24) (by omega) (by omega)
      let raw := extractWindowPre s0 s1 s2 s3 limbIdx bitOff spans hiShift mask
      let carry := carryIntoWindow4 s0 s1 s2 s3 c half w
      let val := raw + carry
      let isNeg := val > half
      let mag := if isNeg then full - val else val
      if mag != 0 then
        let bOff : USize := USize.ofNat bOffN
        have hbOff : bOff.toNat = bOffN := USize.toNat_ofNat_of_lt (by omega)
        have hbOff8 : (bOff + 8).toNat = bOffN + 8 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 8) (by omega)
        have hbOff16 : (bOff + 16).toNat = bOffN + 16 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 16) (by omega)
        have hbOff24 : (bOff + 24).toNat = bOffN + 24 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 24) (by omega)
        have hbOff32 : (bOff + 32).toNat = bOffN + 32 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 32) (by omega)
        have hbOff40 : (bOff + 40).toNat = bOffN + 40 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 40) (by omega)
        have hbOff48 : (bOff + 48).toNat = bOffN + 48 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 48) (by omega)
        have hbOff56 : (bOff + 56).toNat = bOffN + 56 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 56) (by omega)
        let qx0 := ugetU64LE baseBytes bOff (by omega) (by omega)
        let qx1 := ugetU64LE baseBytes (bOff + 8) (by omega) (by omega)
        let qx2 := ugetU64LE baseBytes (bOff + 16) (by omega) (by omega)
        let qx3 := ugetU64LE baseBytes (bOff + 24) (by omega) (by omega)
        let qy0 := ugetU64LE baseBytes (bOff + 32) (by omega) (by omega)
        let qy1 := ugetU64LE baseBytes (bOff + 40) (by omega) (by omega)
        let qy2 := ugetU64LE baseBytes (bOff + 48) (by omega) (by omega)
        let qy3 := ugetU64LE baseBytes (bOff + 56) (by omega) (by omega)
        if (qx0 ||| qx1 ||| qx2 ||| qx3 ||| qy0 ||| qy1 ||| qy2 ||| qy3) != 0 then
          let idx := (mag - 1).toNat
          bkts := bkts.modify idx fun cur =>
            cur.addMixed qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 isNeg
  return bkts

/-- Accumulate and reduce a single window `w` over pre-packed Pallas bases and scalar chunks. -/
def msmWindowPrepacked (baseBytes : ByteArray) (chunks : Array ScalarChunk) (c w : Nat) :
    Jacobian := Id.run do
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
  for chunk in chunks do
    buckets := accumPrepackedChunkPallas buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
  let mut running := FlatXYZZ.inf
  let mut windowSum := FlatXYZZ.inf
  for k in [:numBuckets] do
    let idx := numBuckets - 1 - k
    let bkt := buckets[idx]!
    if !bkt.isInf then
      running := running.add bkt
    if !running.isInf then
      windowSum := windowSum.add running
  return windowSum.toJacobian

/-- Parallel signed-bucket Pippenger MSM on Pallas using pre-packed `baseBytes` (skipping base
re-packing on every Pedersen commitment). Processes `min (baseBytes.size / 64) scalars.size` pairs;
callers must ensure `baseBytes.size % 64 == 0` and `scalars.size ≤ baseBytes.size / 64` (or use
`msmPrepackedChecked`, AUD-21). -/
def msmPrepacked (baseBytes : ByteArray) (scalars : Array VestaFp) : Jacobian := Id.run do
  let n := min (baseBytes.size / 64) scalars.size
  if n == 0 then return Jacobian.inf
  let c := clampWindowBits (optimalWindowBits n)
  let nw := numWindows c
  if n < 64 then
    let chunks := #[packScalarsChunk scalars 0 n]
    let mut sums : Array Jacobian := Array.mkEmpty nw
    for w in [:nw] do
      sums := sums.push (msmWindowPrepacked baseBytes chunks c w)
    return combineWindows sums c
  let s := if n >= 32768 then 3 else 1
  let numChunks := max 16 s
  let chunks := packScalarsPar scalars n numChunks
  if s == 1 then
    let mut tasks : Array (Task Jacobian) := Array.mkEmpty nw
    for w in [:nw] do
      tasks := tasks.push (Task.spawn fun _ => msmWindowPrepacked baseBytes chunks c w)
    let sums := tasks.map Task.get
    return combineWindows sums c
  else
    let nc := chunks.size
    let mut tasks : Array (Task Jacobian) := Array.mkEmpty (nw * s)
    for w in [:nw] do
      for j in [:s] do
        let lo := j * nc / s
        let hi := (j + 1) * nc / s
        if lo < hi then
          let sub := chunks.extract lo hi
          tasks := tasks.push (Task.spawn fun _ => msmWindowPrepacked baseBytes sub c w)
    let partials := tasks.map Task.get
    let mut sums : Array Jacobian := Array.mkEmpty nw
    let mut idx := 0
    for _ in [:nw] do
      let mut acc := Jacobian.inf
      for j in [:s] do
        let lo := j * nc / s
        let hi := (j + 1) * nc / s
        if lo < hi then
          acc := acc.add partials[idx]!
          idx := idx + 1
      sums := sums.push acc
    return combineWindows sums c

/-- Checked pre-packed Pippenger MSM on Pallas rejecting malformed `baseBytes` (not a multiple of
64 bytes) or `scalars.size > baseBytes.size / 64` instead of silently truncating (AUD-21). -/
def msmPrepackedChecked (baseBytes : ByteArray) (scalars : Array VestaFp) :
    Except String Jacobian := do
  if baseBytes.size % 64 != 0 then
    throw s!"Pallas.msmPrepackedChecked: packed base byte length ({baseBytes.size}) is not a multiple of 64"
  let numBases := baseBytes.size / 64
  if scalars.size > numBases then
    throw s!"Pallas.msmPrepackedChecked: scalar count ({scalars.size}) exceeds pre-packed base count ({numBases})"
  pure (msmPrepacked baseBytes scalars)

end Lurk.Pallas

/-! ## Vesta Flat XYZZ Buckets & Parallel Pippenger MSM -/

namespace Lurk.Vesta

open Lurk.MSM

/-- Flat 16-`UInt64` XYZZ projective point `(X, Y, ZZ, ZZZ)` on Vesta representing
`(X / ZZ, Y / ZZZ)` with `ZZ = Z²`, `ZZZ = Z³` (infinity when `ZZ = 0`). -/
structure FlatXYZZ where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  y0 : UInt64
  y1 : UInt64
  y2 : UInt64
  y3 : UInt64
  zz0 : UInt64
  zz1 : UInt64
  zz2 : UInt64
  zz3 : UInt64
  zzz0 : UInt64
  zzz1 : UInt64
  zzz2 : UInt64
  zzz3 : UInt64

namespace FlatXYZZ

@[inline] def inf : FlatXYZZ :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Inhabited FlatXYZZ := ⟨inf⟩

@[inline] def isInf (p : FlatXYZZ) : Bool :=
  (p.zz0 ||| p.zz1 ||| p.zz2 ||| p.zz3) == 0

@[inline] def fAdd (a b : Limbs4) : Limbs4 := Limbs4.addMod Pasta.qLimbs a b
@[inline] def fSub (a b : Limbs4) : Limbs4 := Limbs4.subMod Pasta.qLimbs a b
@[inline] def fMul (a b : Limbs4) : Limbs4 := Limbs4.montMul Pasta.qLimbs Pasta.qNegInv a b
@[inline] def fSqr (a : Limbs4) : Limbs4 := Limbs4.montSqr Pasta.qLimbs Pasta.qNegInv a
@[inline] def fDbl (a : Limbs4) : Limbs4 := Limbs4.addMod Pasta.qLimbs a a
@[inline] def fIsZero (a : Limbs4) : Bool := (a.l0 ||| a.l1 ||| a.l2 ||| a.l3) == 0

/-- `a = 0` XYZZ doubling (`dbl-2008-s-1`, 6M + 3S). Rare edge case when `P = Q` in a bucket. -/
def double : FlatXYZZ → FlatXYZZ
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩ =>
    if (zz0 ||| zz1 ||| zz2 ||| zz3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0 then inf
    else
      let x1L : Limbs4 := ⟨x0, x1, x2, x3⟩
      let y1L : Limbs4 := ⟨y0, y1, y2, y3⟩
      let zz1L : Limbs4 := ⟨zz0, zz1, zz2, zz3⟩
      let zzz1L : Limbs4 := ⟨zzz0, zzz1, zzz2, zzz3⟩
      let u := fDbl y1L
      let v := fSqr u
      let w := fMul u v
      let s := fMul x1L v
      let xSq := fSqr x1L
      let m := fAdd (fDbl xSq) xSq
      let x3L := fSub (fSqr m) (fDbl s)
      let y3L := fSub (fMul m (fSub s x3L)) (fMul w y1L)
      let zz3L := fMul v zz1L
      let zzz3L := fMul w zzz1L
      ⟨x3L.l0, x3L.l1, x3L.l2, x3L.l3,
       y3L.l0, y3L.l1, y3L.l2, y3L.l3,
       zz3L.l0, zz3L.l1, zz3L.l2, zz3L.l3,
       zzz3L.l0, zzz3L.l1, zzz3L.l2, zzz3L.l3⟩

/-- Fast mixed XYZZ + finite Affine addition (`madd-2008-s`, 7M + 2S) taking unboxed `UInt64`
coordinates and `isNeg` flag so the caller allocates zero `Limbs4` boxes. Destructures `p` for
in-place `ResetReuse` when called via `Array.modify`. -/
def addMixed (p : FlatXYZZ)
    (qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 : UInt64) (isNeg : Bool) : FlatXYZZ :=
  let qyRaw : Limbs4 := ⟨qy0, qy1, qy2, qy3⟩
  let qy : Limbs4 := if isNeg then Limbs4.negMod Pasta.qLimbs qyRaw else qyRaw
  match p with
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩ =>
    if (zz0 ||| zz1 ||| zz2 ||| zz3) == 0 then
      let one := Pasta.qRMod
      ⟨qx0, qx1, qx2, qx3,
       qy.l0, qy.l1, qy.l2, qy.l3,
       one.l0, one.l1, one.l2, one.l3,
       one.l0, one.l1, one.l2, one.l3⟩
    else
      let qx : Limbs4 := ⟨qx0, qx1, qx2, qx3⟩
      let x1L : Limbs4 := ⟨x0, x1, x2, x3⟩
      let y1L : Limbs4 := ⟨y0, y1, y2, y3⟩
      let zz1L : Limbs4 := ⟨zz0, zz1, zz2, zz3⟩
      let zzz1L : Limbs4 := ⟨zzz0, zzz1, zzz2, zzz3⟩
      let u2 := fMul qx zz1L
      let s2 := fMul qy zzz1L
      let pL := fSub u2 x1L
      let rL := fSub s2 y1L
      if fIsZero pL then
        if fIsZero rL then
          double ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩
        else inf
      else
        let pp := fSqr pL
        let ppp := fMul pL pp
        let qL := fMul x1L pp
        let x3L := fSub (fSub (fSqr rL) ppp) (fDbl qL)
        let y3L := fSub (fMul rL (fSub qL x3L)) (fMul y1L ppp)
        let zz3L := fMul zz1L pp
        let zzz3L := fMul zzz1L ppp
        ⟨x3L.l0, x3L.l1, x3L.l2, x3L.l3,
         y3L.l0, y3L.l1, y3L.l2, y3L.l3,
         zz3L.l0, zz3L.l1, zz3L.l2, zz3L.l3,
         zzz3L.l0, zzz3L.l1, zzz3L.l2, zzz3L.l3⟩

set_option maxRecDepth 8000 in
/-- Fast XYZZ + XYZZ addition (`add-2008-s`, 12M + 2S) for bucket reduction.
Destructures `p` for in-place `ResetReuse`. -/
def add (p q : FlatXYZZ) : FlatXYZZ :=
  if q.isInf then p
  else
    match p with
    | ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩ =>
      if (zz0 ||| zz1 ||| zz2 ||| zz3) == 0 then q
      else
        let x1L : Limbs4 := ⟨x0, x1, x2, x3⟩
        let y1L : Limbs4 := ⟨y0, y1, y2, y3⟩
        let zz1L : Limbs4 := ⟨zz0, zz1, zz2, zz3⟩
        let zzz1L : Limbs4 := ⟨zzz0, zzz1, zzz2, zzz3⟩
        let x2L : Limbs4 := ⟨q.x0, q.x1, q.x2, q.x3⟩
        let y2L : Limbs4 := ⟨q.y0, q.y1, q.y2, q.y3⟩
        let zz2L : Limbs4 := ⟨q.zz0, q.zz1, q.zz2, q.zz3⟩
        let zzz2L : Limbs4 := ⟨q.zzz0, q.zzz1, q.zzz2, q.zzz3⟩
        let u1 := fMul x1L zz2L
        let u2 := fMul x2L zz1L
        let s1 := fMul y1L zzz2L
        let s2 := fMul y2L zzz1L
        let pL := fSub u2 u1
        let rL := fSub s2 s1
        if fIsZero pL then
          if fIsZero rL then
            double ⟨x0, x1, x2, x3, y0, y1, y2, y3, zz0, zz1, zz2, zz3, zzz0, zzz1, zzz2, zzz3⟩
          else inf
        else
          let pp := fSqr pL
          let ppp := fMul pL pp
          let qL := fMul u1 pp
          let x3L := fSub (fSub (fSqr rL) ppp) (fDbl qL)
          let y3L := fSub (fMul rL (fSub qL x3L)) (fMul s1 ppp)
          let zz3L := fMul (fMul zz1L zz2L) pp
          let zzz3L := fMul (fMul zzz1L zzz2L) ppp
          ⟨x3L.l0, x3L.l1, x3L.l2, x3L.l3,
           y3L.l0, y3L.l1, y3L.l2, y3L.l3,
           zz3L.l0, zz3L.l1, zz3L.l2, zz3L.l3,
           zzz3L.l0, zzz3L.l1, zzz3L.l2, zzz3L.l3⟩

/-- Convert a `FlatXYZZ` point `(X, Y, ZZ, ZZZ)` to canonical `Vesta.Jacobian` `(X·ZZ², Y·ZZZ², ZZZ)`
once per window (zero field inversions). -/
def toJacobian (p : FlatXYZZ) : Jacobian :=
  if p.isInf then Jacobian.inf
  else
    let xL : Limbs4 := ⟨p.x0, p.x1, p.x2, p.x3⟩
    let yL : Limbs4 := ⟨p.y0, p.y1, p.y2, p.y3⟩
    let zzL : Limbs4 := ⟨p.zz0, p.zz1, p.zz2, p.zz3⟩
    let zzzL : Limbs4 := ⟨p.zzz0, p.zzz1, p.zzz2, p.zzz3⟩
    let zz2 := fSqr zzL
    let zzz2 := fSqr zzzL
    let xJ := fMul xL zz2
    let yJ := fMul yL zzz2
    let xFp : VestaFp :=
      if h : Limbs4.lt xJ Pasta.qLimbs then ⟨xJ, Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff xJ Pasta.qLimbs).mp h⟩
      else VestaFp.ofNat xJ.toNat
    let yFp : VestaFp :=
      if h : Limbs4.lt yJ Pasta.qLimbs then ⟨yJ, Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff yJ Pasta.qLimbs).mp h⟩
      else VestaFp.ofNat yJ.toNat
    let zFp : VestaFp :=
      if h : Limbs4.lt zzzL Pasta.qLimbs then ⟨zzzL, Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff zzzL Pasta.qLimbs).mp h⟩
      else VestaFp.ofNat zzzL.toNat
    Jacobian.mkFp xFp yFp zFp

end FlatXYZZ

/-- Pack range `[lo, hi)` of Vesta affine bases and `PallasFp` scalars into a `PackedChunk`. -/
def packChunk (bases : Array Affine) (scalars : Array PallasFp) (lo hi : Nat) : PackedChunk :=
  Id.run do
    let len := hi - lo
    let mut bBa := ByteArray.emptyWithCapacity (len * 64)
    let mut sBa := ByteArray.emptyWithCapacity (len * 32)
    for idx in [lo:hi] do
      let p := bases[idx]!
      if p.isInf then
        bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
      else
        bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
      sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
    return ⟨bBa, sBa, len⟩

/-- Pack `n` Vesta bases and scalars into `numChunks` parallel chunks (when `n ≥ 2048`) to
amortize packing overhead across cores and enable sub-window task splitting. -/
def packChunksPar (bases : Array Affine) (scalars : Array PallasFp) (n : Nat)
    (numChunks : Nat := 16) : Array PackedChunk :=
  if n < 2048 then
    #[packChunk bases scalars 0 n]
  else
    Id.run do
      let kMax := min numChunks n
      let step := (n + kMax - 1) / kMax
      let mut tasks : Array (Task PackedChunk) := Array.mkEmpty kMax
      for k in [:kMax] do
        let lo := k * step
        if lo < n then
          let hi := min (lo + step) n
          tasks := tasks.push (Task.spawn fun _ => packChunk bases scalars lo hi)
      return tasks.map Task.get

/-- Naive reference MSM `∑ i, scalars[i] · bases[i]` (used as differential test oracle). -/
def msmNaive (bases : Array Affine) (scalars : Array PallasFp) : Jacobian := Id.run do
  let n := min bases.size scalars.size
  let mut acc := Jacobian.inf
  for i in [:n] do
    acc := acc.add (bases[i]!.scalarMul scalars[i]!)
  return acc

/-- Accumulate a single `PackedChunk` into `buckets` for window `w` of width `c` with zero heap
allocations per point (`USize` `ByteArray.uget` + unboxed `UInt64` `FlatXYZZ.addMixed`). -/
def accumChunkVesta (buckets : Array FlatXYZZ) (chunk : PackedChunk)
    (c w limbIdx : Nat) (bitOff : UInt64) (spans : Bool) (hiShift mask half full : UInt64) :
    Array FlatXYZZ := Id.run do
  let baseBytes := chunk.baseBytes
  let scalarBytes := chunk.scalarBytes
  let len := chunk.len
  let mut bkts := buckets
  if hBound : len * 64 ≤ baseBytes.size ∧ len * 32 ≤ scalarBytes.size ∧
      len * 64 < USize.size then
    for hi : i in [:len] do
      let hiLt : i < len := hi.2.1
      let sOffN := i * 32
      let bOffN := i * 64
      have hsUS : sOffN + 32 < USize.size := by omega
      have hbUS : bOffN + 64 < USize.size := by omega
      let sOff : USize := USize.ofNat sOffN
      have hsOff : sOff.toNat = sOffN := USize.toNat_ofNat_of_lt (by omega)
      have hsOff8 : (sOff + 8).toNat = sOffN + 8 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 8) (by omega)
      have hsOff16 : (sOff + 16).toNat = sOffN + 16 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 16) (by omega)
      have hsOff24 : (sOff + 24).toNat = sOffN + 24 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 24) (by omega)
      let s0 := ugetU64LE scalarBytes sOff (by omega) (by omega)
      let s1 := ugetU64LE scalarBytes (sOff + 8) (by omega) (by omega)
      let s2 := ugetU64LE scalarBytes (sOff + 16) (by omega) (by omega)
      let s3 := ugetU64LE scalarBytes (sOff + 24) (by omega) (by omega)
      let raw := extractWindowPre s0 s1 s2 s3 limbIdx bitOff spans hiShift mask
      let carry := carryIntoWindow4 s0 s1 s2 s3 c half w
      let val := raw + carry
      let isNeg := val > half
      let mag := if isNeg then full - val else val
      if mag != 0 then
        let bOff : USize := USize.ofNat bOffN
        have hbOff : bOff.toNat = bOffN := USize.toNat_ofNat_of_lt (by omega)
        have hbOff8 : (bOff + 8).toNat = bOffN + 8 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 8) (by omega)
        have hbOff16 : (bOff + 16).toNat = bOffN + 16 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 16) (by omega)
        have hbOff24 : (bOff + 24).toNat = bOffN + 24 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 24) (by omega)
        have hbOff32 : (bOff + 32).toNat = bOffN + 32 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 32) (by omega)
        have hbOff40 : (bOff + 40).toNat = bOffN + 40 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 40) (by omega)
        have hbOff48 : (bOff + 48).toNat = bOffN + 48 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 48) (by omega)
        have hbOff56 : (bOff + 56).toNat = bOffN + 56 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 56) (by omega)
        let qx0 := ugetU64LE baseBytes bOff (by omega) (by omega)
        let qx1 := ugetU64LE baseBytes (bOff + 8) (by omega) (by omega)
        let qx2 := ugetU64LE baseBytes (bOff + 16) (by omega) (by omega)
        let qx3 := ugetU64LE baseBytes (bOff + 24) (by omega) (by omega)
        let qy0 := ugetU64LE baseBytes (bOff + 32) (by omega) (by omega)
        let qy1 := ugetU64LE baseBytes (bOff + 40) (by omega) (by omega)
        let qy2 := ugetU64LE baseBytes (bOff + 48) (by omega) (by omega)
        let qy3 := ugetU64LE baseBytes (bOff + 56) (by omega) (by omega)
        if (qx0 ||| qx1 ||| qx2 ||| qx3 ||| qy0 ||| qy1 ||| qy2 ||| qy3) != 0 then
          let idx := (mag - 1).toNat
          bkts := bkts.modify idx fun cur =>
            cur.addMixed qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 isNeg
  return bkts

/-- Accumulate and reduce a single signed-bucket Pippenger window `w` of width `c` on Vesta
over packed read-only chunks using in-place `FlatXYZZ` buckets via `Array.modify`. -/
def msmWindowChunks (chunks : Array PackedChunk) (c w : Nat) : Jacobian := Id.run do
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
  for chunk in chunks do
    buckets := accumChunkVesta buckets chunk c w limbIdx bitOff spans hiShift mask half full
  let mut running := FlatXYZZ.inf
  let mut windowSum := FlatXYZZ.inf
  for k in [:numBuckets] do
    let idx := numBuckets - 1 - k
    let bkt := buckets[idx]!
    if !bkt.isInf then
      running := running.add bkt
    if !running.isInf then
      windowSum := windowSum.add running
  return windowSum.toJacobian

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

/-- Sequential signed-bucket Pippenger MSM on Vesta with explicit window width `c`.
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`
(or use `msmSeqWithWindowChecked` to reject trailing scalars, AUD-21). -/
def msmSeqWithWindow (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) : Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let chunks := #[packChunk bases scalars 0 n]
    let mut sums : Array Jacobian := Array.mkEmpty nw
    for w in [:nw] do
      sums := sums.push (msmWindowChunks chunks c w)
    return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Vesta with explicit window width `c` and `splits`
point-range sub-tasks per window (each sub-task processes a disjoint slice of packed chunks).
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`. -/
def msmWithWindowSplits (c splits : Nat) (bases : Array Affine) (scalars : Array PallasFp) :
    Jacobian :=
  Id.run do
    let n := min bases.size scalars.size
    if n == 0 then return Jacobian.inf
    if n == 1 then return bases[0]!.scalarMul scalars[0]!
    let c := clampWindowBits c
    let nw := numWindows c
    let s := if splits ≤ 1 || n < 2048 then 1 else splits
    let numChunks := max 16 s
    let chunks := packChunksPar bases scalars n numChunks
    if s == 1 then
      let mut tasks : Array (Task Jacobian) := Array.mkEmpty nw
      for w in [:nw] do
        tasks := tasks.push (Task.spawn fun _ => msmWindowChunks chunks c w)
      let sums := tasks.map Task.get
      return combineWindows sums c
    else
      let nc := chunks.size
      let mut tasks : Array (Task Jacobian) := Array.mkEmpty (nw * s)
      for w in [:nw] do
        for j in [:s] do
          let lo := j * nc / s
          let hi := (j + 1) * nc / s
          if lo < hi then
            let sub := chunks.extract lo hi
            tasks := tasks.push (Task.spawn fun _ => msmWindowChunks sub c w)
      let partials := tasks.map Task.get
      let mut sums : Array Jacobian := Array.mkEmpty nw
      let mut idx := 0
      for _ in [:nw] do
        let mut acc := Jacobian.inf
        for j in [:s] do
          let lo := j * nc / s
          let hi := (j + 1) * nc / s
          if lo < hi then
            acc := acc.add partials[idx]!
            idx := idx + 1
        sums := sums.push acc
      return combineWindows sums c

/-- Parallel signed-bucket Pippenger MSM on Vesta with explicit window width `c`,
spawning independent tasks per window (and sub-window slices for large `n`) via `Task.spawn`.
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`
(or use `msmWithWindowChecked`, AUD-21). -/
def msmWithWindow (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) : Jacobian :=
  let n := min bases.size scalars.size
  let splits := if n >= 32768 then 3 else 1
  msmWithWindowSplits c splits bases scalars

/-- Parallel signed-bucket Pippenger MSM on Vesta with automatic window-width selection.
Uses sequential execution for tiny inputs (`n < 64`) to avoid task-scheduling overhead.
Processes `min bases.size scalars.size` pairs; callers must ensure `scalars.size ≤ bases.size`
(or use `msmChecked` to reject silent truncation, AUD-21). -/
def msm (bases : Array Affine) (scalars : Array PallasFp) : Jacobian :=
  let n := min bases.size scalars.size
  let c := optimalWindowBits n
  if n < 64 then msmSeqWithWindow c bases scalars
  else msmWithWindow c bases scalars

/-- Checked sequential signed-bucket Pippenger MSM on Vesta rejecting `scalars.size > bases.size`
instead of silently truncating trailing scalars (AUD-21). -/
def msmSeqWithWindowChecked (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) :
    Except String Jacobian := do
  if scalars.size > bases.size then
    throw s!"Vesta.msmSeqWithWindowChecked: scalar count ({scalars.size}) exceeds base count ({bases.size})"
  pure (msmSeqWithWindow c bases scalars)

/-- Checked parallel signed-bucket Pippenger MSM on Vesta with explicit window width `c`,
rejecting `scalars.size > bases.size` (AUD-21). -/
def msmWithWindowChecked (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) :
    Except String Jacobian := do
  if scalars.size > bases.size then
    throw s!"Vesta.msmWithWindowChecked: scalar count ({scalars.size}) exceeds base count ({bases.size})"
  pure (msmWithWindow c bases scalars)

/-- Checked parallel signed-bucket Pippenger MSM on Vesta rejecting `scalars.size > bases.size`
instead of silently truncating trailing scalars (AUD-21). -/
def msmChecked (bases : Array Affine) (scalars : Array PallasFp) : Except String Jacobian := do
  if scalars.size > bases.size then
    throw s!"Vesta.msmChecked: scalar count ({scalars.size}) exceeds base count ({bases.size})"
  pure (msm bases scalars)

/-- Pack an array of Vesta affine bases into a contiguous `64 * bases.size`-byte `ByteArray`
(little-endian Montgomery limbs `(x, y)`, with `(0, 0)` encoding infinity) for reuse across
Pedersen commitments (`msmPrepacked`). -/
def packBases (bases : Array Affine) : ByteArray := Id.run do
  let n := bases.size
  let mut bBa := ByteArray.emptyWithCapacity (n * 64)
  for p in bases do
    if p.isInf then
      bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
    else
      bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
  return bBa

/-- Pack range `[lo, hi)` of `PallasFp` scalars into a `ScalarChunk` referencing pre-packed bases. -/
def packScalarsChunk (scalars : Array PallasFp) (lo hi : Nat) : ScalarChunk := Id.run do
  let len := hi - lo
  let mut sBa := ByteArray.emptyWithCapacity (len * 32)
  for idx in [lo:hi] do
    sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
  return ⟨sBa, lo, len⟩

/-- Pack `n` `PallasFp` scalars into `numChunks` parallel `ScalarChunk`s (when `n ≥ 2048`). -/
def packScalarsPar (scalars : Array PallasFp) (n : Nat) (numChunks : Nat := 16) :
    Array ScalarChunk :=
  if n < 2048 then
    #[packScalarsChunk scalars 0 n]
  else
    Id.run do
      let kMax := min numChunks n
      let step := (n + kMax - 1) / kMax
      let mut tasks : Array (Task ScalarChunk) := Array.mkEmpty kMax
      for k in [:kMax] do
        let lo := k * step
        if lo < n then
          let hi := min (lo + step) n
          tasks := tasks.push (Task.spawn fun _ => packScalarsChunk scalars lo hi)
      return tasks.map Task.get

/-- Accumulate a single `ScalarChunk` against a shared pre-packed Vesta `baseBytes` buffer. -/
def accumPrepackedChunkVesta (buckets : Array FlatXYZZ) (baseBytes : ByteArray)
    (chunk : ScalarChunk) (c w limbIdx : Nat) (bitOff : UInt64) (spans : Bool)
    (hiShift mask half full : UInt64) : Array FlatXYZZ := Id.run do
  let scalarBytes := chunk.scalarBytes
  let baseStart := chunk.baseStart
  let len := chunk.len
  let mut bkts := buckets
  if hBound : (baseStart + len) * 64 ≤ baseBytes.size ∧ len * 32 ≤ scalarBytes.size ∧
      (baseStart + len) * 64 < USize.size then
    for hi : i in [:len] do
      let hiLt : i < len := hi.2.1
      let sOffN := i * 32
      let bOffN := (baseStart + i) * 64
      have hsUS : sOffN + 32 < USize.size := by omega
      have hbUS : bOffN + 64 < USize.size := by omega
      let sOff : USize := USize.ofNat sOffN
      have hsOff : sOff.toNat = sOffN := USize.toNat_ofNat_of_lt (by omega)
      have hsOff8 : (sOff + 8).toNat = sOffN + 8 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 8) (by omega)
      have hsOff16 : (sOff + 16).toNat = sOffN + 16 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 16) (by omega)
      have hsOff24 : (sOff + 24).toNat = sOffN + 24 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 24) (by omega)
      let s0 := ugetU64LE scalarBytes sOff (by omega) (by omega)
      let s1 := ugetU64LE scalarBytes (sOff + 8) (by omega) (by omega)
      let s2 := ugetU64LE scalarBytes (sOff + 16) (by omega) (by omega)
      let s3 := ugetU64LE scalarBytes (sOff + 24) (by omega) (by omega)
      let raw := extractWindowPre s0 s1 s2 s3 limbIdx bitOff spans hiShift mask
      let carry := carryIntoWindow4 s0 s1 s2 s3 c half w
      let val := raw + carry
      let isNeg := val > half
      let mag := if isNeg then full - val else val
      if mag != 0 then
        let bOff : USize := USize.ofNat bOffN
        have hbOff : bOff.toNat = bOffN := USize.toNat_ofNat_of_lt (by omega)
        have hbOff8 : (bOff + 8).toNat = bOffN + 8 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 8) (by omega)
        have hbOff16 : (bOff + 16).toNat = bOffN + 16 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 16) (by omega)
        have hbOff24 : (bOff + 24).toNat = bOffN + 24 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 24) (by omega)
        have hbOff32 : (bOff + 32).toNat = bOffN + 32 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 32) (by omega)
        have hbOff40 : (bOff + 40).toNat = bOffN + 40 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 40) (by omega)
        have hbOff48 : (bOff + 48).toNat = bOffN + 48 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 48) (by omega)
        have hbOff56 : (bOff + 56).toNat = bOffN + 56 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 56) (by omega)
        let qx0 := ugetU64LE baseBytes bOff (by omega) (by omega)
        let qx1 := ugetU64LE baseBytes (bOff + 8) (by omega) (by omega)
        let qx2 := ugetU64LE baseBytes (bOff + 16) (by omega) (by omega)
        let qx3 := ugetU64LE baseBytes (bOff + 24) (by omega) (by omega)
        let qy0 := ugetU64LE baseBytes (bOff + 32) (by omega) (by omega)
        let qy1 := ugetU64LE baseBytes (bOff + 40) (by omega) (by omega)
        let qy2 := ugetU64LE baseBytes (bOff + 48) (by omega) (by omega)
        let qy3 := ugetU64LE baseBytes (bOff + 56) (by omega) (by omega)
        if (qx0 ||| qx1 ||| qx2 ||| qx3 ||| qy0 ||| qy1 ||| qy2 ||| qy3) != 0 then
          let idx := (mag - 1).toNat
          bkts := bkts.modify idx fun cur =>
            cur.addMixed qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 isNeg
  return bkts

/-- Accumulate and reduce a single window `w` over pre-packed Vesta bases and scalar chunks. -/
def msmWindowPrepacked (baseBytes : ByteArray) (chunks : Array ScalarChunk) (c w : Nat) :
    Jacobian := Id.run do
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
  for chunk in chunks do
    buckets := accumPrepackedChunkVesta buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
  let mut running := FlatXYZZ.inf
  let mut windowSum := FlatXYZZ.inf
  for k in [:numBuckets] do
    let idx := numBuckets - 1 - k
    let bkt := buckets[idx]!
    if !bkt.isInf then
      running := running.add bkt
    if !running.isInf then
      windowSum := windowSum.add running
  return windowSum.toJacobian

/-- Parallel signed-bucket Pippenger MSM on Vesta using pre-packed `baseBytes` (skipping base
re-packing on every Pedersen commitment). Processes `min (baseBytes.size / 64) scalars.size` pairs;
callers must ensure `baseBytes.size % 64 == 0` and `scalars.size ≤ baseBytes.size / 64` (or use
`msmPrepackedChecked`, AUD-21). -/
def msmPrepacked (baseBytes : ByteArray) (scalars : Array PallasFp) : Jacobian := Id.run do
  let n := min (baseBytes.size / 64) scalars.size
  if n == 0 then return Jacobian.inf
  let c := clampWindowBits (optimalWindowBits n)
  let nw := numWindows c
  if n < 64 then
    let chunks := #[packScalarsChunk scalars 0 n]
    let mut sums : Array Jacobian := Array.mkEmpty nw
    for w in [:nw] do
      sums := sums.push (msmWindowPrepacked baseBytes chunks c w)
    return combineWindows sums c
  let s := if n >= 32768 then 3 else 1
  let numChunks := max 16 s
  let chunks := packScalarsPar scalars n numChunks
  if s == 1 then
    let mut tasks : Array (Task Jacobian) := Array.mkEmpty nw
    for w in [:nw] do
      tasks := tasks.push (Task.spawn fun _ => msmWindowPrepacked baseBytes chunks c w)
    let sums := tasks.map Task.get
    return combineWindows sums c
  else
    let nc := chunks.size
    let mut tasks : Array (Task Jacobian) := Array.mkEmpty (nw * s)
    for w in [:nw] do
      for j in [:s] do
        let lo := j * nc / s
        let hi := (j + 1) * nc / s
        if lo < hi then
          let sub := chunks.extract lo hi
          tasks := tasks.push (Task.spawn fun _ => msmWindowPrepacked baseBytes sub c w)
    let partials := tasks.map Task.get
    let mut sums : Array Jacobian := Array.mkEmpty nw
    let mut idx := 0
    for _ in [:nw] do
      let mut acc := Jacobian.inf
      for j in [:s] do
        let lo := j * nc / s
        let hi := (j + 1) * nc / s
        if lo < hi then
          acc := acc.add partials[idx]!
          idx := idx + 1
      sums := sums.push acc
    return combineWindows sums c

/-- Checked pre-packed Pippenger MSM on Vesta rejecting malformed `baseBytes` (not a multiple of
64 bytes) or `scalars.size > baseBytes.size / 64` instead of silently truncating (AUD-21). -/
def msmPrepackedChecked (baseBytes : ByteArray) (scalars : Array PallasFp) :
    Except String Jacobian := do
  if baseBytes.size % 64 != 0 then
    throw s!"Vesta.msmPrepackedChecked: packed base byte length ({baseBytes.size}) is not a multiple of 64"
  let numBases := baseBytes.size / 64
  if scalars.size > numBases then
    throw s!"Vesta.msmPrepackedChecked: scalar count ({scalars.size}) exceeds pre-packed base count ({numBases})"
  pure (msmPrepacked baseBytes scalars)

end Lurk.Vesta
