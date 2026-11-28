module

public import Lurk.Field.Pasta
public import Lurk.Gadgets.Curve

/-!
# Native Pasta Elliptic Curves (`Pallas` and `Vesta`)

Fast native arithmetic for the Pasta cycle of short Weierstrass elliptic curves `y² = x³ + 5`
(`a = 0, b = 5`, docs/decisions.md D42, D45):
- `Pallas`: base field `PallasFp` (`𝔽_p`), scalar field `VestaFp` (`𝔽_q`), prime order `Pasta.q`.
- `Vesta`: base field `VestaFp` (`𝔽_q`), scalar field `PallasFp` (`𝔽_p`), prime order `Pasta.p`.

Uses flat 12-`UInt64` Jacobian coordinates `(X, Y, Z)` (single 104-byte unboxed allocation with zero
nested `PallasFp`/`VestaFp` heap boxes and in-place `ResetReuse` mutation when uniquely owned)
representing `(X / Z², Y / Z³)` for `Z ≠ 0` and the point at infinity `𝒪` for `Z = 0` (canonical
form `(1, 1, 0)`):
- `dbl-2009-l` doubling (`a = 0`, 2M + 5S),
- `madd-2007-bl` mixed Jacobian + Affine addition (7M + 4S),
- `add-2007-bl` Jacobian + Jacobian addition (11M + 5S),
- explicit edge-case handling (`Z = 0`, `Y = 0`, `P = Q`, `P = -Q`),
- Montgomery batch inversion (`batchToAffine`, 1 field inversion + `3n` multiplications),
- lossless conversion to/from in-circuit `CurvePoint` (`Lurk/Gadgets/Curve.lean`).
-/

@[expose] public section

namespace Lurk

@[inline] def limbs4IsZero (a : Limbs4) : Bool :=
  (a.l0 ||| a.l1 ||| a.l2 ||| a.l3) == 0

/-! ## Pallas curve (`y² = x³ + 5` over `PallasFp`, scalar field `VestaFp`) -/

namespace Pallas

/-- Curve constant `b = 5` in `PallasFp`. -/
def b : PallasFp := PallasFp.ofNat 5

/-- Affine point on Pallas (`y² = x³ + 5` over `PallasFp`), with explicit `isInf` flag. -/
structure Affine where
  x : PallasFp
  y : PallasFp
  isInf : Bool := false
  deriving DecidableEq, Inhabited

/-- Flat unboxed Jacobian projective point `(X, Y, Z)` on Pallas representing `(X / Z², Y / Z³)`
when `Z ≠ 0`, and the point at infinity `𝒪` when `Z = 0`. Stored as 12 `UInt64` limbs with erased
canonical bounds so it compiles to a single 104-byte scalar-only heap block (0 child pointers).

**Equality note (`AUD-37`)**: the derived `DecidableEq`/`BEq` compares raw `(X, Y, Z)` coordinates
structurally, NOT projective equivalence; use `Jacobian.eq` (or compare after `toAffine`) for
projective curve-point equality. -/
structure Jacobian where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  y0 : UInt64
  y1 : UInt64
  y2 : UInt64
  y3 : UInt64
  z0 : UInt64
  z1 : UInt64
  z2 : UInt64
  z3 : UInt64
  xLt : (Limbs4.mk x0 x1 x2 x3).toNat < Pasta.p
  yLt : (Limbs4.mk y0 y1 y2 y3).toNat < Pasta.p
  zLt : (Limbs4.mk z0 z1 z2 z3).toNat < Pasta.p
  deriving DecidableEq

namespace Jacobian

/-- Construct a flat `Jacobian` point from three `PallasFp` coordinates. -/
@[inline] def mkFp (x y z : PallasFp) : Jacobian :=
  ⟨x.val.l0, x.val.l1, x.val.l2, x.val.l3,
   y.val.l0, y.val.l1, y.val.l2, y.val.l3,
   z.val.l0, z.val.l1, z.val.l2, z.val.l3,
   x.isLt, y.isLt, z.isLt⟩

/-- Extract `X` coordinate as `PallasFp`. -/
@[inline] def x (p : Jacobian) : PallasFp := ⟨⟨p.x0, p.x1, p.x2, p.x3⟩, p.xLt⟩

/-- Extract `Y` coordinate as `PallasFp`. -/
@[inline] def y (p : Jacobian) : PallasFp := ⟨⟨p.y0, p.y1, p.y2, p.y3⟩, p.yLt⟩

/-- Extract `Z` coordinate as `PallasFp`. -/
@[inline] def z (p : Jacobian) : PallasFp := ⟨⟨p.z0, p.z1, p.z2, p.z3⟩, p.zLt⟩

/-- Canonical Jacobian point at infinity `(1, 1, 0)`. -/
@[inline] def inf : Jacobian := mkFp PallasFp.one PallasFp.one PallasFp.zero

instance : Inhabited Jacobian := ⟨inf⟩

end Jacobian

namespace Affine

/-- Canonical point at infinity `𝒪`. -/
@[inline] def inf : Affine := ⟨PallasFp.zero, PallasFp.zero, true⟩

/-- Standard Pasta generator `G = (-1, 2)` on `y² = x³ + 5`. -/
def generator : Affine := ⟨PallasFp.neg PallasFp.one, PallasFp.ofNat 2, false⟩

/-- Check whether `p` is infinity or lies on `y² = x³ + 5`. -/
def isOnCurve (p : Affine) : Bool :=
  if p.isInf then p.x == PallasFp.zero && p.y == PallasFp.zero
  else p.y.sqr == p.x.sqr * p.x + b

/-- Point negation `-(x, y) = (x, -y)`. -/
@[inline] def neg (p : Affine) : Affine :=
  if p.isInf then p else ⟨p.x, p.y.neg, false⟩

/-- Lift an affine point to Jacobian coordinates (`Z = 1` for finite points, `(1, 1, 0)` for `𝒪`). -/
@[inline] def toJacobian (p : Affine) : Jacobian :=
  if p.isInf then Jacobian.inf
  else Jacobian.mkFp p.x p.y PallasFp.one

/-- Lossless conversion to in-circuit `CurvePoint PallasFp`. -/
@[inline] def toCurvePoint (p : Affine) : CurvePoint PallasFp :=
  if p.isInf then CurvePoint.inf else ⟨p.x, p.y, PallasFp.zero⟩

/-- Lossless conversion from in-circuit `CurvePoint PallasFp`. -/
@[inline] def ofCurvePoint (p : CurvePoint PallasFp) : Affine :=
  if p.isInf != PallasFp.zero then inf else ⟨p.x, p.y, false⟩

/-- Lossless conversion to reference `CurvePoint (Fp Pasta.p)`. -/
@[inline] def toCurvePointFp (p : Affine) : CurvePoint (Fp Pasta.p) :=
  if p.isInf then CurvePoint.inf else ⟨p.x.toFp, p.y.toFp, 0⟩

/-- Lossless conversion from reference `CurvePoint (Fp Pasta.p)`. -/
@[inline] def ofCurvePointFp (p : CurvePoint (Fp Pasta.p)) : Affine :=
  if p.isInf != 0 then inf else ⟨PallasFp.ofFp p.x, PallasFp.ofFp p.y, false⟩

end Affine

namespace Jacobian

/-- Standard generator `G = (-1, 2, 1)` in Jacobian coordinates. -/
def generator : Jacobian := Affine.generator.toJacobian

/-- Whether `p` represents the point at infinity (`Z = 0`). -/
@[inline] def isInf (p : Jacobian) : Bool :=
  (p.z0 ||| p.z1 ||| p.z2 ||| p.z3) == 0

/-- Lift an affine point to Jacobian coordinates. -/
@[inline] def ofAffine (p : Affine) : Jacobian := p.toJacobian

/-- Check whether `p` is infinity or satisfies `Y² = X³ + 5 Z⁶`. -/
def isOnCurve (p : Jacobian) : Bool :=
  if p.isInf then true
  else
    let z2 := p.z.sqr
    let z6 := z2.sqr * z2
    p.y.sqr == p.x.sqr * p.x + b * z6

/-- Point negation `-(X, Y, Z) = (X, -Y, Z)`. -/
@[inline] def neg : Jacobian → Jacobian
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩ =>
    let ny := PallasFp.neg ⟨⟨y0, y1, y2, y3⟩, hy⟩
    ⟨x0, x1, x2, x3, ny.val.l0, ny.val.l1, ny.val.l2, ny.val.l3, z0, z1, z2, z3, hx, ny.isLt, hz⟩

/-- Projective equality `p == q` on the curve without field inversion. -/
def eq (p q : Jacobian) : Bool :=
  if p.isInf then q.isInf
  else if q.isInf then false
  else
    let pz := p.z
    let qz := q.z
    let pz2 := pz.sqr
    let qz2 := qz.sqr
    if p.x * qz2 != q.x * pz2 then false
    else p.y * (qz2 * qz) == q.y * (pz2 * pz)

/-- Fast `a = 0` Jacobian doubling (`dbl-2009-l`, 2M + 5S).
Handles infinity (`Z = 0`) and 2-torsion (`Y = 0`). Destructures `p` for in-place `ResetReuse`. -/
def double : Jacobian → Jacobian
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩ =>
    if (z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0 then inf
    else
      let px : PallasFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
      let py : PallasFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
      let pz : PallasFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
      let a := px.sqr
      let bVal := py.sqr
      let c := bVal.sqr
      let xPlusB := px + bVal
      let d := (xPlusB.sqr - a - c).double
      let e := a.double + a
      let f := e.sqr
      let x3 := f - d.double
      let c8 := c.double.double.double
      let y3 := e * (d - x3) - c8
      let z3 := py.double * pz
      mkFp x3 y3 z3

/-- Fast mixed Jacobian + Affine addition (`madd-2007-bl`, 7M + 4S).
Handles `q.isInf`, `p.isInf`, `p = q` (doubling), and `p = -q` (infinity). Destructures `p` for
in-place `ResetReuse`. -/
def addMixed (p : Jacobian) (q : Affine) : Jacobian :=
  if q.isInf then p
  else
    match p with
    | ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩ =>
      if (z0 ||| z1 ||| z2 ||| z3) == 0 then
        mkFp q.x q.y PallasFp.one
      else
        let px : PallasFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
        let py : PallasFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
        let pz : PallasFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
        let z1z1 := pz.sqr
        let u2 := q.x * z1z1
        let s2 := q.y * pz * z1z1
        let h := u2 - px
        let r := (s2 - py).double
        if limbs4IsZero h.val then
          if limbs4IsZero r.val then
            double ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
          else inf
        else
          let hh := h.sqr
          let i := hh.double.double
          let j := h * i
          let v := px * i
          let x3 := r.sqr - j - v.double
          let y3 := r * (v - x3) - py.double * j
          let z3 := (pz + h).sqr - z1z1 - hh
          mkFp x3 y3 z3

/-- Non-degenerate tail of `Jacobian.add` (`add-2007-bl`, `h ≠ 0`), split out as `@[noinline]` so
LCNF inlining stays well within default `maxRecDepth` while keeping all intermediate `Limbs4`
unboxed in registers and destructuring `p` (with `q` borrowed) for in-place `ResetReuse`. -/
@[noinline] def addFinish (p : Jacobian) (q : @& Jacobian)
    (u1_0 u1_1 u1_2 u1_3 s1_0 s1_1 s1_2 s1_3
     h0 h1 h2 h3 r0 r1 r2 r3
     z1z1_0 z1z1_1 z1z1_2 z1z1_3 z2z2_0 z2z2_1 z2z2_2 z2z2_3 : UInt64)
    (hu1 : (Limbs4.mk u1_0 u1_1 u1_2 u1_3).toNat < Pasta.p)
    (hs1 : (Limbs4.mk s1_0 s1_1 s1_2 s1_3).toNat < Pasta.p)
    (hh : (Limbs4.mk h0 h1 h2 h3).toNat < Pasta.p)
    (hr : (Limbs4.mk r0 r1 r2 r3).toNat < Pasta.p)
    (hz1z1 : (Limbs4.mk z1z1_0 z1z1_1 z1z1_2 z1z1_3).toNat < Pasta.p)
    (hz2z2 : (Limbs4.mk z2z2_0 z2z2_1 z2z2_2 z2z2_3).toNat < Pasta.p) : Jacobian :=
  let qz := q.z
  match p with
  | ⟨_, _, _, _, _, _, _, _, z0, z1, z2, z3, _, _, hz⟩ =>
    let pz : PallasFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
    let u1 : PallasFp := ⟨⟨u1_0, u1_1, u1_2, u1_3⟩, hu1⟩
    let s1 : PallasFp := ⟨⟨s1_0, s1_1, s1_2, s1_3⟩, hs1⟩
    let h : PallasFp := ⟨⟨h0, h1, h2, h3⟩, hh⟩
    let r : PallasFp := ⟨⟨r0, r1, r2, r3⟩, hr⟩
    let z1z1 : PallasFp := ⟨⟨z1z1_0, z1z1_1, z1z1_2, z1z1_3⟩, hz1z1⟩
    let z2z2 : PallasFp := ⟨⟨z2z2_0, z2z2_1, z2z2_2, z2z2_3⟩, hz2z2⟩
    let i := h.double.sqr
    let j := h * i
    let v := u1 * i
    let x3 := r.sqr - j - v.double
    let y3 := r * (v - x3) - s1.double * j
    let z3 := ((pz + qz).sqr - z1z1 - z2z2) * h
    mkFp x3 y3 z3

/-- Fast Jacobian + Jacobian addition (`add-2007-bl`, 11M + 5S).
Handles `p.isInf`, `q.isInf`, `p = q` (doubling), and `p = -q` (infinity). Passes `p` owned to
`addFinish` (and `double`) for in-place `ResetReuse`. -/
def add (p q : Jacobian) : Jacobian :=
  if q.isInf then p
  else if p.isInf then q
  else
    let px := p.x
    let py := p.y
    let pz := p.z
    let qx := q.x
    let qy := q.y
    let qz := q.z
    let z1z1 := pz.sqr
    let z2z2 := qz.sqr
    let u1 := px * z2z2
    let u2 := qx * z1z1
    let s1 := py * qz * z2z2
    let s2 := qy * pz * z1z1
    let h := u2 - u1
    let r := (s2 - s1).double
    if limbs4IsZero h.val then
      if limbs4IsZero r.val then double p
      else inf
    else
      addFinish p q
        u1.val.l0 u1.val.l1 u1.val.l2 u1.val.l3
        s1.val.l0 s1.val.l1 s1.val.l2 s1.val.l3
        h.val.l0 h.val.l1 h.val.l2 h.val.l3
        r.val.l0 r.val.l1 r.val.l2 r.val.l3
        z1z1.val.l0 z1z1.val.l1 z1z1.val.l2 z1z1.val.l3
        z2z2.val.l0 z2z2.val.l1 z2z2.val.l2 z2z2.val.l3
        u1.isLt s1.isLt h.isLt r.isLt z1z1.isLt z2z2.isLt

/-- Point subtraction `p - q`. -/
@[inline] def sub (p q : Jacobian) : Jacobian :=
  p.add q.neg

/-- Convert a single Jacobian point to canonical affine form (1 field inversion). -/
def toAffine (p : Jacobian) : Affine :=
  if p.isInf then Affine.inf
  else
    let zInv := p.z⁻¹
    let zInv2 := zInv.sqr
    let zInv3 := zInv2 * zInv
    ⟨p.x * zInv2, p.y * zInv3, false⟩

/-- Scalar multiplication `[s] · p` by a 256-bit little-endian `Limbs4` scalar (MSB-to-LSB). -/
def scalarMulLimbs4 (p : Jacobian) (s : Limbs4) : Jacobian := Id.run do
  if p.isInf then return inf
  let mut acc := inf
  let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
  for limb in limbs do
    for i in [:64] do
      acc := acc.double
      if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
        acc := acc.add p
  return acc

/-- Scalar multiplication `[s] · p` by a `VestaFp` scalar (Pallas scalar field `𝔽_q`). -/
def scalarMul (p : Jacobian) (s : VestaFp) : Jacobian :=
  p.scalarMulLimbs4 s.toLimbs4

/-- Scalar multiplication `[n] · p` by a `Nat` scalar. -/
def scalarMulNat (p : Jacobian) (n : Nat) : Jacobian :=
  p.scalarMul (VestaFp.ofNat n)

instance : Zero Jacobian := ⟨inf⟩
instance : Add Jacobian := ⟨add⟩
instance : Sub Jacobian := ⟨sub⟩
instance : Neg Jacobian := ⟨neg⟩

end Jacobian

/-- Scalar multiplication `[s] · p` of an affine point using mixed additions (MSB-to-LSB). -/
def Affine.scalarMulLimbs4 (p : Affine) (s : Limbs4) : Jacobian := Id.run do
  if p.isInf then return Jacobian.inf
  let mut acc := Jacobian.inf
  let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
  for limb in limbs do
    for i in [:64] do
      acc := acc.double
      if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
        acc := acc.addMixed p
  return acc

/-- Scalar multiplication `[s] · p` of an affine point by a `VestaFp` scalar. -/
def Affine.scalarMul (p : Affine) (s : VestaFp) : Jacobian :=
  p.scalarMulLimbs4 s.toLimbs4

/-- Scalar multiplication `[n] · p` of an affine point by a `Nat` scalar. -/
def Affine.scalarMulNat (p : Affine) (n : Nat) : Jacobian :=
  p.scalarMul (VestaFp.ofNat n)

/-- Convert an array of Jacobian points to affine using Montgomery's batch inversion trick
(1 field inversion + `3n` multiplications for `n` non-infinity points). -/
def batchToAffine (pts : Array Jacobian) : Array Affine := Id.run do
  let n := pts.size
  if n == 0 then return #[]
  let mut prods : Array PallasFp := Array.mkEmpty n
  let mut acc : PallasFp := PallasFp.one
  for i in [:n] do
    prods := prods.push acc
    let p := pts[i]!
    if !p.isInf then
      acc := acc * p.z
  let mut invAcc := acc⁻¹
  let mut out : Array Affine := Array.replicate n Affine.inf
  for k in [:n] do
    let i := n - 1 - k
    let p := pts[i]!
    if !p.isInf then
      let zInv := invAcc * prods[i]!
      invAcc := invAcc * p.z
      let zInv2 := zInv.sqr
      let zInv3 := zInv2 * zInv
      out := out.set! i ⟨p.x * zInv2, p.y * zInv3, false⟩
  return out

end Pallas

/-! ## Vesta curve (`y² = x³ + 5` over `VestaFp`, scalar field `PallasFp`) -/

namespace Vesta

/-- Curve constant `b = 5` in `VestaFp`. -/
def b : VestaFp := VestaFp.ofNat 5

/-- Affine point on Vesta (`y² = x³ + 5` over `VestaFp`), with explicit `isInf` flag. -/
structure Affine where
  x : VestaFp
  y : VestaFp
  isInf : Bool := false
  deriving DecidableEq, Inhabited

/-- Flat unboxed Jacobian projective point `(X, Y, Z)` on Vesta representing `(X / Z², Y / Z³)`
when `Z ≠ 0`, and the point at infinity `𝒪` when `Z = 0`. Stored as 12 `UInt64` limbs with erased
canonical bounds so it compiles to a single 104-byte scalar-only heap block (0 child pointers).

**Equality note (`AUD-37`)**: the derived `DecidableEq`/`BEq` compares raw `(X, Y, Z)` coordinates
structurally, NOT projective equivalence; use `Jacobian.eq` (or compare after `toAffine`) for
projective curve-point equality. -/
structure Jacobian where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  y0 : UInt64
  y1 : UInt64
  y2 : UInt64
  y3 : UInt64
  z0 : UInt64
  z1 : UInt64
  z2 : UInt64
  z3 : UInt64
  xLt : (Limbs4.mk x0 x1 x2 x3).toNat < Pasta.q
  yLt : (Limbs4.mk y0 y1 y2 y3).toNat < Pasta.q
  zLt : (Limbs4.mk z0 z1 z2 z3).toNat < Pasta.q
  deriving DecidableEq

namespace Jacobian

/-- Construct a flat `Jacobian` point from three `VestaFp` coordinates. -/
@[inline] def mkFp (x y z : VestaFp) : Jacobian :=
  ⟨x.val.l0, x.val.l1, x.val.l2, x.val.l3,
   y.val.l0, y.val.l1, y.val.l2, y.val.l3,
   z.val.l0, z.val.l1, z.val.l2, z.val.l3,
   x.isLt, y.isLt, z.isLt⟩

/-- Extract `X` coordinate as `VestaFp`. -/
@[inline] def x (p : Jacobian) : VestaFp := ⟨⟨p.x0, p.x1, p.x2, p.x3⟩, p.xLt⟩

/-- Extract `Y` coordinate as `VestaFp`. -/
@[inline] def y (p : Jacobian) : VestaFp := ⟨⟨p.y0, p.y1, p.y2, p.y3⟩, p.yLt⟩

/-- Extract `Z` coordinate as `VestaFp`. -/
@[inline] def z (p : Jacobian) : VestaFp := ⟨⟨p.z0, p.z1, p.z2, p.z3⟩, p.zLt⟩

/-- Canonical Jacobian point at infinity `(1, 1, 0)`. -/
@[inline] def inf : Jacobian := mkFp VestaFp.one VestaFp.one VestaFp.zero

instance : Inhabited Jacobian := ⟨inf⟩

end Jacobian

namespace Affine

/-- Canonical point at infinity `𝒪`. -/
@[inline] def inf : Affine := ⟨VestaFp.zero, VestaFp.zero, true⟩

/-- Standard Pasta generator `G = (-1, 2)` on `y² = x³ + 5`. -/
def generator : Affine := ⟨VestaFp.neg VestaFp.one, VestaFp.ofNat 2, false⟩

/-- Check whether `p` is infinity or lies on `y² = x³ + 5`. -/
def isOnCurve (p : Affine) : Bool :=
  if p.isInf then p.x == VestaFp.zero && p.y == VestaFp.zero
  else p.y.sqr == p.x.sqr * p.x + b

/-- Point negation `-(x, y) = (x, -y)`. -/
@[inline] def neg (p : Affine) : Affine :=
  if p.isInf then p else ⟨p.x, p.y.neg, false⟩

/-- Lift an affine point to Jacobian coordinates (`Z = 1` for finite points, `(1, 1, 0)` for `𝒪`). -/
@[inline] def toJacobian (p : Affine) : Jacobian :=
  if p.isInf then Jacobian.inf
  else Jacobian.mkFp p.x p.y VestaFp.one

/-- Lossless conversion to in-circuit `CurvePoint VestaFp`. -/
@[inline] def toCurvePoint (p : Affine) : CurvePoint VestaFp :=
  if p.isInf then CurvePoint.inf else ⟨p.x, p.y, VestaFp.zero⟩

/-- Lossless conversion from in-circuit `CurvePoint VestaFp`. -/
@[inline] def ofCurvePoint (p : CurvePoint VestaFp) : Affine :=
  if p.isInf != VestaFp.zero then inf else ⟨p.x, p.y, false⟩

/-- Lossless conversion to reference `CurvePoint (Fp Pasta.q)`. -/
@[inline] def toCurvePointFp (p : Affine) : CurvePoint (Fp Pasta.q) :=
  if p.isInf then CurvePoint.inf else ⟨p.x.toFp, p.y.toFp, 0⟩

/-- Lossless conversion from reference `CurvePoint (Fp Pasta.q)`. -/
@[inline] def ofCurvePointFp (p : CurvePoint (Fp Pasta.q)) : Affine :=
  if p.isInf != 0 then inf else ⟨VestaFp.ofFp p.x, VestaFp.ofFp p.y, false⟩

end Affine

namespace Jacobian

/-- Standard generator `G = (-1, 2, 1)` in Jacobian coordinates. -/
def generator : Jacobian := Affine.generator.toJacobian

/-- Whether `p` represents the point at infinity (`Z = 0`). -/
@[inline] def isInf (p : Jacobian) : Bool :=
  (p.z0 ||| p.z1 ||| p.z2 ||| p.z3) == 0

/-- Lift an affine point to Jacobian coordinates. -/
@[inline] def ofAffine (p : Affine) : Jacobian := p.toJacobian

/-- Check whether `p` is infinity or satisfies `Y² = X³ + 5 Z⁶`. -/
def isOnCurve (p : Jacobian) : Bool :=
  if p.isInf then true
  else
    let z2 := p.z.sqr
    let z6 := z2.sqr * z2
    p.y.sqr == p.x.sqr * p.x + b * z6

/-- Point negation `-(X, Y, Z) = (X, -Y, Z)`. -/
@[inline] def neg : Jacobian → Jacobian
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩ =>
    let ny := VestaFp.neg ⟨⟨y0, y1, y2, y3⟩, hy⟩
    ⟨x0, x1, x2, x3, ny.val.l0, ny.val.l1, ny.val.l2, ny.val.l3, z0, z1, z2, z3, hx, ny.isLt, hz⟩

/-- Projective equality `p == q` on the curve without field inversion. -/
def eq (p q : Jacobian) : Bool :=
  if p.isInf then q.isInf
  else if q.isInf then false
  else
    let pz := p.z
    let qz := q.z
    let pz2 := pz.sqr
    let qz2 := qz.sqr
    if p.x * qz2 != q.x * pz2 then false
    else p.y * (qz2 * qz) == q.y * (pz2 * pz)

/-- Fast `a = 0` Jacobian doubling (`dbl-2009-l`, 2M + 5S).
Handles infinity (`Z = 0`) and 2-torsion (`Y = 0`). Destructures `p` for in-place `ResetReuse`. -/
def double : Jacobian → Jacobian
  | ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩ =>
    if (z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0 then inf
    else
      let px : VestaFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
      let py : VestaFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
      let pz : VestaFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
      let a := px.sqr
      let bVal := py.sqr
      let c := bVal.sqr
      let xPlusB := px + bVal
      let d := (xPlusB.sqr - a - c).double
      let e := a.double + a
      let f := e.sqr
      let x3 := f - d.double
      let c8 := c.double.double.double
      let y3 := e * (d - x3) - c8
      let z3 := py.double * pz
      mkFp x3 y3 z3

/-- Fast mixed Jacobian + Affine addition (`madd-2007-bl`, 7M + 4S).
Handles `q.isInf`, `p.isInf`, `p = q` (doubling), and `p = -q` (infinity). Destructures `p` for
in-place `ResetReuse`. -/
def addMixed (p : Jacobian) (q : Affine) : Jacobian :=
  if q.isInf then p
  else
    match p with
    | ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩ =>
      if (z0 ||| z1 ||| z2 ||| z3) == 0 then
        mkFp q.x q.y VestaFp.one
      else
        let px : VestaFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
        let py : VestaFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
        let pz : VestaFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
        let z1z1 := pz.sqr
        let u2 := q.x * z1z1
        let s2 := q.y * pz * z1z1
        let h := u2 - px
        let r := (s2 - py).double
        if limbs4IsZero h.val then
          if limbs4IsZero r.val then
            double ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
          else inf
        else
          let hh := h.sqr
          let i := hh.double.double
          let j := h * i
          let v := px * i
          let x3 := r.sqr - j - v.double
          let y3 := r * (v - x3) - py.double * j
          let z3 := (pz + h).sqr - z1z1 - hh
          mkFp x3 y3 z3

/-- Non-degenerate tail of `Jacobian.add` (`add-2007-bl`, `h ≠ 0`), split out as `@[noinline]` so
LCNF inlining stays well within default `maxRecDepth` while keeping all intermediate `Limbs4`
unboxed in registers and destructuring `p` (with `q` borrowed) for in-place `ResetReuse`. -/
@[noinline] def addFinish (p : Jacobian) (q : @& Jacobian)
    (u1_0 u1_1 u1_2 u1_3 s1_0 s1_1 s1_2 s1_3
     h0 h1 h2 h3 r0 r1 r2 r3
     z1z1_0 z1z1_1 z1z1_2 z1z1_3 z2z2_0 z2z2_1 z2z2_2 z2z2_3 : UInt64)
    (hu1 : (Limbs4.mk u1_0 u1_1 u1_2 u1_3).toNat < Pasta.q)
    (hs1 : (Limbs4.mk s1_0 s1_1 s1_2 s1_3).toNat < Pasta.q)
    (hh : (Limbs4.mk h0 h1 h2 h3).toNat < Pasta.q)
    (hr : (Limbs4.mk r0 r1 r2 r3).toNat < Pasta.q)
    (hz1z1 : (Limbs4.mk z1z1_0 z1z1_1 z1z1_2 z1z1_3).toNat < Pasta.q)
    (hz2z2 : (Limbs4.mk z2z2_0 z2z2_1 z2z2_2 z2z2_3).toNat < Pasta.q) : Jacobian :=
  let qz := q.z
  match p with
  | ⟨_, _, _, _, _, _, _, _, z0, z1, z2, z3, _, _, hz⟩ =>
    let pz : VestaFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
    let u1 : VestaFp := ⟨⟨u1_0, u1_1, u1_2, u1_3⟩, hu1⟩
    let s1 : VestaFp := ⟨⟨s1_0, s1_1, s1_2, s1_3⟩, hs1⟩
    let h : VestaFp := ⟨⟨h0, h1, h2, h3⟩, hh⟩
    let r : VestaFp := ⟨⟨r0, r1, r2, r3⟩, hr⟩
    let z1z1 : VestaFp := ⟨⟨z1z1_0, z1z1_1, z1z1_2, z1z1_3⟩, hz1z1⟩
    let z2z2 : VestaFp := ⟨⟨z2z2_0, z2z2_1, z2z2_2, z2z2_3⟩, hz2z2⟩
    let i := h.double.sqr
    let j := h * i
    let v := u1 * i
    let x3 := r.sqr - j - v.double
    let y3 := r * (v - x3) - s1.double * j
    let z3 := ((pz + qz).sqr - z1z1 - z2z2) * h
    mkFp x3 y3 z3

/-- Fast Jacobian + Jacobian addition (`add-2007-bl`, 11M + 5S).
Handles `p.isInf`, `q.isInf`, `p = q` (doubling), and `p = -q` (infinity). Passes `p` owned to
`addFinish` (and `double`) for in-place `ResetReuse`. -/
def add (p q : Jacobian) : Jacobian :=
  if q.isInf then p
  else if p.isInf then q
  else
    let px := p.x
    let py := p.y
    let pz := p.z
    let qx := q.x
    let qy := q.y
    let qz := q.z
    let z1z1 := pz.sqr
    let z2z2 := qz.sqr
    let u1 := px * z2z2
    let u2 := qx * z1z1
    let s1 := py * qz * z2z2
    let s2 := qy * pz * z1z1
    let h := u2 - u1
    let r := (s2 - s1).double
    if limbs4IsZero h.val then
      if limbs4IsZero r.val then double p
      else inf
    else
      addFinish p q
        u1.val.l0 u1.val.l1 u1.val.l2 u1.val.l3
        s1.val.l0 s1.val.l1 s1.val.l2 s1.val.l3
        h.val.l0 h.val.l1 h.val.l2 h.val.l3
        r.val.l0 r.val.l1 r.val.l2 r.val.l3
        z1z1.val.l0 z1z1.val.l1 z1z1.val.l2 z1z1.val.l3
        z2z2.val.l0 z2z2.val.l1 z2z2.val.l2 z2z2.val.l3
        u1.isLt s1.isLt h.isLt r.isLt z1z1.isLt z2z2.isLt

/-- Point subtraction `p - q`. -/
@[inline] def sub (p q : Jacobian) : Jacobian :=
  p.add q.neg

/-- Convert a single Jacobian point to canonical affine form (1 field inversion). -/
def toAffine (p : Jacobian) : Affine :=
  if p.isInf then Affine.inf
  else
    let zInv := p.z⁻¹
    let zInv2 := zInv.sqr
    let zInv3 := zInv2 * zInv
    ⟨p.x * zInv2, p.y * zInv3, false⟩

/-- Scalar multiplication `[s] · p` by a 256-bit little-endian `Limbs4` scalar (MSB-to-LSB). -/
def scalarMulLimbs4 (p : Jacobian) (s : Limbs4) : Jacobian := Id.run do
  if p.isInf then return inf
  let mut acc := inf
  let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
  for limb in limbs do
    for i in [:64] do
      acc := acc.double
      if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
        acc := acc.add p
  return acc

/-- Scalar multiplication `[s] · p` by a `PallasFp` scalar (Vesta scalar field `𝔽_p`). -/
def scalarMul (p : Jacobian) (s : PallasFp) : Jacobian :=
  p.scalarMulLimbs4 s.toLimbs4

/-- Scalar multiplication `[n] · p` by a `Nat` scalar. -/
def scalarMulNat (p : Jacobian) (n : Nat) : Jacobian :=
  p.scalarMul (PallasFp.ofNat n)

instance : Zero Jacobian := ⟨inf⟩
instance : Add Jacobian := ⟨add⟩
instance : Sub Jacobian := ⟨sub⟩
instance : Neg Jacobian := ⟨neg⟩

end Jacobian

/-- Scalar multiplication `[s] · p` of an affine point using mixed additions (MSB-to-LSB). -/
def Affine.scalarMulLimbs4 (p : Affine) (s : Limbs4) : Jacobian := Id.run do
  if p.isInf then return Jacobian.inf
  let mut acc := Jacobian.inf
  let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
  for limb in limbs do
    for i in [:64] do
      acc := acc.double
      if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
        acc := acc.addMixed p
  return acc

/-- Scalar multiplication `[s] · p` of an affine point by a `PallasFp` scalar. -/
def Affine.scalarMul (p : Affine) (s : PallasFp) : Jacobian :=
  p.scalarMulLimbs4 s.toLimbs4

/-- Scalar multiplication `[n] · p` of an affine point by a `Nat` scalar. -/
def Affine.scalarMulNat (p : Affine) (n : Nat) : Jacobian :=
  p.scalarMul (PallasFp.ofNat n)

/-- Convert an array of Jacobian points to affine using Montgomery's batch inversion trick
(1 field inversion + `3n` multiplications for `n` non-infinity points). -/
def batchToAffine (pts : Array Jacobian) : Array Affine := Id.run do
  let n := pts.size
  if n == 0 then return #[]
  let mut prods : Array VestaFp := Array.mkEmpty n
  let mut acc : VestaFp := VestaFp.one
  for i in [:n] do
    prods := prods.push acc
    let p := pts[i]!
    if !p.isInf then
      acc := acc * p.z
  let mut invAcc := acc⁻¹
  let mut out : Array Affine := Array.replicate n Affine.inf
  for k in [:n] do
    let i := n - 1 - k
    let p := pts[i]!
    if !p.isInf then
      let zInv := invAcc * prods[i]!
      invAcc := invAcc * p.z
      let zInv2 := zInv.sqr
      let zInv3 := zInv2 * zInv
      out := out.set! i ⟨p.x * zInv2, p.y * zInv3, false⟩
  return out

end Vesta

end Lurk
