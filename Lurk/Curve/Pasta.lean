module

public import Lurk.Field.Pasta
public import Lurk.Gadgets.Curve

/-!
# Native Pasta Elliptic Curves (`Pallas` and `Vesta`)

Fast native arithmetic for the Pasta cycle of short Weierstrass elliptic curves `y² = x³ + 5`
(`a = 0, b = 5`, docs/decisions.md D42, D45):
- `Pallas`: base field `PallasFp` (`𝔽_p`), scalar field `VestaFp` (`𝔽_q`), prime order `Pasta.q`.
- `Vesta`: base field `VestaFp` (`𝔽_q`), scalar field `PallasFp` (`𝔽_p`), prime order `Pasta.p`.

Uses Jacobian coordinates `(X, Y, Z)` representing `(X / Z², Y / Z³)` for `Z ≠ 0` and the point at
infinity `𝒪` for `Z = 0` (canonical form `(1, 1, 0)`):
- `dbl-2009-l` doubling (`a = 0`, 2M + 5S),
- `madd-2007-bl` mixed Jacobian + Affine addition (7M + 4S),
- `add-2007-bl` Jacobian + Jacobian addition (11M + 5S),
- explicit edge-case handling (`Z = 0`, `Y = 0`, `P = Q`, `P = -Q`),
- Montgomery batch inversion (`batchToAffine`, 1 field inversion + `3n` multiplications),
- lossless conversion to/from in-circuit `CurvePoint` (`Lurk/Gadgets/Curve.lean`).
-/

@[expose] public section

namespace Lurk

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

/-- Jacobian projective point `(X, Y, Z)` on Pallas representing `(X / Z², Y / Z³)` when `Z ≠ 0`,
and the point at infinity `𝒪` when `Z = 0`. -/
structure Jacobian where
  x : PallasFp
  y : PallasFp
  z : PallasFp
  deriving DecidableEq, Inhabited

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
  if p.isInf then ⟨PallasFp.one, PallasFp.one, PallasFp.zero⟩
  else ⟨p.x, p.y, PallasFp.one⟩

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

/-- Canonical Jacobian point at infinity `(1, 1, 0)`. -/
@[inline] def inf : Jacobian := ⟨PallasFp.one, PallasFp.one, PallasFp.zero⟩

/-- Standard generator `G = (-1, 2, 1)` in Jacobian coordinates. -/
def generator : Jacobian := Affine.generator.toJacobian

/-- Whether `p` represents the point at infinity (`Z = 0`). -/
@[inline] def isInf (p : Jacobian) : Bool := p.z == PallasFp.zero

/-- Lift an affine point to Jacobian coordinates. -/
@[inline] def ofAffine (p : Affine) : Jacobian := p.toJacobian

/-- Check whether `p` is infinity or satisfies `Y² = X³ + 5 Z⁶`. -/
def isOnCurve (p : Jacobian) : Bool :=
  if p.z == PallasFp.zero then true
  else
    let z2 := p.z.sqr
    let z6 := z2.sqr * z2
    p.y.sqr == p.x.sqr * p.x + b * z6

/-- Point negation `-(X, Y, Z) = (X, -Y, Z)`. -/
@[inline] def neg (p : Jacobian) : Jacobian :=
  ⟨p.x, p.y.neg, p.z⟩

/-- Projective equality `p == q` on the curve without field inversion. -/
def eq (p q : Jacobian) : Bool :=
  if p.z == PallasFp.zero then q.z == PallasFp.zero
  else if q.z == PallasFp.zero then false
  else
    let pz2 := p.z.sqr
    let qz2 := q.z.sqr
    if p.x * qz2 != q.x * pz2 then false
    else p.y * (qz2 * q.z) == q.y * (pz2 * p.z)

/-- Fast `a = 0` Jacobian doubling (`dbl-2009-l`, 2M + 5S).
Handles infinity (`Z = 0`) and 2-torsion (`Y = 0`). -/
def double (p : Jacobian) : Jacobian :=
  if p.z == PallasFp.zero || p.y == PallasFp.zero then inf
  else
    let a := p.x.sqr
    let bVal := p.y.sqr
    let c := bVal.sqr
    let xPlusB := p.x + bVal
    let d := (xPlusB.sqr - a - c).double
    let e := a.double + a
    let f := e.sqr
    let x3 := f - d.double
    let c8 := c.double.double.double
    let y3 := e * (d - x3) - c8
    let z3 := p.y.double * p.z
    ⟨x3, y3, z3⟩

/-- Fast mixed Jacobian + Affine addition (`madd-2007-bl`, 7M + 4S).
Handles `q.isInf`, `p.isInf`, `p = q` (doubling), and `p = -q` (infinity). -/
def addMixed (p : Jacobian) (q : Affine) : Jacobian :=
  if q.isInf then p
  else if p.z == PallasFp.zero then ⟨q.x, q.y, PallasFp.one⟩
  else
    let z1z1 := p.z.sqr
    let u2 := q.x * z1z1
    let s2 := q.y * p.z * z1z1
    let h := u2 - p.x
    let r := (s2 - p.y).double
    if h == PallasFp.zero then
      if r == PallasFp.zero then p.double else inf
    else
      let hh := h.sqr
      let i := hh.double.double
      let j := h * i
      let v := p.x * i
      let x3 := r.sqr - j - v.double
      let y3 := r * (v - x3) - p.y.double * j
      let z3 := (p.z + h).sqr - z1z1 - hh
      ⟨x3, y3, z3⟩

/-- Fast Jacobian + Jacobian addition (`add-2007-bl`, 11M + 5S).
Handles `p.isInf`, `q.isInf`, `p = q` (doubling), and `p = -q` (infinity). -/
def add (p q : Jacobian) : Jacobian :=
  if p.z == PallasFp.zero then q
  else if q.z == PallasFp.zero then p
  else
    let z1z1 := p.z.sqr
    let z2z2 := q.z.sqr
    let u1 := p.x * z2z2
    let u2 := q.x * z1z1
    let s1 := p.y * q.z * z2z2
    let s2 := q.y * p.z * z1z1
    let h := u2 - u1
    let r := (s2 - s1).double
    if h == PallasFp.zero then
      if r == PallasFp.zero then p.double else inf
    else
      let i := h.double.sqr
      let j := h * i
      let v := u1 * i
      let x3 := r.sqr - j - v.double
      let y3 := r * (v - x3) - s1.double * j
      let z3 := ((p.z + q.z).sqr - z1z1 - z2z2) * h
      ⟨x3, y3, z3⟩

/-- Point subtraction `p - q`. -/
@[inline] def sub (p q : Jacobian) : Jacobian :=
  p.add q.neg

/-- Convert a single Jacobian point to canonical affine form (1 field inversion). -/
def toAffine (p : Jacobian) : Affine :=
  if p.z == PallasFp.zero then Affine.inf
  else
    let zInv := p.z⁻¹
    let zInv2 := zInv.sqr
    let zInv3 := zInv2 * zInv
    ⟨p.x * zInv2, p.y * zInv3, false⟩

/-- Scalar multiplication `[s] · p` by a 256-bit little-endian `Limbs4` scalar (MSB-to-LSB). -/
def scalarMulLimbs4 (p : Jacobian) (s : Limbs4) : Jacobian := Id.run do
  if p.z == PallasFp.zero then return inf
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
    let z := pts[i]!.z
    if z != PallasFp.zero then
      acc := acc * z
  let mut invAcc := acc⁻¹
  let mut out : Array Affine := Array.replicate n Affine.inf
  for k in [:n] do
    let i := n - 1 - k
    let p := pts[i]!
    if p.z != PallasFp.zero then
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

/-- Jacobian projective point `(X, Y, Z)` on Vesta representing `(X / Z², Y / Z³)` when `Z ≠ 0`,
and the point at infinity `𝒪` when `Z = 0`. -/
structure Jacobian where
  x : VestaFp
  y : VestaFp
  z : VestaFp
  deriving DecidableEq, Inhabited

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
  if p.isInf then ⟨VestaFp.one, VestaFp.one, VestaFp.zero⟩
  else ⟨p.x, p.y, VestaFp.one⟩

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

/-- Canonical Jacobian point at infinity `(1, 1, 0)`. -/
@[inline] def inf : Jacobian := ⟨VestaFp.one, VestaFp.one, VestaFp.zero⟩

/-- Standard generator `G = (-1, 2, 1)` in Jacobian coordinates. -/
def generator : Jacobian := Affine.generator.toJacobian

/-- Whether `p` represents the point at infinity (`Z = 0`). -/
@[inline] def isInf (p : Jacobian) : Bool := p.z == VestaFp.zero

/-- Lift an affine point to Jacobian coordinates. -/
@[inline] def ofAffine (p : Affine) : Jacobian := p.toJacobian

/-- Check whether `p` is infinity or satisfies `Y² = X³ + 5 Z⁶`. -/
def isOnCurve (p : Jacobian) : Bool :=
  if p.z == VestaFp.zero then true
  else
    let z2 := p.z.sqr
    let z6 := z2.sqr * z2
    p.y.sqr == p.x.sqr * p.x + b * z6

/-- Point negation `-(X, Y, Z) = (X, -Y, Z)`. -/
@[inline] def neg (p : Jacobian) : Jacobian :=
  ⟨p.x, p.y.neg, p.z⟩

/-- Projective equality `p == q` on the curve without field inversion. -/
def eq (p q : Jacobian) : Bool :=
  if p.z == VestaFp.zero then q.z == VestaFp.zero
  else if q.z == VestaFp.zero then false
  else
    let pz2 := p.z.sqr
    let qz2 := q.z.sqr
    if p.x * qz2 != q.x * pz2 then false
    else p.y * (qz2 * q.z) == q.y * (pz2 * p.z)

/-- Fast `a = 0` Jacobian doubling (`dbl-2009-l`, 2M + 5S).
Handles infinity (`Z = 0`) and 2-torsion (`Y = 0`). -/
def double (p : Jacobian) : Jacobian :=
  if p.z == VestaFp.zero || p.y == VestaFp.zero then inf
  else
    let a := p.x.sqr
    let bVal := p.y.sqr
    let c := bVal.sqr
    let xPlusB := p.x + bVal
    let d := (xPlusB.sqr - a - c).double
    let e := a.double + a
    let f := e.sqr
    let x3 := f - d.double
    let c8 := c.double.double.double
    let y3 := e * (d - x3) - c8
    let z3 := p.y.double * p.z
    ⟨x3, y3, z3⟩

/-- Fast mixed Jacobian + Affine addition (`madd-2007-bl`, 7M + 4S).
Handles `q.isInf`, `p.isInf`, `p = q` (doubling), and `p = -q` (infinity). -/
def addMixed (p : Jacobian) (q : Affine) : Jacobian :=
  if q.isInf then p
  else if p.z == VestaFp.zero then ⟨q.x, q.y, VestaFp.one⟩
  else
    let z1z1 := p.z.sqr
    let u2 := q.x * z1z1
    let s2 := q.y * p.z * z1z1
    let h := u2 - p.x
    let r := (s2 - p.y).double
    if h == VestaFp.zero then
      if r == VestaFp.zero then p.double else inf
    else
      let hh := h.sqr
      let i := hh.double.double
      let j := h * i
      let v := p.x * i
      let x3 := r.sqr - j - v.double
      let y3 := r * (v - x3) - p.y.double * j
      let z3 := (p.z + h).sqr - z1z1 - hh
      ⟨x3, y3, z3⟩

/-- Fast Jacobian + Jacobian addition (`add-2007-bl`, 11M + 5S).
Handles `p.isInf`, `q.isInf`, `p = q` (doubling), and `p = -q` (infinity). -/
def add (p q : Jacobian) : Jacobian :=
  if p.z == VestaFp.zero then q
  else if q.z == VestaFp.zero then p
  else
    let z1z1 := p.z.sqr
    let z2z2 := q.z.sqr
    let u1 := p.x * z2z2
    let u2 := q.x * z1z1
    let s1 := p.y * q.z * z2z2
    let s2 := q.y * p.z * z1z1
    let h := u2 - u1
    let r := (s2 - s1).double
    if h == VestaFp.zero then
      if r == VestaFp.zero then p.double else inf
    else
      let i := h.double.sqr
      let j := h * i
      let v := u1 * i
      let x3 := r.sqr - j - v.double
      let y3 := r * (v - x3) - s1.double * j
      let z3 := ((p.z + q.z).sqr - z1z1 - z2z2) * h
      ⟨x3, y3, z3⟩

/-- Point subtraction `p - q`. -/
@[inline] def sub (p q : Jacobian) : Jacobian :=
  p.add q.neg

/-- Convert a single Jacobian point to canonical affine form (1 field inversion). -/
def toAffine (p : Jacobian) : Affine :=
  if p.z == VestaFp.zero then Affine.inf
  else
    let zInv := p.z⁻¹
    let zInv2 := zInv.sqr
    let zInv3 := zInv2 * zInv
    ⟨p.x * zInv2, p.y * zInv3, false⟩

/-- Scalar multiplication `[s] · p` by a 256-bit little-endian `Limbs4` scalar (MSB-to-LSB). -/
def scalarMulLimbs4 (p : Jacobian) (s : Limbs4) : Jacobian := Id.run do
  if p.z == VestaFp.zero then return inf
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
    let z := pts[i]!.z
    if z != VestaFp.zero then
      acc := acc * z
  let mut invAcc := acc⁻¹
  let mut out : Array Affine := Array.replicate n Affine.inf
  for k in [:n] do
    let i := n - 1 - k
    let p := pts[i]!
    if p.z != VestaFp.zero then
      let zInv := invAcc * prods[i]!
      invAcc := invAcc * p.z
      let zInv2 := zInv.sqr
      let zInv3 := zInv2 * zInv
      out := out.set! i ⟨p.x * zInv2, p.y * zInv3, false⟩
  return out

end Vesta

end Lurk
