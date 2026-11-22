module

public import Lurk.Curve.Pasta

/-!
# Differential & Group-Law Tests for Native Pasta Curves (`Pallas` and `Vesta`)

Validates native Jacobian `a = 0` arithmetic (`dbl-2009-l`, `madd-2007-bl`, `add-2007-bl`,
`batchToAffine`, `scalarMul`, and `CurvePoint` conversions) against the verified `CurvePoint`
reference (`pointAdd`, `pointDouble`, `scalarMulBits`, D20/D45).
-/

public section

namespace Tests.CurvePasta

open Lurk

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def splitmix64 (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

private def nextNat256 (state : UInt64) : UInt64 × Nat :=
  let (s1, w0) := splitmix64 state
  let (s2, w1) := splitmix64 s1
  let (s3, w2) := splitmix64 s2
  let (s4, w3) := splitmix64 s3
  let n := w0.toNat + (w1.toNat <<< 64) + (w2.toNat <<< 128) + (w3.toNat <<< 192)
  (s4, n)

private def natToBitsVec {F : Type} [PrimeField F] (k : Nat) (n : Nat) : Vector F k :=
  Vector.ofFn fun i : Fin k => if (n >>> i.val) &&& 1 == 1 then 1 else 0

/-- Run all native Pallas and Vesta curve tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- 1. Generator validity & CurvePoint lossless round-trip
  let gP := Pallas.Affine.generator
  let gV := Vesta.Affine.generator
  expect "Pallas: generator G = (-1, 2) is on curve and lossless CurvePoint round-trip"
    (gP.isOnCurve && gP.toJacobian.isOnCurve &&
     Pallas.Affine.ofCurvePoint gP.toCurvePoint == gP &&
     Pallas.Affine.ofCurvePointFp gP.toCurvePointFp == gP &&
     Pallas.Affine.ofCurvePoint Pallas.Affine.inf.toCurvePoint == Pallas.Affine.inf &&
     Pallas.Affine.ofCurvePointFp Pallas.Affine.inf.toCurvePointFp == Pallas.Affine.inf)
  expect "Vesta: generator G = (-1, 2) is on curve and lossless CurvePoint round-trip"
    (gV.isOnCurve && gV.toJacobian.isOnCurve &&
     Vesta.Affine.ofCurvePoint gV.toCurvePoint == gV &&
     Vesta.Affine.ofCurvePointFp gV.toCurvePointFp == gV &&
     Vesta.Affine.ofCurvePoint Vesta.Affine.inf.toCurvePoint == Vesta.Affine.inf &&
     Vesta.Affine.ofCurvePointFp Vesta.Affine.inf.toCurvePointFp == Vesta.Affine.inf)

  -- 2. Group order checks: [q - 1]·G_Pallas + G_Pallas = ∞, [p - 1]·G_Vesta + G_Vesta = ∞
  let qMinus1 := VestaFp.neg VestaFp.one
  let pMinus1 := PallasFp.neg PallasFp.one
  let pOrderCheck := (gP.scalarMul qMinus1).addMixed gP
  let vOrderCheck := (gV.scalarMul pMinus1).addMixed gV
  expect "Pallas: [q - 1]·G + G = ∞ (prime order Pasta.q)"
    (pOrderCheck.isInf && pOrderCheck.toAffine == Pallas.Affine.inf &&
     (gP.scalarMul qMinus1).toAffine == gP.neg)
  expect "Vesta: [p - 1]·G + G = ∞ (prime order Pasta.p)"
    (vOrderCheck.isInf && vOrderCheck.toAffine == Vesta.Affine.inf &&
     (gV.scalarMul pMinus1).toAffine == gV.neg)

  -- 3. Edge cases: ∞, P = Q, P = -Q, 0/1/2/max scalars, Jacobian vs Mixed vs CurvePoint
  let p2 := gP.toJacobian.double
  let p3 := p2.addMixed gP
  let pInf := Pallas.Jacobian.inf
  let pEdgeOk :=
    -- infinity identities
    pInf.double.isInf &&
    (pInf.add p2).eq p2 && (p2.add pInf).eq p2 &&
    (pInf.addMixed gP).eq gP.toJacobian && (p2.addMixed Pallas.Affine.inf).eq p2 &&
    -- P + P = 2P (both add and addMixed)
    (p2.add p2).eq p2.double &&
    (gP.toJacobian.addMixed gP).eq p2 &&
    (p2.addMixed p2.toAffine).eq p2.double &&
    -- P + (-P) = ∞ (both add and addMixed)
    (p2.add p2.neg).isInf &&
    (p3.add p3.neg).isInf &&
    (p2.addMixed p2.toAffine.neg).isInf &&
    (gP.toJacobian.addMixed gP.neg).isInf &&
    -- scalars 0, 1, 2, q-1
    (gP.scalarMul 0).isInf &&
    (gP.scalarMul 1).toAffine == gP &&
    (gP.scalarMul (VestaFp.ofNat 2)).toAffine == p2.toAffine &&
    (pInf.scalarMul (VestaFp.ofNat 12345)).isInf &&
    (Pallas.Affine.inf.scalarMul (VestaFp.ofNat 12345)).isInf &&
    -- non-trivial Z coordinate (Z ≠ 1) with P = Q and P = -Q
    ((p3.add p3).toAffine == p3.double.toAffine) &&
    ((p3.addMixed p3.toAffine).toAffine == p3.double.toAffine) &&
    ((p3.addMixed p3.toAffine.neg).isInf)
  expect "Pallas: edge cases (∞, P=Q, P=-Q, Z≠1, 0/1/2/max scalars)" pEdgeOk

  let v2 := gV.toJacobian.double
  let v3 := v2.addMixed gV
  let vInf := Vesta.Jacobian.inf
  let vEdgeOk :=
    vInf.double.isInf &&
    (vInf.add v2).eq v2 && (v2.add vInf).eq v2 &&
    (vInf.addMixed gV).eq gV.toJacobian && (v2.addMixed Vesta.Affine.inf).eq v2 &&
    (v2.add v2).eq v2.double &&
    (gV.toJacobian.addMixed gV).eq v2 &&
    (v2.addMixed v2.toAffine).eq v2.double &&
    (v2.add v2.neg).isInf &&
    (v3.add v3.neg).isInf &&
    (v2.addMixed v2.toAffine.neg).isInf &&
    (gV.toJacobian.addMixed gV.neg).isInf &&
    (gV.scalarMul 0).isInf &&
    (gV.scalarMul 1).toAffine == gV &&
    (gV.scalarMul (PallasFp.ofNat 2)).toAffine == v2.toAffine &&
    (vInf.scalarMul (PallasFp.ofNat 12345)).isInf &&
    (Vesta.Affine.inf.scalarMul (PallasFp.ofNat 12345)).isInf &&
    ((v3.add v3).toAffine == v3.double.toAffine) &&
    ((v3.addMixed v3.toAffine).toAffine == v3.double.toAffine) &&
    ((v3.addMixed v3.toAffine.neg).isInf)
  expect "Vesta: edge cases (∞, P=Q, P=-Q, Z≠1, 0/1/2/max scalars)" vEdgeOk

  -- 4. Differential tests against verified CurvePoint (pointAdd, pointDouble, scalarMulBits)
  let mut st : UInt64 := 0x4355525645504153
  let mut pDiffOk := true
  let mut vDiffOk := true
  let mut pPtsJ : Array Pallas.Jacobian := #[]
  let mut vPtsJ : Array Vesta.Jacobian := #[]

  for i in [:32] do
    let (st1, aNat) := nextNat256 st
    let (st2, bNat) := nextNat256 st1
    st := st2
    let saP := VestaFp.ofNat aNat
    let sbP := VestaFp.ofNat bNat
    let saV := PallasFp.ofNat aNat
    let sbV := PallasFp.ofNat bNat

    let pA := gP.scalarMul saP
    let pB := gP.scalarMul sbP
    let pAAff := pA.toAffine
    let pBAff := pB.toAffine
    pPtsJ := pPtsJ.push pA
    if i % 7 == 0 then pPtsJ := pPtsJ.push Pallas.Jacobian.inf

    -- Compare double, add, addMixed, neg against CurvePoint PallasFp
    let cpA := pAAff.toCurvePoint
    let cpB := pBAff.toCurvePoint
    if !(pA.isOnCurve && pAAff.isOnCurve && pB.isOnCurve && pBAff.isOnCurve) then
      pDiffOk := false
    if pA.double.toAffine.toCurvePoint != pointDouble cpA then
      pDiffOk := false
    if (pA.add pB).toAffine.toCurvePoint != pointAdd cpA cpB then
      pDiffOk := false
    if (pA.addMixed pBAff).toAffine.toCurvePoint != pointAdd cpA cpB then
      pDiffOk := false
    if pA.neg.toAffine.toCurvePoint != pointNeg cpA then
      pDiffOk := false
    -- Distributivity / scalar homomorphism: [a]G + [b]G == [a + b]G and [a]([b]G) == [a*b]G
    if !(pA.add pB).eq (gP.scalarMul (saP + sbP)) then
      pDiffOk := false
    if i < 8 then
      if !(pB.scalarMul saP).eq (gP.scalarMul (saP * sbP)) then
        pDiffOk := false
      -- Compare full 255-bit scalarMul against verified CurvePoint.scalarMulBits
      let bits := natToBitsVec (F := PallasFp) 255 saP.toNat
      if pAAff.toCurvePoint != scalarMulBits gP.toCurvePoint bits then
        pDiffOk := false

    -- Same for Vesta
    let vA := gV.scalarMul saV
    let vB := gV.scalarMul sbV
    let vAAff := vA.toAffine
    let vBAff := vB.toAffine
    vPtsJ := vPtsJ.push vA
    if i % 7 == 0 then vPtsJ := vPtsJ.push Vesta.Jacobian.inf

    let cvA := vAAff.toCurvePoint
    let cvB := vBAff.toCurvePoint
    if !(vA.isOnCurve && vAAff.isOnCurve && vB.isOnCurve && vBAff.isOnCurve) then
      vDiffOk := false
    if vA.double.toAffine.toCurvePoint != pointDouble cvA then
      vDiffOk := false
    if (vA.add vB).toAffine.toCurvePoint != pointAdd cvA cvB then
      vDiffOk := false
    if (vA.addMixed vBAff).toAffine.toCurvePoint != pointAdd cvA cvB then
      vDiffOk := false
    if vA.neg.toAffine.toCurvePoint != pointNeg cvA then
      vDiffOk := false
    if !(vA.add vB).eq (gV.scalarMul (saV + sbV)) then
      vDiffOk := false
    if i < 8 then
      if !(vB.scalarMul saV).eq (gV.scalarMul (saV * sbV)) then
        vDiffOk := false
      let bitsV := natToBitsVec (F := VestaFp) 255 saV.toNat
      if vAAff.toCurvePoint != scalarMulBits gV.toCurvePoint bitsV then
        vDiffOk := false

  expect "Pallas: 32 random pairs match verified CurvePoint (double/add/addMixed/neg/scalarMulBits)" pDiffOk
  expect "Vesta:  32 random pairs match verified CurvePoint (double/add/addMixed/neg/scalarMulBits)" vDiffOk

  -- 5. Group associativity & commutativity on Jacobian points
  let pX := gP.scalarMul (VestaFp.ofNat 17)
  let pY := gP.scalarMul (VestaFp.ofNat 42)
  let pZ := gP.scalarMul (VestaFp.ofNat 99991)
  expect "Pallas: group commutativity & associativity"
    ((pX.add pY).eq (pY.add pX) &&
     ((pX.add pY).add pZ).eq (pX.add (pY.add pZ)) &&
     ((pX.sub pY).add pY).eq pX)

  let vX := gV.scalarMul (PallasFp.ofNat 17)
  let vY := gV.scalarMul (PallasFp.ofNat 42)
  let vZ := gV.scalarMul (PallasFp.ofNat 99991)
  expect "Vesta:  group commutativity & associativity"
    ((vX.add vY).eq (vY.add vX) &&
     ((vX.add vY).add vZ).eq (vX.add (vY.add vZ)) &&
     ((vX.sub vY).add vY).eq vX)

  -- 6. Montgomery batch inversion (`batchToAffine`) with mixed finite + infinity + empty + all-inf
  let pBatch := Pallas.batchToAffine pPtsJ
  let mut pBatchOk := pBatch.size == pPtsJ.size &&
    (Pallas.batchToAffine #[]).isEmpty &&
    (Pallas.batchToAffine #[Pallas.Jacobian.inf, Pallas.Jacobian.inf]) ==
      #[Pallas.Affine.inf, Pallas.Affine.inf]
  for i in [:pPtsJ.size] do
    if pBatch[i]! != pPtsJ[i]!.toAffine then pBatchOk := false
  expect "Pallas: Montgomery batchToAffine matches individual toAffine (mixed finite/inf/empty)" pBatchOk

  let vBatch := Vesta.batchToAffine vPtsJ
  let mut vBatchOk := vBatch.size == vPtsJ.size &&
    (Vesta.batchToAffine #[]).isEmpty &&
    (Vesta.batchToAffine #[Vesta.Jacobian.inf, Vesta.Jacobian.inf]) ==
      #[Vesta.Affine.inf, Vesta.Affine.inf]
  for i in [:vPtsJ.size] do
    if vBatch[i]! != vPtsJ[i]!.toAffine then vBatchOk := false
  expect "Vesta:  Montgomery batchToAffine matches individual toAffine (mixed finite/inf/empty)" vBatchOk

  failed.get

end Tests.CurvePasta
