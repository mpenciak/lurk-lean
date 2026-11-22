module

public import Lurk.Curve.MSM

/-!
# Differential Tests for Parallel Signed-Bucket Pippenger MSM (`Pallas` and `Vesta`)

Tests:
- Signed-digit window recoding identity `∑ d_w · 2^(w·c) = s` across window widths `c = 2..16`
  and boundary/random 255-bit scalars.
- Parallel `msm` / `msmWithWindow` and sequential `msmSeqWithWindow` vs. naive `∑ s_i · P_i`
  across sizes (`0, 1, 2, 3, 17, 64, 129, 256`), window widths (`2, 3, 4, 5, 7, 8, 12, 15, 16`),
  and edge cases (infinity bases, zero/one/max scalars, duplicate bases, opposite bases `P` and `-P`).
-/

public section

namespace Tests.CurveMSM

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

/-- Verify signed-digit recoding reconstructs `s.toNat` with every magnitude in `[0, 2^(c-1)]`. -/
private def checkRecoding (s : Limbs4) (c : Nat) : Bool := Id.run do
  let nw := MSM.numWindows c
  let half := 1 <<< (c - 1)
  let mut acc : Int := 0
  let mut weight : Int := 1
  let step : Int := (1 <<< c : Nat)
  for w in [:nw] do
    let (isNeg, mag) := MSM.signedWindowDigit s c w
    if mag > half then return false
    let d : Int := if isNeg then -(mag : Int) else (mag : Int)
    acc := acc + d * weight
    weight := weight * step
  return acc == (s.toNat : Int)

/-- Run all MSM differential tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- 1. Signed-digit recoding identity across window widths c = 2..16
  let widths := #[2, 3, 4, 5, 7, 8, 12, 15, 16]
  let mut recodeScalars : Array Limbs4 := #[
    Limbs4.zero,
    Limbs4.one,
    Limbs4.ofNat 2,
    Limbs4.ofNat ((1 <<< 64) - 1),
    Limbs4.ofNat ((1 <<< 128) - 1),
    Limbs4.ofNat ((1 <<< 192) - 1),
    (VestaFp.neg VestaFp.one).toLimbs4,
    (PallasFp.neg PallasFp.one).toLimbs4
  ]
  let mut st : UInt64 := 0x4d534d5245434f44
  for _ in [:64] do
    let (st1, n) := nextNat256 st
    st := st1
    recodeScalars := recodeScalars.push (VestaFp.ofNat n).toLimbs4
  let mut recodeOk := true
  for c in widths do
    for s in recodeScalars do
      if !checkRecoding s c then recodeOk := false
  expect "MSM: signed-digit recoding exact across c ∈ {2,3,4,5,7,8,12,15,16} and 72 scalars" recodeOk

  -- 2. Generate 256 deterministic non-trivial bases and random scalars on Pallas & Vesta
  let nMax := 256
  let mut pBasesJ : Array Pallas.Jacobian := Array.mkEmpty nMax
  let mut vBasesJ : Array Vesta.Jacobian := Array.mkEmpty nMax
  let mut pScalars : Array VestaFp := Array.mkEmpty nMax
  let mut vScalars : Array PallasFp := Array.mkEmpty nMax
  let mut curP := Pallas.Jacobian.generator
  let mut curV := Vesta.Jacobian.generator
  for _ in [:nMax] do
    let (st1, a) := nextNat256 st
    let (st2, b) := nextNat256 st1
    st := st2
    pBasesJ := pBasesJ.push curP
    vBasesJ := vBasesJ.push curV
    pScalars := pScalars.push (VestaFp.ofNat a)
    vScalars := vScalars.push (PallasFp.ofNat b)
    curP := curP.add Pallas.Jacobian.generator
    curV := curV.add Vesta.Jacobian.generator
  let pBases := Pallas.batchToAffine pBasesJ
  let vBases := Vesta.batchToAffine vBasesJ

  -- 3. Differential test across sizes (0, 1, 2, 3, 17, 64, 129, 256)
  let sizes := #[0, 1, 2, 3, 17, 64, 129, 256]
  let mut pSizeOk := true
  let mut vSizeOk := true
  for n in sizes do
    let pb := pBases.extract 0 n
    let ps := pScalars.extract 0 n
    let expP := Pallas.msmNaive pb ps
    if !(Pallas.msm pb ps).eq expP then pSizeOk := false
    if !(Pallas.msmSeqWithWindow (MSM.optimalWindowBits n) pb ps).eq expP then pSizeOk := false

    let vb := vBases.extract 0 n
    let vs := vScalars.extract 0 n
    let expV := Vesta.msmNaive vb vs
    if !(Vesta.msm vb vs).eq expV then vSizeOk := false
    if !(Vesta.msmSeqWithWindow (MSM.optimalWindowBits n) vb vs).eq expV then vSizeOk := false
  expect "Pallas MSM: parallel & sequential match naive across sizes {0,1,2,3,17,64,129,256}" pSizeOk
  expect "Vesta  MSM: parallel & sequential match naive across sizes {0,1,2,3,17,64,129,256}" vSizeOk

  -- 4. Differential test across window widths c ∈ {2, 3, 4, 5, 7, 8, 12, 15, 16} (n = 75)
  let pb75 := pBases.extract 0 75
  let ps75 := pScalars.extract 0 75
  let expP75 := Pallas.msmNaive pb75 ps75
  let vb75 := vBases.extract 0 75
  let vs75 := vScalars.extract 0 75
  let expV75 := Vesta.msmNaive vb75 vs75
  let mut pWidthOk := true
  let mut vWidthOk := true
  for c in widths do
    if !(Pallas.msmWithWindow c pb75 ps75).eq expP75 then pWidthOk := false
    if !(Pallas.msmSeqWithWindow c pb75 ps75).eq expP75 then pWidthOk := false
    if !(Vesta.msmWithWindow c vb75 vs75).eq expV75 then vWidthOk := false
    if !(Vesta.msmSeqWithWindow c vb75 vs75).eq expV75 then vWidthOk := false
  expect "Pallas MSM: parallel & sequential match naive across c ∈ {2,3,4,5,7,8,12,15,16}" pWidthOk
  expect "Vesta  MSM: parallel & sequential match naive across c ∈ {2,3,4,5,7,8,12,15,16}" vWidthOk

  -- 5. Edge cases: all-zero, all-one, max scalars, infinity bases, duplicate & opposite bases
  let gP := Pallas.Affine.generator
  let qMax := VestaFp.neg VestaFp.one
  let pEdgeBases : Array Pallas.Affine := #[
    Pallas.Affine.inf, gP, gP, gP.neg, pBases[5]!, pBases[5]!, pBases[5]!.neg, Pallas.Affine.inf
  ]
  let pEdgeScalars : Array VestaFp := #[
    qMax, 0, 1, 1, qMax, qMax, qMax, VestaFp.ofNat 42
  ]
  let pEdgeOk :=
    (Pallas.msm pEdgeBases pEdgeScalars).eq (Pallas.msmNaive pEdgeBases pEdgeScalars) &&
    (Pallas.msmWithWindow 4 pEdgeBases pEdgeScalars).eq (Pallas.msmNaive pEdgeBases pEdgeScalars) &&
    (Pallas.msm (pBases.extract 0 16) (Array.replicate 16 (0 : VestaFp))).isInf &&
    (Pallas.msm (Array.replicate 16 Pallas.Affine.inf) (pScalars.extract 0 16)).isInf &&
    -- Duplicate base G with identical scalar 7 → bucket doubling inside addMixed
    (Pallas.msm (Array.replicate 8 gP) (Array.replicate 8 (VestaFp.ofNat 7))).eq
      (gP.scalarMul (VestaFp.ofNat 56)) &&
    -- Opposite bases G and -G with identical scalar → bucket cancellation to ∞
    (Pallas.msm #[gP, gP.neg, gP, gP.neg] (Array.replicate 4 qMax)).isInf
  expect "Pallas MSM: edge cases (∞ bases, 0/1/max scalars, duplicate & opposite bases)" pEdgeOk

  let gV := Vesta.Affine.generator
  let pMax := PallasFp.neg PallasFp.one
  let vEdgeBases : Array Vesta.Affine := #[
    Vesta.Affine.inf, gV, gV, gV.neg, vBases[5]!, vBases[5]!, vBases[5]!.neg, Vesta.Affine.inf
  ]
  let vEdgeScalars : Array PallasFp := #[
    pMax, 0, 1, 1, pMax, pMax, pMax, PallasFp.ofNat 42
  ]
  let vEdgeOk :=
    (Vesta.msm vEdgeBases vEdgeScalars).eq (Vesta.msmNaive vEdgeBases vEdgeScalars) &&
    (Vesta.msmWithWindow 4 vEdgeBases vEdgeScalars).eq (Vesta.msmNaive vEdgeBases vEdgeScalars) &&
    (Vesta.msm (vBases.extract 0 16) (Array.replicate 16 (0 : PallasFp))).isInf &&
    (Vesta.msm (Array.replicate 16 Vesta.Affine.inf) (vScalars.extract 0 16)).isInf &&
    (Vesta.msm (Array.replicate 8 gV) (Array.replicate 8 (PallasFp.ofNat 7))).eq
      (gV.scalarMul (PallasFp.ofNat 56)) &&
    (Vesta.msm #[gV, gV.neg, gV, gV.neg] (Array.replicate 4 pMax)).isInf
  expect "Vesta  MSM: edge cases (∞ bases, 0/1/max scalars, duplicate & opposite bases)" vEdgeOk

  failed.get

end Tests.CurveMSM
