module

public import Lurk.Curve.MSM
-- `import all` is used strictly in this test module to construct forged/stale `packedBases`
-- caches against `GeneratorParams`'s `private mk` constructor (AUD-28 defense-in-depth tests).
import all Lurk.Curve.Pedersen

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

  -- 6. Pedersen generator derivation (D44): on-curve, non-infinity, canonical even y, distinctness,
  --    prefix stability, and commitment homomorphism
  let pParams70 := Pallas.GeneratorParams.generate 70  -- exercises Task.spawn parallel path (n ≥ 64)
  let pParams16 := Pallas.GeneratorParams.generate 16  -- exercises sequential path (n < 64)
  let mut pGenOk := pParams70.gens.size == 70 && pParams16.gens.size == 16 &&
    pParams70.h.isOnCurve && !pParams70.h.isInf && pParams70.h.y.isEven &&
    pParams70.h == pParams16.h && pParams70.h == Pallas.deriveBlindingGenerator
  for i in [:70] do
    let g := pParams70.gens[i]!
    if !g.isOnCurve || g.isInf || !g.y.isEven || g == pParams70.h then
      pGenOk := false
    if i < 16 && g != pParams16.gens[i]! then
      pGenOk := false
  -- Pairwise distinctness on first 32 generators + H
  for i in [:32] do
    for j in [i + 1 : 32] do
      if pParams70.gens[i]! == pParams70.gens[j]! then pGenOk := false
  expect "Pallas Pedersen: Poseidon generators valid (on-curve, non-∞, even y, distinct, prefix-stable)" pGenOk

  let vParams70 := Vesta.GeneratorParams.generate 70
  let vParams16 := Vesta.GeneratorParams.generate 16
  let mut vGenOk := vParams70.gens.size == 70 && vParams16.gens.size == 16 &&
    vParams70.h.isOnCurve && !vParams70.h.isInf && vParams70.h.y.isEven &&
    vParams70.h == vParams16.h && vParams70.h == Vesta.deriveBlindingGenerator
  for i in [:70] do
    let g := vParams70.gens[i]!
    if !g.isOnCurve || g.isInf || !g.y.isEven || g == vParams70.h then
      vGenOk := false
    if i < 16 && g != vParams16.gens[i]! then
      vGenOk := false
  for i in [:32] do
    for j in [i + 1 : 32] do
      if vParams70.gens[i]! == vParams70.gens[j]! then vGenOk := false
  expect "Vesta  Pedersen: Poseidon generators valid (on-curve, non-∞, even y, distinct, prefix-stable)" vGenOk

  -- Pedersen additive homomorphism (unblinded and blinded)
  let aP := pScalars.extract 0 16
  let bP := pScalars.extract 16 32
  let abP := Array.ofFn fun i : Fin 16 => aP[i.val]! + bP[i.val]!
  let r1P := pScalars[32]!
  let r2P := pScalars[33]!
  let pPedOk :=
    (Pallas.commit pParams16 aP |>.add (Pallas.commit pParams16 bP)).eq
      (Pallas.commit pParams16 abP) &&
    (Pallas.commitBlinded pParams16 aP r1P |>.add (Pallas.commitBlinded pParams16 bP r2P)).eq
      (Pallas.commitBlinded pParams16 abP (r1P + r2P)) &&
    (Pallas.commitBlindedAffine pParams16 aP 0 == Pallas.commitAffine pParams16 aP) &&
    (Pallas.commit pParams16 (Array.replicate 16 (0 : VestaFp))).isInf &&
    (Pallas.commitBlinded pParams16 (Array.replicate 16 (0 : VestaFp)) r1P).eq
      (pParams16.h.scalarMul r1P)
  expect "Pallas Pedersen: commit & commitBlinded satisfy additive homomorphism & zero/blinding laws" pPedOk

  let aV := vScalars.extract 0 16
  let bV := vScalars.extract 16 32
  let abV := Array.ofFn fun i : Fin 16 => aV[i.val]! + bV[i.val]!
  let r1V := vScalars[32]!
  let r2V := vScalars[33]!
  let vPedOk :=
    (Vesta.commit vParams16 aV |>.add (Vesta.commit vParams16 bV)).eq
      (Vesta.commit vParams16 abV) &&
    (Vesta.commitBlinded vParams16 aV r1V |>.add (Vesta.commitBlinded vParams16 bV r2V)).eq
      (Vesta.commitBlinded vParams16 abV (r1V + r2V)) &&
    (Vesta.commitBlindedAffine vParams16 aV 0 == Vesta.commitAffine vParams16 aV) &&
    (Vesta.commit vParams16 (Array.replicate 16 (0 : PallasFp))).isInf &&
    (Vesta.commitBlinded vParams16 (Array.replicate 16 (0 : PallasFp)) r1V).eq
      (vParams16.h.scalarMul r1V)
  expect "Vesta  Pedersen: commit & commitBlinded satisfy additive homomorphism & zero/blinding laws" vPedOk

  -- 7. AUD-25: extractWindow boundary guards (1 ≤ c ≤ 63) & hashToCurveWithParams no silent fallback
  let sampleLimbs : Limbs4 :=
    ⟨0xdeadbeefcafebabe, 0x0123456789abcdef, 0xfedcba9876543210, 0x1122334455667788⟩
  let sampleNat := sampleLimbs.toNat
  let extractOk :=
    MSM.extractWindow sampleLimbs 1 0 == (sampleNat &&& 1) &&
    MSM.extractWindow sampleLimbs 1 63 == ((sampleNat >>> 63) &&& 1) &&
    MSM.extractWindow sampleLimbs 1 64 == ((sampleNat >>> 64) &&& 1) &&
    MSM.extractWindow sampleLimbs 63 0 == (sampleNat % (1 <<< 63)) &&
    MSM.extractWindow sampleLimbs 63 1 == ((sampleNat >>> 63) % (1 <<< 63)) &&
    MSM.extractWindow sampleLimbs 63 2 == ((sampleNat >>> 126) % (1 <<< 63)) &&
    MSM.extractWindow sampleLimbs 0 0 == 0 &&
    MSM.extractWindow sampleLimbs 64 0 == 0 &&
    MSM.extractWindow sampleLimbs 65 0 == 0
  expect "AUD-25: MSM.extractWindow accurate for 1 ≤ c ≤ 63 and guarded (returns 0) outside" extractOk

  let idMdsP : Vector (Vector PallasFp 3) 3 := #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]]
  let badPoseidonP : PoseidonParams PallasFp 3 :=
    { sboxExp := .pow5, halfFullRounds := 0, partialRounds := 0,
      roundConstants := #v[], mds := idMdsP }
  let mut pNonResIdx? : Option Nat := none
  for cand in [:64] do
    let x := PallasFp.ofNat cand
    if (x.sqr * x + Pallas.b).sqrtCanonical.isNone && pNonResIdx?.isNone then
      pNonResIdx? := some cand
  let pHashNoneOk := match pNonResIdx? with
    | some nrIdx => (Pallas.hashToCurveWithParams badPoseidonP 0 nrIdx).isNone
    | none => false
  let pGenCheckedOk :=
    (match Pallas.GeneratorParams.generateChecked 16 with
     | .ok ck => ck == pParams16
     | .error _ => false) &&
    (match Pallas.GeneratorParams.generateChecked 70 with
     | .ok ck => ck == pParams70
     | .error _ => false) &&
    Pallas.deriveGenerator? 0 == some pParams16.gens[0]! &&
    Pallas.deriveBlindingGenerator? == some pParams16.h
  expect "AUD-25: Pallas hashToCurveWithParams returns none on exhaustion (no Affine.generator fallback) & generateChecked works"
    (pHashNoneOk && pGenCheckedOk)

  let idMdsV : Vector (Vector VestaFp 3) 3 := #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]]
  let badPoseidonV : PoseidonParams VestaFp 3 :=
    { sboxExp := .pow5, halfFullRounds := 0, partialRounds := 0,
      roundConstants := #v[], mds := idMdsV }
  let mut vNonResIdx? : Option Nat := none
  for cand in [:64] do
    let x := VestaFp.ofNat cand
    if (x.sqr * x + Vesta.b).sqrtCanonical.isNone && vNonResIdx?.isNone then
      vNonResIdx? := some cand
  let vHashNoneOk := match vNonResIdx? with
    | some nrIdx => (Vesta.hashToCurveWithParams badPoseidonV 0 nrIdx).isNone
    | none => false
  let vGenCheckedOk :=
    (match Vesta.GeneratorParams.generateChecked 16 with
     | .ok ck => ck == vParams16
     | .error _ => false) &&
    (match Vesta.GeneratorParams.generateChecked 70 with
     | .ok ck => ck == vParams70
     | .error _ => false) &&
    Vesta.deriveGenerator? 0 == some vParams16.gens[0]! &&
    Vesta.deriveBlindingGenerator? == some vParams16.h
  expect "AUD-25: Vesta  hashToCurveWithParams returns none on exhaustion (no Affine.generator fallback) & generateChecked works"
    (vHashNoneOk && vGenCheckedOk)

  -- 8. AUD-21: checked MSM & Pedersen entrypoints reject silent vector truncation (scalars.size > bases.size)
  let isErr {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  let pBases16 := pBases.extract 0 16
  let pScalars10 := pScalars.extract 0 10
  let pScalars16 := pScalars.extract 0 16
  let pScalars17 := pScalars.extract 0 17
  let pPacked16 := Pallas.packBases pBases16
  let pParams16Unpacked : Pallas.GeneratorParams := { pParams16 with packedBases := ByteArray.empty }
  let pAud21Ok :=
    (match Pallas.msmChecked pBases16 pScalars16 with
     | .ok r => r.eq (Pallas.msm pBases16 pScalars16)
     | .error _ => false) &&
    (match Pallas.msmChecked pBases16 pScalars10 with
     | .ok r => r.eq (Pallas.msm pBases16 pScalars10)
     | .error _ => false) &&
    (match Pallas.msmPrepackedChecked pPacked16 pScalars10 with
     | .ok r => r.eq (Pallas.msmPrepacked pPacked16 pScalars10)
     | .error _ => false) &&
    isErr (Pallas.msmChecked pBases16 pScalars17) &&
    isErr (Pallas.msmWithWindowChecked 4 pBases16 pScalars17) &&
    isErr (Pallas.msmSeqWithWindowChecked 4 pBases16 pScalars17) &&
    isErr (Pallas.msmPrepackedChecked pPacked16 pScalars17) &&
    isErr (Pallas.msmPrepackedChecked (pPacked16.push 0) pScalars10) &&
    (match Pallas.commitChecked pParams16 pScalars10 with
     | .ok r => r.eq (Pallas.commit pParams16 pScalars10)
     | .error _ => false) &&
    (match Pallas.commitBlindedAffineChecked pParams16 pScalars16 r1P with
     | .ok r => r == Pallas.commitBlindedAffine pParams16 pScalars16 r1P
     | .error _ => false) &&
    (match Pallas.commitBlindedAffineChecked pParams16Unpacked pScalars16 r1P with
     | .ok r => r == Pallas.commitBlindedAffine pParams16Unpacked pScalars16 r1P
     | .error _ => false) &&
    isErr (Pallas.commitChecked pParams16 pScalars17) &&
    isErr (Pallas.commitBlindedChecked pParams16 pScalars17 r1P) &&
    isErr (Pallas.commitAffineChecked pParams16 pScalars17) &&
    isErr (Pallas.commitBlindedAffineChecked pParams16 pScalars17 r1P) &&
    isErr (Pallas.commitChecked pParams16Unpacked pScalars17)
  expect "AUD-21: Pallas checked MSM & Pedersen APIs accept ≤ bases and reject > bases / unaligned packedBases" pAud21Ok

  let vBases16 := vBases.extract 0 16
  let vScalars10 := vScalars.extract 0 10
  let vScalars16 := vScalars.extract 0 16
  let vScalars17 := vScalars.extract 0 17
  let vPacked16 := Vesta.packBases vBases16
  let vParams16Unpacked : Vesta.GeneratorParams := { vParams16 with packedBases := ByteArray.empty }
  let vAud21Ok :=
    (match Vesta.msmChecked vBases16 vScalars16 with
     | .ok r => r.eq (Vesta.msm vBases16 vScalars16)
     | .error _ => false) &&
    (match Vesta.msmChecked vBases16 vScalars10 with
     | .ok r => r.eq (Vesta.msm vBases16 vScalars10)
     | .error _ => false) &&
    (match Vesta.msmPrepackedChecked vPacked16 vScalars10 with
     | .ok r => r.eq (Vesta.msmPrepacked vPacked16 vScalars10)
     | .error _ => false) &&
    isErr (Vesta.msmChecked vBases16 vScalars17) &&
    isErr (Vesta.msmWithWindowChecked 4 vBases16 vScalars17) &&
    isErr (Vesta.msmSeqWithWindowChecked 4 vBases16 vScalars17) &&
    isErr (Vesta.msmPrepackedChecked vPacked16 vScalars17) &&
    isErr (Vesta.msmPrepackedChecked (vPacked16.push 0) vScalars10) &&
    (match Vesta.commitChecked vParams16 vScalars10 with
     | .ok r => r.eq (Vesta.commit vParams16 vScalars10)
     | .error _ => false) &&
    (match Vesta.commitBlindedAffineChecked vParams16 vScalars16 r1V with
     | .ok r => r == Vesta.commitBlindedAffine vParams16 vScalars16 r1V
     | .error _ => false) &&
    (match Vesta.commitBlindedAffineChecked vParams16Unpacked vScalars16 r1V with
     | .ok r => r == Vesta.commitBlindedAffine vParams16Unpacked vScalars16 r1V
     | .error _ => false) &&
    isErr (Vesta.commitChecked vParams16 vScalars17) &&
    isErr (Vesta.commitBlindedChecked vParams16 vScalars17 r1V) &&
    isErr (Vesta.commitAffineChecked vParams16 vScalars17) &&
    isErr (Vesta.commitBlindedAffineChecked vParams16 vScalars17 r1V) &&
    isErr (Vesta.commitChecked vParams16Unpacked vScalars17)
  expect "AUD-21: Vesta  checked MSM & Pedersen APIs accept ≤ bases and reject > bases / unaligned packedBases" vAud21Ok

  -- 9. AUD-34: Production-path MSM & prepacked/commit oracle tests at c ∈ {10, 12, 13},
  --    parallel packer threshold (n ≥ 2048), and 3-split path (n ≥ 32768).
  --    Uses a known-discrete-log basis P_i = [e_i] · G (with injected ∞ and -P_j entries) so the
  --    independent ground-truth oracle is [∑ s_i * e_i] · G (O(n) field ops + 1 scalarMul), plus
  --    direct `msmNaive` checks at n = 600 (c = 10) including Poseidon `commit`.
  let mkKnownDlogPallas (n : Nat) (seed : UInt64) :
      Array Pallas.Affine × Array VestaFp × Pallas.Jacobian := Id.run do
    let mut basesJ : Array Pallas.Jacobian := Array.mkEmpty n
    let mut scalars : Array VestaFp := Array.mkEmpty n
    let mut cur := Pallas.Jacobian.generator
    let mut e : VestaFp := VestaFp.one
    let mut accScalar : VestaFp := VestaFp.zero
    let mut s := seed
    for i in [:n] do
      let (s1, w) := nextNat256 s
      s := s1
      let sc : VestaFp :=
        if i == 0 then VestaFp.zero
        else if i == 1 then VestaFp.one
        else if i == 2 then VestaFp.neg VestaFp.one
        else VestaFp.ofNat w
      scalars := scalars.push sc
      if i == 7 || i == n / 2 || i == n - 3 then
        basesJ := basesJ.push Pallas.Jacobian.inf
      else if i == 13 || i == n / 3 then
        basesJ := basesJ.push cur.neg
        accScalar := accScalar - sc * e
      else
        basesJ := basesJ.push cur
        accScalar := accScalar + sc * e
      if i % 16 == 0 then
        cur := cur.double
        e := e + e
      else
        cur := cur.add Pallas.Jacobian.generator
        e := e + VestaFp.one
    let bases := Pallas.batchToAffine basesJ
    let expected := Pallas.Affine.generator.scalarMul accScalar
    return (bases, scalars, expected)

  let mkKnownDlogVesta (n : Nat) (seed : UInt64) :
      Array Vesta.Affine × Array PallasFp × Vesta.Jacobian := Id.run do
    let mut basesJ : Array Vesta.Jacobian := Array.mkEmpty n
    let mut scalars : Array PallasFp := Array.mkEmpty n
    let mut cur := Vesta.Jacobian.generator
    let mut e : PallasFp := PallasFp.one
    let mut accScalar : PallasFp := PallasFp.zero
    let mut s := seed
    for i in [:n] do
      let (s1, w) := nextNat256 s
      s := s1
      let sc : PallasFp :=
        if i == 0 then PallasFp.zero
        else if i == 1 then PallasFp.one
        else if i == 2 then PallasFp.neg PallasFp.one
        else PallasFp.ofNat w
      scalars := scalars.push sc
      if i == 7 || i == n / 2 || i == n - 3 then
        basesJ := basesJ.push Vesta.Jacobian.inf
      else if i == 13 || i == n / 3 then
        basesJ := basesJ.push cur.neg
        accScalar := accScalar - sc * e
      else
        basesJ := basesJ.push cur
        accScalar := accScalar + sc * e
      if i % 16 == 0 then
        cur := cur.double
        e := e + e
      else
        cur := cur.add Vesta.Jacobian.generator
        e := e + PallasFp.one
    let bases := Vesta.batchToAffine basesJ
    let expected := Vesta.Affine.generator.scalarMul accScalar
    return (bases, scalars, expected)

  -- Verify window thresholds match the tested sizes
  expect "AUD-34: optimalWindowBits thresholds (600 -> 10, 2100 -> 12, 32768 -> 13)"
    (MSM.optimalWindowBits 600 == 10 &&
     MSM.optimalWindowBits 2100 == 12 &&
     MSM.optimalWindowBits 32768 == 13)

  -- n = 600 (c = 10): check msm, msmPrepacked, msmNaive, and Poseidon GeneratorParams.commit
  let (pB600, pS600, pExp600) := mkKnownDlogPallas 600 0x4155443334500600
  let pCk600 := Pallas.GeneratorParams.generate 600
  let pCommit600Ok := (Pallas.commit pCk600 pS600).eq (Pallas.msmNaive pCk600.gens pS600)
  expect "AUD-34 Pallas MSM (n=600, c=10): msm, msmPrepacked, commit match msmNaive & exact dlog oracle"
    ((Pallas.msm pB600 pS600).eq pExp600 &&
     (Pallas.msmPrepacked (Pallas.packBases pB600) pS600).eq pExp600 &&
     (Pallas.msmNaive pB600 pS600).eq pExp600 &&
     pCommit600Ok)

  let (vB600, vS600, vExp600) := mkKnownDlogVesta 600 0x4155443334560600
  let vCk600 := Vesta.GeneratorParams.generate 600
  let vCommit600Ok := (Vesta.commit vCk600 vS600).eq (Vesta.msmNaive vCk600.gens vS600)
  expect "AUD-34 Vesta  MSM (n=600, c=10): msm, msmPrepacked, commit match msmNaive & exact dlog oracle"
    ((Vesta.msm vB600 vS600).eq vExp600 &&
     (Vesta.msmPrepacked (Vesta.packBases vB600) vS600).eq vExp600 &&
     (Vesta.msmNaive vB600 vS600).eq vExp600 &&
     vCommit600Ok)

  -- n = 2100 (c = 12, parallel packer threshold n ≥ 2048)
  let (pB2100, pS2100, pExp2100) := mkKnownDlogPallas 2100 0x4155443334502100
  expect "AUD-34 Pallas MSM (n=2100, c=12, parallel packer): msm & msmPrepacked match exact dlog oracle"
    ((Pallas.msm pB2100 pS2100).eq pExp2100 &&
     (Pallas.msmPrepacked (Pallas.packBases pB2100) pS2100).eq pExp2100)

  let (vB2100, vS2100, vExp2100) := mkKnownDlogVesta 2100 0x4155443334562100
  expect "AUD-34 Vesta  MSM (n=2100, c=12, parallel packer): msm & msmPrepacked match exact dlog oracle"
    ((Vesta.msm vB2100 vS2100).eq vExp2100 &&
     (Vesta.msmPrepacked (Vesta.packBases vB2100) vS2100).eq vExp2100)

  -- n = 32768 (c = 13, 3-split path n ≥ 32768)
  let (pB32k, pS32k, pExp32k) := mkKnownDlogPallas 32768 0x4155443334508000
  expect "AUD-34 Pallas MSM (n=32768, c=13, 3-split): msm & msmPrepacked match exact dlog oracle"
    ((Pallas.msm pB32k pS32k).eq pExp32k &&
     (Pallas.msmPrepacked (Pallas.packBases pB32k) pS32k).eq pExp32k)

  let (vB32k, vS32k, vExp32k) := mkKnownDlogVesta 32768 0x4155443334568000
  expect "AUD-34 Vesta  MSM (n=32768, c=13, 3-split): msm & msmPrepacked match exact dlog oracle"
    ((Vesta.msm vB32k vS32k).eq vExp32k &&
     (Vesta.msmPrepacked (Vesta.packBases vB32k) vS32k).eq vExp32k)

  -- 10. AUD-28: GeneratorParams smart constructors, validation, normalization, & cache-excluding BEq
  let pForgedZero : Pallas.GeneratorParams :=
    { pParams16 with packedBases := ByteArray.mk (Array.replicate (16 * 64) 0) }
  let pStaleCache : Pallas.GeneratorParams :=
    { pParams16 with gens := pParams16.gens.set! 0 pParams16.gens[0]!.neg }
  let pWithGens := pParams16.withGens (pParams16.gens.set! 0 pParams16.gens[0]!.neg)
  let pWithH := pParams16.withH pParams16.h.neg
  let pOfGens := Pallas.GeneratorParams.ofGens pB2100 pParams16.h
  let pAud28Ok :=
    pParams16.isValidPackedBases &&
    pParams70.isValidPackedBases &&
    (default : Pallas.GeneratorParams).isValidPackedBases &&
    !pForgedZero.isValidPackedBases &&
    !pStaleCache.isValidPackedBases &&
    !pParams16Unpacked.isValidPackedBases &&
    pForgedZero.normalize.isValidPackedBases &&
    pStaleCache.normalize.isValidPackedBases &&
    pWithGens.isValidPackedBases &&
    pWithH.isValidPackedBases &&
    pOfGens.isValidPackedBases &&
    -- Cache-excluding BEq: identical (gens, h) compare equal even when packedBases differs
    (pParams16 == pParams16Unpacked) &&
    (pParams16 == pForgedZero) &&
    (pParams16 == pForgedZero.normalize) &&
    (pParams16 != pWithGens) &&
    (pParams16 != pWithH) &&
    -- Forged all-zero packedBases yields ∞ commitment until normalized; normalize & withGens commit accurately
    (Pallas.commit pForgedZero pScalars16).isInf &&
    (Pallas.commit pForgedZero.normalize pScalars16).eq (Pallas.msmNaive pParams16.gens pScalars16) &&
    (Pallas.commit pWithGens pScalars16).eq (Pallas.msmNaive pWithGens.gens pScalars16) &&
    (Pallas.commit pOfGens pS2100).eq pExp2100
  expect "AUD-28 Pallas: GeneratorParams ofGens/withGens/withH/normalize/isValidPackedBases & cache-excluding BEq"
    pAud28Ok

  let vForgedZero : Vesta.GeneratorParams :=
    { vParams16 with packedBases := ByteArray.mk (Array.replicate (16 * 64) 0) }
  let vStaleCache : Vesta.GeneratorParams :=
    { vParams16 with gens := vParams16.gens.set! 0 vParams16.gens[0]!.neg }
  let vWithGens := vParams16.withGens (vParams16.gens.set! 0 vParams16.gens[0]!.neg)
  let vWithH := vParams16.withH vParams16.h.neg
  let vOfGens := Vesta.GeneratorParams.ofGens vB2100 vParams16.h
  let vAud28Ok :=
    vParams16.isValidPackedBases &&
    vParams70.isValidPackedBases &&
    (default : Vesta.GeneratorParams).isValidPackedBases &&
    !vForgedZero.isValidPackedBases &&
    !vStaleCache.isValidPackedBases &&
    !vParams16Unpacked.isValidPackedBases &&
    vForgedZero.normalize.isValidPackedBases &&
    vStaleCache.normalize.isValidPackedBases &&
    vWithGens.isValidPackedBases &&
    vWithH.isValidPackedBases &&
    vOfGens.isValidPackedBases &&
    (vParams16 == vParams16Unpacked) &&
    (vParams16 == vForgedZero) &&
    (vParams16 == vForgedZero.normalize) &&
    (vParams16 != vWithGens) &&
    (vParams16 != vWithH) &&
    (Vesta.commit vForgedZero vScalars16).isInf &&
    (Vesta.commit vForgedZero.normalize vScalars16).eq (Vesta.msmNaive vParams16.gens vScalars16) &&
    (Vesta.commit vWithGens vScalars16).eq (Vesta.msmNaive vWithGens.gens vScalars16) &&
    (Vesta.commit vOfGens vS2100).eq vExp2100
  expect "AUD-28 Vesta:  GeneratorParams ofGens/withGens/withH/normalize/isValidPackedBases & cache-excluding BEq"
    vAud28Ok

  failed.get

end Tests.CurveMSM
