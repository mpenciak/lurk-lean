module

public import Lurk.Nova.IPA

/-!
# Unit and Integration Tests for Blinded Schnorr ZK-IPA (`E8b`)

Tests both `Pallas.IPA` (base `Lurk.Pallas`, scalars `VestaFp`) and `Vesta.IPA`
(base `Lurk.Vesta`, scalars `PallasFp`) across:
1. `batchInvert` (empty, singleton, all-zero, mixed zeros + non-zeros in 1 inversion).
2. `deriveU?` / `deriveU` (`U_ipa` existence, on-curve, non-infinity, distinct from `ck.h` & `G_0`).
3. `foldGenScalars` and `computeFinalB` vs direct `G_0` / `b_0` halving on `k = 1..4` with
   asymmetric `rPoint` and `u`.
4. Complete IPA round-trips across `k = 1..10` (`N = 2..1024`), covering:
   - zero-blinded (`IPARandomness.zero`) and random-blinded (`IPARandomness.sample*` via
     `SeededRNG`) proofs,
   - oversized key prefix slicing (`ck.gens.size > 2^k`) matching exact-size `ck`,
   - zero-vector / infinity commitment (`C = Affine.inf`, `vEval = 0`).
5. Comprehensive negative tests: tampered `L[j]`, `R[j]`, `rSchnorr`, `z1`, `z2`, `vEval`, `C`,
   wrong `rPoint`, wrong transcript, off-curve & non-canonical infinity points on `C`, `rSchnorr`,
   `L[j]`, `R[j]`, `ck.h`, mismatched `L.size`/`R.size`, `rPoint = #[]`, and undersized `ck`.
-/

public section

namespace Tests.NovaIPA

open Lurk
open Lurk.Nova

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def isError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def natArray {F : Type} [PrimeField F] (len stride offset : Nat) : Array F :=
  Array.ofFn fun i : Fin len => ((i.val * stride + offset : Nat) : F)

private def prodArray {F : Type} [PrimeField F] (xs : Array F) : F :=
  xs.foldl (· * ·) 1

private def transcriptEq (F : Type) [PrimeField F] [TranscriptField F] (a b : ByteTranscript) : Bool :=
  (TranscriptField.squeeze (F := F) a "ipa_eq_probe").1 ==
  (TranscriptField.squeeze (F := F) b "ipa_eq_probe").1

structure IPATestBundle (Affine Jacobian Scalar CK : Type) [PrimeField Scalar] [TranscriptField Scalar] where
  name : String
  ops : IPACurveOps Affine Jacobian Scalar
  beqAff : BEq Affine
  affInf : Affine
  offCurve : Affine
  nonCanonInf : Affine
  shiftPt : Affine → Affine
  genChecked : Nat → Except String CK
  gen : Nat → CK
  ckGens : CK → Array Affine
  ckH : CK → Affine
  withGens : CK → Array Affine → CK
  withH : CK → Affine → CK
  commitBlindedAffine : CK → Array Scalar → Scalar → Affine
  commitChecked : CK → Array Scalar → Except String Jacobian
  deriveU? : Option Affine
  deriveU : Affine
  foldGenScalars : Scalar → Array Scalar → Array Scalar → Array Scalar
  computeFinalB : Array Scalar → Array Scalar → Array Scalar → Scalar
  prove : CK → ByteTranscript → Affine → Array Scalar → Scalar → Array Scalar → Scalar →
    IPARandomness Scalar → Except String (IPAProof Affine Scalar × ByteTranscript)
  verify : CK → ByteTranscript → Affine → Array Scalar → Scalar →
    IPAProof Affine Scalar → Except String ByteTranscript
  nextScalar : SeededRNG → Scalar × SeededRNG
  sampleRand : SeededRNG → Nat → IPARandomness Scalar × SeededRNG

private def pallasBundle :
    IPATestBundle Lurk.Pallas.Affine Lurk.Pallas.Jacobian VestaFp Lurk.Pallas.GeneratorParams where
  name := "Pallas.IPA"
  ops := Pallas.IPA.ops
  beqAff := inferInstance
  affInf := Lurk.Pallas.Affine.inf
  offCurve := ⟨PallasFp.one, PallasFp.one, false⟩
  nonCanonInf := ⟨PallasFp.one, PallasFp.zero, true⟩
  shiftPt p := (p.toJacobian.add Lurk.Pallas.Jacobian.generator).toAffine
  genChecked := Lurk.Pallas.GeneratorParams.generateChecked
  gen := Lurk.Pallas.GeneratorParams.generate
  ckGens ck := ck.gens
  ckH ck := ck.h
  withGens := Lurk.Pallas.GeneratorParams.withGens
  withH := Lurk.Pallas.GeneratorParams.withH
  commitBlindedAffine := Lurk.Pallas.commitBlindedAffine
  commitChecked := Lurk.Pallas.commitChecked
  deriveU? := Pallas.IPA.deriveU?
  deriveU := Pallas.IPA.deriveU
  foldGenScalars := Pallas.IPA.foldGenScalars
  computeFinalB := Pallas.IPA.computeFinalB
  prove := fun ck tr c r v a rA rand => Pallas.IPA.prove ck tr c r v a rA rand
  verify := Pallas.IPA.verify
  nextScalar := SeededRNG.nextVesta
  sampleRand := IPARandomness.sampleVesta

private def vestaBundle :
    IPATestBundle Lurk.Vesta.Affine Lurk.Vesta.Jacobian PallasFp Lurk.Vesta.GeneratorParams where
  name := "Vesta.IPA"
  ops := Vesta.IPA.ops
  beqAff := inferInstance
  affInf := Lurk.Vesta.Affine.inf
  offCurve := ⟨VestaFp.one, VestaFp.one, false⟩
  nonCanonInf := ⟨VestaFp.one, VestaFp.zero, true⟩
  shiftPt p := (p.toJacobian.add Lurk.Vesta.Jacobian.generator).toAffine
  genChecked := Lurk.Vesta.GeneratorParams.generateChecked
  gen := Lurk.Vesta.GeneratorParams.generate
  ckGens ck := ck.gens
  ckH ck := ck.h
  withGens := Lurk.Vesta.GeneratorParams.withGens
  withH := Lurk.Vesta.GeneratorParams.withH
  commitBlindedAffine := Lurk.Vesta.commitBlindedAffine
  commitChecked := Lurk.Vesta.commitChecked
  deriveU? := Vesta.IPA.deriveU?
  deriveU := Vesta.IPA.deriveU
  foldGenScalars := Vesta.IPA.foldGenScalars
  computeFinalB := Vesta.IPA.computeFinalB
  prove := fun ck tr c r v a rA rand => Vesta.IPA.prove ck tr c r v a rA rand
  verify := Vesta.IPA.verify
  nextScalar := SeededRNG.nextPallas
  sampleRand := IPARandomness.samplePallas

@[noinline] def runBatchInvertTests (F : Type) [PrimeField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let emptyRes := batchInvert (#[] : Array F)
  let zeroRes := batchInvert (#[(0 : F), 0, 0])
  let singleVal : F := ((1234567 : Nat) : F)
  let singleRes := batchInvert #[singleVal]
  let mixed : Array F := #[0, ((3 : Nat) : F), 0, ((19 : Nat) : F), ((257 : Nat) : F), 0, (-((5 : Nat) : F))]
  let mixedRes := batchInvert mixed
  let mut mixedOk := mixedRes.size == mixed.size
  for i in [:mixed.size] do
    let xi := mixed[i]!
    let yi := mixedRes[i]!
    if xi == 0 then
      if yi != 0 then mixedOk := false
    else
      if xi * yi != 1 then mixedOk := false
  expect s!"{fieldName} batchInvert: empty, all-zero, singleton, and mixed zero-skipping"
    (emptyRes.isEmpty && zeroRes == #[(0 : F), 0, 0] &&
     singleRes == #[singleVal⁻¹] && singleVal * singleRes[0]! == 1 && mixedOk)

@[noinline] def runIPABasicAndRoundTripTests {Affine Jacobian Scalar CK : Type}
    [PrimeField Scalar] [TranscriptField Scalar] [Inhabited Affine]
    (b : IPATestBundle Affine Jacobian Scalar CK) (ck : CK) (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let _ := b.beqAff

  -- 1. deriveU? / deriveU sanity
  let uOk := match b.deriveU? with
    | none => false
    | some u =>
      u == b.deriveU && b.ops.affineIsOnCurve u && u != b.affInf &&
      u != b.ckH ck && u != (b.ckGens ck)[0]!
  expect s!"{b.name}: deriveU? produces valid non-infinity curve point distinct from G_0, H" uOk

  -- 2. foldGenScalars & computeFinalB vs direct G_0 / b_0 halving on k = 1..4
  let mut foldMatchOk := true
  for k in [1, 2, 3, 4] do
    let bigK := 2 ^ k
    let rPt : Array Scalar := natArray k 7 3
    let u : Array Scalar := natArray k 11 5
    let uInv := batchInvert u
    let z1 : Scalar := ((37 : Nat) : Scalar)
    let s := b.foldGenScalars z1 u uInv
    let b0 := b.computeFinalB rPt u uInv

    let mut gCur := (b.ckGens ck).extract 0 bigK
    let mut bCur := EqPoly.evals rPt
    for j in [:k] do
      let half := gCur.size / 2
      gCur := IPACore.foldGenHalves b.ops
        (gCur.extract 0 half) (gCur.extract half (2 * half)) uInv[j]! u[j]!
      bCur := IPACore.foldScalarHalves
        (bCur.extract 0 half) (bCur.extract half (2 * half)) uInv[j]! u[j]!
    let g0Scaled := b.ops.jacToAffine (b.ops.affineScalarMul gCur[0]! z1)
    let msmG0 := match b.commitChecked ck s with
      | .ok jac => b.ops.jacToAffine jac
      | .error _ => b.affInf
    if s.size != bigK || s[0]! != z1 * prodArray uInv || s[bigK - 1]! != z1 * prodArray u ||
       msmG0 != g0Scaled || b0 != bCur[0]! then
      foldMatchOk := false
  expect s!"{b.name}: foldGenScalars & computeFinalB match direct MSB-first halving (k=1..4)"
    foldMatchOk

  -- 3. Complete round-trips across k = 1..10 (N = 2..1024), zero-blinded and random-blinded
  let tr0 := ByteTranscript.init s!"test/{b.name}"
  let mut rng := SeededRNG.ofSeed (Sha256.hashString s!"{b.name}-seed")
  let mut zeroRoundTripsOk := true
  let mut randRoundTripsOk := true

  for k in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] do
    let bigK := 2 ^ k
    let a : Array Scalar := natArray bigK 13 7
    let rPt : Array Scalar := natArray k 17 5
    let vEval := MLE.eval a rPt

    let cZero := b.commitBlindedAffine ck a 0
    match b.prove ck tr0 cZero rPt vEval a 0 IPARandomness.zero with
    | .error _ => zeroRoundTripsOk := false
    | .ok (proofZ, trPZ) =>
      if proofZ.L.size != k || proofZ.R.size != k || proofZ.rSchnorr != b.affInf then
        zeroRoundTripsOk := false
      match b.verify ck tr0 cZero rPt vEval proofZ with
      | .error _ => zeroRoundTripsOk := false
      | .ok trVZ =>
        if !transcriptEq Scalar trPZ trVZ then
          zeroRoundTripsOk := false

    let (rA, rng1) := b.nextScalar rng
    let (rand, rng2) := b.sampleRand rng1 k
    rng := rng2
    let cRand := b.commitBlindedAffine ck a rA
    match b.prove ck tr0 cRand rPt vEval a rA rand with
    | .error _ => randRoundTripsOk := false
    | .ok (proofR, trPR) =>
      if proofR.L.size != k || proofR.R.size != k ||
         proofR.rSchnorr == b.affInf || !b.ops.affineIsOnCurve proofR.rSchnorr then
        randRoundTripsOk := false
      match b.verify ck tr0 cRand rPt vEval proofR with
      | .error _ => randRoundTripsOk := false
      | .ok trVR =>
        if !transcriptEq Scalar trPR trVR then
          randRoundTripsOk := false

  expect s!"{b.name}: complete zero-blinded round-trips across k=1..10 (N=2..1024)"
    zeroRoundTripsOk
  expect s!"{b.name}: complete random-blinded round-trips across k=1..10 (N=2..1024)"
    randRoundTripsOk

  -- 4. Oversized key prefix slicing vs exact key & C=inf, a=0 edge case
  let ck8 := b.gen 8
  let a3 : Array Scalar := natArray 8 23 11
  let r3 : Array Scalar := natArray 3 9 2
  let v3 := MLE.eval a3 r3
  let rA3 : Scalar := ((42 : Nat) : Scalar)
  let c8 := b.commitBlindedAffine ck8 a3 rA3
  let (rand3, _) := b.sampleRand rng 3
  let prefixAgreeOk :=
    match b.prove ck8 tr0 c8 r3 v3 a3 rA3 rand3, b.prove ck tr0 c8 r3 v3 a3 rA3 rand3 with
    | .ok (p8, trP8), .ok (pBig, trPBig) =>
      p8 == pBig && transcriptEq Scalar trP8 trPBig &&
      (match b.verify ck8 tr0 c8 r3 v3 pBig, b.verify ck tr0 c8 r3 v3 p8 with
       | .ok trV8, .ok trVBig => transcriptEq Scalar trV8 trVBig
       | _, _ => false)
    | _, _ => false
  let zeroVec : Array Scalar := Array.replicate 8 0
  let zeroInfOk :=
    match b.prove ck tr0 b.affInf r3 0 zeroVec 0 rand3 with
    | .ok (pInf, _) =>
      match b.verify ck tr0 b.affInf r3 0 pInf with
      | .ok _ => true
      | .error _ => false
    | .error _ => false
  expect s!"{b.name}: oversized ck prefix slicing matches exact ck & handles C=inf, a=0"
    (prefixAgreeOk && zeroInfOk)

@[noinline] def runIPANegativeTests {Affine Jacobian Scalar CK : Type}
    [PrimeField Scalar] [TranscriptField Scalar] [Inhabited Affine]
    (b : IPATestBundle Affine Jacobian Scalar CK) (ck : CK) (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let _ := b.beqAff
  let tr0 := ByteTranscript.init s!"test/{b.name}/neg"
  let rng := SeededRNG.ofSeed (Sha256.hashString s!"{b.name}-neg-seed")
  let kNeg := 4
  let aNeg : Array Scalar := natArray (2 ^ kNeg) 19 3
  let rNeg : Array Scalar := natArray kNeg 7 1
  let vNeg := MLE.eval aNeg rNeg
  let (rANeg, rng1) := b.nextScalar rng
  let cNeg := b.commitBlindedAffine ck aNeg rANeg
  let (randNeg, _) := b.sampleRand rng1 kNeg
  let (proofNeg, _) ← match b.prove ck tr0 cNeg rNeg vNeg aNeg rANeg randNeg with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"{b.name} neg setup prove failed: {e}")

  let ckSmall := b.withGens ck ((b.ckGens ck).extract 0 (2 ^ kNeg - 1))

  expect s!"{b.name} (neg): tampered L[0] and L[2] rejected"
    (isError (b.verify ck tr0 cNeg rNeg vNeg
      { proofNeg with L := proofNeg.L.set! 0 (b.shiftPt proofNeg.L[0]!) }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg
      { proofNeg with L := proofNeg.L.set! 2 (b.shiftPt proofNeg.L[2]!) }))
  expect s!"{b.name} (neg): tampered R[0] and R[2] rejected"
    (isError (b.verify ck tr0 cNeg rNeg vNeg
      { proofNeg with R := proofNeg.R.set! 0 (b.shiftPt proofNeg.R[0]!) }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg
      { proofNeg with R := proofNeg.R.set! 2 (b.shiftPt proofNeg.R[2]!) }))
  expect s!"{b.name} (neg): tampered rSchnorr, z1, z2 rejected"
    (isError (b.verify ck tr0 cNeg rNeg vNeg
      { proofNeg with rSchnorr := b.shiftPt proofNeg.rSchnorr }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with z1 := proofNeg.z1 + 1 }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with z2 := proofNeg.z2 + 1 }))
  expect s!"{b.name} (neg): tampered vEval, C, wrong rPoint, wrong transcript rejected"
    (isError (b.verify ck tr0 cNeg rNeg (vNeg + 1) proofNeg) &&
     isError (b.verify ck tr0 (b.shiftPt cNeg) rNeg vNeg proofNeg) &&
     isError (b.verify ck tr0 cNeg (rNeg.set! 0 (rNeg[0]! + 1)) vNeg proofNeg) &&
     isError (b.verify ck tr0 cNeg (rNeg.set! 3 (rNeg[3]! + 1)) vNeg proofNeg) &&
     isError (b.verify ck (ByteTranscript.init "wrong") cNeg rNeg vNeg proofNeg))

  -- AUD-38 regression: hyperbola evaluation-point forgery (rPoint' ≠ rPoint with identical b_0)
  let (_, usNeg, _, _) ← match IPACore.replayVerifyTranscript b.ops.absorbPoint b.name
      tr0 b.deriveU cNeg rNeg vNeg proofNeg with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"{b.name} AUD-38 replay failed: {e}")
  let uInvsNeg := batchInvert usNeg
  let f0 := uInvsNeg[0]! * (1 - rNeg[0]!) + usNeg[0]! * rNeg[0]!
  let f1 := uInvsNeg[1]! * (1 - rNeg[1]!) + usNeg[1]! * rNeg[1]!
  let r0Cand := rNeg[0]! + 1
  let f0Cand := uInvsNeg[0]! * (1 - r0Cand) + usNeg[0]! * r0Cand
  let (r0', f0') :=
    if f0Cand == 0 then
      let alt := rNeg[0]! + ((2 : Nat) : Scalar)
      (alt, uInvsNeg[0]! * (1 - alt) + usNeg[0]! * alt)
    else
      (r0Cand, f0Cand)
  let f1' := (f0 * f1) * f0'⁻¹
  let r1' := (f1' - uInvsNeg[1]!) * (usNeg[1]! - uInvsNeg[1]!)⁻¹
  let rForged := (rNeg.set! 0 r0').set! 1 r1'
  expect s!"{b.name} (neg, AUD-38): hyperbola rPoint' forgery with equal b_0 rejected"
    (rForged != rNeg &&
     b.computeFinalB rForged usNeg uInvsNeg == b.computeFinalB rNeg usNeg uInvsNeg &&
     MLE.eval aNeg rForged != vNeg &&
     isError (b.verify ck tr0 cNeg rForged vNeg proofNeg))
  expect s!"{b.name} (neg): off-curve & non-canonical infinity points rejected everywhere"
    (isError (b.verify ck tr0 b.offCurve rNeg vNeg proofNeg) &&
     isError (b.verify ck tr0 b.nonCanonInf rNeg vNeg proofNeg) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with rSchnorr := b.offCurve }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with rSchnorr := b.nonCanonInf }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with L := proofNeg.L.set! 1 b.offCurve }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with L := proofNeg.L.set! 1 b.nonCanonInf }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with R := proofNeg.R.set! 1 b.offCurve }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with R := proofNeg.R.set! 1 b.nonCanonInf }) &&
     isError (b.verify (b.withH ck b.offCurve) tr0 cNeg rNeg vNeg proofNeg) &&
     isError (b.verify (b.withH ck b.nonCanonInf) tr0 cNeg rNeg vNeg proofNeg))
  expect s!"{b.name} (neg): mismatched L/R size, empty/wrong rPoint size, & undersized ck rejected"
    (isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with L := proofNeg.L.pop }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with L := proofNeg.L.push b.affInf }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with R := proofNeg.R.pop }) &&
     isError (b.verify ck tr0 cNeg rNeg vNeg { proofNeg with R := proofNeg.R.push b.affInf }) &&
     isError (b.verify ck tr0 cNeg #[] vNeg proofNeg) &&
     isError (b.verify ck tr0 cNeg (rNeg.push 1) vNeg proofNeg) &&
     isError (b.verify ckSmall tr0 cNeg rNeg vNeg proofNeg) &&
     isError (b.prove ckSmall tr0 cNeg rNeg vNeg aNeg rANeg randNeg) &&
     isError (b.prove ck tr0 cNeg #[] vNeg #[0] rANeg randNeg) &&
     isError (b.prove ck tr0 cNeg rNeg vNeg aNeg.pop rANeg randNeg) &&
     isError (b.prove (b.withH ck b.offCurve) tr0 cNeg rNeg vNeg aNeg rANeg randNeg))

@[noinline] private def runPallasSuite (failed : IO.Ref Nat) : IO Unit := do
  let ck ← match pallasBundle.genChecked 1024 with
    | .ok ck => pure ck
    | .error e => throw (IO.userError s!"Pallas generateChecked 1024 failed: {e}")
  runIPABasicAndRoundTripTests pallasBundle ck failed
  runIPANegativeTests pallasBundle ck failed

@[noinline] private def runVestaSuite (failed : IO.Ref Nat) : IO Unit := do
  let ck ← match vestaBundle.genChecked 1024 with
    | .ok ck => pure ck
    | .error e => throw (IO.userError s!"Vesta generateChecked 1024 failed: {e}")
  runIPABasicAndRoundTripTests vestaBundle ck failed
  runIPANegativeTests vestaBundle ck failed

/-- Run all E8b ZK-IPA tests across both `Pallas.IPA` and `Vesta.IPA`; returns failure count. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  runBatchInvertTests VestaFp "VestaFp" failed
  runBatchInvertTests PallasFp "PallasFp" failed
  runPallasSuite failed
  runVestaSuite failed
  failed.get

end Tests.NovaIPA
