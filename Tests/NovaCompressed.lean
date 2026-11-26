module

public import Lurk.Nova.CompressedSNARK

/-!
# Comprehensive Tests for ZK `RelaxedNIFS`, Relaxed-R1CS `Spartan`, and `CompressedSNARK` (`E8c`)

Covers both curve halves (`Pallas` / `VestaFp` and `Vesta` / `PallasFp`), binary wire codecs,
non-malleability invariants, zero-knowledge randomization, and end-to-end IVC compression.
-/

public section

namespace Tests.NovaCompressed

open Lurk
open Lurk.Nova

/-! ## Local Test Harness & Shared Fixtures -/

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def unwrap! {α : Type} (label : String) : Except String α → IO α
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{label}: unexpected error: {e}")

private def isError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def isOkEq {α : Type} [BEq α] (r : Except String α) (expected : α) : Bool :=
  match r with
  | .ok v => v == expected
  | .error _ => false

private def transcriptEq (F : Type) [PrimeField F] [TranscriptField F] (a b : ByteTranscript) : Bool :=
  (TranscriptField.squeeze (F := F) a "nova_compressed_eq_probe").1 ==
  (TranscriptField.squeeze (F := F) b "nova_compressed_eq_probe").1

private def shiftPallas (p : Lurk.Pallas.Affine) : Lurk.Pallas.Affine :=
  (p.toJacobian.add Lurk.Pallas.Affine.generator.toJacobian).toAffine

private def shiftVesta (p : Lurk.Vesta.Affine) : Lurk.Vesta.Affine :=
  (p.toJacobian.add Lurk.Vesta.Affine.generator.toJacobian).toAffine

private def offCurvePallas : Lurk.Pallas.Affine :=
  ⟨0, 0, false⟩

private def offCurveVesta : Lurk.Vesta.Affine :=
  ⟨0, 0, false⟩

private def synthTestEval {F : Type} [PrimeField F] (x auxHint : F) : F :=
  let t := x * x * x + x + (5 : Nat)
  t * t + (3 : Nat) * x + (1 : Nat) + auxHint

/-- Small non-trivial circuit with `numPub = 2`, `numAux ≥ 3`, and `numCons ≥ 5` so
`numRoundsX ≠ numRoundsW` (exercising `liftPointMSB` padding and sparse R1CS shapes). -/
private def synthTestCircuit {F : Type} [PrimeField F] : Circuit F (F × F) Unit :=
  scope "synthTest" do
    let x := pubInput 0
    let y := pubInput 1
    let x2 ← square x
    let x3 ← mul x2 x
    let t ← materialize (x3 + x + Lin.const ((5 : Nat) : F)) "t"
    let t2 ← square t
    let hint ← alloc fun inp _ => inp.2
    let hintCheck ← mul hint (Lin.const 1 + hint - hint)
    assertEq hintCheck hint "hint self check"
    enforce (x + Lin.const 1) (Lin.const 1) (x + Lin.const 1) "x+1 check"
    enforce (t + x) (Lin.const 1) (t + x) "t+x check"
    assertEq (t2 + Lin.scale ((3 : Nat) : F) x + Lin.const 1 + hint) y "synthTest output"

private def cubicStep : StepCircuit 1 where
  synthesize z := scope "cubicStep" do
    let x := z[0]
    let x2 ← square x
    let x3 ← mul x2 x
    pure #v[x3 + x + .const (VestaFp.ofNat 5)]

private def cubicNative (x : VestaFp) : VestaFp :=
  x * x * x + x + VestaFp.ofNat 5

private def cubicIter (n : Nat) (x : VestaFp) : VestaFp :=
  match n with
  | 0 => x
  | k + 1 => cubicNative (cubicIter k x)

private def altCubicStep : StepCircuit 1 where
  synthesize z := scope "altCubicStep" do
    let x := z[0]
    let x2 ← square x
    let x3 ← mul x2 x
    pure #v[x3 + x + .const (VestaFp.ofNat 7)]

private def fibStep : StepCircuit 2 where
  synthesize z := scope "fibStep" do
    let a := z[0]
    let b := z[1]
    let next ← materialize (a + b) "fib next"
    pure #v[b, next]

private def sqrtHintStep : StepCircuitWithAdvice 1 VestaFp where
  synthesize getHint z := scope "sqrtHintStep" do
    let r ← alloc fun h _ => getHint h
    let r2 ← square r
    assertEq r2 z[0] "r^2 = z"
    pure #v[r + .const (VestaFp.ofNat 5)]

private def nonZeroBlinding (stepIdx : Nat) : BlindingSchedule where
  rW1 := VestaFp.ofNat (101 + stepIdx)
  rT1 := VestaFp.ofNat (203 + stepIdx)
  rW2 := PallasFp.ofNat (307 + stepIdx)
  rT2 := PallasFp.ofNat (409 + stepIdx)
  rNext1 := VestaFp.ofNat (521 + stepIdx)
  rNext2 := PallasFp.ofNat (631 + stepIdx)

private def findNonSquareXRHS {F : Type} [PrimeField F] (b : F) (sqrtCanon : F → Option F)
    (start : Nat := 0) : Nat → Option F
  | 0 => none
  | rem + 1 =>
    let x : F := (start : Nat)
    if (sqrtCanon (x * x * x + b)).isNone then some x
    else findNonSquareXRHS b sqrtCanon (start + 1) rem

/-! ## 1. RelaxedNIFS Tests (Pallas & Vesta) -/

@[noinline] private def runRelaxedNIFSPallasTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let c ← unwrap! "compile Pallas synthTest"
    (synthTestCircuit (F := VestaFp) |>.compile 2)
  let shape := R1CSShape.ofCompiled c
  let ck ← unwrap! "Pallas gen ck" (Lurk.Pallas.GeneratorParams.generateChecked shape.ipaKeySize)
  let mkInst := fun (x h rW : VestaFp) =>
    let inp := (x, h)
    let pub := #[x, synthTestEval x h]
    let w := R1CSWitness.ofCompiled c inp pub rW
    let u := Nova.Pallas.commitWitness ck w pub
    (Nova.Pallas.RelaxedR1CSInstance.fromR1CS u, RelaxedR1CSWitness.fromR1CS shape w)
  let (u0, w0) := mkInst (VestaFp.ofNat 3) (VestaFp.ofNat 7) (VestaFp.ofNat 11)
  let (u1Raw, w1Raw) := mkInst (VestaFp.ofNat 5) (VestaFp.ofNat 13) (VestaFp.ofNat 17)
  let tr0 := ByteTranscript.init "test/rnifs/pallas"
  let (_, u1Fold, w1Fold, _) ← unwrap! "Pallas RelaxedNIFS prep fold"
    (Nova.Pallas.RelaxedNIFS.prove shape ck tr0 u0 w0 u1Raw w1Raw (VestaFp.ofNat 19))
  expect "Pallas RelaxedNIFS: non-unit non-zero E prep satisfies isSatRelaxed"
    (Nova.Pallas.isSatRelaxed shape ck u1Fold w1Fold && u1Fold.u != 1 && u1Fold.u != 0)

  -- Deterministic zero seed
  let (uZ, wZ) ← unwrap! "Pallas sampleRandom zero"
    (Nova.Pallas.sampleRandomSatisfyingRelaxed shape ck RandomRelaxedSeed.zero)
  expect "Pallas sampleRandom zero: satisfies isSatRelaxed"
    (Nova.Pallas.isSatRelaxed shape ck uZ wZ)
  let (pfZ, uStarZ, wStarZ, trProveZ) ← unwrap! "Pallas RelaxedNIFS zero prove"
    (Nova.Pallas.RelaxedNIFS.prove shape ck tr0 u1Fold w1Fold uZ wZ 0)
  let (uVerZ, trVerZ) ← unwrap! "Pallas RelaxedNIFS zero verify"
    (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold pfZ)
  expect "Pallas RelaxedNIFS zero: verify matches prove and preserves isSatRelaxed"
    (uVerZ == uStarZ && transcriptEq VestaFp trProveZ trVerZ &&
      Nova.Pallas.isSatRelaxed shape ck uStarZ wStarZ)

  -- Random seed via SeededRNG
  let rng := SeededRNG.ofSeed "rnifs_pallas_seed".toUTF8
  let (rnd, _) := RandomRelaxedSeed.sampleVesta rng shape.numAux shape.numPub
  let (uR, wR) ← unwrap! "Pallas sampleRandom non-zero"
    (Nova.Pallas.sampleRandomSatisfyingRelaxed shape ck rnd)
  expect "Pallas sampleRandom non-zero: satisfies isSatRelaxed"
    (Nova.Pallas.isSatRelaxed shape ck uR wR)
  let (pfR, uStarR, wStarR, trProveR) ← unwrap! "Pallas RelaxedNIFS non-zero prove"
    (Nova.Pallas.RelaxedNIFS.prove shape ck tr0 u1Fold w1Fold uR wR rnd.rT)
  let (uVerR, trVerR) ← unwrap! "Pallas RelaxedNIFS non-zero verify"
    (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold pfR)
  expect "Pallas RelaxedNIFS non-zero: verify matches, masks fields, preserves isSatRelaxed"
    (uVerR == uStarR && transcriptEq VestaFp trProveR trVerR &&
      uStarR.u != u1Fold.u && uStarR.x != u1Fold.x &&
      uStarR.commW != u1Fold.commW && uStarR.commE != u1Fold.commE &&
      Nova.Pallas.isSatRelaxed shape ck uStarR wStarR)

  -- Negative checks
  let badSeed : RandomRelaxedSeed VestaFp := { rnd with W := rnd.W.push 0 }
  expect "Pallas RelaxedNIFS (neg): rejects mismatched RandomRelaxedSeed length"
    (isError (Nova.Pallas.sampleRandomSatisfyingRelaxed shape ck badSeed))
  expect "Pallas RelaxedNIFS (neg): rejects off-curve commT / U2 points"
    (isError (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold { pfR with commT := offCurvePallas }) &&
     isError (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold
       { pfR with U2 := { pfR.U2 with commW := offCurvePallas } }) &&
     isError (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold
       { pfR with U2 := { pfR.U2 with commE := offCurvePallas } }) &&
     isError (Nova.Pallas.RelaxedNIFS.verify tr0
       { u1Fold with commW := offCurvePallas } pfR))
  expect "Pallas RelaxedNIFS (neg): rejects mismatched U1/U2 public IO arity"
    (isError (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold
      { pfR with U2 := { pfR.U2 with x := pfR.U2.x.push 0 } }))
  let (uBadT, _) ← unwrap! "Pallas RelaxedNIFS tampered commT"
    (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold { pfR with commT := shiftPallas pfR.commT })
  let (uBadU2, _) ← unwrap! "Pallas RelaxedNIFS tampered U2.u"
    (Nova.Pallas.RelaxedNIFS.verify tr0 u1Fold { pfR with U2 := { pfR.U2 with u := pfR.U2.u + 1 } })
  let (uBadTr, trBad) ← unwrap! "Pallas RelaxedNIFS wrong transcript"
    (Nova.Pallas.RelaxedNIFS.verify (tr0.absorbU64 "bad" 1) u1Fold pfR)
  expect "Pallas RelaxedNIFS (neg): tampered commT, U2, or transcript changes U* & falsifies isSatRelaxed"
    (uBadT != uStarR && !Nova.Pallas.isSatRelaxed shape ck uBadT wStarR &&
     uBadU2 != uStarR && !Nova.Pallas.isSatRelaxed shape ck uBadU2 wStarR &&
     uBadTr != uStarR && !transcriptEq VestaFp trBad trProveR)

  -- AUD-38 regression: standalone U1 = -ρ·U2 cancellation forgery fails because U1 is bound in challenge
  let uDef := Nova.Pallas.RelaxedR1CSInstance.default shape.numPub
  let wDef := RelaxedR1CSWitness.default shape (F := VestaFp)
  let (rhoGuess, _) := Nova.Pallas.RelaxedNIFS.challenge tr0 uDef uR Lurk.Pallas.Affine.inf
  let negRho := -rhoGuess
  let negRho2 := -(rhoGuess * rhoGuess)
  let u1Forged : Nova.Pallas.RelaxedR1CSInstance := {
    commW := (uR.commW.scalarMul negRho).toAffine
    commE := (uR.commE.scalarMul negRho2).toAffine
    u := negRho * uR.u
    x := uR.x.map (negRho * ·)
  }
  let uCancelCheck := Nova.Pallas.RelaxedNIFS.foldInstance u1Forged uR Lurk.Pallas.Affine.inf rhoGuess
  let (uStarForged, _) ← unwrap! "Pallas RelaxedNIFS AUD-38 verify forged U1"
    (Nova.Pallas.RelaxedNIFS.verify tr0 u1Forged { U2 := uR, commT := Lurk.Pallas.Affine.inf })
  let (rhoOrig, _) := Nova.Pallas.RelaxedNIFS.challenge tr0 u1Fold pfR.U2 pfR.commT
  let (rhoDiffW, _) := Nova.Pallas.RelaxedNIFS.challenge tr0
    { u1Fold with commW := shiftPallas u1Fold.commW } pfR.U2 pfR.commT
  let (rhoDiffE, _) := Nova.Pallas.RelaxedNIFS.challenge tr0
    { u1Fold with commE := shiftPallas u1Fold.commE } pfR.U2 pfR.commT
  let (rhoDiffU, _) := Nova.Pallas.RelaxedNIFS.challenge tr0
    { u1Fold with u := u1Fold.u + 1 } pfR.U2 pfR.commT
  let (rhoDiffX, _) := Nova.Pallas.RelaxedNIFS.challenge tr0
    { u1Fold with x := u1Fold.x.set! 0 (u1Fold.x[0]! + 1) } pfR.U2 pfR.commT
  expect "Pallas RelaxedNIFS (neg, AUD-38): U1 = -ρ·U2 forgery fails & U1 fields bind challenge"
    (uCancelCheck == uDef &&
     uStarForged != uDef && uStarForged.u != 0 &&
     uStarForged.commW != Lurk.Pallas.Affine.inf &&
     !Nova.Pallas.isSatRelaxed shape ck uStarForged wDef &&
     rhoDiffW != rhoOrig && rhoDiffE != rhoOrig &&
     rhoDiffU != rhoOrig && rhoDiffX != rhoOrig)

@[noinline] private def runRelaxedNIFSVestaTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let c ← unwrap! "compile Vesta synthTest"
    (synthTestCircuit (F := PallasFp) |>.compile 2)
  let shape := R1CSShape.ofCompiled c
  let ck ← unwrap! "Vesta gen ck" (Lurk.Vesta.GeneratorParams.generateChecked shape.ipaKeySize)
  let mkInst := fun (x h rW : PallasFp) =>
    let inp := (x, h)
    let pub := #[x, synthTestEval x h]
    let w := R1CSWitness.ofCompiled c inp pub rW
    let u := Nova.Vesta.commitWitness ck w pub
    (Nova.Vesta.RelaxedR1CSInstance.fromR1CS u, RelaxedR1CSWitness.fromR1CS shape w)
  let (u0, w0) := mkInst (PallasFp.ofNat 4) (PallasFp.ofNat 9) (PallasFp.ofNat 13)
  let (u1Raw, w1Raw) := mkInst (PallasFp.ofNat 6) (PallasFp.ofNat 15) (PallasFp.ofNat 21)
  let tr0 := ByteTranscript.init "test/rnifs/vesta"
  let (_, u1Fold, w1Fold, _) ← unwrap! "Vesta RelaxedNIFS prep fold"
    (Nova.Vesta.RelaxedNIFS.prove shape ck tr0 u0 w0 u1Raw w1Raw (PallasFp.ofNat 23))
  let rng := SeededRNG.ofSeed "rnifs_vesta_seed".toUTF8
  let (rnd, _) := RandomRelaxedSeed.samplePallas rng shape.numAux shape.numPub
  let (uR, wR) ← unwrap! "Vesta sampleRandom non-zero"
    (Nova.Vesta.sampleRandomSatisfyingRelaxed shape ck rnd)
  let (pfR, uStarR, wStarR, trProveR) ← unwrap! "Vesta RelaxedNIFS non-zero prove"
    (Nova.Vesta.RelaxedNIFS.prove shape ck tr0 u1Fold w1Fold uR wR rnd.rT)
  let (uVerR, trVerR) ← unwrap! "Vesta RelaxedNIFS non-zero verify"
    (Nova.Vesta.RelaxedNIFS.verify tr0 u1Fold pfR)
  expect "Vesta RelaxedNIFS non-zero: verify matches, masks fields, preserves isSatRelaxed"
    (uVerR == uStarR && transcriptEq PallasFp trProveR trVerR &&
      uStarR.u != u1Fold.u && uStarR.commW != u1Fold.commW &&
      Nova.Vesta.isSatRelaxed shape ck uStarR wStarR)
  expect "Vesta RelaxedNIFS (neg): rejects off-curve points and mismatched arity"
    (isError (Nova.Vesta.RelaxedNIFS.verify tr0 u1Fold { pfR with commT := offCurveVesta }) &&
     isError (Nova.Vesta.RelaxedNIFS.verify tr0 u1Fold
       { pfR with U2 := { pfR.U2 with commW := offCurveVesta } }) &&
     isError (Nova.Vesta.RelaxedNIFS.verify tr0 u1Fold
       { pfR with U2 := { pfR.U2 with x := pfR.U2.x.push 0 } }))
  let (uBadT, _) ← unwrap! "Vesta RelaxedNIFS tampered commT"
    (Nova.Vesta.RelaxedNIFS.verify tr0 u1Fold { pfR with commT := shiftVesta pfR.commT })
  expect "Vesta RelaxedNIFS (neg): tampered commT falsifies isSatRelaxed"
    (uBadT != uStarR && !Nova.Vesta.isSatRelaxed shape ck uBadT wStarR)

  -- AUD-38 regression: standalone U1 = -ρ·U2 cancellation forgery fails on Vesta
  let uDef := Nova.Vesta.RelaxedR1CSInstance.default shape.numPub
  let wDef := RelaxedR1CSWitness.default shape (F := PallasFp)
  let (rhoGuess, _) := Nova.Vesta.RelaxedNIFS.challenge tr0 uDef uR Lurk.Vesta.Affine.inf
  let negRho := -rhoGuess
  let negRho2 := -(rhoGuess * rhoGuess)
  let u1Forged : Nova.Vesta.RelaxedR1CSInstance := {
    commW := (uR.commW.scalarMul negRho).toAffine
    commE := (uR.commE.scalarMul negRho2).toAffine
    u := negRho * uR.u
    x := uR.x.map (negRho * ·)
  }
  let uCancelCheck := Nova.Vesta.RelaxedNIFS.foldInstance u1Forged uR Lurk.Vesta.Affine.inf rhoGuess
  let (uStarForged, _) ← unwrap! "Vesta RelaxedNIFS AUD-38 verify forged U1"
    (Nova.Vesta.RelaxedNIFS.verify tr0 u1Forged { U2 := uR, commT := Lurk.Vesta.Affine.inf })
  expect "Vesta RelaxedNIFS (neg, AUD-38): U1 = -ρ·U2 forgery fails because U1 binds challenge"
    (uCancelCheck == uDef &&
     uStarForged != uDef && uStarForged.u != 0 &&
     uStarForged.commW != Lurk.Vesta.Affine.inf &&
     !Nova.Vesta.isSatRelaxed shape ck uStarForged wDef)

/-! ## 2. Relaxed-R1CS Spartan Tests (Pallas & Vesta) -/

@[noinline] private def runSpartanPallasTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let c ← unwrap! "compile Pallas Spartan"
    (synthTestCircuit (F := VestaFp) |>.compile 2)
  let shape := R1CSShape.ofCompiled c
  let ck ← unwrap! "Pallas Spartan gen ck" (Lurk.Pallas.GeneratorParams.generateChecked shape.ipaKeySize)
  expect "Pallas Spartan shape: exercises asymmetric s_x != s_w"
    (shape.numRoundsX != shape.numRoundsW && shape.numPub == 2 && shape.numAux >= 3 && shape.numCons >= 5)
  let mkInst := fun (x h rW : VestaFp) =>
    let pub := #[x, synthTestEval x h]
    let w := R1CSWitness.ofCompiled c (x, h) pub rW
    let u := Nova.Pallas.commitWitness ck w pub
    (Nova.Pallas.RelaxedR1CSInstance.fromR1CS u, RelaxedR1CSWitness.fromR1CS shape w)
  let (u0, w0) := mkInst (VestaFp.ofNat 2) (VestaFp.ofNat 5) (VestaFp.ofNat 9)
  let (u1, w1) := mkInst (VestaFp.ofNat 7) (VestaFp.ofNat 11) (VestaFp.ofNat 13)
  let tr0 := ByteTranscript.init "test/spartan/pallas"
  let rng := SeededRNG.ofSeed "spartan_pallas_seed".toUTF8
  let (rnd, rng1) := RandomRelaxedSeed.sampleVesta rng shape.numAux shape.numPub
  let (ipaRand, _) := IPARandomness.sampleVesta rng1 shape.numRoundsK
  let (uR, wR) ← unwrap! "Pallas Spartan sampleRand"
    (Nova.Pallas.sampleRandomSatisfyingRelaxed shape ck rnd)
  let (_, uPre, wPre, _) ← unwrap! "Pallas Spartan fold1"
    (Nova.Pallas.RelaxedNIFS.prove shape ck tr0 u0 w0 u1 w1 (VestaFp.ofNat 29))
  let (_, uStar, wStar, trProve) ← unwrap! "Pallas Spartan fold2"
    (Nova.Pallas.RelaxedNIFS.prove shape ck tr0 uPre wPre uR wR rnd.rT)
  let (snark, trAfterProve) ← unwrap! "Pallas Spartan prove"
    (Nova.Pallas.RelaxedR1CSSNARK.prove shape ck trProve uStar wStar ipaRand)
  let trAfterVerify ← unwrap! "Pallas Spartan verify"
    (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar snark)
  expect "Pallas Spartan: positive non-unit relaxed + ZK-IPA verify succeeds"
    (transcriptEq VestaFp trAfterProve trAfterVerify)

  -- Default / infinity instance also verifies
  let uDef := Nova.Pallas.RelaxedR1CSInstance.default shape.numPub
  let wDef := RelaxedR1CSWitness.default shape (F := VestaFp)
  let (snarkDef, _) ← unwrap! "Pallas Spartan default inf prove"
    (Nova.Pallas.RelaxedR1CSSNARK.prove shape ck tr0 uDef wDef IPARandomness.zero)
  expect "Pallas Spartan: infinity-commitment relaxed instance verifies"
    (!isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck tr0 uDef snarkDef))

  -- Negative tests
  let p0Outer := snark.outerProof.polys[0]!
  let p0Inner := snark.innerProof.polys[0]!
  let p0Batch := snark.batchProof.polys[0]!
  expect "Pallas Spartan (neg): rejects tampered vA/vB/vC/vE/vW/wU/eU"
    (isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with vA := snark.vA + 1 }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with vB := snark.vB + 1 }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with vC := snark.vC + 1 }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with vE := snark.vE + 1 }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with vW := snark.vW + 1 }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with wU := snark.wU + 1 }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with eU := snark.eU + 1 }))
  expect "Pallas Spartan (neg): rejects tampered sumcheck polynomials and IPA fields"
    (isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar
      { snark with outerProof := ⟨snark.outerProof.polys.set! 0 { p0Outer with c0 := p0Outer.c0 + 1 }⟩ }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar
      { snark with innerProof := ⟨snark.innerProof.polys.set! 0 { p0Inner with c2 := p0Inner.c2 + 1 }⟩ }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar
      { snark with batchProof := ⟨snark.batchProof.polys.set! 0 { p0Batch with c0 := p0Batch.c0 + 1 }⟩ }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar
      { snark with ipaProof := { snark.ipaProof with z1 := snark.ipaProof.z1 + 1 } }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar
      { snark with ipaProof := { snark.ipaProof with rSchnorr := shiftPallas snark.ipaProof.rSchnorr } }) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve uStar
      { snark with ipaProof := { snark.ipaProof with L := snark.ipaProof.L.set! 0 (shiftPallas snark.ipaProof.L[0]!) } }))
  let tinyCk := ck.withGens (ck.gens.extract 0 (shape.ipaKeySize - 1))
  expect "Pallas Spartan (neg): rejects wrong transcript, off-curve/wrong-arity U, and undersized ck"
    (isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck (trProve.absorbU64 "bad" 1) uStar snark) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with commW := offCurvePallas } snark) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with commE := offCurvePallas } snark) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with x := uStar.x.push 0 } snark) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape tinyCk trProve uStar snark))

  -- AUD-38 regression: post-α commitment cancellation (commW = α·P, commE = -P) & tampered U / shape
  let trDef0 := SpartanCore.absorbStatement Nova.Pallas.RelaxedR1CSSNARK.ops shape tr0 uDef
  let (rXDef, trDef2) ← unwrap! "Pallas Spartan AUD-38 outer replay"
    (SpartanCore.verifyOuterStage Nova.Pallas.RelaxedR1CSSNARK.ops "Pallas" shape trDef0 uDef.u snarkDef)
  let (r'YDef, trDef4) ← unwrap! "Pallas Spartan AUD-38 inner replay"
    (SpartanCore.verifyInnerStage "Pallas" shape trDef2 uDef.u uDef.x rXDef snarkDef)
  let (_, trDef6) ← unwrap! "Pallas Spartan AUD-38 batch replay"
    (SpartanCore.verifyBatchStage "Pallas" shape trDef4 rXDef r'YDef snarkDef)
  let (alphaDef, _) := TranscriptField.squeeze (F := VestaFp) trDef6 "ipa_alpha"
  let pGen := Lurk.Pallas.Affine.generator
  let uCancel : Nova.Pallas.RelaxedR1CSInstance := {
    uDef with
    commW := (pGen.scalarMul alphaDef).toAffine
    commE := pGen.neg
  }
  let combinedCancel :=
    SpartanCore.combineCommitments Pallas.IPA.ops uCancel.commW uCancel.commE alphaDef
  let shapeExtraCons : R1CSShape VestaFp := ⟨{
    shape.r1cs with
    a := shape.r1cs.a.push #[]
    b := shape.r1cs.b.push #[]
    c := shape.r1cs.c.push #[]
  }⟩
  expect "Pallas Spartan (neg, AUD-38): rejects post-α cancellation (commW=α·P, commE=-P), tampered U, & shape"
    (uCancel.commW.isOnCurve && uCancel.commE.isOnCurve &&
     uCancel.commW != Lurk.Pallas.Affine.inf && uCancel.commE != Lurk.Pallas.Affine.inf &&
     combinedCancel == Lurk.Pallas.Affine.inf &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck tr0 uCancel snarkDef) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with commW := shiftPallas uStar.commW } snark) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with commE := shiftPallas uStar.commE } snark) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with u := uStar.u + 1 } snark) &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with x := uStar.x.set! 0 (uStar.x[0]! + 1) } snark) &&
     shapeExtraCons.isWellFormed &&
     shapeExtraCons.paddedCons == shape.paddedCons &&
     isError (Nova.Pallas.RelaxedR1CSSNARK.verify shapeExtraCons ck trProve uStar snark))

@[noinline] private def runSpartanVestaTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let c ← unwrap! "compile Vesta Spartan"
    (synthTestCircuit (F := PallasFp) |>.compile 2)
  let shape := R1CSShape.ofCompiled c
  let ck ← unwrap! "Vesta Spartan gen ck" (Lurk.Vesta.GeneratorParams.generateChecked shape.ipaKeySize)
  let mkInst := fun (x h rW : PallasFp) =>
    let pub := #[x, synthTestEval x h]
    let w := R1CSWitness.ofCompiled c (x, h) pub rW
    let u := Nova.Vesta.commitWitness ck w pub
    (Nova.Vesta.RelaxedR1CSInstance.fromR1CS u, RelaxedR1CSWitness.fromR1CS shape w)
  let (u0, w0) := mkInst (PallasFp.ofNat 3) (PallasFp.ofNat 8) (PallasFp.ofNat 10)
  let (u1, w1) := mkInst (PallasFp.ofNat 5) (PallasFp.ofNat 12) (PallasFp.ofNat 14)
  let tr0 := ByteTranscript.init "test/spartan/vesta"
  let rng := SeededRNG.ofSeed "spartan_vesta_seed".toUTF8
  let (rnd, rng1) := RandomRelaxedSeed.samplePallas rng shape.numAux shape.numPub
  let (ipaRand, _) := IPARandomness.samplePallas rng1 shape.numRoundsK
  let (uR, wR) ← unwrap! "Vesta Spartan sampleRand"
    (Nova.Vesta.sampleRandomSatisfyingRelaxed shape ck rnd)
  let (_, uPre, wPre, _) ← unwrap! "Vesta Spartan fold1"
    (Nova.Vesta.RelaxedNIFS.prove shape ck tr0 u0 w0 u1 w1 (PallasFp.ofNat 31))
  let (_, uStar, wStar, trProve) ← unwrap! "Vesta Spartan fold2"
    (Nova.Vesta.RelaxedNIFS.prove shape ck tr0 uPre wPre uR wR rnd.rT)
  let (snark, trAfterProve) ← unwrap! "Vesta Spartan prove"
    (Nova.Vesta.RelaxedR1CSSNARK.prove shape ck trProve uStar wStar ipaRand)
  let trAfterVerify ← unwrap! "Vesta Spartan verify"
    (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve uStar snark)
  expect "Vesta Spartan: positive non-unit relaxed + ZK-IPA verify succeeds"
    (transcriptEq PallasFp trAfterProve trAfterVerify)
  expect "Vesta Spartan (neg): rejects tampered scalars, IPA z1, transcript, and off-curve U"
    (isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with vA := snark.vA + 1 }) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with vW := snark.vW + 1 }) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve uStar { snark with wU := snark.wU + 1 }) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve uStar
      { snark with ipaProof := { snark.ipaProof with z1 := snark.ipaProof.z1 + 1 } }) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck (trProve.absorbU64 "bad" 1) uStar snark) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with commW := offCurveVesta } snark))

  -- AUD-38 regression: post-α commitment cancellation (commW = α·P, commE = -P) & tampered U on Vesta
  let uDef := Nova.Vesta.RelaxedR1CSInstance.default shape.numPub
  let wDef := RelaxedR1CSWitness.default shape (F := PallasFp)
  let (snarkDef, _) ← unwrap! "Vesta Spartan AUD-38 default prove"
    (Nova.Vesta.RelaxedR1CSSNARK.prove shape ck tr0 uDef wDef IPARandomness.zero)
  let trDef0 := SpartanCore.absorbStatement Nova.Vesta.RelaxedR1CSSNARK.ops shape tr0 uDef
  let (rXDef, trDef2) ← unwrap! "Vesta Spartan AUD-38 outer replay"
    (SpartanCore.verifyOuterStage Nova.Vesta.RelaxedR1CSSNARK.ops "Vesta" shape trDef0 uDef.u snarkDef)
  let (r'YDef, trDef4) ← unwrap! "Vesta Spartan AUD-38 inner replay"
    (SpartanCore.verifyInnerStage "Vesta" shape trDef2 uDef.u uDef.x rXDef snarkDef)
  let (_, trDef6) ← unwrap! "Vesta Spartan AUD-38 batch replay"
    (SpartanCore.verifyBatchStage "Vesta" shape trDef4 rXDef r'YDef snarkDef)
  let (alphaDef, _) := TranscriptField.squeeze (F := PallasFp) trDef6 "ipa_alpha"
  let pGen := Lurk.Vesta.Affine.generator
  let uCancel : Nova.Vesta.RelaxedR1CSInstance := {
    uDef with
    commW := (pGen.scalarMul alphaDef).toAffine
    commE := pGen.neg
  }
  let combinedCancel :=
    SpartanCore.combineCommitments Vesta.IPA.ops uCancel.commW uCancel.commE alphaDef
  expect "Vesta Spartan (neg, AUD-38): rejects post-α cancellation (commW=α·P, commE=-P) & tampered U"
    (uCancel.commW.isOnCurve && uCancel.commE.isOnCurve &&
     uCancel.commW != Lurk.Vesta.Affine.inf && uCancel.commE != Lurk.Vesta.Affine.inf &&
     combinedCancel == Lurk.Vesta.Affine.inf &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck tr0 uCancel snarkDef) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with commW := shiftVesta uStar.commW } snark) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with commE := shiftVesta uStar.commE } snark) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with u := uStar.u + 1 } snark) &&
     isError (Nova.Vesta.RelaxedR1CSSNARK.verify shape ck trProve
      { uStar with x := uStar.x.set! 0 (uStar.x[0]! + 1) } snark))

/-! ## 3. Canonical Binary Primitive Codec Tests (§8) -/

@[noinline] private def runCodecTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  -- VestaFp canonical scalar round-trip + malleability rejections
  let vVals : Array VestaFp := #[0, 1, -1, VestaFp.ofNat 0x123456789abcdef01234]
  let vOk := vVals.all fun x => isOkEq (decodeVestaFp32 (encodeVestaFp32 x)) x
  let qModBytes := Lurk.MSM.pushLimbs4LE ByteArray.empty Pasta.qLimbs
  let allFF := ByteArray.mk (Array.replicate 32 0xff)
  let bit255V := (encodeVestaFp32 (VestaFp.ofNat 42)).set! 31 0x80
  expect "Codec VestaFp: round-trips and rejects >= q, bit255 alias, and wrong lengths"
    (vOk &&
     isError (decodeVestaFp32 qModBytes) &&
     isError (decodeVestaFp32 allFF) &&
     isError (decodeVestaFp32 bit255V) &&
     isError (decodeVestaFp32 (ByteArray.mk (Array.replicate 31 0))) &&
     isError (decodeVestaFp32 (ByteArray.mk (Array.replicate 33 0))))

  -- PallasFp canonical scalar round-trip + malleability rejections
  let pVals : Array PallasFp := #[0, 1, -1, PallasFp.ofNat 0xfedcba98765432104321]
  let pOk := pVals.all fun x => isOkEq (decodePallasFp32 (encodePallasFp32 x)) x
  let pModBytes := Lurk.MSM.pushLimbs4LE ByteArray.empty Pasta.pLimbs
  let bit255P := (encodePallasFp32 (PallasFp.ofNat 42)).set! 31 0x80
  expect "Codec PallasFp: round-trips and rejects >= p, bit255 alias, and wrong lengths"
    (pOk &&
     isError (decodePallasFp32 pModBytes) &&
     isError (decodePallasFp32 allFF) &&
     isError (decodePallasFp32 bit255P) &&
     isError (decodePallasFp32 (ByteArray.mk (Array.replicate 31 0))))

  -- Pallas & Vesta compressed 33B points
  let gP := Lurk.Pallas.Affine.generator
  let gP2 := shiftPallas gP
  let gV := Lurk.Vesta.Affine.generator
  let gV2 := shiftVesta gV
  let pPtOk :=
    isOkEq (decodePallasAffine33 (encodePallasAffine33 Lurk.Pallas.Affine.inf)) Lurk.Pallas.Affine.inf &&
    isOkEq (decodePallasAffine33 (encodePallasAffine33 gP)) gP &&
    isOkEq (decodePallasAffine33 (encodePallasAffine33 gP.neg)) gP.neg &&
    isOkEq (decodePallasAffine33 (encodePallasAffine33 gP2)) gP2 &&
    isOkEq (decodePallasAffine33 (encodePallasAffine33 gP2.neg)) gP2.neg
  let vPtOk :=
    isOkEq (decodeVestaAffine33 (encodeVestaAffine33 Lurk.Vesta.Affine.inf)) Lurk.Vesta.Affine.inf &&
    isOkEq (decodeVestaAffine33 (encodeVestaAffine33 gV)) gV &&
    isOkEq (decodeVestaAffine33 (encodeVestaAffine33 gV.neg)) gV.neg &&
    isOkEq (decodeVestaAffine33 (encodeVestaAffine33 gV2)) gV2 &&
    isOkEq (decodeVestaAffine33 (encodeVestaAffine33 gV2.neg)) gV2.neg
  let encGP := encodePallasAffine33 gP
  let flippedP := encGP.set! 0 (if encGP.get! 0 == 0x00 then 0x01 else 0x00)
  let infNonZeroP := (encodePallasAffine33 Lurk.Pallas.Affine.inf).set! 1 0x01
  let infNonZeroV := (encodeVestaAffine33 Lurk.Vesta.Affine.inf).set! 32 0x01
  let xGePPt := (ByteArray.empty.push 0x00).append pModBytes
  let xGeVPt := (ByteArray.empty.push 0x00).append qModBytes
  let xBit255P := encGP.set! 32 0x80
  let nonSqXP := findNonSquareXRHS Lurk.Pallas.b PallasFp.sqrtCanonical 0 128 |>.getD 0
  let nonSqXV := findNonSquareXRHS Lurk.Vesta.b VestaFp.sqrtCanonical 0 128 |>.getD 0
  let offCurveBytesP := (ByteArray.empty.push 0x00).append (encodePallasFp32 nonSqXP)
  let offCurveBytesV := (ByteArray.empty.push 0x00).append (encodeVestaFp32 nonSqXV)
  expect "Codec Affine33: round-trips inf/even/odd and rejects bad flags, non-zero inf, >= mod, QNR"
    (pPtOk && vPtOk &&
     isOkEq (decodePallasAffine33 flippedP) gP.neg &&
     isError (decodePallasAffine33 (encGP.set! 0 0x02)) &&
     isError (decodePallasAffine33 (encGP.set! 0 0xff)) &&
     isError (decodePallasAffine33 infNonZeroP) &&
     isError (decodePallasAffine33 xGePPt) &&
     isError (decodePallasAffine33 xBit255P) &&
     isError (decodePallasAffine33 offCurveBytesP) &&
     isError (decodePallasAffine33 (ByteArray.mk (Array.replicate 32 0))) &&
     isError (decodeVestaAffine33 infNonZeroV) &&
     isError (decodeVestaAffine33 xGeVPt) &&
     isError (decodeVestaAffine33 offCurveBytesV))

/-! ## 4. End-to-End CompressedSNARK & Serialization Negative Tests -/

@[noinline] private def runCompressedNegativeTests (failed : IO.Ref Nat)
    (ppCubic ppAlt : PublicParams 1 Unit)
    (snark2 : RecursiveSNARK 1) (proof2 : CompressedSNARK 1)
    (z0 : Vector VestaFp 1) : IO Unit := do
  let expect := expect failed

  -- Binary serialization negative / malleability tests
  let bytes := proof2.toBytes
  let badMagic := bytes.set! 0 0x00
  let badArityHeader := bytes.set! 8 99
  let truncated := bytes.extract 0 (bytes.size - 1)
  let trailing := bytes.push 0x00
  let nonCanonRi1 := bytes.set! (bytes.size - 33) 0x80
  -- Offset of rU1.x UInt32 length: 12B header + 33B commW + 33B commE + 32B u = 110
  let oversizedPubIO :=
    (((bytes.set! 110 0x01).set! 111 0x01).set! 112 0x00).set! 113 0x00
  let maxPubIO :=
    (((bytes.set! 110 0xff).set! 111 0xff).set! 112 0xff).set! 113 0xff
  -- Patch snarkPrimary starts before `rU1.x` count? Check exact offset via `rU1`+`rU2`+`l_u2`+`nifsU2`+`zkFold*`:
  -- 12 + (33+33+32+4+64)[166] + (33+33+32+4+64)[166] + (33+4+64)[101] + 33 + (166+33)[199] + (166+33)[199] = 876
  let oversizedOuterPolys :=
    (((bytes.set! 876 129).set! 877 0).set! 878 0).set! 879 0
  expect "CompressedSNARK.ofBytes (neg): rejects bad magic, wrong arity, truncation, trailing, non-canon, OOM counts"
    (isError (CompressedSNARK.ofBytes 1 badMagic) &&
     isError (CompressedSNARK.ofBytes 2 bytes) &&
     isError (CompressedSNARK.ofBytes 1 badArityHeader) &&
     isError (CompressedSNARK.ofBytes 1 truncated) &&
     isError (CompressedSNARK.ofBytes 1 trailing) &&
     isError (CompressedSNARK.ofBytes 1 nonCanonRi1) &&
     isError (CompressedSNARK.ofBytes 1 oversizedPubIO) &&
     isError (CompressedSNARK.ofBytes 1 maxPubIO) &&
     isError (CompressedSNARK.ofBytes 1 oversizedOuterPolys))

  -- Verify negative tests (IVC header, folding, Spartan, PublicParams)
  expect "CompressedSNARK.verify (neg): rejects wrong numSteps, D39 bound, wrong z0, tampered zi/ri1/ri2"
    (isError (CompressedSNARK.verifyChecked ppCubic proof2 0 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic proof2 3 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic proof2 (2 ^ 130) z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic proof2 2 #v[z0[0] + 1]) &&
     isError (CompressedSNARK.verifyChecked ppCubic { proof2 with zi := #v[proof2.zi[0] + 1] } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic { proof2 with ri1 := proof2.ri1 + 1 } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic { proof2 with ri2 := proof2.ri2 + 1 } 2 z0))

  expect "CompressedSNARK.verify (neg): rejects tampered rU1, rU2, l_u2, nifsU2"
    (isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with rU1 := { proof2.rU1 with commW := shiftPallas proof2.rU1.commW } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with rU1 := { proof2.rU1 with commW := offCurvePallas } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with rU1 := { proof2.rU1 with u := proof2.rU1.u + 1 } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with rU1 := { proof2.rU1 with u := VestaFp.ofNat Pasta.p } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with rU2 := { proof2.rU2 with commE := shiftVesta proof2.rU2.commE } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with l_u2 := { proof2.l_u2 with commW := shiftVesta proof2.l_u2.commW } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with nifsU2 := ⟨shiftVesta proof2.nifsU2.commT⟩ } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with nifsU2 := ⟨offCurveVesta⟩ } 2 z0))

  expect "CompressedSNARK.verify (neg): rejects tampered zkFoldPrimary/Secondary and snarkPrimary/Secondary"
    (isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with zkFoldPrimary := { proof2.zkFoldPrimary with commT := shiftPallas proof2.zkFoldPrimary.commT } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with zkFoldPrimary :=
        { proof2.zkFoldPrimary with U2 := { proof2.zkFoldPrimary.U2 with u := proof2.zkFoldPrimary.U2.u + 1 } } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with zkFoldSecondary := { proof2.zkFoldSecondary with commT := shiftVesta proof2.zkFoldSecondary.commT } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with snarkPrimary := { proof2.snarkPrimary with vA := proof2.snarkPrimary.vA + 1 } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with snarkPrimary := { proof2.snarkPrimary with vW := proof2.snarkPrimary.vW + 1 } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with snarkPrimary :=
        { proof2.snarkPrimary with ipaProof := { proof2.snarkPrimary.ipaProof with z1 := proof2.snarkPrimary.ipaProof.z1 + 1 } } } 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppCubic
      { proof2 with snarkSecondary := { proof2.snarkSecondary with wU := proof2.snarkSecondary.wU + 1 } } 2 z0))

  -- Wrong PublicParams + non-compression PublicParams (isValid = true, isValidForCompression = false)
  let smallCkPrim := ppCubic.ckPrimary.withGens
    (ppCubic.ckPrimary.gens.extract 0 ppCubic.shapePrimary.minGenerators)
  let ppNonComp ← unwrap! "build non-compression pp"
    (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires smallCkPrim ppCubic.ckSecondary)
  expect "CompressedSNARK (neg): rejects wrong ppAlt and non-compression PublicParams"
    (ppNonComp.isValid && !ppNonComp.isValidForCompression &&
     isError (CompressedSNARK.verifyChecked ppAlt proof2 2 z0) &&
     isError (CompressedSNARK.verifyChecked ppNonComp proof2 2 z0) &&
     isError (CompressedSNARK.prove ppNonComp snark2 CompressRandomness.zero) &&
     isError (CompressedSNARK.prove ppCubic { snark2 with z0 := #v[z0[0] + 1] } CompressRandomness.zero))

@[noinline] private def runCompressedCubicTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let ppCubic ← unwrap! "setup cubicStep" (PublicParams.setup cubicStep)
  let ppAlt ← unwrap! "setup altCubicStep" (PublicParams.setup altCubicStep)
  let z0 : Vector VestaFp 1 := #v[VestaFp.ofNat 3]

  -- 1 step (deterministic zero compression)
  let snark1 ← unwrap! "IVC step 1" (RecursiveSNARK.init ppCubic z0 () BlindingSchedule.zero)
  let proof1 ← unwrap! "CompressedSNARK prove 1-step zero"
    (CompressedSNARK.prove ppCubic snark1 CompressRandomness.zero)
  let zi1 ← unwrap! "CompressedSNARK verify 1-step"
    (CompressedSNARK.verify ppCubic proof1 1 z0)
  let zi1Chk ← unwrap! "CompressedSNARK verifyChecked 1-step"
    (CompressedSNARK.verifyChecked ppCubic proof1 1 z0)
  expect "CompressedSNARK 1-step cubicStep: zi == cubicIter 1 3"
    (zi1 == #v[cubicIter 1 z0[0]] && zi1Chk == zi1)

  -- 2 steps with OS BlindingSchedule.sampleIO and proveIO
  let blind1 ← BlindingSchedule.sampleIO
  let blind2 ← BlindingSchedule.sampleIO
  let snark2a ← unwrap! "IVC blind step 1" (RecursiveSNARK.init ppCubic z0 () blind1)
  let proof1IO ← unwrap! "CompressedSNARK proveIO 1-step" (← CompressedSNARK.proveIO ppCubic snark2a)
  let zi1IO ← unwrap! "CompressedSNARK verifyChecked 1-step IO"
    (CompressedSNARK.verifyChecked ppCubic proof1IO 1 z0)
  expect "CompressedSNARK 1-step proveIO (AUD-39): verifies & blinds nifsU2.commT != inf"
    (zi1IO == #v[cubicIter 1 z0[0]] && proof1IO.nifsU2.commT != Lurk.Vesta.Affine.inf)

  let snark2 ← unwrap! "IVC blind step 2" (RecursiveSNARK.step ppCubic snark2a () blind2)
  let proof2A ← unwrap! "CompressedSNARK proveIO 2-step A" (← CompressedSNARK.proveIO ppCubic snark2)
  let proof2B ← unwrap! "CompressedSNARK proveIO 2-step B" (← CompressedSNARK.proveIO ppCubic snark2)
  let zi2A ← unwrap! "CompressedSNARK verifyChecked 2-step A"
    (CompressedSNARK.verifyChecked ppCubic proof2A 2 z0)
  let zi2B ← unwrap! "CompressedSNARK verifyChecked 2-step B"
    (CompressedSNARK.verifyChecked ppCubic proof2B 2 z0)
  expect "CompressedSNARK 2-step proveIO: both verify and match cubicIter 2 3"
    (zi2A == #v[cubicIter 2 z0[0]] && zi2B == zi2A)

  -- Witness-hiding check across two independent proveIO runs (including nifsU2.commT, AUD-39)
  let rU2'A ← unwrap! "fold nifsU2 A"
    (Nova.Vesta.NIFS.verify ppCubic.digest.primary proof2A.rU2 proof2A.l_u2 proof2A.nifsU2)
  let rU2'B ← unwrap! "fold nifsU2 B"
    (Nova.Vesta.NIFS.verify ppCubic.digest.primary proof2B.rU2 proof2B.l_u2 proof2B.nifsU2)
  let trBaseA := CompressedSNARK.initTranscript ppCubic.digest 2 z0 proof2A.zi
    proof2A.rU1 proof2A.rU2 proof2A.l_u2 proof2A.nifsU2 proof2A.ri1 proof2A.ri2
  let trBaseB := CompressedSNARK.initTranscript ppCubic.digest 2 z0 proof2B.zi
    proof2B.rU1 proof2B.rU2 proof2B.l_u2 proof2B.nifsU2 proof2B.ri1 proof2B.ri2
  let (u1StarA, _) ← unwrap! "zkFoldPrimary A"
    (Nova.Pallas.RelaxedNIFS.verify (trBaseA.absorbU64 "curve_branch" 0) proof2A.rU1 proof2A.zkFoldPrimary)
  let (u1StarB, _) ← unwrap! "zkFoldPrimary B"
    (Nova.Pallas.RelaxedNIFS.verify (trBaseB.absorbU64 "curve_branch" 0) proof2B.rU1 proof2B.zkFoldPrimary)
  let (u2StarA, _) ← unwrap! "zkFoldSecondary A"
    (Nova.Vesta.RelaxedNIFS.verify (trBaseA.absorbU64 "curve_branch" 1) rU2'A proof2A.zkFoldSecondary)
  let (u2StarB, _) ← unwrap! "zkFoldSecondary B"
    (Nova.Vesta.RelaxedNIFS.verify (trBaseB.absorbU64 "curve_branch" 1) rU2'B proof2B.zkFoldSecondary)
  expect "CompressedSNARK witness hiding (AUD-39): independent proveIO yields distinct nifsU2.commT, zkFold*, & U*"
    (proof2A.nifsU2.commT != proof2B.nifsU2.commT &&
     proof2A.zkFoldPrimary.U2 != proof2B.zkFoldPrimary.U2 &&
     proof2A.zkFoldSecondary.U2 != proof2B.zkFoldSecondary.U2 &&
     proof2A.zkFoldPrimary.commT != proof2B.zkFoldPrimary.commT &&
     proof2A.zkFoldSecondary.commT != proof2B.zkFoldSecondary.commT &&
     u1StarA != u1StarB && u2StarA != u2StarB)

  -- AUD-41 regression: proveIO rejects unblinded IVC inputs while pure prove accepts them
  let unblindedRes ← CompressedSNARK.proveIO ppCubic snark1
  let zeroRi1Res ← CompressedSNARK.proveIO ppCubic { snark2 with ri1 := 0 }
  let zeroRi2Res ← CompressedSNARK.proveIO ppCubic { snark2 with ri2 := 0 }
  let zeroRW1Res ← CompressedSNARK.proveIO ppCubic
    { snark2 with rW1 := { snark2.rW1 with rW := 0 } }
  let zeroLW2Res ← CompressedSNARK.proveIO ppCubic
    { snark2 with l_w2 := { snark2.l_w2 with rW := 0 } }
  expect "CompressedSNARK.proveIO (neg, AUD-41): rejects unblinded IVC inputs (zero schedule or zero ri1/ri2/rW1.rW/l_w2.rW)"
    (isError unblindedRes && isError zeroRi1Res && isError zeroRi2Res &&
     isError zeroRW1Res && isError zeroLW2Res)

  -- AUD-42 regression: initTranscript distinguishes numSteps >= 2^64 (no UInt64 truncation) & ofBytes rejects arity >= 2^32
  let trSteps2 := CompressedSNARK.initTranscript ppCubic.digest 2 z0 proof2A.zi
    proof2A.rU1 proof2A.rU2 proof2A.l_u2 proof2A.nifsU2 proof2A.ri1 proof2A.ri2
  let trStepsShift := CompressedSNARK.initTranscript ppCubic.digest (2 + UInt64.size) z0 proof2A.zi
    proof2A.rU1 proof2A.rU2 proof2A.l_u2 proof2A.nifsU2 proof2A.ri1 proof2A.ri2
  expect "CompressedSNARK (AUD-42): initTranscript avoids numSteps UInt64 truncation & ofBytes rejects arity >= 2^32"
    (!transcriptEq VestaFp trSteps2 trStepsShift &&
     ppCubic.isValidForCompression &&
     isError (CompressedSNARK.ofBytes (UInt32.size + 1) proof2A.toBytes))

  -- Serialization round-trip + size check
  let bytes := proof2A.toBytes
  let decoded ← unwrap! "CompressedSNARK.ofBytes 2-step" (CompressedSNARK.ofBytes 1 bytes)
  let ziDec ← unwrap! "verifyChecked decoded" (CompressedSNARK.verifyChecked ppCubic decoded 2 z0)
  expect s!"CompressedSNARK binary round-trip: size={bytes.size} B (~9-11 KB) and verifyChecked passes"
    (bytes.size > 6000 && bytes.size < 16000 && decoded == proof2A && ziDec == zi2A)

  -- 5 steps with nonZeroBlinding + prove
  let mut snark5 ← unwrap! "IVC 5-step init" (RecursiveSNARK.init ppCubic z0 () (nonZeroBlinding 1))
  for k in [2:6] do
    snark5 ← unwrap! s!"IVC 5-step {k}" (RecursiveSNARK.step ppCubic snark5 () (nonZeroBlinding k))
  let proof5 ← unwrap! "CompressedSNARK proveIO 5-step" (← CompressedSNARK.proveIO ppCubic snark5)
  let zi5 ← unwrap! "CompressedSNARK verifyChecked 5-step"
    (CompressedSNARK.verifyChecked ppCubic proof5 5 z0)
  expect "CompressedSNARK 5-step cubicStep: zi == cubicIter 5 3"
    (zi5 == #v[cubicIter 5 z0[0]])

  runCompressedNegativeTests failed ppCubic ppAlt snark2 proof2A z0

@[noinline] private def runCompressedMultiArityAndAdviceTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  -- arity = 2 fibStep (3 steps)
  let ppFib ← unwrap! "setup fibStep" (PublicParams.setup fibStep)
  let z0Fib : Vector VestaFp 2 := #v[VestaFp.ofNat 1, VestaFp.ofNat 1]
  let mut fibSnark ← unwrap! "fib step 1" (RecursiveSNARK.init ppFib z0Fib () (nonZeroBlinding 11))
  for k in [2:4] do
    fibSnark ← unwrap! s!"fib step {k}" (RecursiveSNARK.step ppFib fibSnark () (nonZeroBlinding (10 + k)))
  let fibProof ← unwrap! "CompressedSNARK fibStep proveIO" (← CompressedSNARK.proveIO ppFib fibSnark)
  let fibBytes := fibProof.toBytes
  let fibDecoded ← unwrap! "CompressedSNARK fibStep ofBytes" (CompressedSNARK.ofBytes 2 fibBytes)
  let fibZi ← unwrap! "CompressedSNARK fibStep verifyChecked"
    (CompressedSNARK.verifyChecked ppFib fibDecoded 3 z0Fib)
  expect "CompressedSNARK arity=2 fibStep 3-step round-trip: zi == (3, 5)"
    (fibDecoded == fibProof && fibZi == #v[VestaFp.ofNat 3, VestaFp.ofNat 5])

  -- Advice-bearing circuit (sqrtHintStep, 2 steps)
  let ppSqrt ← unwrap! "setupWithAdvice sqrtHintStep" (PublicParams.setupWithAdvice sqrtHintStep)
  let z0Sqrt : Vector VestaFp 1 := #v[VestaFp.ofNat 16]
  let sqrt1 ← unwrap! "sqrt step 1"
    (RecursiveSNARK.init ppSqrt z0Sqrt (VestaFp.ofNat 4) (nonZeroBlinding 21))
  let sqrt2 ← unwrap! "sqrt step 2"
    (RecursiveSNARK.step ppSqrt sqrt1 (VestaFp.ofNat 3) (nonZeroBlinding 22))
  let sqrtProof ← unwrap! "CompressedSNARK sqrtHintStep proveIO"
    (← CompressedSNARK.proveIO ppSqrt sqrt2)
  let sqrtZi ← unwrap! "CompressedSNARK sqrtHintStep verifyChecked"
    (CompressedSNARK.verifyChecked ppSqrt sqrtProof 2 z0Sqrt)
  expect "CompressedSNARK advice sqrtHintStep 2-step: zi == #v[8]"
    (sqrtZi == #v[VestaFp.ofNat 8])

/-! ## Entry Point -/

def run : IO Nat := do
  let failed ← IO.mkRef 0
  runRelaxedNIFSPallasTests failed
  runRelaxedNIFSVestaTests failed
  runSpartanPallasTests failed
  runSpartanVestaTests failed
  runCodecTests failed
  runCompressedCubicTests failed
  runCompressedMultiArityAndAdviceTests failed
  failed.get

end Tests.NovaCompressed
