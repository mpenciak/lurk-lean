module

public import Lurk.Nova.Sumcheck
public import Lurk.Gadgets.Basic

/-!
# Unit and Integration Tests for `MLE`, `ByteTranscript`, and `Sumcheck` (`E8a`)

Tests both `VestaFp` and `PallasFp` across:
1. `EqPoly` & `MLE` (`Lurk/Nova/MLE.lean`):
   - Asymmetric 3-variable `EqPoly.evals` vs `EqPoly.eval` / `EqPoly.evalBits` (strictly MSB-first)
     and Lagrange partition of unity `∑ EqPoly.evals r == 1`.
   - `MLE.eval_bindFirst` and `MLE.innerProd` agreement across `s = 1..5`.
   - `MLE.padPow2Zero` prefix-zero identity (`liftPointMSB`).
   - Split-`Z` and sparse matrix identities (`evalSparseABC`, `evalUX`, `buildBoundMatrixRowComb`,
     `assembleSplitZ`) on a concrete compiled non-trivial R1CS shape (`numPub = 3`, `numAux = 5`,
     `numCons = 6`, testing both standard `u = 1` and relaxed `u ≠ 1`, `E ≠ 0`).
2. `ByteTranscript` & `SeededRNG` (`Lurk/Nova/Transcript.lean`):
   - Determinism, domain-separation sensitivity, type-tag separation, label length-framing, array
     length-framing, canonical point encoding (including dirty-coord infinity vs affine `(0, 0)`),
     `squeezeNonZero ≠ 0`, sequential `squeezeArray` agreement, and an independent `Sha256`
     wire-format + Montgomery-form reference test.
3. `Sumcheck` (`Lurk/Nova/Sumcheck.lean`):
   - `UniPolyDeg2` / `UniPolyDeg3` interpolation and evaluation.
   - `proveProductDeg2`/`verifyDeg2`, `proveBatchDeg2`/`verifyDeg2`, `proveOuterDeg3`/`verifyDeg3`
     round-trips for `s = 0..5` (covering `1..5` and edge case `0`, with zero and non-zero claims),
     plus end-to-end 3-stage Spartan sumcheck composition on the concrete relaxed R1CS instance.
   - Negative tests: tampered `c0`, `c2`, `c3`, wrong `initialClaim`, wrong `label`, wrong
     `numRounds`, tampered proof length, and prover array-length mismatch errors.
-/

public section

namespace Tests.NovaSumcheck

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

private def compile! {F H α : Type} [PrimeField F] (numPub : Nat) (c : Circuit F H α) :
    IO (Compiled F H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

/-! ## Helpers for deterministic test vectors and concrete R1CS shapes -/

private def natArray {F : Type} [PrimeField F] (len : Nat) (stride offset : Nat) : Array F :=
  Array.ofFn fun i : Fin len => ((i.val * stride + offset : Nat) : F)

private def sumArray {F : Type} [PrimeField F] (xs : Array F) : F :=
  xs.foldl (· + ·) 0

private def boolBitsMSB {F : Type} [PrimeField F] (numVars idx : Nat) : Array F :=
  Array.ofFn fun j : Fin numVars =>
    if idx.testBit (numVars - 1 - j.val) then 1 else 0

/-- Concrete non-trivial R1CS test circuit with `numPub = 3 ≥ 2`, `numAux = 5 ≥ 3`,
`numCons = 6 ≥ 3` (none of which are powers of two, exercising padding and `spartanCol`). -/
private def spartanSplitZCircuit {F : Type} [PrimeField F] : Circuit F Unit Unit :=
  scope "spartanSplitZ" do
    let x0 := pubInput 0
    let x1 := pubInput 1
    let y := pubInput 2
    let x0Sq ← mul x0 x0
    let x0Cube ← mul x0Sq x0
    let zFlag ← isZero (x1 - Lin.const ((3 : Nat) : F))
    let rhs := x1 + zFlag + Lin.const ((2 : Nat) : F)
    let prod ← mul (x0Cube + x1 + Lin.const ((5 : Nat) : F)) rhs
    assertEq prod y "spartan output"

private def spartanSplitZEval {F : Type} [PrimeField F] (x0 x1 : F) : F :=
  let zFlag : F := if x1 == ((3 : Nat) : F) then 1 else 0
  (x0 * x0 * x0 + x1 + ((5 : Nat) : F)) * (x1 + zFlag + ((2 : Nat) : F))

/-! ## Part 1: `EqPoly` & `MLE` Tests (generic over `VestaFp` and `PallasFp`) -/

@[noinline] def runMLETestsFor (F : Type) [PrimeField F] [TranscriptField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed

  -- 1a. Asymmetric 3-variable EqPoly.evals vs EqPoly.eval & EqPoly.evalBits + sum == 1
  let r3 : Array F := #[((3 : Nat) : F), ((7 : Nat) : F), ((11 : Nat) : F)]
  let evals3 := EqPoly.evals r3
  let mut eqPointMatch := evals3.size == 8
  for idx in [:8] do
    let xBits := boolBitsMSB 3 idx
    let ev := EqPoly.eval r3 xBits
    let eb := EqPoly.evalBits r3 idx
    if evals3[idx]! != ev || evals3[idx]! != eb then
      eqPointMatch := false
  -- Strictly MSB-first: idx = 1 = 0b001 -> x = (0, 0, 1); idx = 4 = 0b100 -> x = (1, 0, 0)
  let msbIdx1 := (1 - r3[0]!) * (1 - r3[1]!) * r3[2]!
  let msbIdx4 := r3[0]! * (1 - r3[1]!) * (1 - r3[2]!)
  expect s!"{fieldName} EqPoly: asymmetric 3-var evals == eval == evalBits (MSB-first)"
    (eqPointMatch && evals3[1]! == msbIdx1 && evals3[4]! == msbIdx4)
  expect s!"{fieldName} EqPoly: sum over hypercube == 1"
    (sumArray evals3 == 1)

  -- Edge cases: 0 vars, 1 var, Boolean one-hot point #[1, 0, 1] -> idx 5
  let evals0 := EqPoly.evals (#[] : Array F)
  let evals1 := EqPoly.evals #[((5 : Nat) : F)]
  let boolEvals := EqPoly.evals (#[1, 0, 1] : Array F)
  let mut oneHotOk := boolEvals.size == 8
  for idx in [:8] do
    if boolEvals[idx]! != (if idx == 5 then (1 : F) else 0) then
      oneHotOk := false
  expect s!"{fieldName} EqPoly: 0-var, 1-var, and Boolean one-hot basis"
    (evals0 == #[1] && evals1 == #[1 - ((5 : Nat) : F), ((5 : Nat) : F)] && oneHotOk)

  -- 1b. MLE.eval_bindFirst & MLE.innerProd across s = 1..5
  let mut bindFirstOk := true
  for s in [1, 2, 3, 4, 5] do
    let len := 2 ^ s
    let v : Array F := natArray len 17 5
    let r : Array F := natArray s 7 3
    let r0 := r[0]!
    let rRest := r.extract 1 r.size
    let bound := MLE.bindFirst v r0
    let lhs := MLE.eval bound rRest
    let rhs := MLE.eval v r
    let ip := MLE.innerProd v (EqPoly.evals r)
    if bound.size != len / 2 || lhs != rhs || rhs != ip then
      bindFirstOk := false
  expect s!"{fieldName} MLE: eval_bindFirst & innerProd(EqPoly.evals) across s=1..5" bindFirstOk

  -- 1c. MLE.padPow2Zero prefix-zero identity (liftPointMSB)
  let v4 : Array F := natArray 4 13 9
  let v4Pad16 := MLE.padPow2Zero v4 16
  let r2 : Array F := #[((13 : Nat) : F), ((29 : Nat) : F)]
  let r2Lifted := MLE.liftPointMSB 4 r2
  let v5 : Array F := natArray 5 11 4
  let v5Pad8 := MLE.padPow2Zero v5 8
  let v5Pad16 := MLE.padPow2Zero v5 16
  let prefixZeroOk :=
    v4Pad16.size == 16 &&
    r2Lifted == #[(0 : F), (0 : F), r2[0]!, r2[1]!] &&
    MLE.eval v4Pad16 r2Lifted == MLE.eval v4 r2 &&
    MLE.eval v4Pad16 (#[(0 : F), (0 : F)] ++ r2) == MLE.eval v4 r2 &&
    v5Pad8.size == 8 && v5Pad8[5]! == 0 && v5Pad8[6]! == 0 && v5Pad8[7]! == 0 &&
    MLE.eval v5Pad8 #[(0 : F), (1 : F), (0 : F)] == v5[2]! &&
    MLE.eval v5Pad16 (MLE.liftPointMSB 4 r3) == MLE.eval v5Pad8 r3
  expect s!"{fieldName} MLE: padPow2Zero prefix-zero identity & liftPointMSB" prefixZeroOk

  -- 1d. Split-Z identity on concrete compiled non-trivial R1CS shape
  let comp ← compile! (F := F) (H := Unit) 3 spartanSplitZCircuit
  let shape := R1CSShape.ofCompiled comp
  expect s!"{fieldName} R1CSShape: non-trivial sizing (numPub≥2, numAux≥3, numCons≥3)"
    (shape.isWellFormed && shape.numPub == 3 && shape.numAux == 5 && shape.numCons == 6 &&
     shape.paddedCons == 8 && shape.paddedVarsHalf == 8 && shape.ipaKeySize == 8 &&
     shape.numRoundsX == 3 && shape.numRoundsW == 3 && shape.numRoundsY == 4 &&
     shape.numRoundsK == 3)

  -- Standard instance (u = 1, isZero true branch x1 = 3)
  let x0Std : F := ((7 : Nat) : F)
  let x1Std : F := ((3 : Nat) : F)
  let pubStd : Array F := #[x0Std, x1Std, spartanSplitZEval x0Std x1Std]
  let witStd := R1CSWitness.ofCompiled comp () pubStd 0

  -- Relaxed instance (u = 17, non-zero E)
  let uRel : F := ((17 : Nat) : F)
  let wRel : Array F := natArray shape.numAux 19 2
  let xRel : Array F := #[((5 : Nat) : F), ((9 : Nat) : F), ((11 : Nat) : F)]
  let zRel := R1CSShape.assembleRelaxed wRel uRel xRel
  let (azRel, bzRel, czRel) := shape.mulVecABC zRel
  let eRel : Array F := Array.ofFn fun i : Fin shape.numCons =>
    azRel[i.val]! * bzRel[i.val]! - uRel * czRel[i.val]!

  let checkSplitZ := fun (W : Array F) (u : F) (X : Array F) (E : Array F) =>
    let z := R1CSShape.assembleRelaxed W u X
    let (az, bz, cz) := shape.mulVecABC z
    let azPad := MLE.padPow2Zero az shape.paddedCons
    let bzPad := MLE.padPow2Zero bz shape.paddedCons
    let czPad := MLE.padPow2Zero cz shape.paddedCons
    let ePad := MLE.padPow2Zero E shape.paddedCons
    let rx : Array F := natArray shape.numRoundsX 23 3
    let ry : Array F := natArray shape.numRoundsY 31 5
    let rIn : F := ((19 : Nat) : F)
    let eqRx := EqPoly.evals rx
    let eqRy := EqPoly.evals ry
    let zPad := MLE.assembleSplitZ shape W u X
    let mRx := MLE.buildBoundMatrixRowComb shape eqRx rIn
    let (vA, vB, vC) := MLE.evalSparseABC shape rx ry
    let ry0 := ry[0]!
    let ryRest := ry.extract 1 ry.size
    let wPad := MLE.padPow2Zero W shape.paddedVarsHalf
    let vW := MLE.eval wPad ryRest
    let vUX := MLE.evalUX u X ryRest
    let vZ := (1 - ry0) * vW + ry0 * vUX
    let mRxZ := MLE.innerProd mRx zPad
    let rhsEval := MLE.eval azPad rx + rIn * MLE.eval bzPad rx + rIn * rIn * MLE.eval czPad rx
    let sparseComb := vA + rIn * vB + rIn * rIn * vC
    let outerCheck :=
      MLE.innerProd eqRx (Array.ofFn fun i : Fin shape.paddedCons =>
        azPad[i.val]! * bzPad[i.val]! - u * czPad[i.val]! - ePad[i.val]!)
    isSatRelaxedConstraints shape W E u X &&
    zPad.size == 2 * shape.paddedVarsHalf &&
    mRx.size == 2 * shape.paddedVarsHalf &&
    vZ == MLE.eval zPad ry &&
    mRxZ == rhsEval &&
    MLE.innerProd mRx eqRy == sparseComb &&
    outerCheck == 0

  expect s!"{fieldName} MLE split-Z: standard witness (u=1, isZero branch)"
    (isSatConstraints shape witStd.W pubStd &&
     checkSplitZ witStd.W 1 pubStd (Array.replicate shape.numCons 0))
  expect s!"{fieldName} MLE split-Z: relaxed witness (u=17, E≠0)"
    (checkSplitZ wRel uRel xRel eRel)

  -- 1e. Parallel Task.spawn path of evalSparseABC (ipaKeySize = 256 ≥ 128)
  let bigNumCons := 130
  let bigNumAux := 4
  let bigNumPub := 2
  let bigNumVars := bigNumAux + 1 + bigNumPub
  let mkBigRow (matKind i : Nat) : Row F :=
    if matKind == 0 then #[(i % bigNumAux, ((i + 1 : Nat) : F)), (bigNumAux, 1)]
    else if matKind == 1 then #[((i + 1) % bigNumVars, (-(1 : F))), (bigNumAux + 1 + (i % bigNumPub), ((2 : Nat) : F))]
    else #[(i % bigNumVars, ((3 : Nat) : F))]
  let bigShape : R1CSShape F := ⟨{
    numAux := bigNumAux
    numPub := bigNumPub
    a := Array.ofFn fun i : Fin bigNumCons => mkBigRow 0 i.val
    b := Array.ofFn fun i : Fin bigNumCons => mkBigRow 1 i.val
    c := Array.ofFn fun i : Fin bigNumCons => mkBigRow 2 i.val
  }⟩
  let rxBig : Array F := natArray bigShape.numRoundsX 5 2
  let ryBig : Array F := natArray bigShape.numRoundsY 7 3
  let rInBig : F := ((11 : Nat) : F)
  let mRxBig := MLE.buildBoundMatrixRowComb bigShape (EqPoly.evals rxBig) rInBig
  let (bigA, bigB, bigC) := MLE.evalSparseABC bigShape rxBig ryBig
  expect s!"{fieldName} MLE: evalSparseABC parallel Task.spawn path (ipaKeySize={bigShape.ipaKeySize})"
    (bigShape.isWellFormed && bigShape.ipaKeySize >= 128 &&
     MLE.innerProd mRxBig (EqPoly.evals ryBig) == bigA + rInBig * bigB + rInBig * rInBig * bigC)

/-! ## Part 2: `ByteTranscript` & `SeededRNG` Tests -/

private def loadLE64 (bytes : ByteArray) (off : Nat) : UInt64 :=
  (bytes.get! off).toUInt64 |||
  ((bytes.get! (off + 1)).toUInt64 <<< 8) |||
  ((bytes.get! (off + 2)).toUInt64 <<< 16) |||
  ((bytes.get! (off + 3)).toUInt64 <<< 24) |||
  ((bytes.get! (off + 4)).toUInt64 <<< 32) |||
  ((bytes.get! (off + 5)).toUInt64 <<< 40) |||
  ((bytes.get! (off + 6)).toUInt64 <<< 48) |||
  ((bytes.get! (off + 7)).toUInt64 <<< 56)

private def mask255ToLimbs4 (d : ByteArray) : Limbs4 :=
  let b31 := (d.get! 31) &&& 0x7f
  let l0 := loadLE64 d 0
  let l1 := loadLE64 d 8
  let l2 := loadLE64 d 16
  let l3 :=
    (d.get! 24).toUInt64 |||
    ((d.get! 25).toUInt64 <<< 8) |||
    ((d.get! 26).toUInt64 <<< 16) |||
    ((d.get! 27).toUInt64 <<< 24) |||
    ((d.get! 28).toUInt64 <<< 32) |||
    ((d.get! 29).toUInt64 <<< 40) |||
    ((d.get! 30).toUInt64 <<< 48) |||
    (b31.toUInt64 <<< 56)
  ⟨l0, l1, l2, l3⟩

private def manualRatchet (st : Sha256.State) (label : String) : ByteArray × Sha256.State :=
  let st1 := Sha256.updateByte st 0xFE
  let st2 := Sha256.updateUInt64LE st1 label.utf8ByteSize.toUInt64
  let st3 := Sha256.updateString st2 label
  let seed := Sha256.finalize st3
  let next := Sha256.updateBytes (Sha256.updateString Sha256.init "lurk2/nova/tr_ratchet/v1") seed
  (seed, next)

private def manualSqueezeVesta (st : Sha256.State) (label : String) :
    VestaFp × Limbs4 × Sha256.State := Id.run do
  let (seed, nextSt) := manualRatchet st label
  for ctr in [:1024] do
    let d := Sha256.finalize <|
      Sha256.updateUInt64LE
        (Sha256.updateBytes (Sha256.updateString Sha256.init "lurk2/nova/tr_expand/v01") seed)
        ctr.toUInt64
    let l := mask255ToLimbs4 d
    if l.toNat < Pasta.q then
      return (VestaFp.ofNat l.toNat, l, nextSt)
  return (VestaFp.zero, Limbs4.zero, nextSt)

private def manualSqueezePallas (st : Sha256.State) (label : String) :
    PallasFp × Limbs4 × Sha256.State := Id.run do
  let (seed, nextSt) := manualRatchet st label
  for ctr in [:1024] do
    let d := Sha256.finalize <|
      Sha256.updateUInt64LE
        (Sha256.updateBytes (Sha256.updateString Sha256.init "lurk2/nova/tr_expand/v01") seed)
        ctr.toUInt64
    let l := mask255ToLimbs4 d
    if l.toNat < Pasta.p then
      return (PallasFp.ofNat l.toNat, l, nextSt)
  return (PallasFp.zero, Limbs4.zero, nextSt)

@[noinline] def runTranscriptTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed

  let pGen := Lurk.Pallas.Affine.generator
  let p2 := (pGen.toJacobian.double).toAffine
  let vGen := Lurk.Vesta.Affine.generator
  let v2 := (vGen.toJacobian.double).toAffine
  let vf1 := VestaFp.ofNat 0xdeadbeef12345678
  let vf2 := VestaFp.ofNat (Pasta.q - 13)
  let pf1 := PallasFp.ofNat 0xcafebabe87654321
  let pf2 := PallasFp.ofNat (Pasta.p - 7)

  -- 2a. Determinism across all typed absorb & squeeze operations
  let runSeq := fun () =>
    let t := ByteTranscript.init "lurk2/test/tr/v1"
    let t := t.absorbU64 "u" 42
    let t := t.absorbVesta "vf" vf1
    let t := t.absorbPallas "pf" pf1
    let t := t.absorbPallasPoint "pp" pGen
    let t := t.absorbVestaPoint "vp" vGen
    let t := t.absorbVestaArray "va" #[vf1, vf2]
    let t := t.absorbPallasArray "pa" #[pf1, pf2]
    let t := t.absorbPallasPointArray "ppa" #[pGen, Lurk.Pallas.Affine.inf, p2]
    let t := t.absorbVestaPointArray "vpa" #[vGen, Lurk.Vesta.Affine.inf, v2]
    let (s1, t) := t.squeezeVesta "s1"
    let (s2, t) := t.squeezePallas "s2"
    let (s3, t) := t.squeezeNonZeroVesta "s3"
    let (s4, t) := t.squeezeNonZeroPallas "s4"
    let (va, t) := t.squeezeVestaArray "va_sq" 3
    let (pa, _) := t.squeezePallasArray "pa_sq" 3
    (s1, s2, s3, s4, va, pa)
  let resA := runSeq ()
  let resB := runSeq ()
  expect "ByteTranscript: determinism across all absorb/squeeze operations" (resA == resB)

  -- 2b. Domain separation & type-tag separation
  let cDom1 := (ByteTranscript.init "dom/A").squeezeVesta "c" |>.1
  let cDom2 := (ByteTranscript.init "dom/B").squeezeVesta "c" |>.1
  let cU64 := ((ByteTranscript.init "dom").absorbU64 "x" 42).squeezeVesta "c" |>.1
  let cV := ((ByteTranscript.init "dom").absorbVesta "x" (VestaFp.ofNat 42)).squeezeVesta "c" |>.1
  let cP := ((ByteTranscript.init "dom").absorbPallas "x" (PallasFp.ofNat 42)).squeezeVesta "c" |>.1
  let cVA := ((ByteTranscript.init "dom").absorbVestaArray "x" #[VestaFp.ofNat 42]).squeezeVesta "c" |>.1
  let cPA := ((ByteTranscript.init "dom").absorbPallasArray "x" #[PallasFp.ofNat 42]).squeezeVesta "c" |>.1
  expect "ByteTranscript: domain-separation & type-tag sensitivity"
    (cDom1 != cDom2 && cU64 != cV && cU64 != cP && cU64 != cVA && cU64 != cPA &&
     cV != cP && cV != cVA && cP != cPA && cVA != cPA)

  -- 2c. Label length framing (e.g. ("ab","c") vs ("a","bc"))
  let trBase := ByteTranscript.init "framing"
  let l1 := ((trBase.absorbVesta "ab" vf1).absorbVesta "c" vf2).squeezeVesta "out" |>.1
  let l2 := ((trBase.absorbVesta "a" vf1).absorbVesta "bc" vf2).squeezeVesta "out" |>.1
  let d1 := (ByteTranscript.init "ab").squeezeVesta "c" |>.1
  let d2 := (ByteTranscript.init "a").squeezeVesta "bc" |>.1
  let sq1 := (trBase.absorbU64 "ab" 9).squeezeVesta "c" |>.1
  let sq2 := (trBase.absorbU64 "a" 9).squeezeVesta "bc" |>.1
  expect "ByteTranscript: label length framing prevents boundary collisions"
    (l1 != l2 && d1 != d2 && sq1 != sq2)

  -- 2d. Array length framing
  let a1 := ((trBase.absorbVestaArray "x" #[vf1]).absorbVestaArray "y" #[vf2, VestaFp.one]).squeezeVesta "o" |>.1
  let a2 := ((trBase.absorbVestaArray "x" #[vf1, vf2]).absorbVestaArray "y" #[VestaFp.one]).squeezeVesta "o" |>.1
  let a3 := (trBase.absorbVestaArray "x" #[vf1]).squeezeVesta "o" |>.1
  let a4 := (trBase.absorbVestaArray "x" #[vf1, VestaFp.zero]).squeezeVesta "o" |>.1
  let aEmpty := (trBase.absorbVestaArray "x" #[]).squeezeVesta "o" |>.1
  let aNone := trBase.squeezeVesta "o" |>.1
  let p1 := ((trBase.absorbPallasArray "x" #[pf1]).absorbPallasArray "y" #[pf2, PallasFp.one]).squeezePallas "o" |>.1
  let p2' := ((trBase.absorbPallasArray "x" #[pf1, pf2]).absorbPallasArray "y" #[PallasFp.one]).squeezePallas "o" |>.1
  expect "ByteTranscript: array length framing prevents element shifting & zero-padding collisions"
    (a1 != a2 && a3 != a4 && aEmpty != aNone && p1 != p2')

  -- 2e. Canonical point encoding (including infinity with dirty coords vs finite (0, 0))
  let dirtyPallasInf : Lurk.Pallas.Affine := ⟨PallasFp.ofNat 123, PallasFp.ofNat 456, true⟩
  let zeroPallasFinite : Lurk.Pallas.Affine := ⟨PallasFp.zero, PallasFp.zero, false⟩
  let cPInfCanon := (trBase.absorbPallasPoint "pt" Lurk.Pallas.Affine.inf).squeezePallas "o" |>.1
  let cPInfDirty := (trBase.absorbPallasPoint "pt" dirtyPallasInf).squeezePallas "o" |>.1
  let cPZeroFin := (trBase.absorbPallasPoint "pt" zeroPallasFinite).squeezePallas "o" |>.1
  let cPGen := (trBase.absorbPallasPoint "pt" pGen).squeezePallas "o" |>.1

  let dirtyVestaInf : Lurk.Vesta.Affine := ⟨VestaFp.ofNat 321, VestaFp.ofNat 654, true⟩
  let zeroVestaFinite : Lurk.Vesta.Affine := ⟨VestaFp.zero, VestaFp.zero, false⟩
  let cVInfCanon := (trBase.absorbVestaPoint "pt" Lurk.Vesta.Affine.inf).squeezeVesta "o" |>.1
  let cVInfDirty := (trBase.absorbVestaPoint "pt" dirtyVestaInf).squeezeVesta "o" |>.1
  let cVZeroFin := (trBase.absorbVestaPoint "pt" zeroVestaFinite).squeezeVesta "o" |>.1
  let cVGen := (trBase.absorbVestaPoint "pt" vGen).squeezeVesta "o" |>.1

  let cArrInfDirty :=
    (trBase.absorbPallasPointArray "pts" #[dirtyPallasInf, pGen]).squeezeVesta "o" |>.1
  let cArrInfCanon :=
    (trBase.absorbPallasPointArray "pts" #[Lurk.Pallas.Affine.inf, pGen]).squeezeVesta "o" |>.1

  expect "ByteTranscript: canonical point encoding (infinity masks coords & differs from finite (0,0))"
    (cPInfCanon == cPInfDirty && cPInfCanon != cPZeroFin && cPInfCanon != cPGen &&
     cVInfCanon == cVInfDirty && cVInfCanon != cVZeroFin && cVInfCanon != cVGen &&
     cArrInfCanon == cArrInfDirty)

  -- 2f. squeezeNonZero != 0 + squeezeArray consistency with single-ratchet counter expansion
  let mut nzOk := true
  let mut tNZ := ByteTranscript.init "nonzero_check"
  for idx in [:32] do
    let (v, t1) := tNZ.squeezeNonZeroVesta s!"v_{idx}"
    let (p, t2) := t1.squeezeNonZeroPallas s!"p_{idx}"
    if v == 0 || p == 0 then
      nzOk := false
    tNZ := t2
  let (vOneArr, vOneTr) := trBase.squeezeVestaArray "single" 1
  let (vOne, vOneTr2) := trBase.squeezeVesta "single"
  let (pOneArr, pOneTr) := trBase.squeezePallasArray "single" 1
  let (pOne, pOneTr2) := trBase.squeezePallas "single"
  let (vArr4, vArr4Tr) := trBase.squeezeVestaArray "vec" 4
  let (pArr4, pArr4Tr) := trBase.squeezePallasArray "vec" 4
  let (vArr4Follow, _) := vArr4Tr.squeezeVesta "follow"
  let (vArr4SingleTrFollow, _) := (trBase.squeezeVesta "vec").2.squeezeVesta "follow"
  let (pArr4Follow, _) := pArr4Tr.squeezePallas "follow"
  let (pArr4SingleTrFollow, _) := (trBase.squeezePallas "vec").2.squeezePallas "follow"
  expect "ByteTranscript: squeezeNonZero ≠ 0 and squeezeArray single-ratchet consistency"
    (nzOk && vOneArr == #[vOne] && (vOneTr.squeezeVesta "x").1 == (vOneTr2.squeezeVesta "x").1 &&
     pOneArr == #[pOne] && (pOneTr.squeezePallas "x").1 == (pOneTr2.squeezePallas "x").1 &&
     vArr4.size == 4 && vArr4[0]! == (trBase.squeezeVesta "vec").1 &&
     vArr4[0]! != vArr4[1]! && vArr4[1]! != vArr4[2]! && vArr4[2]! != vArr4[3]! &&
     vArr4Follow == vArr4SingleTrFollow &&
     pArr4.size == 4 && pArr4[0]! == (trBase.squeezePallas "vec").1 &&
     pArr4[0]! != pArr4[1]! && pArr4[1]! != pArr4[2]! && pArr4[2]! != pArr4[3]! &&
     pArr4Follow == pArr4SingleTrFollow)

  -- 2g. Independent SHA-256 reference wire-format & Montgomery-conversion test
  let dom := "kat/v1"
  let st0 := Sha256.updateString
    (Sha256.updateUInt64LE (Sha256.updateByte Sha256.init 0x00) dom.utf8ByteSize.toUInt64) dom
  let lbl := "n"
  let st1 := Sha256.updateUInt64LE
    (Sha256.updateString (Sha256.updateUInt64LE (Sha256.updateByte st0 0x01) lbl.utf8ByteSize.toUInt64) lbl)
    7
  let (expV, limbsV, st2) := manualSqueezeVesta st1 "c1"
  let (expP, limbsP, _) := manualSqueezePallas st2 "c2"

  let trKat := (ByteTranscript.init dom).absorbU64 lbl 7
  let (gotV, trKat1) := trKat.squeezeVesta "c1"
  let (gotP, _) := trKat1.squeezePallas "c2"
  expect "ByteTranscript: matches independent SHA-256 wire format and enters Montgomery form"
    (gotV == expV && gotV.toNat == limbsV.toNat && (limbsV == Limbs4.zero || gotV.val != limbsV) &&
     gotP == expP && gotP.toNat == limbsP.toNat && (limbsP == Limbs4.zero || gotP.val != limbsP))

  -- 2h. TranscriptField inv2/inv6 algebraic invariants + SeededRNG sanity
  let invOk :=
    (((2 : Nat) : VestaFp) * (TranscriptField.inv2 : VestaFp) == 1) &&
    (((6 : Nat) : VestaFp) * (TranscriptField.inv6 : VestaFp) == 1) &&
    (((2 : Nat) : PallasFp) * (TranscriptField.inv2 : PallasFp) == 1) &&
    (((6 : Nat) : PallasFp) * (TranscriptField.inv6 : PallasFp) == 1)
  let seedBytes := Sha256.hashString "deterministic-seed"
  let (rv1, rng1) := (SeededRNG.ofSeed seedBytes).nextVesta
  let (rv2, _) := rng1.nextVesta
  let (rp1, _) := (SeededRNG.ofSeed seedBytes).nextPallas
  let (rv1b, _) := (SeededRNG.ofSeed seedBytes).nextVesta
  let osRng ← SeededRNG.fromOS
  let (osV, _) := osRng.nextVesta
  let (osP, _) := osRng.nextPallas
  expect "TranscriptField inv2/inv6 & SeededRNG determinism/OS sampling"
    (invOk && rv1 == rv1b && rv1 != rv2 && rv1 != 0 && rp1 != 0 && osV != 0 && osP != 0)

/-! ## Part 3: `Sumcheck` Positive & Negative Tests (generic over `VestaFp` and `PallasFp`) -/

private def transcriptEq (F : Type) [PrimeField F] [TranscriptField F] (a b : ByteTranscript) : Bool :=
  (TranscriptField.squeeze (F := F) a "eq_probe").1 ==
  (TranscriptField.squeeze (F := F) b "eq_probe").1

@[noinline] def runPolyInterpTests (F : Type) [PrimeField F] [TranscriptField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed

  -- 3a. Direct UniPolyDeg2 / UniPolyDeg3 interpolation check
  let y2_0 : F := ((5 : Nat) : F)
  let y2_1 : F := ((14 : Nat) : F)
  let y2_2 : F := ((29 : Nat) : F) -- g(X) = 5 + 6X + 3X^2
  let p2 := UniPolyDeg2.fromEvals y2_0 y2_1 y2_2
  let claim2 := y2_0 + y2_1
  let deg2PolyOk :=
    p2.eval claim2 0 == y2_0 &&
    p2.eval claim2 1 == y2_1 &&
    p2.eval claim2 ((2 : Nat) : F) == y2_2 &&
    p2.eval claim2 ((7 : Nat) : F) == ((5 + 6 * 7 + 3 * 49 : Nat) : F)

  let y3_0 : F := ((2 : Nat) : F)
  let y3_1 : F := ((10 : Nat) : F)
  let y3_2 : F := ((32 : Nat) : F)
  let y3_3 : F := ((74 : Nat) : F) -- g(X) = 2 + 3X + 4X^2 + X^3
  let p3 := UniPolyDeg3.fromEvals y3_0 y3_1 y3_2 y3_3
  let claim3 := y3_0 + y3_1
  let deg3PolyOk :=
    p3.eval claim3 0 == y3_0 &&
    p3.eval claim3 1 == y3_1 &&
    p3.eval claim3 ((2 : Nat) : F) == y3_2 &&
    p3.eval claim3 ((3 : Nat) : F) == y3_3 &&
    p3.eval claim3 ((5 : Nat) : F) == ((2 + 15 + 100 + 125 : Nat) : F)
  expect s!"{fieldName} UniPolyDeg2/Deg3: fromEvals & eval interpolation exact"
    (deg2PolyOk && deg3PolyOk)

@[noinline] def runSumcheckRoundTripTests (F : Type) [PrimeField F] [TranscriptField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let tr0 := ByteTranscript.init s!"sumcheck_{fieldName}"

  -- 3b. Positive round-trips across s = 0..5 for ProductDeg2, BatchDeg2, OuterDeg3
  let mut prodOk := true
  let mut batchOk := true
  let mut outerZeroOk := true
  let mut outerNonZeroOk := true

  for s in [0, 1, 2, 3, 4, 5] do
    let n := 2 ^ s
    let a : Array F := natArray n 13 7
    let b : Array F := natArray n 29 3

    -- ProductDeg2
    let claimProd := MLE.innerProd a b
    match Sumcheck.proveProductDeg2 tr0 "prod" s a b with
    | .error _ => prodOk := false
    | .ok (proof, rP, a0, b0, trP) =>
      if proof.polys.size != s || rP.size != s then
        prodOk := false
      match Sumcheck.verifyDeg2 tr0 "prod" s claimProd proof with
      | .error _ => prodOk := false
      | .ok (rV, finalEval, trV) =>
        if rV != rP || !transcriptEq F trV trP ||
           a0 != MLE.eval a rV || b0 != MLE.eval b rV ||
           finalEval != a0 * b0 then
          prodOk := false

    -- BatchDeg2
    let w : Array F := natArray n 17 11
    let e : Array F := natArray n 31 5
    let rW : Array F := natArray s 7 2
    let rE : Array F := natArray s 11 9
    let bW := EqPoly.evals rW
    let bE := EqPoly.evals rE
    let beta : F := ((19 : Nat) : F)
    let claimBatch := MLE.eval w rW + beta * MLE.eval e rE
    match Sumcheck.proveBatchDeg2 tr0 "batch" s w e bW bE beta with
    | .error _ => batchOk := false
    | .ok (proof, rP, w0, e0, trP) =>
      if proof.polys.size != s || rP.size != s then
        batchOk := false
      match Sumcheck.verifyDeg2 tr0 "batch" s claimBatch proof with
      | .error _ => batchOk := false
      | .ok (rV, finalEval, trV) =>
        let expectedEval := w0 * EqPoly.eval rW rV + beta * e0 * EqPoly.eval rE rV
        if rV != rP || !transcriptEq F trV trP ||
           w0 != MLE.eval w rV || e0 != MLE.eval e rV ||
           finalEval != expectedEval then
          batchOk := false

    -- OuterDeg3 (claim = 0 satisfying instance + non-zero claim instance)
    let tau : Array F := natArray s 5 4
    let eqTau := EqPoly.evals tau
    let az : Array F := natArray n 11 3
    let bz : Array F := natArray n 19 5
    let cz : Array F := natArray n 23 2
    let u : F := ((7 : Nat) : F)
    let eSat : Array F := Array.ofFn fun i : Fin n =>
      az[i.val]! * bz[i.val]! - u * cz[i.val]!
    match Sumcheck.proveOuterDeg3 tr0 "outer_sat" s eqTau az bz cz eSat u with
    | .error _ => outerZeroOk := false
    | .ok (proof, rP, vA, vB, vC, vE, trP) =>
      if proof.polys.size != s || rP.size != s then
        outerZeroOk := false
      match Sumcheck.verifyDeg3 tr0 "outer_sat" s 0 proof with
      | .error _ => outerZeroOk := false
      | .ok (rV, finalEval, trV) =>
        let expectedEval := EqPoly.eval tau rV * (vA * vB - u * vC - vE)
        if rV != rP || !transcriptEq F trV trP ||
           vA != MLE.eval az rV || vB != MLE.eval bz rV ||
           vC != MLE.eval cz rV || vE != MLE.eval eSat rV ||
           finalEval != expectedEval then
          outerZeroOk := false

    let eNonSat : Array F := natArray n 37 1
    let claimNonSat := sumArray (Array.ofFn fun i : Fin n =>
      eqTau[i.val]! * (az[i.val]! * bz[i.val]! - u * cz[i.val]! - eNonSat[i.val]!))
    match Sumcheck.proveOuterDeg3 tr0 "outer_nz" s eqTau az bz cz eNonSat u with
    | .error _ => outerNonZeroOk := false
    | .ok (proof, rP, vA, vB, vC, vE, trP) =>
      match Sumcheck.verifyDeg3 tr0 "outer_nz" s claimNonSat proof with
      | .error _ => outerNonZeroOk := false
      | .ok (rV, finalEval, trV) =>
        let expectedEval := EqPoly.eval tau rV * (vA * vB - u * vC - vE)
        if rV != rP || !transcriptEq F trV trP ||
           vA != MLE.eval az rV || vB != MLE.eval bz rV ||
           vC != MLE.eval cz rV || vE != MLE.eval eNonSat rV ||
           finalEval != expectedEval then
          outerNonZeroOk := false

  expect s!"{fieldName} Sumcheck: proveProductDeg2/verifyDeg2 round-trips (s=0..5)" prodOk
  expect s!"{fieldName} Sumcheck: proveBatchDeg2/verifyDeg2 round-trips (s=0..5)" batchOk
  expect s!"{fieldName} Sumcheck: proveOuterDeg3/verifyDeg3 round-trips claim=0 (s=0..5)" outerZeroOk
  expect s!"{fieldName} Sumcheck: proveOuterDeg3/verifyDeg3 round-trips claim≠0 (s=0..5)" outerNonZeroOk

@[noinline] def runSumcheckNegativeTests (F : Type) [PrimeField F] [TranscriptField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let tr0 := ByteTranscript.init s!"sumcheck_{fieldName}"

  -- 3c. Negative tests for Deg2 and Deg3 (tampered c0, c2, c3, wrong initialClaim, wrong label,
  --     wrong numRounds, tampered proof length, prover length mismatch)
  let sNeg := 4
  let nNeg := 2 ^ sNeg
  let aNeg : Array F := natArray nNeg 13 7
  let bNeg : Array F := natArray nNeg 29 3
  let claimProdNeg := MLE.innerProd aNeg bNeg
  let (proofD2, rD2, _, _, _) ← match Sumcheck.proveProductDeg2 tr0 "neg_d2" sNeg aNeg bNeg with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"proveProductDeg2 failed: {err}")

  let checkDeg2RejectsOracle := fun (claim : F) (lbl : String) (p : SumcheckProofDeg2 F) =>
    match Sumcheck.verifyDeg2 tr0 lbl sNeg claim p with
    | .error _ => true
    | .ok (rV, finalEval, _) =>
      finalEval != MLE.eval aNeg rV * MLE.eval bNeg rV

  let p0D2 := proofD2.polys[0]!
  let p1D2 := proofD2.polys[1]!
  let tamperC0D2 : SumcheckProofDeg2 F := ⟨proofD2.polys.set! 0 { p0D2 with c0 := p0D2.c0 + 1 }⟩
  let tamperC2D2 : SumcheckProofDeg2 F := ⟨proofD2.polys.set! 1 { p1D2 with c2 := p1D2.c2 + 1 }⟩
  let tamperPopD2 : SumcheckProofDeg2 F := ⟨proofD2.polys.pop⟩
  let tamperPushD2 : SumcheckProofDeg2 F := ⟨proofD2.polys.push p0D2⟩

  expect s!"{fieldName} Sumcheck (neg Deg2): tampered c0 rejected at oracle check"
    (checkDeg2RejectsOracle claimProdNeg "neg_d2" tamperC0D2)
  expect s!"{fieldName} Sumcheck (neg Deg2): tampered c2 rejected at oracle check"
    (checkDeg2RejectsOracle claimProdNeg "neg_d2" tamperC2D2)
  expect s!"{fieldName} Sumcheck (neg Deg2): wrong initialClaim rejected at oracle check"
    (checkDeg2RejectsOracle (claimProdNeg + 1) "neg_d2" proofD2)
  expect s!"{fieldName} Sumcheck (neg Deg2): wrong label diverges challenges & fails oracle"
    (match Sumcheck.verifyDeg2 tr0 "wrong_lbl" sNeg claimProdNeg proofD2 with
     | .error _ => false
     | .ok (rV, finalEval, _) => rV != rD2 && finalEval != MLE.eval aNeg rV * MLE.eval bNeg rV)
  expect s!"{fieldName} Sumcheck (neg Deg2): wrong numRounds & tampered polys.size return .error"
    (isError (Sumcheck.verifyDeg2 tr0 "neg_d2" (sNeg + 1) claimProdNeg proofD2) &&
     isError (Sumcheck.verifyDeg2 tr0 "neg_d2" (sNeg - 1) claimProdNeg proofD2) &&
     isError (Sumcheck.verifyDeg2 tr0 "neg_d2" sNeg claimProdNeg tamperPopD2) &&
     isError (Sumcheck.verifyDeg2 tr0 "neg_d2" sNeg claimProdNeg tamperPushD2))

  -- Deg3 negative tests
  let tauNeg : Array F := natArray sNeg 5 4
  let eqTauNeg := EqPoly.evals tauNeg
  let czNeg : Array F := natArray nNeg 23 2
  let uNeg : F := ((7 : Nat) : F)
  let eNeg : Array F := Array.ofFn fun i : Fin nNeg =>
    aNeg[i.val]! * bNeg[i.val]! - uNeg * czNeg[i.val]!
  let (proofD3, rD3, _, _, _, _, _) ←
    match Sumcheck.proveOuterDeg3 tr0 "neg_d3" sNeg eqTauNeg aNeg bNeg czNeg eNeg uNeg with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"proveOuterDeg3 failed: {err}")

  let checkDeg3RejectsOracle := fun (claim : F) (lbl : String) (p : SumcheckProofDeg3 F) =>
    match Sumcheck.verifyDeg3 tr0 lbl sNeg claim p with
    | .error _ => true
    | .ok (rV, finalEval, _) =>
      let expected := EqPoly.eval tauNeg rV *
        (MLE.eval aNeg rV * MLE.eval bNeg rV - uNeg * MLE.eval czNeg rV - MLE.eval eNeg rV)
      finalEval != expected

  let p0D3 := proofD3.polys[0]!
  let p1D3 := proofD3.polys[1]!
  let tamperC0D3 : SumcheckProofDeg3 F := ⟨proofD3.polys.set! 0 { p0D3 with c0 := p0D3.c0 + 1 }⟩
  let tamperC2D3 : SumcheckProofDeg3 F := ⟨proofD3.polys.set! 1 { p1D3 with c2 := p1D3.c2 + 1 }⟩
  let tamperC3D3 : SumcheckProofDeg3 F := ⟨proofD3.polys.set! 0 { p0D3 with c3 := p0D3.c3 + 1 }⟩
  let tamperPopD3 : SumcheckProofDeg3 F := ⟨proofD3.polys.pop⟩
  let tamperPushD3 : SumcheckProofDeg3 F := ⟨proofD3.polys.push p0D3⟩

  expect s!"{fieldName} Sumcheck (neg Deg3): tampered c0 rejected at oracle check"
    (checkDeg3RejectsOracle 0 "neg_d3" tamperC0D3)
  expect s!"{fieldName} Sumcheck (neg Deg3): tampered c2 rejected at oracle check"
    (checkDeg3RejectsOracle 0 "neg_d3" tamperC2D3)
  expect s!"{fieldName} Sumcheck (neg Deg3): tampered c3 rejected at oracle check"
    (checkDeg3RejectsOracle 0 "neg_d3" tamperC3D3)
  expect s!"{fieldName} Sumcheck (neg Deg3): wrong initialClaim rejected at oracle check"
    (checkDeg3RejectsOracle 1 "neg_d3" proofD3)
  expect s!"{fieldName} Sumcheck (neg Deg3): wrong label diverges challenges & fails oracle"
    (match Sumcheck.verifyDeg3 tr0 "wrong_lbl" sNeg 0 proofD3 with
     | .error _ => false
     | .ok (rV, finalEval, _) =>
       let expected := EqPoly.eval tauNeg rV *
         (MLE.eval aNeg rV * MLE.eval bNeg rV - uNeg * MLE.eval czNeg rV - MLE.eval eNeg rV)
       rV != rD3 && finalEval != expected)
  expect s!"{fieldName} Sumcheck (neg Deg3): wrong numRounds & tampered polys.size return .error"
    (isError (Sumcheck.verifyDeg3 tr0 "neg_d3" (sNeg + 1) 0 proofD3) &&
     isError (Sumcheck.verifyDeg3 tr0 "neg_d3" (sNeg - 1) 0 proofD3) &&
     isError (Sumcheck.verifyDeg3 tr0 "neg_d3" sNeg 0 tamperPopD3) &&
     isError (Sumcheck.verifyDeg3 tr0 "neg_d3" sNeg 0 tamperPushD3))

  -- Prover length mismatch errors
  let bW4 := EqPoly.evals (natArray sNeg 3 1)
  let bE4 := EqPoly.evals (natArray sNeg 5 2)
  let proverMismatchOk :=
    isError (Sumcheck.proveProductDeg2 tr0 "err" sNeg aNeg.pop bNeg) &&
    isError (Sumcheck.proveProductDeg2 tr0 "err" sNeg aNeg bNeg.pop) &&
    isError (Sumcheck.proveBatchDeg2 tr0 "err" sNeg aNeg.pop eNeg bW4 bE4 1) &&
    isError (Sumcheck.proveBatchDeg2 tr0 "err" sNeg aNeg eNeg.pop bW4 bE4 1) &&
    isError (Sumcheck.proveBatchDeg2 tr0 "err" sNeg aNeg eNeg bW4.pop bE4 1) &&
    isError (Sumcheck.proveBatchDeg2 tr0 "err" sNeg aNeg eNeg bW4 bE4.pop 1) &&
    isError (Sumcheck.proveOuterDeg3 tr0 "err" sNeg eqTauNeg.pop aNeg bNeg czNeg eNeg uNeg) &&
    isError (Sumcheck.proveOuterDeg3 tr0 "err" sNeg eqTauNeg aNeg.pop bNeg czNeg eNeg uNeg) &&
    isError (Sumcheck.proveOuterDeg3 tr0 "err" sNeg eqTauNeg aNeg bNeg.pop czNeg eNeg uNeg) &&
    isError (Sumcheck.proveOuterDeg3 tr0 "err" sNeg eqTauNeg aNeg bNeg czNeg.pop eNeg uNeg) &&
    isError (Sumcheck.proveOuterDeg3 tr0 "err" sNeg eqTauNeg aNeg bNeg czNeg eNeg.pop uNeg)
  expect s!"{fieldName} Sumcheck (neg): provers reject array length mismatches" proverMismatchOk

  -- 3d. End-to-end 3-stage Spartan sumcheck pipeline on concrete relaxed R1CS instance
@[noinline] def runSpartanPipelineTest (F : Type) [PrimeField F] [TranscriptField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let tr0 := ByteTranscript.init s!"sumcheck_spartan_{fieldName}"
  let comp ← compile! (F := F) (H := Unit) 3 spartanSplitZCircuit
  let shape := R1CSShape.ofCompiled comp
  let uSp : F := ((17 : Nat) : F)
  let wSp : Array F := natArray shape.numAux 19 2
  let xSp : Array F := #[((5 : Nat) : F), ((9 : Nat) : F), ((11 : Nat) : F)]
  let zSp := R1CSShape.assembleRelaxed wSp uSp xSp
  let (azRaw, bzRaw, czRaw) := shape.mulVecABC zSp
  let eSp : Array F := Array.ofFn fun i : Fin shape.numCons =>
    azRaw[i.val]! * bzRaw[i.val]! - uSp * czRaw[i.val]!

  let sx := shape.numRoundsX
  let sw := shape.numRoundsW
  let sy := shape.numRoundsY
  let k := shape.numRoundsK
  let mPow := shape.paddedCons
  let kPow := shape.ipaKeySize

  let (tauSp, tr1) := (TranscriptField.squeeze (F := F) tr0 "outer_tau") |> fun (t0, trA) =>
    Id.run do
      let mut out : Array F := #[t0]
      let mut t := trA
      for idx in [1:sx] do
        let (x, t') := TranscriptField.squeeze t s!"outer_tau_{idx}"
        out := out.push x
        t := t'
      return (out, t)

  let azPad := MLE.padPow2Zero azRaw mPow
  let bzPad := MLE.padPow2Zero bzRaw mPow
  let czPad := MLE.padPow2Zero czRaw mPow
  let ePadM := MLE.padPow2Zero eSp mPow
  let eqTauSp := EqPoly.evals tauSp

  let (outerProof, rxP, vA, vB, vC, vE, tr2) ←
    match Sumcheck.proveOuterDeg3 tr1 "outer" sx eqTauSp azPad bzPad czPad ePadM uSp with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"Spartan outer prove failed: {err}")
  let tr2 := TranscriptField.absorbArray tr2 "outer_evals" #[vA, vB, vC, vE]
  let (rIn, tr3) := TranscriptField.squeeze tr2 "inner_r"
  let eqRxSp := EqPoly.evals rxP
  let mRxSp := MLE.buildBoundMatrixRowComb shape eqRxSp rIn
  let zPadSp := MLE.assembleSplitZ shape wSp uSp xSp
  let (innerProof, ryP, _, _, tr4) ←
    match Sumcheck.proveProductDeg2 tr3 "inner" sy mRxSp zPadSp with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"Spartan inner prove failed: {err}")
  let ryRest := ryP.extract 1 ryP.size
  let wPadW := MLE.padPow2Zero wSp shape.paddedVarsHalf
  let vW := MLE.eval wPadW ryRest
  let tr4 := TranscriptField.absorb tr4 "inner_vw" vW
  let (beta, tr5) := TranscriptField.squeeze tr4 "batch_beta"
  let rHatW := MLE.liftPointMSB k ryRest
  let rHatE := MLE.liftPointMSB k rxP
  let wPadK := MLE.padPow2Zero wSp kPow
  let ePadK := MLE.padPow2Zero eSp kPow
  let bW := EqPoly.evals rHatW
  let bE := EqPoly.evals rHatE
  let (batchProof, ruP, wu, eu, tr6) ←
    match Sumcheck.proveBatchDeg2 tr5 "batch" k wPadK ePadK bW bE beta with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"Spartan batch prove failed: {err}")
  let tr6 := TranscriptField.absorbArray tr6 "batch_evals" #[wu, eu]

  -- Verifier replay of all 3 stages
  let (rxV, eOuter, vTr2) ←
    match Sumcheck.verifyDeg3 tr1 "outer" sx 0 outerProof with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"Spartan outer verify failed: {err}")
  let outerVerOk := rxV == rxP && eOuter == EqPoly.eval tauSp rxV * (vA * vB - uSp * vC - vE)
  let vTr2 := TranscriptField.absorbArray vTr2 "outer_evals" #[vA, vB, vC, vE]
  let (rInV, vTr3) := TranscriptField.squeeze vTr2 "inner_r"
  let claimIn := vA + rInV * vB + rInV * rInV * vC
  let (ryV, eInner, vTr4) ←
    match Sumcheck.verifyDeg2 vTr3 "inner" sy claimIn innerProof with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"Spartan inner verify failed: {err}")
  let (mA, mB, mC) := MLE.evalSparseABC shape rxV ryV
  let vUX := MLE.evalUX uSp xSp (ryV.extract 1 ryV.size)
  let vZ := (1 - ryV[0]!) * vW + ryV[0]! * vUX
  let innerVerOk := ryV == ryP && eInner == (mA + rInV * mB + rInV * rInV * mC) * vZ
  let vTr4 := TranscriptField.absorb vTr4 "inner_vw" vW
  let (betaV, vTr5) := TranscriptField.squeeze vTr4 "batch_beta"
  let claimBat := vW + betaV * vE
  let (ruV, eBat, vTr6) ←
    match Sumcheck.verifyDeg2 vTr5 "batch" k claimBat batchProof with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"Spartan batch verify failed: {err}")
  let vTr6 := TranscriptField.absorbArray vTr6 "batch_evals" #[wu, eu]
  let rHatWV := MLE.liftPointMSB k (ryV.extract 1 ryV.size)
  let rHatEV := MLE.liftPointMSB k rxV
  let batchVerOk :=
    ryRest.size == sw &&
    MLE.eval wPadK rHatW == vW &&
    MLE.eval ePadK rHatE == vE &&
    ruV == ruP &&
    eBat == wu * EqPoly.eval rHatWV ruV + betaV * eu * EqPoly.eval rHatEV ruV &&
    transcriptEq F vTr6 tr6

  expect s!"{fieldName} Sumcheck: 3-stage Spartan sumcheck pipeline on relaxed R1CS"
    (outerVerOk && innerVerOk && batchVerOk)

@[noinline] private def runVestaMLE (failed : IO.Ref Nat) : IO Unit :=
  runMLETestsFor VestaFp "VestaFp" failed

@[noinline] private def runPallasMLE (failed : IO.Ref Nat) : IO Unit :=
  runMLETestsFor PallasFp "PallasFp" failed

@[noinline] private def runVestaSumcheck (failed : IO.Ref Nat) : IO Unit := do
  runPolyInterpTests VestaFp "VestaFp" failed
  runSumcheckRoundTripTests VestaFp "VestaFp" failed
  runSumcheckNegativeTests VestaFp "VestaFp" failed
  runSpartanPipelineTest VestaFp "VestaFp" failed

@[noinline] private def runPallasSumcheck (failed : IO.Ref Nat) : IO Unit := do
  runPolyInterpTests PallasFp "PallasFp" failed
  runSumcheckRoundTripTests PallasFp "PallasFp" failed
  runSumcheckNegativeTests PallasFp "PallasFp" failed
  runSpartanPipelineTest PallasFp "PallasFp" failed

/-- Run all E8a (`MLE`, `ByteTranscript`, `Sumcheck`) tests on both `VestaFp` and `PallasFp`;
returns failure count. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  runVestaMLE failed
  runPallasMLE failed
  runTranscriptTests failed
  runVestaSumcheck failed
  runPallasSumcheck failed
  failed.get

end Tests.NovaSumcheck
