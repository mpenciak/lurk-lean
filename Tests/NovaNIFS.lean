module

public import Lurk.Nova.NIFS
public import Lurk.Circuit.Check
public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bool

/-!
# End-to-End Tests for Native Nova NIFS (`Lurk/Nova/NIFS.lean`)

Verifies bit-for-bit agreement between native `Lurk.Nova.Pallas.NIFS` / `Lurk.Nova.Vesta.NIFS`,
`cycleNovaNIFSVerify`, and in-circuit `cycleNovaNIFSVerifyCheckedCompact` (`Lurk/Gadgets/NovaFold.lean`)
on BOTH sides of the Pallas/Vesta cycle:
- Real compiled `arity = 2` circuits over `VestaFp` (folded on Pallas, verified in `PallasFp`) and
  over `PallasFp` (folded on Vesta, verified in `VestaFp`).
- Multi-step folding chains with deterministic `rT := 0` and non-zero blinding scalars `rW, rE, rT`
  (D50), large 254-bit public inputs (including `Pasta.p < x < Pasta.q` on the `VestaFp` side).
- Independent manual SAFE `Transcript` verification of the 30-element absorption order.
- Negative tests: wrong `ppDigest`, tampered `commT`, tampered `u2.commW`, tampered `u2.x`,
  off-curve and non-canonical infinity points on all 4 commitments, arity mismatch, and cycle
  no-wrap bound violations on `U1.u`.
-/

public section

namespace Tests.NovaNIFS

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

/-! ## Real `arity = 2` test circuit for folding -/

/-- Native evaluation of `cubicStepCircuit`: `y = (x³ + x + 5)² + 3 * x + 1` (plus an `isZero x`
branch so the R1CS has non-trivial `A, B, C` matrices and non-zero cross-terms `T`). -/
private def cubicStepEval {F : Type} [PrimeField F] (x : F) : F :=
  let x2 := x * x
  let x3 := x2 * x
  let t := x3 + x + ((5 : Nat) : F)
  let t2 := t * t
  let z : F := if x == 0 then 1 else 0
  t2 + ((3 : Nat) : F) * x + z + 1

/-- Real non-trivial `arity = 2` circuit (`pubInput 0 = x`, `pubInput 1 = y`) asserting
`y = cubicStepEval x`. Produces multiple quadratic constraints and auxiliary variables. -/
private def cubicStepCircuit {F : Type} [PrimeField F] : Circuit F Unit Unit :=
  scope "cubicStep" do
    let x := pubInput 0
    let y := pubInput 1
    let x2 ← mul x x
    let x3 ← mul x2 x
    let t := x3 + x + Lin.const ((5 : Nat) : F)
    let t2 ← mul t t
    let z ← isZero x
    let out := t2 + Lin.scale ((3 : Nat) : F) x + z + Lin.const 1
    assertEq out y "cubicStep output"

/-! ## In-circuit `cycleNovaNIFSVerifyCheckedCompact` test harness (`arity = 2, k = 4`) -/

private def pubPoint {F : Type} [PrimeField F] (offset : Nat) : CurvePoint (Lin F) :=
  ⟨pubInput offset, pubInput (offset + 1), pubInput (offset + 2)⟩

private def pubLimbs {F : Type} [PrimeField F] (k offset : Nat) : Limbs k (Lin F) :=
  ⟨Vector.ofFn fun i : Fin k => pubInput (offset + i.val)⟩

private def pubCycleRelaxed {F : Type} [PrimeField F] (offset : Nat) :
    CycleRelaxedR1CSInstance 2 4 (Lin F) :=
  ⟨pubPoint offset, pubPoint (offset + 3), pubInput (offset + 6),
   Vector.ofFn fun j : Fin 2 => pubLimbs 4 (offset + 7 + 4 * j.val)⟩

private def assertPointEq {F H : Type} [PrimeField F]
    (a b : CurvePoint (Lin F)) : Circuit F H Unit := do
  assertEq a.x b.x "point.x"
  assertEq a.y b.y "point.y"
  assertEq a.isInf b.isInf "point.isInf"

private def assertCycleRelaxedEq {F H : Type} [PrimeField F]
    (a b : CycleRelaxedR1CSInstance 2 4 (Lin F)) : Circuit F H Unit := do
  assertPointEq a.commW b.commW
  assertPointEq a.commE b.commE
  assertEq a.u b.u "cycle relaxed.u"
  Circuit.forFin 2 fun j => assertLimbsEq a.x[j] b.x[j]

private def pointArr {F : Type} (p : CurvePoint F) : Array F :=
  #[p.x, p.y, p.isInf]

private def limbsVecArr {F : Type} {arity k : Nat} (xs : Vector (Limbs k F) arity) : Array F :=
  xs.toList.foldl (fun acc l => acc ++ l.limbs.toArray) #[]

private def cycleRelaxedArr {F : Type} (inst : CycleRelaxedR1CSInstance 2 4 F) : Array F :=
  pointArr inst.commW ++ pointArr inst.commE ++ #[inst.u] ++ limbsVecArr inst.x

/-- Public input vector (length 45) for the compiled `cycleNovaNIFSVerifyCheckedCompact` wrapper:
`ppDigest (1) | running (15) | fresh (11) | commT (3) | expected (15)`. -/
private def mkCycleNIFSPub {F : Type}
    (inp : CycleNovaNIFSInput 2 4 F) (expected : CycleRelaxedR1CSInstance 2 4 F) : Array F :=
  #[inp.ppDigest] ++ cycleRelaxedArr inp.running ++ pointArr inp.fresh.commW ++
  limbsVecArr inp.fresh.x ++ pointArr inp.commT ++ cycleRelaxedArr expected

private def compileCycleVerifier {F : Type} [PrimeField F]
    (params : PoseidonParams F 3) (b : F) (mLimbs : Limbs 4 F) : IO (Compiled F Unit) :=
  compile! (F := F) (H := Unit) 45 do
    let cycInput : CycleNovaNIFSInput 2 4 (Lin F) :=
      ⟨pubInput 0,
       pubCycleRelaxed 1,
       ⟨pubPoint 16, Vector.ofFn fun j : Fin 2 => pubLimbs 4 (19 + 4 * j.val)⟩,
       pubPoint 27⟩
    let out ← cycleNovaNIFSVerifyCheckedCompact (rate := nifsRate) (by decide)
      params b nifsLimbWidth nifsCarryWidth mLimbs nifsFullBits nifsChallBits (by decide) cycInput
    assertCycleRelaxedEq out (pubCycleRelaxed 30)

/-! ## Pallas-side tests (`VestaFp` circuits, Pallas commitments, `PallasFp` verifier) -/

private def manualPallasChallenge (ppDigest : PallasFp)
    (U1 : Nova.Pallas.RelaxedR1CSInstance) (u2 : Nova.Pallas.R1CSInstance)
    (commT : Lurk.Pallas.Affine) : VestaFp :=
  let hr : 0 < 2 := by omega
  let perm := poseidonPerm Lurk.Pallas.poseidonT3Params
  let st := Transcript.initPattern (F := PallasFp) (rate := 2)
    (DomainTag.novaCycleNIFSIOPattern 30) DomainTag.novaCycleNIFSDomainSep
  let st := Transcript.absorbFieldWith hr perm st ppDigest
  let st := Transcript.absorbPointWith hr perm st U1.commW.toCurvePoint
  let st := Transcript.absorbPointWith hr perm st U1.commE.toCurvePoint
  let st := Transcript.absorbFieldWith hr perm st (PallasFp.ofNat U1.u.toNat)
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 U1.x[0]!.toNat)
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 U1.x[1]!.toNat)
  let st := Transcript.absorbPointWith hr perm st u2.commW.toCurvePoint
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 u2.x[0]!.toNat)
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 u2.x[1]!.toNat)
  let st := Transcript.absorbPointWith hr perm st commT.toCurvePoint
  let (rFull, _) := Transcript.squeezeFieldWith hr perm st
  VestaFp.ofNat (rFull.toNat % 2 ^ 128)

private def runPallasTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed

  -- Compile Primary circuit over VestaFp (`arity = 2`) and Secondary verifier over PallasFp.
  let stepC ← compile! (F := VestaFp) (H := Unit) 2 cubicStepCircuit
  let shape := R1CSShape.ofCompiled stepC
  let ck := Lurk.Pallas.GeneratorParams.generate shape.minGenerators
  let verC ← compileCycleVerifier Lurk.Pallas.poseidonT3Params Lurk.Pallas.b qLimbsInPallasFp
  expect "Pallas NIFS: in-circuit cycleNovaNIFSVerifyCheckedCompact has zero blowupWarnings"
    verC.blowupWarnings.isEmpty

  let mkFresh (x : VestaFp) (rW : VestaFp) :
      Nova.Pallas.R1CSInstance × R1CSWitness VestaFp :=
    let pub : Array VestaFp := #[x, cubicStepEval x]
    let w := R1CSWitness.ofCompiled stepC () pub rW
    let u := Nova.Pallas.commitWitness ck w pub
    (u, w)

  let ppDigest : PallasFp := PallasFp.ofNat 0x50616c6c61735050446967657374

  -- Helper checking full bit-for-bit agreement on one folding step.
  let checkStep (label : String)
      (U1 : Nova.Pallas.RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
      (u2 : Nova.Pallas.R1CSInstance) (W2 : R1CSWitness VestaFp)
      (rT : VestaFp) :
      IO (Nova.Pallas.NIFSProof × Nova.Pallas.RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) := do
    expect s!"Pallas NIFS ({label}): fresh instance isSat" (Nova.Pallas.isSat shape ck u2 W2)
    let (proof, U', W') := Nova.Pallas.NIFS.prove ppDigest shape ck U1 W1 u2 W2 rT
    let r := Nova.Pallas.NIFS.challenge ppDigest U1 u2 proof.commT
    let rManual := manualPallasChallenge ppDigest U1 u2 proof.commT
    expect s!"Pallas NIFS ({label}): challenge matches manual 30-element SAFE transcript"
      (r == rManual && r.toNat < 2 ^ 128)
    let verifyOk := match Nova.Pallas.NIFS.verify ppDigest U1 u2 proof with
      | .ok Uv => Uv == U'
      | .error _ => false
    expect s!"Pallas NIFS ({label}): NIFS.verify agrees with NIFS.prove" verifyOk
    expect s!"Pallas NIFS ({label}): folded witness satisfies isSatRelaxed"
      (Nova.Pallas.isSatRelaxed shape ck U' W')
    expect s!"Pallas NIFS ({label}): blinding scalars folded per D50"
      (W'.rW == W1.rW + r * W2.rW && W'.rE == W1.rE + r * rT)
    -- Bit-for-bit agreement with `cycleNovaNIFSVerify` (native cycle verifier)
    let cycInp := Nova.Pallas.toCycleNIFSInput ppDigest U1 u2 proof.commT
    let cycExpected := cycleNovaNIFSVerify (rate := nifsRate) (by decide)
      Lurk.Pallas.poseidonT3Params nifsLimbWidth qLimbsInPallasFp nifsChallBits cycInp
    expect s!"Pallas NIFS ({label}): bit-for-bit match with cycleNovaNIFSVerify"
      (U'.toCycleInstance == cycExpected)
    -- Bit-for-bit satisfaction of in-circuit `cycleNovaNIFSVerifyCheckedCompact`
    expect s!"Pallas NIFS ({label}): satisfies in-circuit cycleNovaNIFSVerifyCheckedCompact"
      (verC.check () (mkCycleNIFSPub cycInp U'.toCycleInstance)).isEmpty
    return (proof, U', W')

  -- 1. Base-case fold (default running instance, unblinded rW = 0, deterministic rT = 0)
  let U0 := Nova.Pallas.RelaxedR1CSInstance.default 2
  let W0 := RelaxedR1CSWitness.default (F := VestaFp) shape
  let (u1, w1) := mkFresh (VestaFp.ofNat 0) 0
  let (proof1, U1, W1) ← checkStep "step 1: base case, x=0, rW=0, rT=0" U0 W0 u1 w1 0

  -- Determinism check for default rT := 0
  let (proof1b, U1b, W1b) := Nova.Pallas.NIFS.prove ppDigest shape ck U0 W0 u1 w1
  expect "Pallas NIFS: default rT := 0 is deterministic"
    (proof1 == proof1b && U1 == U1b && W1.W == W1b.W && W1.E == W1b.E &&
     W1.rW == W1b.rW && W1.rE == W1b.rE)

  -- 2. Step 2 with non-zero blinding scalars (rW, rT) and large 254-bit x (Pasta.p < x < Pasta.q!)
  let xAboveP : VestaFp := VestaFp.ofNat (Pasta.p + 123456789)
  expect "Pallas NIFS: test input satisfies Pasta.p < x < Pasta.q"
    (Pasta.p < xAboveP.toNat && xAboveP.toNat < Pasta.q)
  let (u2, w2) := mkFresh xAboveP (VestaFp.ofNat 0xdeadbeef12345678)
  let rT2 := VestaFp.ofNat 0xcafebabe87654321
  let (proof2, U2, W2) ← checkStep "step 2: Pasta.p < x < Pasta.q, non-zero rW & rT" U1 W1 u2 w2 rT2

  -- Confirm non-zero rT changes commT (and challenge) compared to rT = 0
  let (proof2Zero, U2Zero, W2Zero) := Nova.Pallas.NIFS.prove ppDigest shape ck U1 W1 u2 w2 0
  expect "Pallas NIFS: non-zero rT produces distinct commT from rT = 0 while both verify"
    (proof2.commT != proof2Zero.commT && U2 != U2Zero &&
     Nova.Pallas.isSatRelaxed shape ck U2Zero W2Zero)

  -- 3. Step 3: multi-step fold with non-zero running (rW, rE) AND non-zero (rW3, rT3), x = q - 1
  let (u3, w3) := mkFresh (VestaFp.ofNat (Pasta.q - 1)) (VestaFp.ofNat 0x1122334455667788)
  let rT3 := VestaFp.ofNat 0x99aabbccddeeff01
  let (_proof3, U3, W3) ← checkStep "step 3: multi-fold x = q - 1, non-zero rW/rE/rT" U2 W2 u3 w3 rT3

  -- 4. Step 4: fourth consecutive fold
  let (u4, w4) := mkFresh (VestaFp.ofNat 42) (VestaFp.ofNat 777)
  let _ ← checkStep "step 4: 4-step chain" U3 W3 u4 w4 (VestaFp.ofNat 999)

  -- 5. Negative tests (on step 2's valid `(U1, u2, proof2, U2, W2)`):
  let cycInp2 := Nova.Pallas.toCycleNIFSInput ppDigest U1 u2 proof2.commT

  -- 5a. Wrong ppDigest
  let wrongPP := ppDigest + PallasFp.one
  let wrongPPRes := Nova.Pallas.NIFS.verify wrongPP U1 u2 proof2
  expect "Pallas NIFS (neg): wrong ppDigest yields different instance & fails isSatRelaxed"
    (match wrongPPRes with
     | .ok Ubad => Ubad != U2 && !Nova.Pallas.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Pallas NIFS (neg): in-circuit verifier rejects wrong ppDigest"
    !(verC.check () (mkCycleNIFSPub { cycInp2 with ppDigest := wrongPP } U2.toCycleInstance)).isEmpty

  -- 5b. Tampered commT (valid curve point, wrong commitment)
  let badCommT := (proof2.commT.toJacobian.add Lurk.Pallas.Jacobian.generator).toAffine
  let tamperedTProof : Nova.Pallas.NIFSProof := ⟨badCommT⟩
  expect "Pallas NIFS (neg): tampered commT fails isSatRelaxed & disagrees with U2"
    (match Nova.Pallas.NIFS.verify ppDigest U1 u2 tamperedTProof with
     | .ok Ubad => Ubad != U2 && !Nova.Pallas.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Pallas NIFS (neg): in-circuit verifier rejects tampered commT"
    !(verC.check () (mkCycleNIFSPub { cycInp2 with commT := badCommT.toCurvePoint }
      U2.toCycleInstance)).isEmpty

  -- 5c. Tampered u2.commW (valid curve point, wrong commitment)
  let badCommW := (u2.commW.toJacobian.add Lurk.Pallas.Jacobian.generator).toAffine
  let tamperedW2 : Nova.Pallas.R1CSInstance := { u2 with commW := badCommW }
  expect "Pallas NIFS (neg): tampered u2.commW fails isSatRelaxed & disagrees with U2"
    (match Nova.Pallas.NIFS.verify ppDigest U1 tamperedW2 proof2 with
     | .ok Ubad => Ubad != U2 && !Nova.Pallas.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Pallas NIFS (neg): in-circuit verifier rejects tampered u2.commW"
    !(verC.check () (mkCycleNIFSPub (Nova.Pallas.toCycleNIFSInput ppDigest U1 tamperedW2 proof2.commT)
      U2.toCycleInstance)).isEmpty

  -- 5d. Tampered u2.x
  let tamperedX2 : Nova.Pallas.R1CSInstance := { u2 with x := #[u2.x[0]! + VestaFp.one, u2.x[1]!] }
  expect "Pallas NIFS (neg): tampered u2.x fails isSatRelaxed & disagrees with U2"
    (match Nova.Pallas.NIFS.verify ppDigest U1 tamperedX2 proof2 with
     | .ok Ubad => Ubad != U2 && !Nova.Pallas.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Pallas NIFS (neg): in-circuit verifier rejects tampered u2.x"
    !(verC.check () (mkCycleNIFSPub (Nova.Pallas.toCycleNIFSInput ppDigest U1 tamperedX2 proof2.commT)
      U2.toCycleInstance)).isEmpty

  -- 5e. Off-curve & non-canonical infinity points rejected by NIFS.verify
  let offCurve : Lurk.Pallas.Affine := ⟨PallasFp.one, PallasFp.one, false⟩
  let nonCanonInf : Lurk.Pallas.Affine := ⟨PallasFp.one, PallasFp.zero, true⟩
  expect "Pallas NIFS (neg): rejects off-curve commT"
    (isError (Nova.Pallas.NIFS.verify ppDigest U1 u2 ⟨offCurve⟩))
  expect "Pallas NIFS (neg): rejects non-canonical infinity commT"
    (isError (Nova.Pallas.NIFS.verify ppDigest U1 u2 ⟨nonCanonInf⟩))
  expect "Pallas NIFS (neg): rejects off-curve u2.commW"
    (isError (Nova.Pallas.NIFS.verify ppDigest U1 { u2 with commW := offCurve } proof2))
  expect "Pallas NIFS (neg): rejects non-canonical infinity u2.commW"
    (isError (Nova.Pallas.NIFS.verify ppDigest U1 { u2 with commW := nonCanonInf } proof2))
  expect "Pallas NIFS (neg): rejects off-curve U1.commW"
    (isError (Nova.Pallas.NIFS.verify ppDigest { U1 with commW := offCurve } u2 proof2))
  expect "Pallas NIFS (neg): rejects off-curve U1.commE"
    (isError (Nova.Pallas.NIFS.verify ppDigest { U1 with commE := offCurve } u2 proof2))

  -- 5f. Arity mismatch rejected
  expect "Pallas NIFS (neg): rejects public-input arity mismatch"
    (isError (Nova.Pallas.NIFS.verify ppDigest U1 { u2 with x := #[u2.x[0]!] } proof2))

  -- 5g. Cycle no-wrap bound on U1.u rejected
  expect "Pallas NIFS (neg): rejects U1.u at cycle no-wrap boundary (Pasta.p - 2^128)"
    (isError (Nova.Pallas.NIFS.verify ppDigest { U1 with u := VestaFp.ofNat (Pasta.p - 2 ^ 128) }
      u2 proof2))
  expect "Pallas NIFS (neg): rejects U1.u = Pasta.p - 1 (violates no-wrap)"
    (isError (Nova.Pallas.NIFS.verify ppDigest { U1 with u := VestaFp.ofNat (Pasta.p - 1) }
      u2 proof2))

  -- 5h. AUD-21: NIFS.proveChecked agrees with NIFS.prove and rejects undersized ck / mismatched lengths
  let smallCk : Lurk.Pallas.GeneratorParams :=
    { ck with gens := ck.gens.extract 0 (shape.minGenerators - 1), packedBases := ByteArray.empty }
  let badShape : R1CSShape VestaFp := ⟨{ shape.r1cs with b := shape.r1cs.b.pop }⟩
  let proveCheckedOk :=
    (match Nova.Pallas.NIFS.proveChecked ppDigest shape ck U1 W1 u2 w2 rT2 with
     | .ok res => res == (proof2, U2, W2)
     | .error _ => false) &&
    (match Nova.Pallas.NIFS.proveChecked ppDigest shape ck U0 W0 u1 w1 0 with
     | .ok res => res == (proof1, U1, W1)
     | .error _ => false) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest badShape ck U1 W1 u2 w2 rT2) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest shape smallCk U1 W1 u2 w2 rT2) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest shape smallCk U0 W0 u1 w1 0) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest shape ck U1 { W1 with W := W1.W.pop } u2 w2 rT2) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest shape ck U1 { W1 with E := W1.E.pop } u2 w2 rT2) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest shape ck U1 W1 u2 { w2 with W := w2.W.push 0 } rT2) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest shape ck { U1 with x := U1.x.pop } W1 u2 w2 rT2) &&
    isError (Nova.Pallas.NIFS.proveChecked ppDigest shape ck U1 W1 { u2 with x := u2.x.push 0 } w2 rT2)
  expect "AUD-21 Pallas NIFS.proveChecked: matches prove on valid inputs and rejects undersized ck / length mismatches"
    proveCheckedOk

/-! ## Vesta-side tests (`PallasFp` circuits, Vesta commitments, `VestaFp` verifier) -/

private def manualVestaChallenge (ppDigest : VestaFp)
    (U1 : Nova.Vesta.RelaxedR1CSInstance) (u2 : Nova.Vesta.R1CSInstance)
    (commT : Lurk.Vesta.Affine) : PallasFp :=
  let hr : 0 < 2 := by omega
  let perm := poseidonPerm Lurk.Vesta.poseidonT3Params
  let st := Transcript.initPattern (F := VestaFp) (rate := 2)
    (DomainTag.novaCycleNIFSIOPattern 30) DomainTag.novaCycleNIFSDomainSep
  let st := Transcript.absorbFieldWith hr perm st ppDigest
  let st := Transcript.absorbPointWith hr perm st U1.commW.toCurvePoint
  let st := Transcript.absorbPointWith hr perm st U1.commE.toCurvePoint
  let st := Transcript.absorbFieldWith hr perm st (VestaFp.ofNat U1.u.toNat)
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 U1.x[0]!.toNat)
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 U1.x[1]!.toNat)
  let st := Transcript.absorbPointWith hr perm st u2.commW.toCurvePoint
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 u2.x[0]!.toNat)
  let st := Transcript.absorbLimbsWith hr perm st (natToLimbs 4 64 u2.x[1]!.toNat)
  let st := Transcript.absorbPointWith hr perm st commT.toCurvePoint
  let (rFull, _) := Transcript.squeezeFieldWith hr perm st
  PallasFp.ofNat (rFull.toNat % 2 ^ 128)

private def runVestaTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed

  -- Compile Secondary circuit over PallasFp (`arity = 2`) and Primary verifier over VestaFp.
  let stepC ← compile! (F := PallasFp) (H := Unit) 2 cubicStepCircuit
  let shape := R1CSShape.ofCompiled stepC
  let ck := Lurk.Vesta.GeneratorParams.generate shape.minGenerators
  let verC ← compileCycleVerifier Lurk.Vesta.poseidonT3Params Lurk.Vesta.b pLimbsInVestaFp
  expect "Vesta NIFS: in-circuit cycleNovaNIFSVerifyCheckedCompact has zero blowupWarnings"
    verC.blowupWarnings.isEmpty

  let mkFresh (x : PallasFp) (rW : PallasFp) :
      Nova.Vesta.R1CSInstance × R1CSWitness PallasFp :=
    let pub : Array PallasFp := #[x, cubicStepEval x]
    let w := R1CSWitness.ofCompiled stepC () pub rW
    let u := Nova.Vesta.commitWitness ck w pub
    (u, w)

  let ppDigest : VestaFp := VestaFp.ofNat 0x56657374615050446967657374

  let checkStep (label : String)
      (U1 : Nova.Vesta.RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
      (u2 : Nova.Vesta.R1CSInstance) (W2 : R1CSWitness PallasFp)
      (rT : PallasFp) :
      IO (Nova.Vesta.NIFSProof × Nova.Vesta.RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) := do
    expect s!"Vesta NIFS ({label}): fresh instance isSat" (Nova.Vesta.isSat shape ck u2 W2)
    let (proof, U', W') := Nova.Vesta.NIFS.prove ppDigest shape ck U1 W1 u2 W2 rT
    let r := Nova.Vesta.NIFS.challenge ppDigest U1 u2 proof.commT
    let rManual := manualVestaChallenge ppDigest U1 u2 proof.commT
    expect s!"Vesta NIFS ({label}): challenge matches manual 30-element SAFE transcript"
      (r == rManual && r.toNat < 2 ^ 128)
    let verifyOk := match Nova.Vesta.NIFS.verify ppDigest U1 u2 proof with
      | .ok Uv => Uv == U'
      | .error _ => false
    expect s!"Vesta NIFS ({label}): NIFS.verify agrees with NIFS.prove" verifyOk
    expect s!"Vesta NIFS ({label}): folded witness satisfies isSatRelaxed"
      (Nova.Vesta.isSatRelaxed shape ck U' W')
    expect s!"Vesta NIFS ({label}): blinding scalars folded per D50"
      (W'.rW == W1.rW + r * W2.rW && W'.rE == W1.rE + r * rT)
    -- Bit-for-bit agreement with `cycleNovaNIFSVerify`
    let cycInp := Nova.Vesta.toCycleNIFSInput ppDigest U1 u2 proof.commT
    let cycExpected := cycleNovaNIFSVerify (rate := nifsRate) (by decide)
      Lurk.Vesta.poseidonT3Params nifsLimbWidth pLimbsInVestaFp nifsChallBits cycInp
    expect s!"Vesta NIFS ({label}): bit-for-bit match with cycleNovaNIFSVerify"
      (U'.toCycleInstance == cycExpected)
    -- Bit-for-bit satisfaction of in-circuit `cycleNovaNIFSVerifyCheckedCompact`
    expect s!"Vesta NIFS ({label}): satisfies in-circuit cycleNovaNIFSVerifyCheckedCompact"
      (verC.check () (mkCycleNIFSPub cycInp U'.toCycleInstance)).isEmpty
    return (proof, U', W')

  -- 1. Base-case fold (default running instance, unblinded rW = 0, deterministic rT = 0)
  let U0 := Nova.Vesta.RelaxedR1CSInstance.default 2
  let W0 := RelaxedR1CSWitness.default (F := PallasFp) shape
  let (u1, w1) := mkFresh (PallasFp.ofNat 0) 0
  let (proof1, U1, W1) ← checkStep "step 1: base case, x=0, rW=0, rT=0" U0 W0 u1 w1 0

  -- Determinism check for default rT := 0
  let (proof1b, U1b, W1b) := Nova.Vesta.NIFS.prove ppDigest shape ck U0 W0 u1 w1
  expect "Vesta NIFS: default rT := 0 is deterministic"
    (proof1 == proof1b && U1 == U1b && W1.W == W1b.W && W1.E == W1b.E &&
     W1.rW == W1b.rW && W1.rE == W1b.rE)

  -- 2. Step 2 with non-zero blinding scalars (rW, rT) and large 254-bit x near Pasta.p - 1
  let xNearP : PallasFp := PallasFp.ofNat (Pasta.p - 7)
  let (u2, w2) := mkFresh xNearP (PallasFp.ofNat 0xfeedface11223344)
  let rT2 := PallasFp.ofNat 0x0123456789abcdef
  let (proof2, U2, W2) ← checkStep "step 2: x = p - 7, non-zero rW & rT" U1 W1 u2 w2 rT2

  -- Confirm non-zero rT changes commT compared to rT = 0
  let (proof2Zero, U2Zero, W2Zero) := Nova.Vesta.NIFS.prove ppDigest shape ck U1 W1 u2 w2 0
  expect "Vesta NIFS: non-zero rT produces distinct commT from rT = 0 while both verify"
    (proof2.commT != proof2Zero.commT && U2 != U2Zero &&
     Nova.Vesta.isSatRelaxed shape ck U2Zero W2Zero)

  -- 3. Step 3: multi-step fold with non-zero running (rW, rE) AND non-zero (rW3, rT3)
  let (u3, w3) := mkFresh
    (PallasFp.ofNat 0x123456789abcdef0fedcba98765432100123456789abcdef1122334455667788)
    (PallasFp.ofNat 0xabcdef0123456789)
  let rT3 := PallasFp.ofNat 0x55aa55aa55aa55aa
  let (_proof3, U3, W3) ← checkStep "step 3: multi-fold 254-bit x, non-zero rW/rE/rT" U2 W2 u3 w3 rT3

  -- 4. Step 4: fourth consecutive fold
  let (u4, w4) := mkFresh (PallasFp.ofNat 1337) (PallasFp.ofNat 888)
  let _ ← checkStep "step 4: 4-step chain" U3 W3 u4 w4 (PallasFp.ofNat 444)

  -- 5. Negative tests (on step 2's valid `(U1, u2, proof2, U2, W2)`):
  let cycInp2 := Nova.Vesta.toCycleNIFSInput ppDigest U1 u2 proof2.commT

  -- 5a. Wrong ppDigest
  let wrongPP := ppDigest + VestaFp.one
  let wrongPPRes := Nova.Vesta.NIFS.verify wrongPP U1 u2 proof2
  expect "Vesta NIFS (neg): wrong ppDigest yields different instance & fails isSatRelaxed"
    (match wrongPPRes with
     | .ok Ubad => Ubad != U2 && !Nova.Vesta.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Vesta NIFS (neg): in-circuit verifier rejects wrong ppDigest"
    !(verC.check () (mkCycleNIFSPub { cycInp2 with ppDigest := wrongPP } U2.toCycleInstance)).isEmpty

  -- 5b. Tampered commT
  let badCommT := (proof2.commT.toJacobian.add Lurk.Vesta.Jacobian.generator).toAffine
  let tamperedTProof : Nova.Vesta.NIFSProof := ⟨badCommT⟩
  expect "Vesta NIFS (neg): tampered commT fails isSatRelaxed & disagrees with U2"
    (match Nova.Vesta.NIFS.verify ppDigest U1 u2 tamperedTProof with
     | .ok Ubad => Ubad != U2 && !Nova.Vesta.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Vesta NIFS (neg): in-circuit verifier rejects tampered commT"
    !(verC.check () (mkCycleNIFSPub { cycInp2 with commT := badCommT.toCurvePoint }
      U2.toCycleInstance)).isEmpty

  -- 5c. Tampered u2.commW
  let badCommW := (u2.commW.toJacobian.add Lurk.Vesta.Jacobian.generator).toAffine
  let tamperedW2 : Nova.Vesta.R1CSInstance := { u2 with commW := badCommW }
  expect "Vesta NIFS (neg): tampered u2.commW fails isSatRelaxed & disagrees with U2"
    (match Nova.Vesta.NIFS.verify ppDigest U1 tamperedW2 proof2 with
     | .ok Ubad => Ubad != U2 && !Nova.Vesta.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Vesta NIFS (neg): in-circuit verifier rejects tampered u2.commW"
    !(verC.check () (mkCycleNIFSPub (Nova.Vesta.toCycleNIFSInput ppDigest U1 tamperedW2 proof2.commT)
      U2.toCycleInstance)).isEmpty

  -- 5d. Tampered u2.x
  let tamperedX2 : Nova.Vesta.R1CSInstance := { u2 with x := #[u2.x[0]! + PallasFp.one, u2.x[1]!] }
  expect "Vesta NIFS (neg): tampered u2.x fails isSatRelaxed & disagrees with U2"
    (match Nova.Vesta.NIFS.verify ppDigest U1 tamperedX2 proof2 with
     | .ok Ubad => Ubad != U2 && !Nova.Vesta.isSatRelaxed shape ck Ubad W2
     | .error _ => false)
  expect "Vesta NIFS (neg): in-circuit verifier rejects tampered u2.x"
    !(verC.check () (mkCycleNIFSPub (Nova.Vesta.toCycleNIFSInput ppDigest U1 tamperedX2 proof2.commT)
      U2.toCycleInstance)).isEmpty

  -- 5e. Off-curve & non-canonical infinity points rejected by NIFS.verify
  let offCurve : Lurk.Vesta.Affine := ⟨VestaFp.one, VestaFp.one, false⟩
  let nonCanonInf : Lurk.Vesta.Affine := ⟨VestaFp.one, VestaFp.zero, true⟩
  expect "Vesta NIFS (neg): rejects off-curve commT"
    (isError (Nova.Vesta.NIFS.verify ppDigest U1 u2 ⟨offCurve⟩))
  expect "Vesta NIFS (neg): rejects non-canonical infinity commT"
    (isError (Nova.Vesta.NIFS.verify ppDigest U1 u2 ⟨nonCanonInf⟩))
  expect "Vesta NIFS (neg): rejects off-curve u2.commW"
    (isError (Nova.Vesta.NIFS.verify ppDigest U1 { u2 with commW := offCurve } proof2))
  expect "Vesta NIFS (neg): rejects non-canonical infinity u2.commW"
    (isError (Nova.Vesta.NIFS.verify ppDigest U1 { u2 with commW := nonCanonInf } proof2))
  expect "Vesta NIFS (neg): rejects off-curve U1.commW"
    (isError (Nova.Vesta.NIFS.verify ppDigest { U1 with commW := offCurve } u2 proof2))
  expect "Vesta NIFS (neg): rejects off-curve U1.commE"
    (isError (Nova.Vesta.NIFS.verify ppDigest { U1 with commE := offCurve } u2 proof2))

  -- 5f. Arity mismatch rejected
  expect "Vesta NIFS (neg): rejects public-input arity mismatch"
    (isError (Nova.Vesta.NIFS.verify ppDigest U1 { u2 with x := #[u2.x[0]!] } proof2))

  -- 5g. Cycle no-wrap bound on U1.u rejected
  expect "Vesta NIFS (neg): rejects U1.u at cycle no-wrap boundary (Pasta.p - 2^128)"
    (isError (Nova.Vesta.NIFS.verify ppDigest { U1 with u := PallasFp.ofNat (Pasta.p - 2 ^ 128) }
      u2 proof2))
  expect "Vesta NIFS (neg): rejects U1.u = Pasta.p - 1 (violates no-wrap)"
    (isError (Nova.Vesta.NIFS.verify ppDigest { U1 with u := PallasFp.ofNat (Pasta.p - 1) }
      u2 proof2))

  -- 5h. AUD-21: NIFS.proveChecked agrees with NIFS.prove and rejects undersized ck / mismatched lengths
  let smallCk : Lurk.Vesta.GeneratorParams :=
    { ck with gens := ck.gens.extract 0 (shape.minGenerators - 1), packedBases := ByteArray.empty }
  let badShape : R1CSShape PallasFp := ⟨{ shape.r1cs with b := shape.r1cs.b.pop }⟩
  let proveCheckedOk :=
    (match Nova.Vesta.NIFS.proveChecked ppDigest shape ck U1 W1 u2 w2 rT2 with
     | .ok res => res == (proof2, U2, W2)
     | .error _ => false) &&
    (match Nova.Vesta.NIFS.proveChecked ppDigest shape ck U0 W0 u1 w1 0 with
     | .ok res => res == (proof1, U1, W1)
     | .error _ => false) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest badShape ck U1 W1 u2 w2 rT2) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest shape smallCk U1 W1 u2 w2 rT2) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest shape smallCk U0 W0 u1 w1 0) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest shape ck U1 { W1 with W := W1.W.pop } u2 w2 rT2) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest shape ck U1 { W1 with E := W1.E.pop } u2 w2 rT2) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest shape ck U1 W1 u2 { w2 with W := w2.W.push 0 } rT2) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest shape ck { U1 with x := U1.x.pop } W1 u2 w2 rT2) &&
    isError (Nova.Vesta.NIFS.proveChecked ppDigest shape ck U1 W1 { u2 with x := u2.x.push 0 } w2 rT2)
  expect "AUD-21 Vesta NIFS.proveChecked: matches prove on valid inputs and rejects undersized ck / length mismatches"
    proveCheckedOk

/-- Run all native Nova NIFS tests on both Pallas and Vesta; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  runPallasTests failed
  runVestaTests failed
  failed.get

end Tests.NovaNIFS
