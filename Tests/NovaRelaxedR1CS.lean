module

public import Lurk.Nova.RelaxedR1CS
public import Lurk.Nova.Digest
public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bits

/-!
# Unit Tests for Native Relaxed R1CS (`Lurk/Nova/RelaxedR1CS.lean`)

Tests both sides of the Pallas/Vesta curve cycle:
- **Pallas side** (`Lurk.Nova.Pallas`): circuits over `VestaFp`, commitments on `Lurk.Pallas`
  (base field `PallasFp`), in-circuit cycle instances over `PallasFp`.
- **Vesta side** (`Lurk.Nova.Vesta`): circuits over `PallasFp`, commitments on `Lurk.Vesta`
  (base field `VestaFp`), in-circuit cycle instances over `VestaFp`.

Covers:
1. Default/trivial relaxed instance satisfiability (`isSatRelaxed`).
2. Real compiled circuit witnesses with `rW = 0` and non-zero `rW` (`isSat` & `fromR1CS`).
3. Cross-term `T` + `fold` satisfiability across `r = 0`, `r = 1`, 128-bit `r`, and full-field `r`,
   with both zero and non-zero blinding scalars `(rW, rE, rT)`.
4. Multi-fold chain (`default` + `u1` + `u2` + `u3` + `u4`) verifying non-zero error vector `E`
   and `isSatRelaxed` at every step.
5. Lossless `toCycleInstance` / `ofCycleInstance` round-trips and bit-for-bit agreement with
   `cycleNovaFold` (`Lurk/Gadgets/NovaFold.lean`).
6. Negative tests: tampered `commW`, `commE`, `rW`, `rE`, `W`, `E`, `x`, `u`, non-canonical
   infinity, wrong vector lengths, undersized `ck`, and malformed shape all rejected.
-/

public section

namespace Tests.NovaRelaxedR1CS

open Lurk
open Lurk.Nova

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

/-- A non-trivial 2-public-input step circuit over any `PrimeField F`:
given `x = pubInput 0`, `y = pubInput 1`, computes `t = x^3 + x + 5`, checks `isZero (x - 3)` to
select between `t` and `t + 17`, enforces `out == y`, and constrains an 8-bit helper wire so the
R1CS has rich `A`, `B`, `C` matrices (multiplications, constants, linear combinations, bits). -/
private def testCircuit {F : Type} [PrimeField F] : Circuit F Unit (Lin F) :=
  scope "novaTestStep" do
    let x : Lin F := pubInput 0
    let y : Lin F := pubInput 1
    let x2 ← mul x x
    let x3 ← mul x2 x
    let poly : Lin F := x3 + x + Lin.const ((5 : Nat) : F)
    let isThree ← isZero (x - Lin.const ((3 : Nat) : F))
    let chosen ← select isThree (poly + Lin.const ((17 : Nat) : F)) poly
    let _ ← toBits 8 (x + Lin.const (1 : F))
    assertEq chosen y "step output equals pub[1]"
    pure chosen

/-- Native evaluation of `testCircuit` for valid inputs (`x.toNat + 1 < 256`). -/
private def evalTestCircuit {F : Type} [PrimeField F] (x : F) : F :=
  let poly := x * x * x + x + ((5 : Nat) : F)
  if x == ((3 : Nat) : F) then poly + ((17 : Nat) : F) else poly

private def bitsOfNat {F : Type} [PrimeField F] (n : Nat) (k : Nat) : Vector F k :=
  Vector.ofFn fun i : Fin k => if n.testBit i.val then 1 else 0

/-! ## Pallas Side Tests (`VestaFp` circuits, `Lurk.Pallas` commitments, `PallasFp` verifier) -/

private def runPallasTests (expect : String → Bool → IO Unit) : IO Unit := do
  let compiled ← match (testCircuit (F := VestaFp)).compile 2 with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Pallas testCircuit compile failed: {e}")
  let shape := R1CSShape.ofCompiled compiled
  let ck := Lurk.Pallas.GeneratorParams.generate shape.minGenerators

  expect "Pallas: shape well-formed & non-trivial"
    (shape.isWellFormed && shape.numPub == 2 && shape.numAux > 0 && shape.numCons > 0 &&
     shape.minGenerators == max shape.numAux shape.numCons &&
     ck.gens.size == shape.minGenerators)

  -- 1. Default relaxed instance satisfies isSatRelaxed.
  let uDef := Nova.Pallas.RelaxedR1CSInstance.default shape.numPub
  let wDef := RelaxedR1CSWitness.default (F := VestaFp) shape
  expect "Pallas: default relaxed instance satisfies isSatRelaxed"
    (Nova.Pallas.isSatRelaxed shape ck uDef wDef)

  -- 2. Real compiled circuit witnesses with rW = 0 and non-zero rW satisfy isSat.
  let mkInst (xVal : Nat) (rW : VestaFp) :
      Nova.Pallas.R1CSInstance × R1CSWitness VestaFp :=
    let x0 := VestaFp.ofNat xVal
    let x1 := evalTestCircuit x0
    let pub := #[x0, x1]
    let wit := R1CSWitness.ofCompiled compiled () pub rW
    let inst := Nova.Pallas.commitWitness ck wit pub
    (inst, wit)

  let (u1, w1) := mkInst 7 VestaFp.zero
  let (u2, w2) := mkInst 3 (VestaFp.ofNat 0x123456789abcdef0123456789abcdef)
  let (u3, w3) := mkInst 42 (VestaFp.ofNat 0xfedcba98765432100123456789abcdef)
  let (u4, w4) := mkInst 199 (VestaFp.ofNat 0xdeadbeefcafebabe1122334455667788)

  expect "Pallas: assembleRelaxed matches R1CS.assemble for u = 1"
    (R1CSShape.assembleRelaxed w1.W 1 u1.x == R1CS.assemble w1.W u1.x)
  expect "Pallas: real witness (rW = 0) satisfies isSat"
    (Nova.Pallas.isSat shape ck u1 w1)
  expect "Pallas: real witness (rW ≠ 0) satisfies isSat"
    (Nova.Pallas.isSat shape ck u2 w2)
  expect "Pallas: lifted fromR1CS satisfies isSatRelaxed"
    (Nova.Pallas.isSatRelaxed shape ck
      (Nova.Pallas.RelaxedR1CSInstance.fromR1CS u2)
      (RelaxedR1CSWitness.fromR1CS shape w2))

  -- 3. Cross-term T + fold satisfies isSatRelaxed for r = 0, r = 1, 128-bit r, full-field r,
  --    with zero and non-zero blinding scalars (rW, rE, rT).
  let U0 := Nova.Pallas.RelaxedR1CSInstance.fromR1CS u1
  let W0 := RelaxedR1CSWitness.fromR1CS shape w1
  let z1 := R1CSShape.assembleRelaxed W0.W U0.u U0.x
  let z2 := R1CSShape.assemble w2.W u2.x
  expect "Pallas: computeCrossTerm equals computeCrossTermGeneral with u2 = 1"
    (computeCrossTerm shape U0.u z1 z2 == computeCrossTermGeneral shape U0.u 1 z1 z2)

  let challenges : Array (String × VestaFp × VestaFp) := #[
    ("r=0, rT=0", VestaFp.zero, VestaFp.zero),
    ("r=1, rT=0", VestaFp.one, VestaFp.zero),
    ("r=128b, rT=0", VestaFp.ofNat 0x9e3779b97f4a7c15a5a5a5a55a5a5a5a, VestaFp.zero),
    ("r=128b, rT≠0", VestaFp.ofNat 0x0123456789abcdef1122334455667788,
      VestaFp.ofNat 0x8877665544332211fedcba9876543210),
    ("r=full, rT≠0", VestaFp.neg (VestaFp.ofNat 13),
      VestaFp.neg (VestaFp.ofNat 29))
  ]
  let mut singleFoldsOk := true
  for (_, r, rT) in challenges do
    let (T, commT) := Nova.Pallas.commitT shape ck U0 W0 u2 w2 rT
    let Uf := U0.fold u2 commT r
    let Wf := W0.fold w2 T rT r
    if !Nova.Pallas.isSatRelaxed shape ck Uf Wf then
      singleFoldsOk := false
  expect "Pallas: cross-term + fold satisfies isSatRelaxed across r ∈ {0,1,128b,full} & rT"
    singleFoldsOk

  -- 4. Multi-fold chain: default + u1 + u2 + u3 + u4 with non-zero blinding scalars.
  let steps : Array (Nova.Pallas.R1CSInstance × R1CSWitness VestaFp × VestaFp × VestaFp) := #[
    (u1, w1, VestaFp.ofNat 0x11112222333344445555666677778888, VestaFp.ofNat 0xaaa1),
    (u2, w2, VestaFp.ofNat 0x9999aaaabbbbccccddddeeeeffff0001, VestaFp.ofNat 0xbbb2),
    (u3, w3, VestaFp.ofNat 0x13579bdf2468ace013579bdf2468ace0, VestaFp.ofNat 0xccc3),
    (u4, w4, VestaFp.ofNat 0xf0e1d2c3b4a5968778695a4b3c2d1e0f, VestaFp.ofNat 0xddd4)
  ]
  let mut curU := uDef
  let mut curW := wDef
  let mut chainOk := true
  for (ui, wi, r, rT) in steps do
    let (T, commT) := Nova.Pallas.commitT shape ck curU curW ui wi rT
    curU := curU.fold ui commT r
    curW := curW.fold wi T rT r
    if !Nova.Pallas.isSatRelaxed shape ck curU curW then
      chainOk := false
  let hasNonZeroE := curW.E.any (· != VestaFp.zero)
  expect "Pallas: multi-fold chain (default + u1 + u2 + u3 + u4) satisfies isSatRelaxed"
    (chainOk && hasNonZeroE && curU.u != VestaFp.zero && curW.rW != VestaFp.zero &&
     curW.rE != VestaFp.zero)

  -- 5. Cycle instance conversion round-trips & agreement with cycleNovaFold (over PallasFp, mod q).
  let defRoundTrip := Nova.Pallas.RelaxedR1CSInstance.ofCycleInstance uDef.toCycleInstance == uDef
  let u2RoundTrip := Nova.Pallas.R1CSInstance.ofCycleInstance u2.toCycleInstance == u2
  let curURoundTrip := Nova.Pallas.RelaxedR1CSInstance.ofCycleInstance curU.toCycleInstance == curU
  -- Check exact limb correspondence with VestaFp.toLimbs4 for a large 254-bit scalar.
  let bigX := VestaFp.neg (VestaFp.ofNat 77)
  let bigInst : Nova.Pallas.R1CSInstance := ⟨u2.commW, #[bigX, VestaFp.ofNat 12345]⟩
  let bigCycle := bigInst.toCycleInstance
  let bigL4 := bigX.toLimbs4
  let limbsMatch :=
    bigCycle.x[0].limbs[0] == PallasFp.ofNat bigL4.l0.toNat &&
    bigCycle.x[0].limbs[1] == PallasFp.ofNat bigL4.l1.toNat &&
    bigCycle.x[0].limbs[2] == PallasFp.ofNat bigL4.l2.toNat &&
    bigCycle.x[0].limbs[3] == PallasFp.ofNat bigL4.l3.toNat &&
    Nova.Pallas.R1CSInstance.ofCycleInstance bigCycle == bigInst
  expect "Pallas: toCycleInstance / ofCycleInstance lossless round-trip & limb layout"
    (defRoundTrip && u2RoundTrip && curURoundTrip && limbsMatch)

  -- Cross-check native fold vs Lurk.cycleNovaFold (128-bit challenge, modulus Pasta.q in PallasFp).
  let rNat128 : Nat := 0x7a6b5c4d3e2f10988901f2e3d4c5b6a7
  let rVesta := VestaFp.ofNat rNat128
  let rPallas := PallasFp.ofNat rNat128
  let rBits : Vector PallasFp 128 := bitsOfNat rNat128 128
  let rLimbs : Limbs 4 PallasFp := natToLimbs 4 64 rNat128
  let qModLimbs : Limbs 4 PallasFp := natToLimbs 4 64 Pasta.q
  let (_, commTCheck) := Nova.Pallas.commitT shape ck curU curW u3 w3 (VestaFp.ofNat 999)
  let foldedNative := curU.fold u3 commTCheck rVesta
  let foldedCycle := cycleNovaFold 64 qModLimbs
    ⟨curU.toCycleInstance, u3.toCycleInstance, commTCheck.toCurvePoint, rPallas, rBits, rLimbs⟩
  expect "Pallas: RelaxedR1CSInstance.fold matches cycleNovaFold bit-for-bit"
    (foldedNative.toCycleInstance == foldedCycle)

  -- 6. Negative tests (every tampered field / length / parameter must be rejected).
  let bumpPt (p : Lurk.Pallas.Affine) : Lurk.Pallas.Affine :=
    (p.toJacobian.add Lurk.Pallas.Jacobian.generator).toAffine
  let badInf : Lurk.Pallas.Affine := ⟨PallasFp.one, PallasFp.ofNat 2, true⟩

  expect "Pallas neg: isSat rejects wrong commW"
    (!Nova.Pallas.isSat shape ck { u2 with commW := bumpPt u2.commW } w2)
  expect "Pallas neg: isSat rejects non-canonical infinity commW"
    (!Nova.Pallas.isSat shape ck { u2 with commW := badInf } w2)
  expect "Pallas neg: isSat rejects wrong rW"
    (!Nova.Pallas.isSat shape ck u2 { w2 with rW := w2.rW + VestaFp.one })
  expect "Pallas neg: isSat rejects wrong W"
    (!Nova.Pallas.isSat shape ck u2 { w2 with W := w2.W.set! 0 (w2.W[0]! + VestaFp.one) })
  expect "Pallas neg: isSat rejects wrong W length"
    (!Nova.Pallas.isSat shape ck u2 { w2 with W := w2.W.push VestaFp.zero })
  expect "Pallas neg: isSat rejects wrong x"
    (!Nova.Pallas.isSat shape ck { u2 with x := u2.x.set! 1 (u2.x[1]! + VestaFp.one) } w2)
  expect "Pallas neg: isSat rejects wrong x length"
    (!Nova.Pallas.isSat shape ck { u2 with x := u2.x.push VestaFp.zero } w2)
  expect "Pallas neg: isSat rejects undersized ck"
    (!Nova.Pallas.isSat shape { ck with gens := ck.gens.extract 0 (shape.numAux - 1) } u2 w2)

  expect "Pallas neg: isSatRelaxed rejects wrong commW"
    (!Nova.Pallas.isSatRelaxed shape ck { curU with commW := bumpPt curU.commW } curW)
  expect "Pallas neg: isSatRelaxed rejects wrong commE"
    (!Nova.Pallas.isSatRelaxed shape ck { curU with commE := bumpPt curU.commE } curW)
  expect "Pallas neg: isSatRelaxed rejects non-canonical infinity commE"
    (!Nova.Pallas.isSatRelaxed shape ck { curU with commE := badInf } curW)
  expect "Pallas neg: isSatRelaxed rejects wrong rW"
    (!Nova.Pallas.isSatRelaxed shape ck curU { curW with rW := curW.rW + VestaFp.one })
  expect "Pallas neg: isSatRelaxed rejects wrong rE"
    (!Nova.Pallas.isSatRelaxed shape ck curU { curW with rE := curW.rE + VestaFp.one })
  expect "Pallas neg: isSatRelaxed rejects wrong W"
    (!Nova.Pallas.isSatRelaxed shape ck curU
      { curW with W := curW.W.set! 0 (curW.W[0]! + VestaFp.one) })
  expect "Pallas neg: isSatRelaxed rejects wrong E"
    (!Nova.Pallas.isSatRelaxed shape ck curU
      { curW with E := curW.E.set! 0 (curW.E[0]! + VestaFp.one) })
  expect "Pallas neg: isSatRelaxed rejects wrong E length"
    (!Nova.Pallas.isSatRelaxed shape ck curU { curW with E := curW.E.pop })
  expect "Pallas neg: isSatRelaxed rejects wrong x"
    (!Nova.Pallas.isSatRelaxed shape ck
      { curU with x := curU.x.set! 0 (curU.x[0]! + VestaFp.one) } curW)
  expect "Pallas neg: isSatRelaxed rejects wrong u"
    (!Nova.Pallas.isSatRelaxed shape ck { curU with u := curU.u + VestaFp.one } curW)
  expect "Pallas neg: isSatRelaxed rejects undersized ck"
    (!Nova.Pallas.isSatRelaxed shape
      (ck.withGens (ck.gens.extract 0 (shape.minGenerators - 1))) curU curW)
  let badShape : R1CSShape VestaFp := ⟨{ shape.r1cs with b := shape.r1cs.b.pop }⟩
  expect "Pallas neg: isSatRelaxed rejects malformed shape"
    (!Nova.Pallas.isSatRelaxed badShape ck curU curW)
  let oobRowP : Row VestaFp := #[(shape.numVars, VestaFp.one)]
  let badColA : R1CSShape VestaFp := ⟨{ shape.r1cs with a := shape.r1cs.a.set! 0 oobRowP }⟩
  let badColB : R1CSShape VestaFp := ⟨{ shape.r1cs with b := shape.r1cs.b.set! 0 oobRowP }⟩
  let badColC : R1CSShape VestaFp := ⟨{ shape.r1cs with c := shape.r1cs.c.set! 0 oobRowP }⟩
  expect "AUD-25 Pallas: isWellFormed rejects out-of-range column indices in A, B, and C"
    (!badColA.isWellFormed && !badColB.isWellFormed && !badColC.isWellFormed &&
     !Nova.Pallas.isSat badColA ck u2 w2 && !Nova.Pallas.isSatRelaxed badColC ck curU curW)
  -- AUD-30: isWellFormed rejects dimension counters ≥ 2^64 (preventing .toUInt64 aliasing in Digest)
  let u64Lim : Nat := UInt64.size
  let badPub64P : R1CSShape VestaFp := ⟨{ shape.r1cs with numPub := u64Lim }⟩
  let badAux64P : R1CSShape VestaFp := ⟨{ shape.r1cs with numAux := u64Lim }⟩
  let badVarsBoundaryP : R1CSShape VestaFp :=
    ⟨{ shape.r1cs with numAux := u64Lim - 1, numPub := 0 }⟩
  let badVarsSplitP : R1CSShape VestaFp :=
    ⟨{ shape.r1cs with numAux := u64Lim / 2, numPub := u64Lim / 2 }⟩
  let badAliasColP : R1CSShape VestaFp :=
    ⟨{ shape.r1cs with numAux := u64Lim, a := shape.r1cs.a.set! 0 #[(u64Lim, VestaFp.one)] }⟩
  expect "AUD-30 Pallas: isWellFormed rejects numPub/numAux/numVars ≥ 2^64 & UInt64-aliased columns"
    (!badPub64P.isWellFormed && !badAux64P.isWellFormed &&
     !badVarsBoundaryP.isWellFormed && !badVarsSplitP.isWellFormed &&
     !badAliasColP.isWellFormed)

  -- 7. AUD-21: checked commitment, cross-term, and witness/instance folding guards
  let isErr {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  let isOkEq {α : Type} [BEq α] (expected : α) : Except String α → Bool
    | .ok v => v == expected
    | .error _ => false
  let smallCkW : Lurk.Pallas.GeneratorParams :=
    ck.withGens (ck.gens.extract 0 (shape.numAux - 1))
  let smallCkE : Lurk.Pallas.GeneratorParams :=
    ck.withGens (ck.gens.extract 0 (shape.numCons - 1))
  let (tCur, commTCur) := Nova.Pallas.commitT shape ck curU curW u3 w3 (VestaFp.ofNat 55)
  let pAud21Ok :=
    isOkEq #[VestaFp.ofNat 42, VestaFp.ofNat 53]
      (vecAddScaledChecked #[VestaFp.ofNat 2, VestaFp.ofNat 3] #[VestaFp.ofNat 4, VestaFp.ofNat 5]
        (VestaFp.ofNat 10)) &&
    isErr (vecAddScaledChecked #[VestaFp.one] #[VestaFp.one, VestaFp.one] VestaFp.one) &&
    isOkEq u2 (Nova.Pallas.commitWitnessChecked ck w2 u2.x) &&
    isErr (Nova.Pallas.commitWitnessChecked smallCkW w2 u2.x) &&
    isOkEq curU (Nova.Pallas.commitRelaxedWitnessChecked ck curW curU.u curU.x) &&
    isErr (Nova.Pallas.commitRelaxedWitnessChecked smallCkW curW curU.u curU.x) &&
    isErr (Nova.Pallas.commitRelaxedWitnessChecked smallCkE curW curU.u curU.x) &&
    isOkEq (tCur, commTCur) (Nova.Pallas.commitTChecked shape ck curU curW u3 w3 (VestaFp.ofNat 55)) &&
    -- Undersized ck rejected on BOTH recursive path and zero-U1 base-case fast path
    isErr (Nova.Pallas.commitTChecked shape smallCkE curU curW u3 w3 0) &&
    isErr (Nova.Pallas.commitTChecked shape smallCkE uDef wDef u1 w1 0) &&
    isErr (Nova.Pallas.commitTChecked badShape ck curU curW u3 w3 0) &&
    isErr (Nova.Pallas.commitTChecked shape ck curU { curW with W := curW.W.pop } u3 w3 0) &&
    isErr (Nova.Pallas.commitTChecked shape ck curU curW u3 { w3 with W := w3.W.push 0 } 0) &&
    isErr (Nova.Pallas.commitTChecked shape ck { curU with x := curU.x.pop } curW u3 w3 0) &&
    isErr (Nova.Pallas.commitTChecked shape ck curU curW { u3 with x := u3.x.push 0 } w3 0) &&
    isOkEq (curW.fold w3 tCur (VestaFp.ofNat 55) rVesta)
      (curW.foldChecked w3 tCur (VestaFp.ofNat 55) rVesta) &&
    isErr (curW.foldChecked { w3 with W := w3.W.pop } tCur 0 rVesta) &&
    isErr (curW.foldChecked w3 tCur.pop 0 rVesta) &&
    isOkEq (curU.fold u3 commTCur rVesta) (curU.foldChecked u3 commTCur rVesta) &&
    isErr (curU.foldChecked { u3 with x := u3.x.pop } commTCur rVesta)
  expect "AUD-21 Pallas: checked commitWitness/commitRelaxedWitness/commitT/fold/vecAddScaled reject truncation & length mismatches"
    pAud21Ok

/-! ## Vesta Side Tests (`PallasFp` circuits, `Lurk.Vesta` commitments, `VestaFp` verifier) -/

private def runVestaTests (expect : String → Bool → IO Unit) : IO Unit := do
  let compiled ← match (testCircuit (F := PallasFp)).compile 2 with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Vesta testCircuit compile failed: {e}")
  let shape := R1CSShape.ofCompiled compiled
  let ck := Lurk.Vesta.GeneratorParams.generate shape.minGenerators

  expect "Vesta: shape well-formed & non-trivial"
    (shape.isWellFormed && shape.numPub == 2 && shape.numAux > 0 && shape.numCons > 0 &&
     shape.minGenerators == max shape.numAux shape.numCons &&
     ck.gens.size == shape.minGenerators)

  -- 1. Default relaxed instance satisfies isSatRelaxed.
  let uDef := Nova.Vesta.RelaxedR1CSInstance.default shape.numPub
  let wDef := RelaxedR1CSWitness.default (F := PallasFp) shape
  expect "Vesta: default relaxed instance satisfies isSatRelaxed"
    (Nova.Vesta.isSatRelaxed shape ck uDef wDef)

  -- 2. Real compiled circuit witnesses with rW = 0 and non-zero rW satisfy isSat.
  let mkInst (xVal : Nat) (rW : PallasFp) :
      Nova.Vesta.R1CSInstance × R1CSWitness PallasFp :=
    let x0 := PallasFp.ofNat xVal
    let x1 := evalTestCircuit x0
    let pub := #[x0, x1]
    let wit := R1CSWitness.ofCompiled compiled () pub rW
    let inst := Nova.Vesta.commitWitness ck wit pub
    (inst, wit)

  let (u1, w1) := mkInst 5 PallasFp.zero
  let (u2, w2) := mkInst 3 (PallasFp.ofNat 0xabcdef0123456789abcdef0123456789)
  let (u3, w3) := mkInst 17 (PallasFp.ofNat 0x0102030405060708090a0b0c0d0e0f10)
  let (u4, w4) := mkInst 250 (PallasFp.ofNat 0xf1e2d3c4b5a69788796a5b4c3d2e1f00)

  expect "Vesta: assembleRelaxed matches R1CS.assemble for u = 1"
    (R1CSShape.assembleRelaxed w1.W 1 u1.x == R1CS.assemble w1.W u1.x)
  expect "Vesta: real witness (rW = 0) satisfies isSat"
    (Nova.Vesta.isSat shape ck u1 w1)
  expect "Vesta: real witness (rW ≠ 0) satisfies isSat"
    (Nova.Vesta.isSat shape ck u2 w2)
  expect "Vesta: lifted fromR1CS satisfies isSatRelaxed"
    (Nova.Vesta.isSatRelaxed shape ck
      (Nova.Vesta.RelaxedR1CSInstance.fromR1CS u2)
      (RelaxedR1CSWitness.fromR1CS shape w2))

  -- 3. Cross-term T + fold satisfies isSatRelaxed across challenges & blinding scalars.
  let U0 := Nova.Vesta.RelaxedR1CSInstance.fromR1CS u1
  let W0 := RelaxedR1CSWitness.fromR1CS shape w1
  let z1 := R1CSShape.assembleRelaxed W0.W U0.u U0.x
  let z2 := R1CSShape.assemble w2.W u2.x
  expect "Vesta: computeCrossTerm equals computeCrossTermGeneral with u2 = 1"
    (computeCrossTerm shape U0.u z1 z2 == computeCrossTermGeneral shape U0.u 1 z1 z2)

  let challenges : Array (String × PallasFp × PallasFp) := #[
    ("r=0, rT=0", PallasFp.zero, PallasFp.zero),
    ("r=1, rT=0", PallasFp.one, PallasFp.zero),
    ("r=128b, rT=0", PallasFp.ofNat 0xdeadbeef0123456789abcdefcafebabe, PallasFp.zero),
    ("r=128b, rT≠0", PallasFp.ofNat 0x31415926535897932384626433832795,
      PallasFp.ofNat 0x27182818284590452353602874713526),
    ("r=full, rT≠0", PallasFp.neg (PallasFp.ofNat 19),
      PallasFp.neg (PallasFp.ofNat 37))
  ]
  let mut singleFoldsOk := true
  for (_, r, rT) in challenges do
    let (T, commT) := Nova.Vesta.commitT shape ck U0 W0 u2 w2 rT
    let Uf := U0.fold u2 commT r
    let Wf := W0.fold w2 T rT r
    if !Nova.Vesta.isSatRelaxed shape ck Uf Wf then
      singleFoldsOk := false
  expect "Vesta: cross-term + fold satisfies isSatRelaxed across r ∈ {0,1,128b,full} & rT"
    singleFoldsOk

  -- 4. Multi-fold chain: default + u1 + u2 + u3 + u4 with non-zero blinding scalars.
  let steps : Array (Nova.Vesta.R1CSInstance × R1CSWitness PallasFp × PallasFp × PallasFp) := #[
    (u1, w1, PallasFp.ofNat 0x22223333444455556666777788889999, PallasFp.ofNat 0x111a),
    (u2, w2, PallasFp.ofNat 0xaaaa1111bbbb2222cccc3333dddd4444, PallasFp.ofNat 0x222b),
    (u3, w3, PallasFp.ofNat 0x2468ace013579bdf2468ace013579bdf, PallasFp.ofNat 0x333c),
    (u4, w4, PallasFp.ofNat 0x0f1e2d3c4b5a69788796a5b4c3d2e1f0, PallasFp.ofNat 0x444d)
  ]
  let mut curU := uDef
  let mut curW := wDef
  let mut chainOk := true
  for (ui, wi, r, rT) in steps do
    let (T, commT) := Nova.Vesta.commitT shape ck curU curW ui wi rT
    curU := curU.fold ui commT r
    curW := curW.fold wi T rT r
    if !Nova.Vesta.isSatRelaxed shape ck curU curW then
      chainOk := false
  let hasNonZeroE := curW.E.any (· != PallasFp.zero)
  expect "Vesta: multi-fold chain (default + u1 + u2 + u3 + u4) satisfies isSatRelaxed"
    (chainOk && hasNonZeroE && curU.u != PallasFp.zero && curW.rW != PallasFp.zero &&
     curW.rE != PallasFp.zero)

  -- 5. Cycle instance conversion round-trips & agreement with cycleNovaFold (over VestaFp, mod p).
  let defRoundTrip := Nova.Vesta.RelaxedR1CSInstance.ofCycleInstance uDef.toCycleInstance == uDef
  let u2RoundTrip := Nova.Vesta.R1CSInstance.ofCycleInstance u2.toCycleInstance == u2
  let curURoundTrip := Nova.Vesta.RelaxedR1CSInstance.ofCycleInstance curU.toCycleInstance == curU
  let bigX := PallasFp.neg (PallasFp.ofNat 91)
  let bigInst : Nova.Vesta.R1CSInstance := ⟨u2.commW, #[bigX, PallasFp.ofNat 67890]⟩
  let bigCycle := bigInst.toCycleInstance
  let bigL4 := bigX.toLimbs4
  let limbsMatch :=
    bigCycle.x[0].limbs[0] == VestaFp.ofNat bigL4.l0.toNat &&
    bigCycle.x[0].limbs[1] == VestaFp.ofNat bigL4.l1.toNat &&
    bigCycle.x[0].limbs[2] == VestaFp.ofNat bigL4.l2.toNat &&
    bigCycle.x[0].limbs[3] == VestaFp.ofNat bigL4.l3.toNat &&
    Nova.Vesta.R1CSInstance.ofCycleInstance bigCycle == bigInst
  expect "Vesta: toCycleInstance / ofCycleInstance lossless round-trip & limb layout"
    (defRoundTrip && u2RoundTrip && curURoundTrip && limbsMatch)

  -- Cross-check native fold vs Lurk.cycleNovaFold (128-bit challenge, modulus Pasta.p in VestaFp).
  let rNat128 : Nat := 0x6b5c4d3e2f10987a901f2e3d4c5b6a78
  let rPallas := PallasFp.ofNat rNat128
  let rVesta := VestaFp.ofNat rNat128
  let rBits : Vector VestaFp 128 := bitsOfNat rNat128 128
  let rLimbs : Limbs 4 VestaFp := natToLimbs 4 64 rNat128
  let pModLimbs : Limbs 4 VestaFp := natToLimbs 4 64 Pasta.p
  let (_, commTCheck) := Nova.Vesta.commitT shape ck curU curW u3 w3 (PallasFp.ofNat 777)
  let foldedNative := curU.fold u3 commTCheck rPallas
  let foldedCycle := cycleNovaFold 64 pModLimbs
    ⟨curU.toCycleInstance, u3.toCycleInstance, commTCheck.toCurvePoint, rVesta, rBits, rLimbs⟩
  expect "Vesta: RelaxedR1CSInstance.fold matches cycleNovaFold bit-for-bit"
    (foldedNative.toCycleInstance == foldedCycle)

  -- 6. Negative tests.
  let bumpPt (p : Lurk.Vesta.Affine) : Lurk.Vesta.Affine :=
    (p.toJacobian.add Lurk.Vesta.Jacobian.generator).toAffine
  let badInf : Lurk.Vesta.Affine := ⟨VestaFp.one, VestaFp.ofNat 2, true⟩

  expect "Vesta neg: isSat rejects wrong commW"
    (!Nova.Vesta.isSat shape ck { u2 with commW := bumpPt u2.commW } w2)
  expect "Vesta neg: isSat rejects non-canonical infinity commW"
    (!Nova.Vesta.isSat shape ck { u2 with commW := badInf } w2)
  expect "Vesta neg: isSat rejects wrong rW"
    (!Nova.Vesta.isSat shape ck u2 { w2 with rW := w2.rW + PallasFp.one })
  expect "Vesta neg: isSat rejects wrong W"
    (!Nova.Vesta.isSat shape ck u2 { w2 with W := w2.W.set! 0 (w2.W[0]! + PallasFp.one) })
  expect "Vesta neg: isSat rejects wrong W length"
    (!Nova.Vesta.isSat shape ck u2 { w2 with W := w2.W.push PallasFp.zero })
  expect "Vesta neg: isSat rejects wrong x"
    (!Nova.Vesta.isSat shape ck { u2 with x := u2.x.set! 1 (u2.x[1]! + PallasFp.one) } w2)
  expect "Vesta neg: isSat rejects wrong x length"
    (!Nova.Vesta.isSat shape ck { u2 with x := u2.x.push PallasFp.zero } w2)
  expect "Vesta neg: isSat rejects undersized ck"
    (!Nova.Vesta.isSat shape { ck with gens := ck.gens.extract 0 (shape.numAux - 1) } u2 w2)

  expect "Vesta neg: isSatRelaxed rejects wrong commW"
    (!Nova.Vesta.isSatRelaxed shape ck { curU with commW := bumpPt curU.commW } curW)
  expect "Vesta neg: isSatRelaxed rejects wrong commE"
    (!Nova.Vesta.isSatRelaxed shape ck { curU with commE := bumpPt curU.commE } curW)
  expect "Vesta neg: isSatRelaxed rejects non-canonical infinity commE"
    (!Nova.Vesta.isSatRelaxed shape ck { curU with commE := badInf } curW)
  expect "Vesta neg: isSatRelaxed rejects wrong rW"
    (!Nova.Vesta.isSatRelaxed shape ck curU { curW with rW := curW.rW + PallasFp.one })
  expect "Vesta neg: isSatRelaxed rejects wrong rE"
    (!Nova.Vesta.isSatRelaxed shape ck curU { curW with rE := curW.rE + PallasFp.one })
  expect "Vesta neg: isSatRelaxed rejects wrong W"
    (!Nova.Vesta.isSatRelaxed shape ck curU
      { curW with W := curW.W.set! 0 (curW.W[0]! + PallasFp.one) })
  expect "Vesta neg: isSatRelaxed rejects wrong E"
    (!Nova.Vesta.isSatRelaxed shape ck curU
      { curW with E := curW.E.set! 0 (curW.E[0]! + PallasFp.one) })
  expect "Vesta neg: isSatRelaxed rejects wrong E length"
    (!Nova.Vesta.isSatRelaxed shape ck curU { curW with E := curW.E.pop })
  expect "Vesta neg: isSatRelaxed rejects wrong x"
    (!Nova.Vesta.isSatRelaxed shape ck
      { curU with x := curU.x.set! 0 (curU.x[0]! + PallasFp.one) } curW)
  expect "Vesta neg: isSatRelaxed rejects wrong u"
    (!Nova.Vesta.isSatRelaxed shape ck { curU with u := curU.u + PallasFp.one } curW)
  expect "Vesta neg: isSatRelaxed rejects undersized ck"
    (!Nova.Vesta.isSatRelaxed shape
      (ck.withGens (ck.gens.extract 0 (shape.minGenerators - 1))) curU curW)
  let badShape : R1CSShape PallasFp := ⟨{ shape.r1cs with b := shape.r1cs.b.pop }⟩
  expect "Vesta neg: isSatRelaxed rejects malformed shape"
    (!Nova.Vesta.isSatRelaxed badShape ck curU curW)
  let oobRowV : Row PallasFp := #[(shape.numVars, PallasFp.one)]
  let badColA : R1CSShape PallasFp := ⟨{ shape.r1cs with a := shape.r1cs.a.set! 0 oobRowV }⟩
  let badColB : R1CSShape PallasFp := ⟨{ shape.r1cs with b := shape.r1cs.b.set! 0 oobRowV }⟩
  let badColC : R1CSShape PallasFp := ⟨{ shape.r1cs with c := shape.r1cs.c.set! 0 oobRowV }⟩
  expect "AUD-25 Vesta: isWellFormed rejects out-of-range column indices in A, B, and C"
    (!badColA.isWellFormed && !badColB.isWellFormed && !badColC.isWellFormed &&
     !Nova.Vesta.isSat badColA ck u2 w2 && !Nova.Vesta.isSatRelaxed badColC ck curU curW)
  -- AUD-30: isWellFormed rejects dimension counters ≥ 2^64 (preventing .toUInt64 aliasing in Digest)
  let u64Lim : Nat := UInt64.size
  let badPub64V : R1CSShape PallasFp := ⟨{ shape.r1cs with numPub := u64Lim }⟩
  let badAux64V : R1CSShape PallasFp := ⟨{ shape.r1cs with numAux := u64Lim }⟩
  let badVarsBoundaryV : R1CSShape PallasFp :=
    ⟨{ shape.r1cs with numAux := u64Lim - 1, numPub := 0 }⟩
  let badVarsSplitV : R1CSShape PallasFp :=
    ⟨{ shape.r1cs with numAux := u64Lim / 2, numPub := u64Lim / 2 }⟩
  let badAliasColV : R1CSShape PallasFp :=
    ⟨{ shape.r1cs with numAux := u64Lim, a := shape.r1cs.a.set! 0 #[(u64Lim, PallasFp.one)] }⟩
  expect "AUD-30 Vesta: isWellFormed rejects numPub/numAux/numVars ≥ 2^64 & UInt64-aliased columns"
    (!badPub64V.isWellFormed && !badAux64V.isWellFormed &&
     !badVarsBoundaryV.isWellFormed && !badVarsSplitV.isWellFormed &&
     !badAliasColV.isWellFormed)

  -- 7. AUD-21: checked commitment, cross-term, and witness/instance folding guards
  let isErr {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  let isOkEq {α : Type} [BEq α] (expected : α) : Except String α → Bool
    | .ok v => v == expected
    | .error _ => false
  let smallCkW : Lurk.Vesta.GeneratorParams :=
    ck.withGens (ck.gens.extract 0 (shape.numAux - 1))
  let smallCkE : Lurk.Vesta.GeneratorParams :=
    ck.withGens (ck.gens.extract 0 (shape.numCons - 1))
  let (tCur, commTCur) := Nova.Vesta.commitT shape ck curU curW u3 w3 (PallasFp.ofNat 55)
  let vAud21Ok :=
    isOkEq #[PallasFp.ofNat 42, PallasFp.ofNat 53]
      (vecAddScaledChecked #[PallasFp.ofNat 2, PallasFp.ofNat 3] #[PallasFp.ofNat 4, PallasFp.ofNat 5]
        (PallasFp.ofNat 10)) &&
    isErr (vecAddScaledChecked #[PallasFp.one] #[PallasFp.one, PallasFp.one] PallasFp.one) &&
    isOkEq u2 (Nova.Vesta.commitWitnessChecked ck w2 u2.x) &&
    isErr (Nova.Vesta.commitWitnessChecked smallCkW w2 u2.x) &&
    isOkEq curU (Nova.Vesta.commitRelaxedWitnessChecked ck curW curU.u curU.x) &&
    isErr (Nova.Vesta.commitRelaxedWitnessChecked smallCkW curW curU.u curU.x) &&
    isErr (Nova.Vesta.commitRelaxedWitnessChecked smallCkE curW curU.u curU.x) &&
    isOkEq (tCur, commTCur) (Nova.Vesta.commitTChecked shape ck curU curW u3 w3 (PallasFp.ofNat 55)) &&
    -- Undersized ck rejected on BOTH recursive path and zero-U1 base-case fast path
    isErr (Nova.Vesta.commitTChecked shape smallCkE curU curW u3 w3 0) &&
    isErr (Nova.Vesta.commitTChecked shape smallCkE uDef wDef u1 w1 0) &&
    isErr (Nova.Vesta.commitTChecked badShape ck curU curW u3 w3 0) &&
    isErr (Nova.Vesta.commitTChecked shape ck curU { curW with W := curW.W.pop } u3 w3 0) &&
    isErr (Nova.Vesta.commitTChecked shape ck curU curW u3 { w3 with W := w3.W.push 0 } 0) &&
    isErr (Nova.Vesta.commitTChecked shape ck { curU with x := curU.x.pop } curW u3 w3 0) &&
    isErr (Nova.Vesta.commitTChecked shape ck curU curW { u3 with x := u3.x.push 0 } w3 0) &&
    isOkEq (curW.fold w3 tCur (PallasFp.ofNat 55) rPallas)
      (curW.foldChecked w3 tCur (PallasFp.ofNat 55) rPallas) &&
    isErr (curW.foldChecked { w3 with W := w3.W.pop } tCur 0 rPallas) &&
    isErr (curW.foldChecked w3 tCur.pop 0 rPallas) &&
    isOkEq (curU.fold u3 commTCur rPallas) (curU.foldChecked u3 commTCur rPallas) &&
    isErr (curU.foldChecked { u3 with x := u3.x.pop } commTCur rPallas)
  expect "AUD-21 Vesta: checked commitWitness/commitRelaxedWitness/commitT/fold/vecAddScaled reject truncation & length mismatches"
    vAud21Ok

private def perturbMatrixCoeff {F : Type} [PrimeField F] (m : Array (Row F)) : Array (Row F) := Id.run do
  for i in [:m.size] do
    let row := m[i]!
    if row.size > 0 then
      let (col, coeff) := row[0]!
      return m.set! i (row.set! 0 (col, coeff + 1))
  return m

private def perturbMatrixCol {F : Type} [PrimeField F] (m : Array (Row F)) : Array (Row F) := Id.run do
  for i in [:m.size] do
    let row := m[i]!
    if row.size > 0 then
      let (col, coeff) := row[0]!
      return m.set! i (row.set! 0 (col + 1, coeff))
  return m

/-- Larger circuit (~250 constraints) for verifying `computePPDigest` performance. -/
private def mediumCircuit {F : Type} [PrimeField F] : Circuit F Unit (Lin F) :=
  scope "mediumDigestTest" do
    let mut cur : Lin F := pubInput 0
    for _ in [:250] do
      let sq ← mul cur cur
      cur := sq + pubInput 1 + Lin.const (1 : F)
    pure cur

private def runDigestTests (expect : String → Bool → IO Unit) : IO Unit := do
  -- 1. FIPS 180-4 SHA-256 Known-Answer Tests (NIST standard vectors + streaming chunked parity).
  let katEmpty :=
    Sha256.toHex (Sha256.hashString "") ==
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  let katAbc :=
    Sha256.toHex (Sha256.hashString "abc") ==
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  let kat448 :=
    Sha256.toHex (Sha256.hashString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  let kat896 :=
    Sha256.toHex (Sha256.hashString
      "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") ==
      "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
  let millionA := ByteArray.mk (Array.replicate 1000000 ('a'.toNat.toUInt8))
  let kat1M :=
    Sha256.toHex (Sha256.hash millionA) ==
      "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
  -- Streaming updateUInt64LE fast-path (aligned) vs unaligned byte-by-byte equivalence
  let stAligned := Sha256.updateUInt64LE Sha256.init 0x0123456789abcdef
  let stUnaligned := Sha256.updateUInt64LE (Sha256.updateByte Sha256.init 0x42) 0x0123456789abcdef
  let refBytesAligned := ByteArray.mk #[0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01]
  let refBytesUnaligned := ByteArray.mk #[0x42, 0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01]
  let streamOk :=
    Sha256.finalize stAligned == Sha256.hash refBytesAligned &&
    Sha256.finalize stUnaligned == Sha256.hash refBytesUnaligned
  expect "PPDigest: SHA-256 passes NIST FIPS 180-4 KATs (0, 3, 56, 112, 1M bytes) & streaming LE"
    (katEmpty && katAbc && kat448 && kat896 && kat1M && streamOk)

  -- 2. Compile test shapes and derive commitment keys.
  let cP ← match (testCircuit (F := VestaFp)).compile 2 with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Digest Pallas compile failed: {e}")
  let cS ← match (testCircuit (F := PallasFp)).compile 2 with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Digest Vesta compile failed: {e}")
  let shapeP := R1CSShape.ofCompiled cP
  let shapeS := R1CSShape.ofCompiled cS
  let ckP := Lurk.Pallas.GeneratorParams.generate shapeP.minGenerators
  let ckS := Lurk.Vesta.GeneratorParams.generate shapeS.minGenerators

  -- 3. Determinism, non-zero, 250-bit truncation bound, and matching cross-field values.
  let d1 := computePPDigest 2 shapeP shapeS ckP ckS
  let d2 := computePPDigest 2 shapeP shapeS ckP ckS
  expect "PPDigest: deterministic, non-zero, matching VestaFp/PallasFp, and < 2^250 < min(p, q)"
    (d1 == d2 && d1.primary != VestaFp.zero && d1.secondary != PallasFp.zero &&
     d1.primary.toNat == d1.secondary.toNat &&
     d1.primary.toNat < 2 ^ ppDigestTruncBits &&
     d1.primary.toNat < Pasta.p && d1.primary.toNat < Pasta.q)

  -- 4. Sensitivity to arity (AUD-19 / D63).
  let dArity := computePPDigest 3 shapeP shapeS ckP ckS
  expect "PPDigest: sensitive to arity"
    (dArity.primary != d1.primary && dArity.secondary != d1.secondary)

  -- 5. Sensitivity: every dimension or matrix-entry change in Primary changes BOTH digests.
  let primVariants : Array (R1CSShape VestaFp) := #[
    ⟨{ shapeP.r1cs with numPub := shapeP.numPub + 1 }⟩,
    ⟨{ shapeP.r1cs with numAux := shapeP.numAux + 1 }⟩,
    ⟨{ shapeP.r1cs with a := perturbMatrixCoeff shapeP.r1cs.a }⟩,
    ⟨{ shapeP.r1cs with b := perturbMatrixCol shapeP.r1cs.b }⟩,
    ⟨{ shapeP.r1cs with c := perturbMatrixCoeff shapeP.r1cs.c }⟩,
    ⟨{ shapeP.r1cs with a := shapeP.r1cs.a.push #[], b := shapeP.r1cs.b.push #[],
                        c := shapeP.r1cs.c.push #[] }⟩
  ]
  let primSensitive := primVariants.all fun sp =>
    let dp := computePPDigest 2 sp shapeS ckP ckS
    dp.primary != d1.primary && dp.secondary != d1.secondary
  expect "PPDigest: sensitive to numPub/numAux/A/B/C/row changes in Primary shape" primSensitive

  -- 6. Sensitivity: every dimension or matrix-entry change in Secondary changes BOTH digests.
  let secVariants : Array (R1CSShape PallasFp) := #[
    ⟨{ shapeS.r1cs with numPub := shapeS.numPub + 1 }⟩,
    ⟨{ shapeS.r1cs with numAux := shapeS.numAux + 1 }⟩,
    ⟨{ shapeS.r1cs with a := perturbMatrixCoeff shapeS.r1cs.a }⟩,
    ⟨{ shapeS.r1cs with b := perturbMatrixCol shapeS.r1cs.b }⟩,
    ⟨{ shapeS.r1cs with c := perturbMatrixCoeff shapeS.r1cs.c }⟩,
    ⟨{ shapeS.r1cs with a := shapeS.r1cs.a.push #[], b := shapeS.r1cs.b.push #[],
                        c := shapeS.r1cs.c.push #[] }⟩
  ]
  let secSensitive := secVariants.all fun ss =>
    let ds := computePPDigest 2 shapeP ss ckP ckS
    ds.primary != d1.primary && ds.secondary != d1.secondary
  expect "PPDigest: sensitive to numPub/numAux/A/B/C/row changes in Secondary shape" secSensitive

  -- 7. Sensitivity to ckPrimary and ckSecondary generators (G_i, H, length, isInf) (AUD-19 / D63).
  let ckPGenBump : Lurk.Pallas.GeneratorParams :=
    ckP.withGens (ckP.gens.set! 0 (ckP.gens[0]!.neg))
  let ckPHBump : Lurk.Pallas.GeneratorParams :=
    ckP.withH ckP.h.neg
  let ckPLenBump : Lurk.Pallas.GeneratorParams :=
    ckP.withGens (ckP.gens.push Lurk.Pallas.Affine.generator)
  let ckPInfBump : Lurk.Pallas.GeneratorParams :=
    ckP.withH Lurk.Pallas.Affine.inf
  let ckSGenBump : Lurk.Vesta.GeneratorParams :=
    ckS.withGens (ckS.gens.set! 0 (ckS.gens[0]!.neg))
  let ckSHBump : Lurk.Vesta.GeneratorParams :=
    ckS.withH ckS.h.neg
  let ckSLenBump : Lurk.Vesta.GeneratorParams :=
    ckS.withGens (ckS.gens.push Lurk.Vesta.Affine.generator)
  let ckSInfBump : Lurk.Vesta.GeneratorParams :=
    ckS.withH Lurk.Vesta.Affine.inf
  let ckSensitive :=
    (#[ckPGenBump, ckPHBump, ckPLenBump, ckPInfBump].all fun ckp =>
      let dp := computePPDigest 2 shapeP shapeS ckp ckS
      dp.primary != d1.primary && dp.secondary != d1.secondary) &&
    (#[ckSGenBump, ckSHBump, ckSLenBump, ckSInfBump].all fun cks =>
      let ds := computePPDigest 2 shapeP shapeS ckP cks
      ds.primary != d1.primary && ds.secondary != d1.secondary)
  expect "PPDigest: sensitive to ckPrimary & ckSecondary (G_i, H, length, isInf)" ckSensitive

  -- 8. Fast runtime on a 250-constraint circuit pair.
  let medP ← match (mediumCircuit (F := VestaFp)).compile 2 with
    | .ok c => pure (R1CSShape.ofCompiled c)
    | .error e => throw (IO.userError s!"Digest medium Pallas compile failed: {e}")
  let medS ← match (mediumCircuit (F := PallasFp)).compile 2 with
    | .ok c => pure (R1CSShape.ofCompiled c)
    | .error e => throw (IO.userError s!"Digest medium Vesta compile failed: {e}")
  let medCkP := Lurk.Pallas.GeneratorParams.generate medP.minGenerators
  let medCkS := Lurk.Vesta.GeneratorParams.generate medS.minGenerators
  let t0 ← IO.monoMsNow
  let dMed := computePPDigest 2 medP medS medCkP medCkS
  let elapsedMs := (← IO.monoMsNow) - t0
  IO.println s!"      PPDigest (250c × 2 shapes + CKs, SHA-256): {elapsedMs} ms"
  expect "PPDigest: 250-constraint dual-shape+CK SHA-256 hash completes fast (< 500 ms) & non-zero"
    (elapsedMs < 500 && dMed.primary != VestaFp.zero && dMed.secondary != PallasFp.zero &&
     dMed != d1)

/-- Run all Native Relaxed R1CS and PPDigest tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed
  runPallasTests expect
  runVestaTests expect
  runDigestTests expect
  failed.get

end Tests.NovaRelaxedR1CS
