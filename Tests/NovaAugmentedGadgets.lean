module

public import Lurk.Field.Pasta
public import Lurk.Circuit.Check
public import Lurk.Nova.AugmentedGadgets

/-!
# Runtime tests for Nova Augmented Step Circuit Helper Gadgets

Exercises `Lurk.Nova.AugmentedGadgets` on both `PallasFp` (`Pasta.p`) and `VestaFp` (`Pasta.q`):
- Default `CycleRelaxedR1CSInstance` (`defaultCycleRelaxedInstance` / `Lin`);
- Conditional assertions (`condAssertEq`, `condAssertVecEq`, `condAssertLimbsEq`,
  `condAssertCurvePointEq`, `condAssertCycleRelaxedEq`);
- Unconditional structural assertions (`assertVecEq`, `assertCurvePointEq`, `assertCycleRelaxedEq`);
- Conditional selectors (`selectVec`, `selectLimbs`, `selectCycleRelaxed`);
- 250-bit cross-field IVC state hash (`ivcStateHashCompact` for both Primary `stateArity = 2`
  and Secondary `stateArity = 0`, plus compile-time guard rejection);
- Native-to-limbs bridge (`assertNativeMatchesLimbs` including boundary `2^250 - 1`, overflow
  `2^250`, unbounded-limb rejection, and compile-time guard rejection).

Checks exact constraint/allocation counts, `blowupWarnings.isEmpty`, positive and negative witness
cases, and forged-witness rejection via `R1CS.isSat`.
-/

public section

namespace Tests.NovaAugmentedGadgets

open Lurk

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def isCompileError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def compile! {F H α : Type} [PrimeField F] (numPub : Nat) (c : Circuit F H α) :
    IO (Compiled F H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

private def pubVec {F : Type} [PrimeField F] (n offset : Nat) : Vector (Lin F) n :=
  Vector.ofFn fun i : Fin n => pubInput (offset + i.val)

private def pubLimbs {F : Type} [PrimeField F] (k offset : Nat) : Limbs k (Lin F) :=
  ⟨pubVec k offset⟩

private def pubPoint {F : Type} [PrimeField F] (offset : Nat) : CurvePoint (Lin F) :=
  ⟨pubInput offset, pubInput (offset + 1), pubInput (offset + 2)⟩

private def pubCycleRelaxed {F : Type} [PrimeField F] (arity k offset : Nat) :
    CycleRelaxedR1CSInstance arity k (Lin F) where
  commW := pubPoint offset
  commE := pubPoint (offset + 3)
  u := pubInput (offset + 6)
  x := Vector.ofFn fun j : Fin arity => pubLimbs k (offset + 7 + j.val * k)

private def pointArr {F : Type} (p : CurvePoint F) : Array F :=
  #[p.x, p.y, p.isInf]

private def limbsArr {F : Type} {k : Nat} (l : Limbs k F) : Array F :=
  l.limbs.toArray

private def cycleRelaxedArr {F : Type} {arity k : Nat}
    (u : CycleRelaxedR1CSInstance arity k F) : Array F :=
  pointArr u.commW ++ pointArr u.commE ++ #[u.u] ++
    (limbsVecFlat u.x).toArray

private def ivcInputArr {F : Type} {stateArity ioArity k : Nat}
    (inp : IVCStateHashInput stateArity ioArity k F) : Array F :=
  #[inp.ppDigest, inp.i] ++ inp.z0.toArray ++ inp.zi.toArray ++ cycleRelaxedArr inp.U ++ #[inp.r]

private def ivcHashOutArr {F : Type} {k : Nat} (out : IVCHashOut k F) : Array F :=
  #[out.hNative] ++ limbsArr out.hLimbs

private def pubIVCInput {F : Type} [PrimeField F] (stateArity ioArity k offset : Nat) :
    IVCStateHashInput stateArity ioArity k (Lin F) where
  ppDigest := pubInput offset
  i := pubInput (offset + 1)
  z0 := pubVec stateArity (offset + 2)
  zi := pubVec stateArity (offset + 2 + stateArity)
  U := pubCycleRelaxed ioArity k (offset + 2 + 2 * stateArity)
  r := pubInput (offset + 9 + 2 * stateArity + ioArity * k)

private def runFieldSuite {F : Type} [PrimeField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let f (n : Nat) : F := (n : F)

  let g : CurvePoint F := ⟨-(1 : F), f 2, 0⟩
  let g2 := pointDouble g
  let g3 := pointAdd g2 g
  let inf : CurvePoint F := CurvePoint.inf

  let l1 : Limbs 4 F := natToLimbs 4 64 0x0123456789abcdef_fedcba9876543210
  let l2 : Limbs 4 F := natToLimbs 4 64 0x00ff00ff00ff00ff_1122334455667788
  let l3 : Limbs 4 F := natToLimbs 4 64 9876543210123456789
  let l4 : Limbs 4 F := natToLimbs 4 64 42

  let instDefault : CycleRelaxedR1CSInstance 2 4 F := defaultCycleRelaxedInstance 2 4
  let instA : CycleRelaxedR1CSInstance 2 4 F := ⟨g, g2, f 7, #v[l1, l2]⟩
  let instB : CycleRelaxedR1CSInstance 2 4 F := ⟨g3, inf, f 19, #v[l3, l4]⟩

  -- 1. `condAssertEq` (1 constraint, 0 allocs)
  let condEqC ← compile! (F := F) (H := Unit) 3
    (condAssertEq (pubInput 0) (pubInput 1) (pubInput 2) "cond eq")
  expect s!"{fieldName}: condAssertEq shape (1c, 0a, 0 warns)"
    (condEqC.shape.numConstraints == 1 && condEqC.shape.numAux == 0 &&
     condEqC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: condAssertEq cond=0 allows unequal"
    (condEqC.check () #[0, f 10, f 20]).isEmpty
  expect s!"{fieldName}: condAssertEq cond=1 accepts equal"
    (condEqC.check () #[1, f 10, f 10]).isEmpty
  expect s!"{fieldName}: condAssertEq cond=1 rejects unequal"
    (!(condEqC.check () #[1, f 10, f 20]).isEmpty)

  -- 2. `condAssertVecEq` (n = 3: 3c, 0a) and `assertVecEq` (3c, 0a)
  let condVecC ← compile! (F := F) (H := Unit) 7
    (condAssertVecEq (pubInput 0) (pubVec 3 1) (pubVec 3 4))
  expect s!"{fieldName}: condAssertVecEq(3) shape (3c, 0a, 0 warns)"
    (condVecC.shape.numConstraints == 3 && condVecC.shape.numAux == 0 &&
     condVecC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: condAssertVecEq cond=0 allows mismatch"
    (condVecC.check () #[0, f 1, f 2, f 3, f 9, f 8, f 7]).isEmpty
  expect s!"{fieldName}: condAssertVecEq cond=1 accepts match"
    (condVecC.check () #[1, f 1, f 2, f 3, f 1, f 2, f 3]).isEmpty
  expect s!"{fieldName}: condAssertVecEq cond=1 rejects mismatch"
    (!(condVecC.check () #[1, f 1, f 2, f 3, f 1, f 99, f 3]).isEmpty)

  let vecEqC ← compile! (F := F) (H := Unit) 6
    (assertVecEq (pubVec 3 0) (pubVec 3 3))
  expect s!"{fieldName}: assertVecEq(3) shape (3c, 0a, 0 warns)"
    (vecEqC.shape.numConstraints == 3 && vecEqC.shape.numAux == 0 &&
     vecEqC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: assertVecEq accepts equal & rejects unequal"
    ((vecEqC.check () #[f 4, f 5, f 6, f 4, f 5, f 6]).isEmpty &&
     !(vecEqC.check () #[f 4, f 5, f 6, f 4, f 5, f 7]).isEmpty)

  -- 3. `condAssertLimbsEq` (k = 4: 4c, 0a)
  let condLimbsC ← compile! (F := F) (H := Unit) 9
    (condAssertLimbsEq (pubInput 0) (pubLimbs 4 1) (pubLimbs 4 5))
  expect s!"{fieldName}: condAssertLimbsEq(4) shape (4c, 0a, 0 warns)"
    (condLimbsC.shape.numConstraints == 4 && condLimbsC.shape.numAux == 0 &&
     condLimbsC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: condAssertLimbsEq positive & negative cases"
    ((condLimbsC.check () (#[0] ++ limbsArr l1 ++ limbsArr l2)).isEmpty &&
     (condLimbsC.check () (#[1] ++ limbsArr l1 ++ limbsArr l1)).isEmpty &&
     !(condLimbsC.check () (#[1] ++ limbsArr l1 ++ limbsArr l2)).isEmpty)

  -- 4. `condAssertCurvePointEq` (3c, 0a) and `assertCurvePointEq` (3c, 0a)
  let condPtC ← compile! (F := F) (H := Unit) 7
    (condAssertCurvePointEq (pubInput 0) (pubPoint 1) (pubPoint 4))
  expect s!"{fieldName}: condAssertCurvePointEq shape (3c, 0a, 0 warns)"
    (condPtC.shape.numConstraints == 3 && condPtC.shape.numAux == 0 &&
     condPtC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: condAssertCurvePointEq positive & negative cases"
    ((condPtC.check () (#[0] ++ pointArr g ++ pointArr inf)).isEmpty &&
     (condPtC.check () (#[1] ++ pointArr g ++ pointArr g)).isEmpty &&
     !(condPtC.check () (#[1] ++ pointArr g ++ pointArr g2)).isEmpty)

  let ptEqC ← compile! (F := F) (H := Unit) 6
    (assertCurvePointEq (pubPoint 0) (pubPoint 3))
  expect s!"{fieldName}: assertCurvePointEq shape (3c, 0a, 0 warns) & checks"
    (ptEqC.shape.numConstraints == 3 && ptEqC.shape.numAux == 0 &&
     ptEqC.blowupWarnings.isEmpty &&
     (ptEqC.check () (pointArr g2 ++ pointArr g2)).isEmpty &&
     !(ptEqC.check () (pointArr g2 ++ pointArr inf)).isEmpty)

  -- 5. `condAssertCycleRelaxedEq` & `assertCycleRelaxedEq` (arity=2, k=4 => 7 + 8 = 15c, 0a)
  let condInstC ← compile! (F := F) (H := Unit) 31
    (condAssertCycleRelaxedEq (pubInput 0) (pubCycleRelaxed 2 4 1) (pubCycleRelaxed 2 4 16))
  expect s!"{fieldName}: condAssertCycleRelaxedEq(2,4) shape (15c, 0a, 0 warns)"
    (condInstC.shape.numConstraints == 15 && condInstC.shape.numAux == 0 &&
     condInstC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: condAssertCycleRelaxedEq cond=0 allows mismatch"
    (condInstC.check () (#[0] ++ cycleRelaxedArr instA ++ cycleRelaxedArr instB)).isEmpty
  expect s!"{fieldName}: condAssertCycleRelaxedEq cond=1 accepts equal"
    (condInstC.check () (#[1] ++ cycleRelaxedArr instA ++ cycleRelaxedArr instA)).isEmpty
  let instATampU : CycleRelaxedR1CSInstance 2 4 F := { instA with u := instA.u + 1 }
  let instATampX : CycleRelaxedR1CSInstance 2 4 F := { instA with x := #v[l1, l4] }
  expect s!"{fieldName}: condAssertCycleRelaxedEq cond=1 rejects tampered commW/u/x"
    (!(condInstC.check () (#[1] ++ cycleRelaxedArr instA ++ cycleRelaxedArr instB)).isEmpty &&
     !(condInstC.check () (#[1] ++ cycleRelaxedArr instA ++ cycleRelaxedArr instATampU)).isEmpty &&
     !(condInstC.check () (#[1] ++ cycleRelaxedArr instA ++ cycleRelaxedArr instATampX)).isEmpty)

  let instEqC ← compile! (F := F) (H := Unit) 30
    (assertCycleRelaxedEq (pubCycleRelaxed 2 4 0) (pubCycleRelaxed 2 4 15))
  expect s!"{fieldName}: assertCycleRelaxedEq(2,4) shape (15c, 0a, 0 warns) & checks"
    (instEqC.shape.numConstraints == 15 && instEqC.shape.numAux == 0 &&
     instEqC.blowupWarnings.isEmpty &&
     (instEqC.check () (cycleRelaxedArr instDefault ++ cycleRelaxedArr instDefault)).isEmpty &&
     !(instEqC.check () (cycleRelaxedArr instDefault ++ cycleRelaxedArr instA)).isEmpty)

  -- Check `defaultCycleRelaxedInstanceLin` matches `defaultCycleRelaxedInstance`.
  let defInstC ← compile! (F := F) (H := Unit) 15
    (assertCycleRelaxedEq (defaultCycleRelaxedInstanceLin 2 4) (pubCycleRelaxed 2 4 0))
  expect s!"{fieldName}: defaultCycleRelaxedInstanceLin matches native default"
    ((defInstC.check () (cycleRelaxedArr instDefault)).isEmpty &&
     !(defInstC.check () (cycleRelaxedArr instA)).isEmpty)

  -- 6. `selectVec`, `selectLimbs`, `selectCycleRelaxed`
  let selVecC ← compile! (F := F) (H := Unit) 10 (do
    let r ← selectVec (pubInput 0) (pubVec 3 1) (pubVec 3 4)
    assertVecEq r (pubVec 3 7))
  expect s!"{fieldName}: selectVec(3) shape (3 select + 3 eq = 6c, 3a, 0 warns)"
    (selVecC.shape.numConstraints == 6 && selVecC.shape.numAux == 3 &&
     selVecC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: selectVec cond=1 picks a, cond=0 picks b, rejects wrong output"
    ((selVecC.check () #[1, f 1, f 2, f 3, f 7, f 8, f 9, f 1, f 2, f 3]).isEmpty &&
     (selVecC.check () #[0, f 1, f 2, f 3, f 7, f 8, f 9, f 7, f 8, f 9]).isEmpty &&
     !(selVecC.check () #[1, f 1, f 2, f 3, f 7, f 8, f 9, f 7, f 8, f 9]).isEmpty)

  let selLimbsC ← compile! (F := F) (H := Unit) 13 (do
    let r ← selectLimbs (pubInput 0) (pubLimbs 4 1) (pubLimbs 4 5)
    assertLimbsEq r (pubLimbs 4 9))
  expect s!"{fieldName}: selectLimbs(4) shape (4 select + 4 eq = 8c, 4a, 0 warns)"
    (selLimbsC.shape.numConstraints == 8 && selLimbsC.shape.numAux == 4 &&
     selLimbsC.blowupWarnings.isEmpty)
  expect s!"{fieldName}: selectLimbs cond=1/0 positive & negative"
    ((selLimbsC.check () (#[1] ++ limbsArr l1 ++ limbsArr l2 ++ limbsArr l1)).isEmpty &&
     (selLimbsC.check () (#[0] ++ limbsArr l1 ++ limbsArr l2 ++ limbsArr l2)).isEmpty &&
     !(selLimbsC.check () (#[0] ++ limbsArr l1 ++ limbsArr l2 ++ limbsArr l1)).isEmpty)

  let selInstC ← compile! (F := F) (H := Unit) 46 (do
    let r ← selectCycleRelaxed (pubInput 0) (pubCycleRelaxed 2 4 1) (pubCycleRelaxed 2 4 16)
    assertCycleRelaxedEq r (pubCycleRelaxed 2 4 31))
  expect s!"{fieldName}: selectCycleRelaxed(2,4) shape (15 select + 15 eq = 30c, 15a, 0 warns)"
    (selInstC.shape.numConstraints == 30 && selInstC.shape.numAux == 15 &&
     selInstC.blowupWarnings.isEmpty)
  let selPub1 := #[1] ++ cycleRelaxedArr instDefault ++ cycleRelaxedArr instA ++
    cycleRelaxedArr instDefault
  let selPub0 := #[0] ++ cycleRelaxedArr instDefault ++ cycleRelaxedArr instA ++
    cycleRelaxedArr instA
  let selPubBad := #[0] ++ cycleRelaxedArr instDefault ++ cycleRelaxedArr instA ++
    cycleRelaxedArr instDefault
  expect s!"{fieldName}: selectCycleRelaxed cond=1 picks default, cond=0 picks instA"
    ((selInstC.check () selPub1).isEmpty &&
     (selInstC.check () selPub0).isEmpty &&
     !(selInstC.check () selPubBad).isEmpty)
  -- Forged witness test via R1CS.isSat: corrupt aux[0] on a valid selectCycleRelaxed instance.
  let validAux := selInstC.witgen () selPub0
  let forgedAux := validAux.set! 0 (validAux[0]! + 1)
  expect s!"{fieldName}: selectCycleRelaxed forged aux witness rejected by R1CS.isSat"
    (selInstC.shape.isSat (R1CS.assemble validAux selPub0) &&
     !selInstC.shape.isSat (R1CS.assemble forgedAux selPub0))

  -- 7. `ivcStateHashCompact`: Primary (`stateArity = 2, ioArity = 2, k = 4`) &
  --    Secondary (`stateArity = 0, ioArity = 2, k = 4`) using Neptune Pasta Poseidon (`t = 3`, `rate = 2`).
  let hr2 : 0 < 2 := by omega
  let poseidonT3 : PoseidonParams F 3 := PoseidonParams.mkNeptuneParams 3 4 55

  -- Primary: absorbed = 10 + 2*2 + 2*4 = 22 elements (incl. r_i, D62),
  -- pub inputs = 22 + 5 (hNative + 4 limbs) = 27.
  expect s!"{fieldName}: ivcStateHashAbsorbCount Primary(2,2,4)=22 & Secondary(0,2,4)=18"
    (ivcStateHashAbsorbCount 2 2 4 == 22 && ivcStateHashAbsorbCount 0 2 4 == 18)

  let primInp : IVCStateHashInput 2 2 4 F :=
    ⟨f 0xdeadbeef, f 3, #v[f 10, f 20], #v[f 30, f 40], instA, f 0x99887766⟩
  let primOut := ivcStateHash hr2 poseidonT3 primInp
  expect s!"{fieldName}: native Primary ivcStateHash fits in 250 bits & limbs match"
    (PrimeField.toNat primOut.hNative < 2 ^ novaHashBits &&
     limbsBoundedBool 64 primOut.hLimbs &&
     limbsToNat 64 primOut.hLimbs == PrimeField.toNat primOut.hNative)

  let primHashC ← compile! (F := F) (H := Unit) 27 (do
    let inp := pubIVCInput 2 2 4 0
    let out ← ivcStateHashCompact hr2 poseidonT3 inp
    assertEq out.hNative (pubInput 22) "primary hNative"
    assertLimbsEq out.hLimbs (pubLimbs 4 23))
  -- Exact constraint breakdown (rate=2, 22 absorbs => 11 permutations * 237c = 2607c,
  -- toBitsCanonical 255 = 256c + lessThanConst(255, modulus), materialize = 1c, plus 5 output eqs).
  let primPub := ivcInputArr primInp ++ ivcHashOutArr primOut
  expect s!"{fieldName}: Primary ivcStateHashCompact 0 blowupWarnings"
    primHashC.blowupWarnings.isEmpty
  expect s!"{fieldName}: Primary ivcStateHashCompact matches native (hNative & hLimbs)"
    (primHashC.check () primPub).isEmpty
  expect s!"{fieldName}: Primary ivcStateHashCompact rejects tampered hNative / hLimbs / ppDigest / i / r"
    (!(primHashC.check () (primPub.set! 22 (primOut.hNative + 1))).isEmpty &&
     !(primHashC.check () (primPub.set! 23 (primOut.hLimbs.limbs[0] + 1))).isEmpty &&
     !(primHashC.check () (primPub.set! 26 (primOut.hLimbs.limbs[3] + 1))).isEmpty &&
     !(primHashC.check () (primPub.set! 0 (primInp.ppDigest + 1))).isEmpty &&
     !(primHashC.check () (primPub.set! 1 (primInp.i + 1))).isEmpty &&
     !(primHashC.check () (primPub.set! 21 (primInp.r + 1))).isEmpty)

  -- Base-case Primary input (`i = 0`, `z_i = z_0`, `U = default`, `r = 0`).
  let primBaseInp : IVCStateHashInput 2 2 4 F :=
    ⟨f 0xdeadbeef, 0, #v[f 10, f 20], #v[f 10, f 20], instDefault, 0⟩
  let primBaseOut := ivcStateHash hr2 poseidonT3 primBaseInp
  expect s!"{fieldName}: Primary ivcStateHashCompact base case (i=0, U=default) satisfied"
    (primHashC.check () (ivcInputArr primBaseInp ++ ivcHashOutArr primBaseOut)).isEmpty

  -- Secondary: stateArity = 0, ioArity = 2, k = 4 => absorbed = 18, pub inputs = 18 + 5 = 23.
  let secInp : IVCStateHashInput 0 2 4 F :=
    ⟨f 0xdeadbeef, f 3, #v[], #v[], instB, f 0x11223344⟩
  let secOut := ivcStateHash hr2 poseidonT3 secInp
  expect s!"{fieldName}: native Secondary ivcStateHash fits in 250 bits & limbs match"
    (PrimeField.toNat secOut.hNative < 2 ^ novaHashBits &&
     limbsBoundedBool 64 secOut.hLimbs &&
     limbsToNat 64 secOut.hLimbs == PrimeField.toNat secOut.hNative)

  let secHashC ← compile! (F := F) (H := Unit) 23 (do
    let inp := pubIVCInput 0 2 4 0
    let out ← ivcStateHashCompact hr2 poseidonT3 inp
    assertEq out.hNative (pubInput 18) "secondary hNative"
    assertLimbsEq out.hLimbs (pubLimbs 4 19))
  let secPub := ivcInputArr secInp ++ ivcHashOutArr secOut
  expect s!"{fieldName}: Secondary ivcStateHashCompact 0 blowupWarnings"
    secHashC.blowupWarnings.isEmpty
  -- Secondary has 18 absorbs => 9 perms vs Primary's 22 absorbs => 11 perms (2 fewer perms = 474c less).
  expect s!"{fieldName}: Secondary ivcStateHashCompact saves 2 Poseidon perms (474c) vs Primary"
    (primHashC.shape.numConstraints == secHashC.shape.numConstraints + 474)
  expect s!"{fieldName}: Secondary ivcStateHashCompact matches native & rejects tampering"
    ((secHashC.check () secPub).isEmpty &&
     !(secHashC.check () (secPub.set! 18 (secOut.hNative + 1))).isEmpty &&
     !(secHashC.check () (secPub.set! 19 (secOut.hLimbs.limbs[0] + 1))).isEmpty &&
     !(secHashC.check () (secPub.set! 17 (secInp.r + 1))).isEmpty)

  -- Domain/pattern separation between Primary (zero state) and Secondary (empty state) on same U.
  let primZeroState : IVCStateHashInput 2 2 4 F := ⟨f 1, 0, #v[0, 0], #v[0, 0], instDefault, 0⟩
  let secEmptyState : IVCStateHashInput 0 2 4 F := ⟨f 1, 0, #v[], #v[], instDefault, 0⟩
  expect s!"{fieldName}: SAFE pattern separates Primary(zero state) from Secondary(empty state)"
    ((ivcStateHash hr2 poseidonT3 primZeroState).hNative !=
     (ivcStateHash hr2 poseidonT3 secEmptyState).hNative)

  -- Blinding salt sensitivity (D62 / AUD-18): distinct salts yield distinct state hashes.
  let primSalted : IVCStateHashInput 2 2 4 F := { primZeroState with r := f 42 }
  expect s!"{fieldName}: distinct blinding salt r changes ivcStateHash output (D62)"
    ((ivcStateHash hr2 poseidonT3 primZeroState).hNative !=
     (ivcStateHash hr2 poseidonT3 primSalted).hNative)

  -- Compile-time guard rejection for `ivcStateHashGadgetWith` (`hashBits = 256` exceeds modulus).
  let badHashRes :=
    (ivcStateHashGadgetWith (F := F) (H := Unit) hr2 64 256 256 (by decide)
      (poseidonPermCompactGadget poseidonT3) (toBitsCanonical 256) (limbsOfBits 4 64)
      (pubIVCInput 0 2 4 0)).compile 18
  expect s!"{fieldName}: ivcStateHashGadgetWith rejects hashBits=256 (2^256 > modulus)"
    (isCompileError badHashRes)

  -- 8. `assertNativeMatchesLimbs` (w = 64, hashBits = 250, k = 4 => 250 + 1 + 4 = 255c, 250a)
  let matchC ← compile! (F := F) (H := Unit) 5
    (assertNativeMatchesLimbs (F := F) (H := Unit) 64 novaHashBits (pubInput 0) (pubLimbs 4 1))
  expect s!"{fieldName}: assertNativeMatchesLimbs(64,250,k=4) shape (255c, 250a, 0 warns)"
    (matchC.shape.numConstraints == 255 && matchC.shape.numAux == 250 &&
     matchC.blowupWarnings.isEmpty)
  let max250Nat : Nat := 2 ^ novaHashBits - 1
  let max250F : F := (max250Nat : F)
  let max250L : Limbs 4 F := natToLimbs 4 64 max250Nat
  let over250Nat : Nat := 2 ^ novaHashBits
  let over250F : F := (over250Nat : F)
  let over250L : Limbs 4 F := natToLimbs 4 64 over250Nat
  -- Unbounded limb representing 2^64 in limb 0 instead of limb 1.
  let unboundedL : Limbs 4 F := ⟨#v[((2 ^ 64 : Nat) : F), 0, 0, 0]⟩
  expect s!"{fieldName}: assertNativeMatchesLimbs accepts 0, max 2^250-1, and ivcStateHash output"
    ((matchC.check () (#[0] ++ limbsArr (natToLimbs 4 64 0))).isEmpty &&
     (matchC.check () (#[max250F] ++ limbsArr max250L)).isEmpty &&
     (matchC.check () (#[primOut.hNative] ++ limbsArr primOut.hLimbs)).isEmpty &&
     (matchC.check () (#[secOut.hNative] ++ limbsArr secOut.hLimbs)).isEmpty)
  expect s!"{fieldName}: assertNativeMatchesLimbs rejects overflow 2^250, mismatch, & unbounded limb"
    (!(matchC.check () (#[over250F] ++ limbsArr over250L)).isEmpty &&
     !(matchC.check () (#[f 42] ++ limbsArr (natToLimbs 4 64 43))).isEmpty &&
     !(matchC.check () (#[((2 ^ 64 : Nat) : F)] ++ limbsArr unboundedL)).isEmpty)

  -- Compile-time guard rejection for `assertNativeMatchesLimbs` (`2^256 > modulus` and `hashBits > k*w`).
  let badMatchMod :=
    (assertNativeMatchesLimbs (F := F) (H := Unit) 64 256 (pubInput 0) (pubLimbs 4 1)).compile 5
  let badMatchFit :=
    (assertNativeMatchesLimbs (F := F) (H := Unit) 64 250 (pubInput 0) (pubLimbs 3 1)).compile 4
  expect s!"{fieldName}: assertNativeMatchesLimbs rejects invalid hashBits=256 and 250 > 3*64"
    (isCompileError badMatchMod && isCompileError badMatchFit)

  IO.println s!"  [metrics] {fieldName}: Primary ivcStateHash(2,2,4)={primHashC.shape.numConstraints}c/\
    {primHashC.shape.numAux}a, Secondary ivcStateHash(0,2,4)={secHashC.shape.numConstraints}c/\
    {secHashC.shape.numAux}a, assertNativeMatchesLimbs={matchC.shape.numConstraints}c/\
    {matchC.shape.numAux}a"

/-- Run Nova augmented-circuit helper gadget tests on both `PallasFp` and `VestaFp`. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  IO.println "\n--- Nova Augmented Circuit Helper Gadgets (PallasFp & VestaFp) ---"
  runFieldSuite (F := PallasFp) "PallasFp" failed
  runFieldSuite (F := VestaFp) "VestaFp" failed
  failed.get

end Tests.NovaAugmentedGadgets
