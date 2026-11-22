module

public import Lurk

/-!
# Runtime tests for NonNative multi-limb arithmetic gadgets (AUD-2, AUD-10)

Tests `assertLimbsLessThanConst`, `limbsMulModLazy`, and canonical `limbsMulMod` (including the
AUD-2 forged-witness regression test over `Pasta.PallasScalar`), parameter guards, and
`Compiled.blowupWarnings` / `linNodes` budgets.
-/

public section

namespace Tests.GadgetsNonNative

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

private def pubLimbs {F : Type} [PrimeField F] (k offset : Nat) : Limbs k (Lin F) :=
  ⟨Vector.ofFn fun i : Fin k => pubInput (offset + i.val)⟩

/-- Forged witness generator matching `limbsMulModLazy`'s exact allocation order, returning
`(q - 1, r + m)` instead of canonical `(q, r)`. -/
private def forgedMulModLazyGen {F H : Type} [PrimeField F] (w cw : Nat) {k : Nat}
    (mLimbs : Limbs k F) (ab : Both (Limbs k) (Limbs k) (Lin F)) :
    Circuit F H (LimbsMulModOut k (Lin F)) :=
  scope "limbsMulModLazy" do
    guard (limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0)
      s!"limbsMulModLazy: modulus limbs must be < 2^{w} and non-zero"
    let mNat := limbsToNat w mLimbs
    let qVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let qVal := if mNat = 0 then 0 else (aVal * bVal) / mNat - 1
      (natToLimbs (F := F) k w qVal).limbs
    let rVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let rVal := if mNat = 0 then 0 else (aVal * bVal) % mNat + mNat
      (natToLimbs (F := F) k w rVal).limbs
    let q : Limbs k (Lin F) := ⟨qVec⟩
    let r : Limbs k (Lin F) := ⟨rVec⟩
    assertLimbsRange w q
    assertLimbsRange w r
    let abProd ← limbsMul w cw (ab.1, ab.2)
    let qmProd ← limbsMul w cw (q, limbsConst mLimbs)
    let rExt : Limbs (2 * k) (Lin F) := limbsZeroExtend r
    let rhs ← limbsAdd w (qmProd, rExt)
    assertEq rhs.carry 0 "mulMod rhs carry is zero"
    assertLimbsEq abProd rhs.sum
    pure ⟨q, r⟩

/-- Forged witness generator matching canonical `limbsMulMod`'s exact allocation order, returning
`(q - 1, r + m)` instead of canonical `(q, r)`. -/
private def forgedMulModCanonGen {F H : Type} [PrimeField F] (w cw : Nat) {k : Nat}
    (mLimbs : Limbs k F) (ab : Both (Limbs k) (Limbs k) (Lin F)) :
    Circuit F H (LimbsMulModOut k (Lin F)) :=
  scope "limbsMulMod" do
    guard (limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0 &&
        2 ^ w ≤ PrimeField.modulus F)
      s!"limbsMulMod: modulus limbs must be < 2^{w}, non-zero, and 2^{w} ≤ modulus {PrimeField.modulus F}"
    let mNat := limbsToNat w mLimbs
    let qVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let qVal := if mNat = 0 then 0 else (aVal * bVal) / mNat - 1
      (natToLimbs (F := F) k w qVal).limbs
    let rVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let rVal := if mNat = 0 then 0 else (aVal * bVal) % mNat + mNat
      (natToLimbs (F := F) k w rVal).limbs
    let q : Limbs k (Lin F) := ⟨qVec⟩
    let r : Limbs k (Lin F) := ⟨rVec⟩
    assertLimbsRange w q
    assertLimbsRange w r
    assertLimbsLessThanConst w mLimbs r
    let abProd ← limbsMul w cw (ab.1, ab.2)
    let qmProd ← limbsMul w cw (q, limbsConst mLimbs)
    let rExt : Limbs (2 * k) (Lin F) := limbsZeroExtend r
    let rhs ← limbsAdd w (qmProd, rExt)
    assertEq rhs.carry 0 "mulMod rhs carry is zero"
    assertLimbsEq abProd rhs.sum
    pure ⟨q, r⟩

/-- Run all non-native gadget tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- AUD-2 forged-witness test: w = 4, cw = 6, k = 2, m = 7, a = 5, b = 6 over Pasta.PallasScalar
  -- Canonical (q, r) = (4, 2); forged (q, r) = (3, 9) satisfies lazy but is rejected by canonical.
  let m7 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 7
  let a5 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 5
  let b6 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 6
  let qHonest : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 4
  let rHonest : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 2
  let qForged : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 3
  let rForged : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 9

  let pubHonest : Array Pasta.PallasScalar :=
    a5.limbs.toArray ++ b6.limbs.toArray ++ qHonest.limbs.toArray ++ rHonest.limbs.toArray
  let pubForged : Array Pasta.PallasScalar :=
    a5.limbs.toArray ++ b6.limbs.toArray ++ qForged.limbs.toArray ++ rForged.limbs.toArray

  let lazyC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← limbsMulModLazy 4 6 m7 (pubLimbs 2 0, pubLimbs 2 2)
    assertLimbsEq out.quot (pubLimbs 2 4)
    assertLimbsEq out.rem (pubLimbs 2 6))
  let forgedLazyGenC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← forgedMulModLazyGen 4 6 m7 (pubLimbs 2 0, pubLimbs 2 2)
    assertLimbsEq out.quot (pubLimbs 2 4)
    assertLimbsEq out.rem (pubLimbs 2 6))
  expect "AUD-2: forged lazy generator matches limbsMulModLazy shape"
    (lazyC.shape.numConstraints == forgedLazyGenC.shape.numConstraints &&
     lazyC.shape.numAux == forgedLazyGenC.shape.numAux)
  let forgedLazyWit := forgedLazyGenC.witgen () pubForged
  expect "AUD-2: forged (q=3, r=9) satisfies limbsMulModLazy R1CS.isSat"
    (lazyC.shape.isSat (R1CS.assemble forgedLazyWit pubForged))

  let canonC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← limbsMulMod 4 6 m7 (pubLimbs 2 0, pubLimbs 2 2)
    assertLimbsEq out.quot (pubLimbs 2 4)
    assertLimbsEq out.rem (pubLimbs 2 6))
  let forgedCanonGenC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← forgedMulModCanonGen 4 6 m7 (pubLimbs 2 0, pubLimbs 2 2)
    assertLimbsEq out.quot (pubLimbs 2 4)
    assertLimbsEq out.rem (pubLimbs 2 6))
  expect "AUD-2: canonical limbsMulMod accepts honest (q=4, r=2)"
    (canonC.check () pubHonest).isEmpty
  expect "AUD-2: forged canonical generator matches limbsMulMod shape"
    (canonC.shape.numConstraints == forgedCanonGenC.shape.numConstraints &&
     canonC.shape.numAux == forgedCanonGenC.shape.numAux)
  let forgedCanonFailures := forgedCanonGenC.check () pubForged
  expect "AUD-2: forged (q=3, r=9) fails ONLY the < modulus constraint in limbsMulMod"
    (forgedCanonFailures.size == 1 &&
     (forgedCanonFailures.map (·.info.toString)).any (fun s => s.endsWith "(limbs < modulus)"))
  let forgedCanonWit := forgedCanonGenC.witgen () pubForged
  expect "AUD-2: forged (q=3, r=9) witness is REJECTED by limbsMulMod R1CS.isSat"
    (!canonC.shape.isSat (R1CS.assemble forgedCanonWit pubForged))

  -- Also check that forcing the final comparison wire (`tieLt` right before `assertEq lt 1`) to 1
  -- still fails R1CS.isSat (the `boolAnd` / `lessThanConst` constraints catch the tampering).
  let ltPrefixC ← compile! (F := Pasta.PallasScalar) (H := Unit) 2 (do
    let q : Limbs 2 (Lin Pasta.PallasScalar) := ⟨← allocN 2 fun _ _ => #v[0, 0]⟩
    let r : Limbs 2 (Lin Pasta.PallasScalar) := ⟨← allocN 2 fun _ _ => #v[0, 0]⟩
    assertLimbsRange 4 q
    assertLimbsRange 4 r
    assertLimbsLessThanConst 4 m7 r)
  let forgedCanonWitTampered := forgedCanonWit.set! (ltPrefixC.shape.numAux - 1) 1
  expect "AUD-2: tampered comparison wire for (q=3, r=9) is REJECTED by limbsMulMod R1CS.isSat"
    (!canonC.shape.isSat (R1CS.assemble forgedCanonWitTampered pubForged))

  -- Standalone assertLimbsLessThanConst tests (w = 4, k = 2)
  let lt7C ← compile! (F := Pasta.PallasScalar) (H := Unit) 2
    (assertLimbsLessThanConst 4 m7 (pubLimbs 2 0))
  for v in [0, 1, 6] do
    let vL : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 v
    expect s!"assertLimbsLessThanConst(m=7): accepts {v}" (lt7C.check () vL.limbs.toArray).isEmpty
  for v in [7, 8, 9, 16, 255] do
    let vL : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 v
    expect s!"assertLimbsLessThanConst(m=7): rejects {v}" (!(lt7C.check () vL.limbs.toArray).isEmpty)

  -- Low limb is 0 (m = 16 = #[0, 1], exercises none + mVal == 0 branch)
  let m16 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 16
  let lt16C ← compile! (F := Pasta.PallasScalar) (H := Unit) 2
    (assertLimbsLessThanConst 4 m16 (pubLimbs 2 0))
  for v in [0, 15] do
    let vL : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 v
    expect s!"assertLimbsLessThanConst(m=16): accepts {v}" (lt16C.check () vL.limbs.toArray).isEmpty
  for v in [16, 17, 255] do
    let vL : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 v
    expect s!"assertLimbsLessThanConst(m=16): rejects {v}" (!(lt16C.check () vL.limbs.toArray).isEmpty)

  -- Zero modulus m = 0 (exercises all-none -> assertEq 0 1)
  let m0 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 0
  let lt0C ← compile! (F := Pasta.PallasScalar) (H := Unit) 2
    (assertLimbsLessThanConst 4 m0 (pubLimbs 2 0))
  expect "assertLimbsLessThanConst(m=0): rejects 0"
    (!(lt0C.check () (natToLimbs (F := Pasta.PallasScalar) 2 4 0).limbs.toArray).isEmpty)

  -- Full 256-bit Pasta boundaries + blow-up checks
  let qLimbs : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 Pasta.q
  let ltQC ← compile! (F := Pasta.VestaScalar) (H := Unit) 4
    (assertLimbsLessThanConst 64 qLimbs (pubLimbs 4 0))
  let qStats := ltQC.scopes.total
  let qNnz := qStats.nnzA + qStats.nnzB + qStats.nnzC
  IO.println s!"assertLimbsLessThanConst(k=4, w=64, Pasta.q): constraints={qStats.constraints}, \
    allocs={qStats.allocs}, nnz=({qStats.nnzA}, {qStats.nnzB}, {qStats.nnzC}) [total {qNnz}], \
    linNodes={qStats.linNodes}, blowupWarnings={ltQC.blowupWarnings.size}"
  expect "assertLimbsLessThanConst(Pasta.q): zero blowupWarnings and linear linNodes"
    (ltQC.blowupWarnings.isEmpty && qStats.linNodes < 3 * qNnz)
  expect "assertLimbsLessThanConst(Pasta.q): accepts 0"
    (ltQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 0).limbs.toArray).isEmpty
  expect "assertLimbsLessThanConst(Pasta.q): accepts q - 1"
    (ltQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 (Pasta.q - 1)).limbs.toArray).isEmpty
  expect "assertLimbsLessThanConst(Pasta.q): rejects q"
    (!(ltQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 Pasta.q).limbs.toArray).isEmpty)
  expect "assertLimbsLessThanConst(Pasta.q): rejects q + 1"
    (!(ltQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 (Pasta.q + 1)).limbs.toArray).isEmpty)

  let pLimbs : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 Pasta.p
  let ltPC ← compile! (F := Pasta.PallasScalar) (H := Unit) 4
    (assertLimbsLessThanConst 64 pLimbs (pubLimbs 4 0))
  expect "assertLimbsLessThanConst(Pasta.p): zero blowupWarnings"
    ltPC.blowupWarnings.isEmpty
  expect "assertLimbsLessThanConst(Pasta.p): accepts p - 1"
    (ltPC.check () (natToLimbs (F := Pasta.PallasScalar) 4 64 (Pasta.p - 1)).limbs.toArray).isEmpty
  expect "assertLimbsLessThanConst(Pasta.p): rejects p"
    (!(ltPC.check () (natToLimbs (F := Pasta.PallasScalar) 4 64 Pasta.p).limbs.toArray).isEmpty)

  -- Compile-time guards on assertLimbsLessThanConst and limbsMulMod
  expect "guard (Fp 13): assertLimbsLessThanConst w=4 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((assertLimbsLessThanConst (F := Fp 13) (H := Unit) 4
      ⟨#v[1, 0]⟩ (pubLimbs 2 0)).compile 2))
  expect "guard (Fp 101): assertLimbsLessThanConst w=2 out-of-range modulus limb fails compilation"
    (isCompileError ((assertLimbsLessThanConst (F := Fp 101) (H := Unit) 2
      ⟨#v[((4 : Nat) : Fp 101), 0]⟩ (pubLimbs 2 0)).compile 2))
  expect "guard (Fp 101): limbsMulMod w=2 zero modulus fails compilation"
    (isCompileError ((limbsMulMod (F := Fp 101) (H := Unit) (k := 2) 2 4
      ⟨#v[0, 0]⟩ (pubLimbs 2 0, pubLimbs 2 2)).compile 4))

  failed.get

end Tests.GadgetsNonNative
