module

public import Lurk

/-!
# Runtime tests for NonNative multi-limb arithmetic gadgets (AUD-2, AUD-10)

Tests `assertLimbsLessThanConst`, `limbsMulModLazy`, canonical `limbsMulMod` (including the AUD-2
forged-witness regression test over `Pasta.PallasScalar`), and the AUD-10 non-native arithmetic
gadgets (`limbsOfBits`, `limbsToField`, `fieldToLimbs`, `limbsReduce`, `limbsAddMod`,
`limbsMulAddMod`) over both Pasta base fields, including parameter guards and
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

private def pubBits {F : Type} [PrimeField F] (n offset : Nat) : Vector (Lin F) n :=
  Vector.ofFn fun i : Fin n => pubInput (offset + i.val)

private def natToBitsVec {F : Type} [PrimeField F] (n val : Nat) : Vector F n :=
  Vector.ofFn fun i : Fin n => if val.testBit i.val then 1 else 0

private def checkStats {F H : Type} (failed : IO.Ref Nat) (label : String)
    (c : Compiled F H) : IO Unit := do
  let st := c.scopes.total
  let nnz := st.nnzA + st.nnzB + st.nnzC
  IO.println s!"{label}: constraints={st.constraints}, allocs={st.allocs}, \
    nnz=({st.nnzA}, {st.nnzB}, {st.nnzC}) [total {nnz}], \
    linNodes={st.linNodes}, blowupWarnings={c.blowupWarnings.size}"
  expect failed s!"{label}: zero blowupWarnings and linear linNodes"
    (c.blowupWarnings.isEmpty && st.linNodes < 3 * nnz)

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

/-- Forged witness generator matching `limbsMulAddModGrouped`'s exact allocation order, allowing
explicit `(qLoVal, qHiVal, remVal)` overrides for AUD-2 / AUD-34 forged-witness regression tests
(e.g. non-canonical `rem ≥ m` via `(q - 1, rem + m)` or non-boolean `qHi`). -/
private def forgedMulAddModGroupedGen {F H : Type} [PrimeField F] (w cw : Nat) {k : Nat}
    (mLimbs : Limbs k F) (x₁ r x₂ : Limbs k (Lin F))
    (forgedQLo forgedQHi forgedRem : Nat) : Circuit F H (Limbs k (Lin F)) :=
  scope "limbsMulAddModGrouped" do
    guard (1 ≤ k && 1 ≤ w && k * 2 ^ w ≤ 2 ^ cw &&
        2 ^ (2 * w + cw + 3) ≤ PrimeField.modulus F &&
        limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0)
      s!"limbsMulAddModGrouped: invalid parameters (k={k}, w={w}, cw={cw}, modulus={PrimeField.modulus F}) or invalid modulus limbs"
    let qLoVec ← allocN k fun _ _ => (natToLimbs (F := F) k w forgedQLo).limbs
    let qHi ← alloc fun _ _ => (forgedQHi : F)
    let remVec ← allocN k fun _ _ => (natToLimbs (F := F) k w forgedRem).limbs
    let qLo : Limbs k (Lin F) := ⟨qLoVec⟩
    let rem : Limbs k (Lin F) := ⟨remVec⟩
    assertLimbsRange w qLo
    assertBool qHi "mulAddMod qHi is boolean"
    assertLimbsCanonicalFast w mLimbs rem
    let cPrev ← mulAddSuperColCarryAux w cw mLimbs x₁ r x₂ qLo qHi rem (k - 1)
    let pos0 ← mulAddPosColGadget x₁ r x₂ (2 * (k - 1))
    let pos1 ← mulAddPosColGadget x₁ r x₂ (2 * (k - 1) + 1)
    let baseNat : Nat := 2 ^ w
    let baseF : F := (baseNat : F)
    let b2Nat : Nat := 2 ^ (2 * w)
    let oNat : Nat := 2 ^ (cw + 1)
    let ob2F : F := ((oNat * b2Nat : Nat) : F)
    let oPlusOb2F : F := ((oNat + oNat * b2Nat : Nat) : F)
    let pSup := Lin.compact (pos0 + .scale baseF pos1)
    let nSup := Lin.compact (mulAddNegColLin mLimbs qLo qHi rem (2 * (k - 1)) +
      .scale baseF (mulAddNegColLin mLimbs qLo qHi rem (2 * (k - 1) + 1)))
    assertEq (pSup + cPrev + .const ob2F) (nSup + .const oPlusOb2F)
      "mulAddMod final super-column"
    pure rem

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

  -- AUD-10: limbsOfBits and limbsOfBitsLin (0 constraints, 0 allocs)
  let lobSmallC ← compile! (F := Pasta.PallasScalar) (H := Unit) 10 (do
    let out ← limbsOfBits 2 4 (pubBits 8 0)
    assertLimbsEq out (pubLimbs 2 8))
  expect "limbsOfBits(k=2, w=4): matches natToLimbs on 0, 7, 165, 255" (
    [0, 7, 165, 255].all fun v =>
      let bits := natToBitsVec (F := Pasta.PallasScalar) 8 v
      let limbs : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 v
      (lobSmallC.check () (bits.toArray ++ limbs.limbs.toArray)).isEmpty)
  let lobZeroCheck ← compile! (F := Pasta.PallasScalar) (H := Unit) 8
    (limbsOfBits 2 4 (pubBits 8 0))
  expect "limbsOfBits(k=2, w=4): 0 constraints and 0 allocs"
    (lobZeroCheck.shape.numConstraints == 0 && lobZeroCheck.shape.numAux == 0)
  let lob256C ← compile! (F := Pasta.PallasScalar) (H := Unit) 260 (do
    let out ← limbsOfBits 4 64 (pubBits 256 0)
    assertLimbsEq out (pubLimbs 4 256))
  for v in [0, 1, Pasta.p - 1, Pasta.q - 1, 2 ^ 256 - 1] do
    let bits := natToBitsVec (F := Pasta.PallasScalar) 256 v
    let limbs : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 v
    expect s!"limbsOfBits(k=4, w=64): matches natToLimbs ({v % 1000})"
      (lob256C.check () (bits.toArray ++ limbs.limbs.toArray)).isEmpty
  expect "guard (Fp 13): limbsOfBits w=4 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((limbsOfBits (F := Fp 13) (H := Unit) 2 4 (pubBits 8 0)).compile 8))

  -- AUD-10: limbsToField and limbsToFieldGadget (0 constraints, 0 allocs)
  let ltfZeroC ← compile! (F := Pasta.PallasScalar) (H := Unit) 4
    (limbsToFieldGadget 64 (pubLimbs 4 0))
  expect "limbsToFieldGadget(k=4, w=64): 0 constraints and 0 allocs"
    (ltfZeroC.shape.numConstraints == 0 && ltfZeroC.shape.numAux == 0)
  let ltfPallasC ← compile! (F := Pasta.PallasScalar) (H := Unit) 5 (do
    let out ← limbsToFieldGadget 64 (pubLimbs 4 0)
    assertEq out (pubInput 4) "limbsToField matches pubInput 4")
  for v in [0, 1, 2 ^ 64, Pasta.q - 1, Pasta.q, Pasta.q + 7, 2 ^ 256 - 1] do
    let vLimbs : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 v
    let expected : Pasta.PallasScalar := (v : Pasta.PallasScalar)
    expect s!"limbsToField(PallasScalar): matches mod q ({v % 1000})"
      (ltfPallasC.check () (vLimbs.limbs.toArray ++ #[expected])).isEmpty
  let ltfVestaC ← compile! (F := Pasta.VestaScalar) (H := Unit) 5 (do
    let out ← limbsToFieldGadget 64 (pubLimbs 4 0)
    assertEq out (pubInput 4) "limbsToField matches pubInput 4")
  for v in [0, 1, 2 ^ 64, Pasta.p - 1, Pasta.p, 2 ^ 256 - 1] do
    let vLimbs : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 v
    let expected : Pasta.VestaScalar := (v : Pasta.VestaScalar)
    expect s!"limbsToField(VestaScalar): matches mod p ({v % 1000})"
      (ltfVestaC.check () (vLimbs.limbs.toArray ++ #[expected])).isEmpty

  -- AUD-10: fieldToLimbs (k=4, w=64, fullBits=255) over both Pasta fields + round-trip
  let ftlPallasC ← compile! (F := Pasta.PallasScalar) (H := Unit) 5 (do
    let out ← fieldToLimbs 4 64 255 (by decide) (pubInput 0)
    assertLimbsEq out (pubLimbs 4 1)
    assertEq (limbsToField 64 out) (pubInput 0) "fieldToLimbs round-trip")
  checkStats failed "fieldToLimbs(k=4, w=64, 255, PallasScalar)" ftlPallasC
  for v in [0, 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 128 + 12345, Pasta.q - 1] do
    let x : Pasta.PallasScalar := (v : Pasta.PallasScalar)
    let xLimbs : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 v
    expect s!"fieldToLimbs(PallasScalar): decomposes {v % 1000}"
      (ftlPallasC.check () (#[x] ++ xLimbs.limbs.toArray)).isEmpty
  let ftlVestaC ← compile! (F := Pasta.VestaScalar) (H := Unit) 5 (do
    let out ← fieldToLimbs 4 64 255 (by decide) (pubInput 0)
    assertLimbsEq out (pubLimbs 4 1)
    assertEq (limbsToField 64 out) (pubInput 0) "fieldToLimbs round-trip")
  checkStats failed "fieldToLimbs(k=4, w=64, 255, VestaScalar)" ftlVestaC
  for v in [0, 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 192 + 98765, Pasta.p - 1] do
    let x : Pasta.VestaScalar := (v : Pasta.VestaScalar)
    let xLimbs : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 v
    expect s!"fieldToLimbs(VestaScalar): decomposes {v % 1000}"
      (ftlVestaC.check () (#[x] ++ xLimbs.limbs.toArray)).isEmpty
  expect "guard (Fp 13): fieldToLimbs w=4 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((fieldToLimbs (F := Fp 13) (H := Unit) 2 4 4 (by decide) (pubInput 0)).compile 1))
  expect "guard (PallasScalar): fieldToLimbs fullBits=254 fails compilation (q > 2^254)"
    (isCompileError ((fieldToLimbs (F := Pasta.PallasScalar) (H := Unit)
      4 64 254 (by decide) (pubInput 0)).compile 1))

  -- AUD-10: limbsReduce (k=4, w=64, cw=66) over both Pasta fields + forged witness check
  let redPallasC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← limbsReduce 64 66 pLimbs (pubLimbs 4 0)
    assertLimbsEq out (pubLimbs 4 4))
  checkStats failed "limbsReduce(k=4, w=64, cw=66, mod p / PallasScalar)" redPallasC
  for v in [0, 1, Pasta.p - 1, Pasta.p, Pasta.p + 1, 2 * Pasta.p + 42, 2 ^ 256 - 1] do
    let xL : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 v
    let rL : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (v % Pasta.p)
    expect s!"limbsReduce(PallasScalar, mod p): reduces {v % 1000}"
      (redPallasC.check () (xL.limbs.toArray ++ rL.limbs.toArray)).isEmpty
  let badRedX : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (Pasta.p + 5)
  let badRedOut : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (Pasta.p + 5)
  expect "limbsReduce(PallasScalar, mod p): rejects non-canonical remainder (p + 5)"
    (!(redPallasC.check () (badRedX.limbs.toArray ++ badRedOut.limbs.toArray)).isEmpty)

  let redVestaC ← compile! (F := Pasta.VestaScalar) (H := Unit) 8 (do
    let out ← limbsReduce 64 66 qLimbs (pubLimbs 4 0)
    assertLimbsEq out (pubLimbs 4 4))
  checkStats failed "limbsReduce(k=4, w=64, cw=66, mod q / VestaScalar)" redVestaC
  for v in [0, 1, Pasta.q - 1, Pasta.q, Pasta.q + 1, 2 * Pasta.q + 99, 2 ^ 256 - 1] do
    let xL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 v
    let rL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 (v % Pasta.q)
    expect s!"limbsReduce(VestaScalar, mod q): reduces {v % 1000}"
      (redVestaC.check () (xL.limbs.toArray ++ rL.limbs.toArray)).isEmpty
  expect "guard (Fp 101): limbsReduce w=2 zero modulus fails compilation"
    (isCompileError ((limbsReduce (F := Fp 101) (H := Unit) (k := 2) 2 4
      ⟨#v[0, 0]⟩ (pubLimbs 2 0)).compile 2))
  expect "guard (PallasScalar): limbsReduce k*2^w > 2^cw fails compilation"
    (isCompileError ((limbsReduce (F := Pasta.PallasScalar) (H := Unit) (k := 4) 64 65
      pLimbs (pubLimbs 4 0)).compile 4))

  -- AUD-10: limbsAddMod (k=4, w=64) over both Pasta fields + carry=1 small-limb test
  let addModPallasC ← compile! (F := Pasta.PallasScalar) (H := Unit) 12 (do
    let out ← limbsAddMod 64 pLimbs (pubLimbs 4 0, pubLimbs 4 4)
    assertLimbsEq out (pubLimbs 4 8))
  checkStats failed "limbsAddMod(k=4, w=64, mod p / PallasScalar)" addModPallasC
  for (a, b) in [(0, 0), (123, 456), (1, Pasta.p - 1), (Pasta.p - 1, 1),
                 (Pasta.p - 1, Pasta.p - 1), (Pasta.p / 2 + 5, Pasta.p / 2 + 9)] do
    let aL : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 a
    let bL : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 b
    let rL : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 ((a + b) % Pasta.p)
    expect s!"limbsAddMod(PallasScalar, mod p): ({a % 1000} + {b % 1000}) % p"
      (addModPallasC.check () (aL.limbs.toArray ++ bL.limbs.toArray ++ rL.limbs.toArray)).isEmpty
  let badAddOut : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (Pasta.p + 3)
  expect "limbsAddMod(PallasScalar, mod p): rejects non-canonical sum p + 3"
    (!(addModPallasC.check ()
      ((natToLimbs (F := Pasta.PallasScalar) 4 64 (Pasta.p - 1)).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64 4).limbs.toArray ++
       badAddOut.limbs.toArray)).isEmpty)

  let addModVestaC ← compile! (F := Pasta.VestaScalar) (H := Unit) 12 (do
    let out ← limbsAddMod 64 qLimbs (pubLimbs 4 0, pubLimbs 4 4)
    assertLimbsEq out (pubLimbs 4 8))
  checkStats failed "limbsAddMod(k=4, w=64, mod q / VestaScalar)" addModVestaC
  for (a, b) in [(0, 0), (77, 88), (1, Pasta.q - 1), (Pasta.q - 1, Pasta.q - 1)] do
    let aL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 a
    let bL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 b
    let rL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 ((a + b) % Pasta.q)
    expect s!"limbsAddMod(VestaScalar, mod q): ({a % 1000} + {b % 1000}) % q"
      (addModVestaC.check () (aL.limbs.toArray ++ bL.limbs.toArray ++ rL.limbs.toArray)).isEmpty

  -- Small-limb carry=1 check for limbsAddMod: w=4, k=2, m=200, a=190, b=150 (sum=340 >= 256)
  let m200 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 200
  let addModCarryC ← compile! (F := Pasta.PallasScalar) (H := Unit) 6 (do
    let out ← limbsAddMod 4 m200 (pubLimbs 2 0, pubLimbs 2 2)
    assertLimbsEq out (pubLimbs 2 4))
  expect "limbsAddMod(k=2, w=4, m=200): handles carry=1 (190 + 150) % 200 = 140"
    (addModCarryC.check ()
      ((natToLimbs (F := Pasta.PallasScalar) 2 4 190).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 2 4 150).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 2 4 140).limbs.toArray)).isEmpty
  expect "guard (Fp 13): limbsAddMod w=3 fails compilation (2^(3+1) = 16 > 13)"
    (isCompileError ((limbsAddMod (F := Fp 13) (H := Unit) (k := 2) 3
      (natToLimbs 2 3 5) (pubLimbs 2 0, pubLimbs 2 2)).compile 4))

  -- AUD-10: limbsMulAddMod ((x₁ + r * x₂) % m) for k=4, w=64, cw=66 over BOTH Pasta fields
  let mulAddPallasC ← compile! (F := Pasta.PallasScalar) (H := Unit) 16 (do
    let out ← limbsMulAddMod 64 66 pLimbs (pubLimbs 4 0) (pubLimbs 4 4) (pubLimbs 4 8)
    assertLimbsEq out (pubLimbs 4 12))
  checkStats failed "limbsMulAddMod(k=4, w=64, cw=66, mod p / PallasScalar)" mulAddPallasC
  let pallasCases : List (Nat × Nat × Nat) := [
    (0, 0, 0),
    (1, 0, Pasta.p - 1),
    (0, 2 ^ 128 + 5, Pasta.p - 1),
    (Pasta.p - 1, Pasta.p - 1, Pasta.p - 1),
    (Pasta.p - 2, Pasta.p - 1, Pasta.p - 3),
    (0x123456789abcdef0112233445566778899aabbccddeeff00102030405060708,
     0x23456789abcdef01112233445566778899aabbccddeeff000102030405060708,
     0x3141592653589793238462643383279502884197169399375105820974944592),
    (Pasta.p / 3, Pasta.p - 5, 2 ^ 256 - 1),
    (Pasta.p - 1, 2 ^ 256 - 1, Pasta.p - 5)
  ]
  for (x1, r, x2) in pallasCases do
    let x1L : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 x1
    let rL  : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 r
    let x2L : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 x2
    let expL : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 ((x1 + r * x2) % Pasta.p)
    let pub := x1L.limbs.toArray ++ rL.limbs.toArray ++ x2L.limbs.toArray ++ expL.limbs.toArray
    expect s!"limbsMulAddMod(PallasScalar, mod p): ({x1 % 1000} + {r % 1000} * {x2 % 1000}) % p"
      (mulAddPallasC.check () pub).isEmpty
  -- When both r and x2 exceed m enough that quotient >= 2^256, advice fails (soundness holds):
  expect "limbsMulAddMod(PallasScalar, mod p): quotient >= 2^256 cannot pass"
    (!(mulAddPallasC.check ()
      ((natToLimbs (F := Pasta.PallasScalar) 4 64 (Pasta.p / 3)).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64 (2 ^ 255 + 17)).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64 (2 ^ 256 - 1)).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64
         (((Pasta.p / 3) + (2 ^ 255 + 17) * (2 ^ 256 - 1)) % Pasta.p)).limbs.toArray)).isEmpty)
  let badMulAddOut : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 1
  expect "limbsMulAddMod(PallasScalar, mod p): rejects wrong output for (0 + 0 * 0) % p"
    (!(mulAddPallasC.check ()
      ((natToLimbs (F := Pasta.PallasScalar) 4 64 0).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64 0).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64 0).limbs.toArray ++
       badMulAddOut.limbs.toArray)).isEmpty)

  let mulAddVestaC ← compile! (F := Pasta.VestaScalar) (H := Unit) 16 (do
    let out ← limbsMulAddMod 64 66 qLimbs (pubLimbs 4 0) (pubLimbs 4 4) (pubLimbs 4 8)
    assertLimbsEq out (pubLimbs 4 12))
  checkStats failed "limbsMulAddMod(k=4, w=64, cw=66, mod q / VestaScalar)" mulAddVestaC
  let vestaCases : List (Nat × Nat × Nat) := [
    (0, 0, 0),
    (1, 0, Pasta.q - 1),
    (0, 2 ^ 128 + 5, Pasta.q - 1),
    (Pasta.q - 1, Pasta.q - 1, Pasta.q - 1),
    (Pasta.q - 2, Pasta.q - 1, Pasta.q - 3),
    (0x123456789abcdef0112233445566778899aabbccddeeff00102030405060708,
     0x23456789abcdef01112233445566778899aabbccddeeff000102030405060708,
     0x2718281828459045235360287471352662497757247093699959574966967627),
    (Pasta.q / 3, Pasta.q - 5, 2 ^ 256 - 1),
    (Pasta.q - 1, 2 ^ 256 - 1, Pasta.q - 5)
  ]
  for (x1, r, x2) in vestaCases do
    let x1L : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 x1
    let rL  : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 r
    let x2L : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 x2
    let expL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 ((x1 + r * x2) % Pasta.q)
    let pub := x1L.limbs.toArray ++ rL.limbs.toArray ++ x2L.limbs.toArray ++ expL.limbs.toArray
    expect s!"limbsMulAddMod(VestaScalar, mod q): ({x1 % 1000} + {r % 1000} * {x2 % 1000}) % q"
      (mulAddVestaC.check () pub).isEmpty

  -- End-to-end fieldToLimbs -> limbsReduce -> limbsMulAddMod pipeline over PallasScalar
  let e2eC ← compile! (F := Pasta.PallasScalar) (H := Unit) 7 (do
    let x1 ← limbsReduce 64 66 pLimbs (← fieldToLimbs 4 64 255 (by decide) (pubInput 0))
    let r  ← fieldToLimbs 4 64 255 (by decide) (pubInput 1)
    let x2 ← limbsReduce 64 66 pLimbs (← fieldToLimbs 4 64 255 (by decide) (pubInput 2))
    let out ← limbsMulAddMod 64 66 pLimbs x1 r x2
    assertLimbsEq out (pubLimbs 4 3))
  checkStats failed "fieldToLimbs+limbsReduce+limbsMulAddMod(PallasScalar)" e2eC
  let e2eX1 := Pasta.p + 123456789
  let e2eR  := Pasta.q - 42
  let e2eX2 := Pasta.q - 1
  let e2eExp : Limbs 4 Pasta.PallasScalar :=
    natToLimbs 4 64 (((e2eX1 % Pasta.p) + e2eR * (e2eX2 % Pasta.p)) % Pasta.p)
  expect "end-to-end fieldToLimbs -> limbsReduce -> limbsMulAddMod matches Nat mod p"
    (e2eC.check () (#[(e2eX1 : Pasta.PallasScalar), (e2eR : Pasta.PallasScalar),
      (e2eX2 : Pasta.PallasScalar)] ++ e2eExp.limbs.toArray)).isEmpty

  -- AUD-35: compile-time parameter guards on limbsMulAddModGrouped
  expect "AUD-35 guard: limbsMulAddModGrouped rejects k = 0 (1 ≤ k violated)"
    (isCompileError ((limbsMulAddModGrouped (F := Pasta.PallasScalar) (H := Unit) (k := 0)
      64 66 ⟨#v[]⟩ (pubLimbs 0 0) (pubLimbs 0 0) (pubLimbs 0 0)).compile 0))
  expect "AUD-35 guard: limbsMulAddModGrouped rejects w = 0 (1 ≤ w violated)"
    (isCompileError ((limbsMulAddModGrouped (F := Pasta.PallasScalar) (H := Unit) (k := 2)
      0 2 ⟨#v[0, 0]⟩ (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4)).compile 6))
  expect "AUD-35 guard: limbsMulAddModGrouped rejects k * 2^w > 2^cw (k=4, w=64, cw=65)"
    (isCompileError ((limbsMulAddModGrouped (F := Pasta.PallasScalar) (H := Unit) (k := 4)
      64 65 pLimbs (pubLimbs 4 0) (pubLimbs 4 4) (pubLimbs 4 8)).compile 12))
  expect "AUD-35 guard: limbsMulAddModGrouped rejects 2^(2*w + cw + 3) > modulus (even when 2^w ≤ modulus)"
    (isCompileError ((limbsMulAddModGrouped (F := Fp 101) (H := Unit) (k := 2)
      2 3 (natToLimbs 2 2 5) (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4)).compile 6))
  expect "AUD-35 guard (Pasta): limbsMulAddModGrouped rejects 2^(2*85 + 87 + 3) > Pasta.q"
    (isCompileError ((limbsMulAddModGrouped (F := Pasta.PallasScalar) (H := Unit) (k := 4)
      85 87 (natToLimbs 4 85 Pasta.p) (pubLimbs 4 0) (pubLimbs 4 4) (pubLimbs 4 8)).compile 12))
  expect "AUD-35 guard: limbsMulAddModGrouped rejects zero modulus"
    (isCompileError ((limbsMulAddModGrouped (F := Pasta.PallasScalar) (H := Unit) (k := 4)
      64 66 (natToLimbs 4 64 0) (pubLimbs 4 0) (pubLimbs 4 4) (pubLimbs 4 8)).compile 12))
  expect "AUD-35 guard: limbsMulAddModGrouped rejects out-of-range modulus limb"
    (isCompileError ((limbsMulAddModGrouped (F := Pasta.PallasScalar) (H := Unit) (k := 2)
      4 6 ⟨#v[((16 : Nat) : Pasta.PallasScalar), 0]⟩ (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4)).compile 6))

  -- AUD-34: `assertLimbsCanonicalFast` positive, boundary, out-of-range limb, and forged-witness tests
  let canonFast7C ← compile! (F := Pasta.PallasScalar) (H := Unit) 2
    (assertLimbsCanonicalFast 4 m7 (pubLimbs 2 0))
  expect "AUD-34 assertLimbsCanonicalFast(k=2, w=4, m=7): accepts {0,1,6} and rejects {7,8,9,16,255} + out-of-range limb"
    ([0, 1, 6].all (fun v => (canonFast7C.check () (natToLimbs (F := Pasta.PallasScalar) 2 4 v).limbs.toArray).isEmpty) &&
     [7, 8, 9, 16, 255].all (fun v => !(canonFast7C.check () (natToLimbs (F := Pasta.PallasScalar) 2 4 v).limbs.toArray).isEmpty) &&
     !(canonFast7C.check () #[((16 : Nat) : Pasta.PallasScalar), 0]).isEmpty)
  let canonFast7Wit := canonFast7C.witgen () (natToLimbs (F := Pasta.PallasScalar) 2 4 7).limbs.toArray
  expect "AUD-34 assertLimbsCanonicalFast(m=7): forged witness for x = 7 (tampered cmp wire) rejected"
    (!canonFast7C.shape.isSat (R1CS.assemble canonFast7Wit (natToLimbs (F := Pasta.PallasScalar) 2 4 7).limbs.toArray) &&
     !canonFast7C.shape.isSat
       (R1CS.assemble (canonFast7Wit.set! (canonFast7Wit.size - 1) 1)
         (natToLimbs (F := Pasta.PallasScalar) 2 4 7).limbs.toArray))

  let canonFast16C ← compile! (F := Pasta.PallasScalar) (H := Unit) 2
    (assertLimbsCanonicalFast 4 m16 (pubLimbs 2 0))
  let canonFast0C ← compile! (F := Pasta.PallasScalar) (H := Unit) 2
    (assertLimbsCanonicalFast 4 m0 (pubLimbs 2 0))
  expect "AUD-34 assertLimbsCanonicalFast(m=16 / m=0): edge bounds exact"
    ([0, 15].all (fun v => (canonFast16C.check () (natToLimbs (F := Pasta.PallasScalar) 2 4 v).limbs.toArray).isEmpty) &&
     [16, 17, 255].all (fun v => !(canonFast16C.check () (natToLimbs (F := Pasta.PallasScalar) 2 4 v).limbs.toArray).isEmpty) &&
     !(canonFast0C.check () (natToLimbs (F := Pasta.PallasScalar) 2 4 0).limbs.toArray).isEmpty)

  let canonFastQC ← compile! (F := Pasta.VestaScalar) (H := Unit) 4
    (assertLimbsCanonicalFast 64 qLimbs (pubLimbs 4 0))
  let canonBaseQC ← compile! (F := Pasta.VestaScalar) (H := Unit) 4 (do
    assertLimbsRange 64 (pubLimbs 4 0)
    assertLimbsLessThanConst 64 qLimbs (pubLimbs 4 0))
  expect "AUD-34 assertLimbsCanonicalFast(Pasta.q): fewer constraints than baseline, zero blowupWarnings, accepts 0/q-1, rejects q/q+1/limb>=2^64"
    (canonFastQC.shape.numConstraints < canonBaseQC.shape.numConstraints &&
     canonFastQC.blowupWarnings.isEmpty &&
     (canonFastQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 0).limbs.toArray).isEmpty &&
     (canonFastQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 (Pasta.q - 1)).limbs.toArray).isEmpty &&
     !(canonFastQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 Pasta.q).limbs.toArray).isEmpty &&
     !(canonFastQC.check () (natToLimbs (F := Pasta.VestaScalar) 4 64 (Pasta.q + 1)).limbs.toArray).isEmpty &&
     !(canonFastQC.check () #[((2 ^ 64 : Nat) : Pasta.VestaScalar), 0, 0, 0]).isEmpty)

  let canonFastPC ← compile! (F := Pasta.PallasScalar) (H := Unit) 4
    (assertLimbsCanonicalFast 64 pLimbs (pubLimbs 4 0))
  expect "AUD-34 assertLimbsCanonicalFast(Pasta.p): zero blowupWarnings, accepts p-1, rejects p & limb>=2^64"
    (canonFastPC.blowupWarnings.isEmpty &&
     (canonFastPC.check () (natToLimbs (F := Pasta.PallasScalar) 4 64 (Pasta.p - 1)).limbs.toArray).isEmpty &&
     !(canonFastPC.check () (natToLimbs (F := Pasta.PallasScalar) 4 64 Pasta.p).limbs.toArray).isEmpty &&
     !(canonFastPC.check () #[((2 ^ 64 : Nat) : Pasta.PallasScalar), 0, 0, 0]).isEmpty)

  expect "AUD-34 assertLimbsCanonicalFast: compile-time guards"
    (isCompileError ((assertLimbsCanonicalFast (F := Fp 13) (H := Unit) 4
      ⟨#v[1, 0]⟩ (pubLimbs 2 0)).compile 2) &&
     isCompileError ((assertLimbsCanonicalFast (F := Fp 101) (H := Unit) 2
      ⟨#v[((4 : Nat) : Fp 101), 0]⟩ (pubLimbs 2 0)).compile 2))

  -- AUD-34: `limbsMulAddModFast` positive tests (Pasta grouped path + small-field fallback)
  let mulAddFastPallasC ← compile! (F := Pasta.PallasScalar) (H := Unit) 16 (do
    let out ← limbsMulAddModFast 64 66 pLimbs (pubLimbs 4 0) (pubLimbs 4 4) (pubLimbs 4 8)
    assertLimbsEq out (pubLimbs 4 12))
  checkStats failed "AUD-34 limbsMulAddModFast(k=4, w=64, cw=66, mod p / PallasScalar)" mulAddFastPallasC
  expect "AUD-34 limbsMulAddModFast(PallasScalar): saves >3000c vs baseline limbsMulAddMod"
    (mulAddFastPallasC.shape.numConstraints + 3000 < mulAddPallasC.shape.numConstraints)
  for (x1, r, x2) in pallasCases do
    let x1L : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 x1
    let rL  : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 r
    let x2L : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 x2
    let expL : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 ((x1 + r * x2) % Pasta.p)
    let pub := x1L.limbs.toArray ++ rL.limbs.toArray ++ x2L.limbs.toArray ++ expL.limbs.toArray
    expect s!"AUD-34 limbsMulAddModFast(PallasScalar, mod p): ({x1 % 1000} + {r % 1000} * {x2 % 1000}) % p"
      (mulAddFastPallasC.check () pub).isEmpty
  -- Quotient >= 2 * B^k overflow cannot pass in grouped fast path either:
  expect "AUD-34 limbsMulAddModFast(PallasScalar, mod p): quotient overflow >= 2 * B^k rejected"
    (!(mulAddFastPallasC.check ()
      ((natToLimbs (F := Pasta.PallasScalar) 4 64 (Pasta.p / 3)).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64 (2 ^ 256 - 1)).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64 (2 ^ 256 - 1)).limbs.toArray ++
       (natToLimbs (F := Pasta.PallasScalar) 4 64
         (((Pasta.p / 3) + (2 ^ 256 - 1) * (2 ^ 256 - 1)) % Pasta.p)).limbs.toArray)).isEmpty)

  let mulAddFastVestaC ← compile! (F := Pasta.VestaScalar) (H := Unit) 16 (do
    let out ← limbsMulAddModFast 64 66 qLimbs (pubLimbs 4 0) (pubLimbs 4 4) (pubLimbs 4 8)
    assertLimbsEq out (pubLimbs 4 12))
  checkStats failed "AUD-34 limbsMulAddModFast(k=4, w=64, cw=66, mod q / VestaScalar)" mulAddFastVestaC
  for (x1, r, x2) in vestaCases do
    let x1L : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 x1
    let rL  : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 r
    let x2L : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 x2
    let expL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 ((x1 + r * x2) % Pasta.q)
    let pub := x1L.limbs.toArray ++ rL.limbs.toArray ++ x2L.limbs.toArray ++ expL.limbs.toArray
    expect s!"AUD-34 limbsMulAddModFast(VestaScalar, mod q): ({x1 % 1000} + {r % 1000} * {x2 % 1000}) % q"
      (mulAddFastVestaC.check () pub).isEmpty

  -- Small-field fallback path of limbsMulAddModFast (Fp 1009, k=2, w=2, cw=3: 2^(w+cw)=32 <= 1009 < 1024=2^(2w+cw+3))
  let mSmall1009 : Limbs 2 (Fp 1009) := natToLimbs 2 2 11
  let mulAddFastFallbackC ← compile! (F := Fp 1009) (H := Unit) 8 (do
    let out ← limbsMulAddModFast 2 3 mSmall1009 (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4)
    assertLimbsEq out (pubLimbs 2 6))
  expect "AUD-34 limbsMulAddModFast(Fp 1009 fallback): accepts (3 + 5 * 6) % 11 = 0 and rejects wrong rem = 1"
    ((mulAddFastFallbackC.check ()
        ((natToLimbs (F := Fp 1009) 2 2 3).limbs.toArray ++
         (natToLimbs (F := Fp 1009) 2 2 5).limbs.toArray ++
         (natToLimbs (F := Fp 1009) 2 2 6).limbs.toArray ++
         (natToLimbs (F := Fp 1009) 2 2 0).limbs.toArray)).isEmpty &&
     !(mulAddFastFallbackC.check ()
        ((natToLimbs (F := Fp 1009) 2 2 3).limbs.toArray ++
         (natToLimbs (F := Fp 1009) 2 2 5).limbs.toArray ++
         (natToLimbs (F := Fp 1009) 2 2 6).limbs.toArray ++
         (natToLimbs (F := Fp 1009) 2 2 1).limbs.toArray)).isEmpty)

  -- AUD-34 / AUD-2-style forged-witness regressions on `limbsMulAddModFast` (grouped path):
  -- w = 4, cw = 6, k = 2, m = 7 over Pasta.PallasScalar (2^(2*4+6+3) = 2^17 <= Pasta.q, so grouped path runs!)
  -- Input: x1 = 3, r = 5, x2 = 6 => x1 + r * x2 = 33 = 4 * 7 + 5 (honest qLo=4, qHi=0, rem=5).
  -- Forgery 1 (non-canonical rem >= m): qLo = 3, qHi = 0, rem = 12 (3*7 + 12 = 33, algebraically exact!).
  -- Forgery 2 (wrong rem / arithmetic mismatch): qLo = 4, qHi = 0, rem = 6.
  -- Forgery 3 (non-boolean qHi = 2 alias): qLo = 4, qHi = 2, rem = 5.
  let maFastSmallC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← limbsMulAddModFast 4 6 m7 (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4)
    assertLimbsEq out (pubLimbs 2 6))
  let x1_3 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 3
  let r_5  : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 5
  let x2_6 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 6
  let remHon5 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 5
  let remNonCanon12 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 12
  let remWrong6 : Limbs 2 Pasta.PallasScalar := natToLimbs 2 4 6
  let pubMaHon := x1_3.limbs.toArray ++ r_5.limbs.toArray ++ x2_6.limbs.toArray ++ remHon5.limbs.toArray
  let pubMaNonCanon := x1_3.limbs.toArray ++ r_5.limbs.toArray ++ x2_6.limbs.toArray ++ remNonCanon12.limbs.toArray
  let pubMaWrong := x1_3.limbs.toArray ++ r_5.limbs.toArray ++ x2_6.limbs.toArray ++ remWrong6.limbs.toArray
  expect "AUD-34 limbsMulAddModFast(k=2,w=4,m=7): accepts honest (3 + 5*6) % 7 = 5"
    (maFastSmallC.check () pubMaHon).isEmpty

  let forgedNonCanonGenC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← forgedMulAddModGroupedGen 4 6 m7 (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4) 3 0 12
    assertLimbsEq out (pubLimbs 2 6))
  expect "AUD-34 limbsMulAddModFast: forged generator shape matches limbsMulAddModFast"
    (maFastSmallC.shape.numConstraints == forgedNonCanonGenC.shape.numConstraints &&
     maFastSmallC.shape.numAux == forgedNonCanonGenC.shape.numAux)
  let forgedNonCanonFails := forgedNonCanonGenC.check () pubMaNonCanon
  let forgedNonCanonWit := forgedNonCanonGenC.witgen () pubMaNonCanon
  -- Locate the final aux wire of `assertLimbsCanonicalFast` right inside the grouped circuit prefix
  let canonPrefixC ← compile! (F := Pasta.PallasScalar) (H := Unit) 6 (do
    let qLo : Limbs 2 (Lin Pasta.PallasScalar) := ⟨← allocN 2 fun _ _ => #v[0, 0]⟩
    let qHi ← alloc fun _ _ => (0 : Pasta.PallasScalar)
    let rem : Limbs 2 (Lin Pasta.PallasScalar) := ⟨← allocN 2 fun _ _ => #v[0, 0]⟩
    assertLimbsRange 4 qLo
    assertBool qHi "mulAddMod qHi is boolean"
    assertLimbsCanonicalFast 4 m7 rem)
  let forgedNonCanonWitTampered := forgedNonCanonWit.set! (canonPrefixC.shape.numAux - 1) 1
  expect "AUD-34 limbsMulAddModFast (AUD-2 forgery): forged (q=3, rem=12 >= m) fails ONLY < bound & is rejected by R1CS.isSat (even if cmp wire tampered)"
    (forgedNonCanonFails.size == 1 &&
     !maFastSmallC.shape.isSat (R1CS.assemble forgedNonCanonWit pubMaNonCanon) &&
     !maFastSmallC.shape.isSat (R1CS.assemble forgedNonCanonWitTampered pubMaNonCanon))

  let forgedWrongGenC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← forgedMulAddModGroupedGen 4 6 m7 (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4) 4 0 6
    assertLimbsEq out (pubLimbs 2 6))
  let forgedWrongWit := forgedWrongGenC.witgen () pubMaWrong
  expect "AUD-34 limbsMulAddModFast: forged wrong remainder (q=4, rem=6) rejected by R1CS.isSat"
    (!maFastSmallC.shape.isSat (R1CS.assemble forgedWrongWit pubMaWrong))

  let forgedQHiGenC ← compile! (F := Pasta.PallasScalar) (H := Unit) 8 (do
    let out ← forgedMulAddModGroupedGen 4 6 m7 (pubLimbs 2 0) (pubLimbs 2 2) (pubLimbs 2 4) 4 2 5
    assertLimbsEq out (pubLimbs 2 6))
  let forgedQHiWit := forgedQHiGenC.witgen () pubMaHon
  expect "AUD-34 limbsMulAddModFast: forged non-boolean qHi = 2 alias rejected by R1CS.isSat"
    (!maFastSmallC.shape.isSat (R1CS.assemble forgedQHiWit pubMaHon))

  failed.get

end Tests.GadgetsNonNative
