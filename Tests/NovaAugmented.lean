module

public import Lurk.Circuit.Check
public import Lurk.Nova.Augmented

/-!
# Runtime tests for Nova Primary and Secondary Augmented Step Circuits

Compiles and executes both `primaryAugmentedBody` (over `VestaFp`, with concrete cubic step
circuit `z ↦ z³ + z + 5` and an advice-carrying step circuit `StepCircuitWithAdvice`) and
`secondaryAugmentedBody` (over `PallasFp`), checking:
- Zero `blowupWarnings` and exact public-input shape (`numPub = 2`);
- Full 2-step mutually recursive IVC cycle (`i = 0` Primary → `i = 0` Secondary → `i = 1` Primary →
  `i = 1` Secondary) matching native `ivcHashPrimary` / `ivcHashSecondary` and `cycleNovaNIFSVerify`
  bit-for-bit;
- Negative rejection tests covering every base-case, recursive-hash, NIFS on-curve/canonical,
  250-bit cross-field forwarding, and public-IO constraint.
-/

public section

namespace Tests.NovaAugmented

open Lurk
open Lurk.Nova

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def unwrap! {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"compilation failed: {e}")

/-- Concrete pure step circuit `z ↦ z³ + z + 5` (arity 1, 2 constraints). -/
private def cubicStep : StepCircuit 1 where
  synthesize z := scope "cubicStep" do
    let x := z[0]
    let x2 ← square x
    let x3 ← mul x2 x
    pure #v[x3 + x + .const (VestaFp.ofNat 5)]

private def cubicNative (x : VestaFp) : VestaFp :=
  x * x * x + x + VestaFp.ofNat 5

/-- Advice-carrying step circuit: reads a square-root hint `r : VestaFp` from `UserH`, constrains
`r² = z[0]`, and outputs `z' = #v[r + 1]`. -/
private def sqrtHintStep : StepCircuitWithAdvice 1 VestaFp where
  synthesize getHint z := scope "sqrtHintStep" do
    let r ← alloc fun h _ => getHint h
    let r2 ← square r
    assertEq r2 z[0] "r^2 = z"
    pure #v[r + 1]

/-- Run all Nova augmented step circuit tests. Returns failure count. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed
  IO.println "\n--- Nova Primary & Secondary Augmented Step Circuits ---"

  let hr2 : 0 < 2 := by omega

  -- 1. Compile Primary (cubicStep) and Secondary augmented circuits.
  let primC ← unwrap! (compilePrimaryAugmentedPure cubicStep)
  let secC ← unwrap! compileSecondaryAugmented

  expect "augmented: Primary numPub = 2 & 0 blowupWarnings"
    (primC.shape.numPub == 2 && primC.blowupWarnings.isEmpty)
  expect "augmented: Secondary numPub = 2 & 0 blowupWarnings"
    (secC.shape.numPub == 2 && secC.blowupWarnings.isEmpty)
  IO.println s!"  [metrics] Primary(cubic): constraints={primC.shape.numConstraints}, \
    allocs={primC.shape.numAux}, pub={primC.shape.numPub}, warns={primC.blowupWarnings.size}"
  IO.println s!"  [metrics] Secondary:      constraints={secC.shape.numConstraints}, \
    allocs={secC.shape.numAux}, pub={secC.shape.numPub}, warns={secC.blowupWarnings.size}"

  -- Shared public-parameter digests (simulated distinct values in each field).
  let ppP : VestaFp := VestaFp.ofNat 0x123456789abcdef
  let ppS : PallasFp := PallasFp.ofNat 0x123456789abcdef

  -- Stand-in valid on-curve commitments for Primary (on Pallas, base PallasFp) and
  -- Secondary (on Vesta, base VestaFp).
  let palG : CurvePoint PallasFp := Pallas.Affine.generator.toCurvePoint
  let palG2 : CurvePoint PallasFp := pointDouble palG
  let palG3 : CurvePoint PallasFp := pointAdd palG2 palG
  let vesG : CurvePoint VestaFp := Vesta.Affine.generator.toCurvePoint
  let vesG2 : CurvePoint VestaFp := pointDouble vesG

  -- 2. Full 2-step mutually recursive IVC cycle:
  --    Step 0 Primary -> Step 0 Secondary -> Step 1 Primary -> Step 1 Secondary.
  let z0 : Vector VestaFp 1 := #v[VestaFp.ofNat 3]
  let z1 : Vector VestaFp 1 := #v[cubicNative z0[0]]
  let z2 : Vector VestaFp 1 := #v[cubicNative z1[0]]

  -- === Step 0: Primary (i = 0) ===
  let rP0 : VestaFp := VestaFp.ofNat 0x51525354
  let rS0 : PallasFp := PallasFp.ofNat 0x61626364
  let rP1 : VestaFp := VestaFp.ofNat 0x71727374
  let rS1 : PallasFp := PallasFp.ofNat 0x81828384
  let U2_0 : CycleRelaxedR1CSInstance 2 4 VestaFp := defaultCycleRelaxedInstance 2 4
  let advP0 : PrimaryAdvice 1 Unit := PrimaryAdvice.mkBase () ppP z0 rP0
  let hP0 : VestaFp := ivcHashPrimary ppP 1 z0 z1 U2_0 rP0
  let pubP0 : Array VestaFp := #[hP0, 0]
  expect "Primary i=0 (base case): honest witness satisfies all constraints (check & isSatPub)"
    ((primC.check advP0 pubP0).isEmpty &&
     primC.isSatPub (In := Vec 2) advP0 #v[hP0, 0])

  -- === Step 0: Secondary (i = 0) ===
  let U1_0 : CycleRelaxedR1CSInstance 2 4 PallasFp := defaultCycleRelaxedInstance 2 4
  let u1_0 : CycleR1CSInstance 2 4 PallasFp :=
    ⟨palG, #v[natToLimbs 4 64 hP0.toNat, defaultZeroLimbs 4]⟩
  let commT1_0 : CurvePoint PallasFp := CurvePoint.inf
  let advS0 : SecondaryAdvice := SecondaryAdvice.mkBase ppS u1_0 commT1_0 rS0
  let U1_1 : CycleRelaxedR1CSInstance 2 4 PallasFp :=
    cycleNovaNIFSVerify hr2 Pallas.poseidonT3Params 64 qLimbsPallas 128
      ⟨ppS, U1_0, u1_0, commT1_0⟩
  let hS0 : PallasFp := ivcHashSecondary ppS 1 U1_1 rS0
  let pubS0 : Array PallasFp := #[PallasFp.ofNat hP0.toNat, hS0]
  expect "Secondary i=0 (base case): honest witness folds u1_0 & matches native hashes (check & isSatPub)"
    ((secC.check advS0 pubS0).isEmpty &&
     secC.isSatPub (In := Vec 2) advS0 #v[PallasFp.ofNat hP0.toNat, hS0])

  -- === Step 1: Primary (i = 1) ===
  let u2_0 : CycleR1CSInstance 2 4 VestaFp :=
    ⟨vesG, #v[natToLimbs 4 64 hP0.toNat, natToLimbs 4 64 hS0.toNat]⟩
  let commT2_0 : CurvePoint VestaFp := vesG2
  let advP1 : PrimaryAdvice 1 Unit :=
    { userAdvice := ()
      ppDigest := ppP
      i := VestaFp.ofNat 1
      z0 := z0
      zi := z1
      U2 := U2_0
      u2 := u2_0
      commT2 := commT2_0
      ri := rP0
      rNext := rP1 }
  let U2_1 : CycleRelaxedR1CSInstance 2 4 VestaFp :=
    cycleNovaNIFSVerify hr2 Vesta.poseidonT3Params 64 pLimbsVesta 128
      ⟨ppP, U2_0, u2_0, commT2_0⟩
  let hP1 : VestaFp := ivcHashPrimary ppP 2 z0 z2 U2_1 rP1
  let pubP1 : Array VestaFp := #[hP1, VestaFp.ofNat hS0.toNat]
  expect "Primary i=1 (recursive step): honest witness verifies hIn, folds u2_0, steps F"
    (primC.check advP1 pubP1).isEmpty

  -- === Step 1: Secondary (i = 1) ===
  let u1_1 : CycleR1CSInstance 2 4 PallasFp :=
    ⟨palG2, #v[natToLimbs 4 64 hP1.toNat, natToLimbs 4 64 hS0.toNat]⟩
  let commT1_1 : CurvePoint PallasFp := palG3
  let advS1 : SecondaryAdvice :=
    { ppDigest := ppS
      i := PallasFp.ofNat 1
      U1 := U1_1
      u1 := u1_1
      commT1 := commT1_1
      ri := rS0
      rNext := rS1 }
  let U1_2 : CycleRelaxedR1CSInstance 2 4 PallasFp :=
    cycleNovaNIFSVerify hr2 Pallas.poseidonT3Params 64 qLimbsPallas 128
      ⟨ppS, U1_1, u1_1, commT1_1⟩
  let hS1 : PallasFp := ivcHashSecondary ppS 2 U1_2 rS1
  let pubS1 : Array PallasFp := #[PallasFp.ofNat hP1.toNat, hS1]
  expect "Secondary i=1 (recursive step): honest witness verifies hIn, folds u1_1, forwards hP1"
    (secC.check advS1 pubS1).isEmpty

  -- 3. Negative tests: Primary i = 0.
  let badZiBase := { advP0 with zi := #v[z0[0] + 1] }
  let hP0BadZi := ivcHashPrimary ppP 1 z0 #v[cubicNative (z0[0] + 1)] U2_0 rP0
  expect "Primary i=0 negative: z_i ≠ z_0 rejected"
    (!(primC.check badZiBase #[hP0BadZi, 0]).isEmpty)
  expect "Primary i=0 negative: wrong pubIO[0] rejected"
    (!(primC.check advP0 #[hP0 + 1, 0]).isEmpty)
  expect "Primary i=0 negative: non-zero pubIO[1] rejected"
    (!(primC.check advP0 #[hP0, 1]).isEmpty)

  -- 4. Negative tests: Primary i = 1.
  let badU2X0 : CycleR1CSInstance 2 4 VestaFp :=
    { u2_0 with x := #v[natToLimbs 4 64 (hP0.toNat + 1), u2_0.x[1]] }
  let U2_1BadX0 := cycleNovaNIFSVerify hr2 Vesta.poseidonT3Params 64 pLimbsVesta 128
    ⟨ppP, U2_0, badU2X0, commT2_0⟩
  let hP1BadX0 := ivcHashPrimary ppP 2 z0 z2 U2_1BadX0 rP1
  expect "Primary i=1 negative: wrong u2.x[0] (hIn mismatch) rejected"
    (!(primC.check { advP1 with u2 := badU2X0 } #[hP1BadX0, VestaFp.ofNat hS0.toNat]).isEmpty)
  expect "Primary i=1 negative: wrong ri salt (hIn mismatch, D62) rejected"
    (!(primC.check { advP1 with ri := rP0 + 1 } pubP1).isEmpty)
  expect "Primary i=1 negative: wrong rNext salt (hOut mismatch, D62) rejected"
    (!(primC.check { advP1 with rNext := rP1 + 1 } pubP1).isEmpty)
  expect "Primary i=1 negative: wrong pubIO[0] rejected"
    (!(primC.check advP1 #[hP1 + 1, VestaFp.ofNat hS0.toNat]).isEmpty)
  expect "Primary i=1 negative: wrong pubIO[1] (forwarded secondary hash) rejected"
    (!(primC.check advP1 #[hP1, VestaFp.ofNat hS0.toNat + 1]).isEmpty)
  let offCurveVes : CurvePoint VestaFp := ⟨VestaFp.ofNat 1, VestaFp.ofNat 1, 0⟩
  expect "Primary i=1 negative: off-curve u2.commW rejected"
    (!(primC.check { advP1 with u2 := { u2_0 with commW := offCurveVes } } pubP1).isEmpty)
  expect "Primary i=1 negative: off-curve commT2 rejected"
    (!(primC.check { advP1 with commT2 := offCurveVes } pubP1).isEmpty)
  let nonCanonU2 : CycleR1CSInstance 2 4 VestaFp :=
    { u2_0 with x := #v[u2_0.x[0], pLimbsVesta] }
  expect "Primary i=1 negative: non-canonical u2.x[1] = Pasta.p rejected"
    (!(primC.check { advP1 with u2 := nonCanonU2 }
      #[hP1, VestaFp.ofNat Pasta.p]).isEmpty)

  -- 5. Negative tests: Secondary i = 0.
  let nonDefU1 : CycleRelaxedR1CSInstance 2 4 PallasFp := { U1_0 with u := 1 }
  let U1_1BadDef := cycleNovaNIFSVerify hr2 Pallas.poseidonT3Params 64 qLimbsPallas 128
    ⟨ppS, nonDefU1, u1_0, commT1_0⟩
  expect "Secondary i=0 negative: U1 ≠ default rejected"
    (!(secC.check { advS0 with U1 := nonDefU1 }
      #[PallasFp.ofNat hP0.toNat, ivcHashSecondary ppS 1 U1_1BadDef rS0]).isEmpty)
  let badU1X1Base : CycleR1CSInstance 2 4 PallasFp :=
    { u1_0 with x := #v[u1_0.x[0], natToLimbs 4 64 1] }
  let U1_1BadX1 := cycleNovaNIFSVerify hr2 Pallas.poseidonT3Params 64 qLimbsPallas 128
    ⟨ppS, U1_0, badU1X1Base, commT1_0⟩
  expect "Secondary i=0 negative: u1.x[1] ≠ 0 rejected"
    (!(secC.check { advS0 with u1 := badU1X1Base }
      #[PallasFp.ofNat hP0.toNat, ivcHashSecondary ppS 1 U1_1BadX1 rS0]).isEmpty)
  expect "Secondary i=0 negative: wrong pubIO[0] rejected"
    (!(secC.check advS0 #[PallasFp.ofNat hP0.toNat + 1, hS0]).isEmpty)
  expect "Secondary i=0 negative: wrong pubIO[1] rejected"
    (!(secC.check advS0 #[PallasFp.ofNat hP0.toNat, hS0 + 1]).isEmpty)
  -- Overflow 2^250 in u1.x[0] rejected by `assertNativeMatchesLimbs 64 250`.
  let over250U1 : CycleR1CSInstance 2 4 PallasFp :=
    ⟨palG, #v[natToLimbs 4 64 (2 ^ novaHashBits), defaultZeroLimbs 4]⟩
  let U1_1Over := cycleNovaNIFSVerify hr2 Pallas.poseidonT3Params 64 qLimbsPallas 128
    ⟨ppS, U1_0, over250U1, commT1_0⟩
  expect "Secondary i=0 negative: u1.x[0] = 2^250 rejected by 250-bit limbs bridge"
    (!(secC.check (SecondaryAdvice.mkBase ppS over250U1 commT1_0 rS0)
      #[PallasFp.ofNat (2 ^ novaHashBits), ivcHashSecondary ppS 1 U1_1Over rS0]).isEmpty)

  -- 6. Negative tests: Secondary i = 1.
  let badU1X1Rec : CycleR1CSInstance 2 4 PallasFp :=
    { u1_1 with x := #v[u1_1.x[0], natToLimbs 4 64 (hS0.toNat + 1)] }
  let U1_2BadX1 := cycleNovaNIFSVerify hr2 Pallas.poseidonT3Params 64 qLimbsPallas 128
    ⟨ppS, U1_1, badU1X1Rec, commT1_1⟩
  expect "Secondary i=1 negative: wrong u1.x[1] (hIn mismatch) rejected"
    (!(secC.check { advS1 with u1 := badU1X1Rec }
      #[PallasFp.ofNat hP1.toNat, ivcHashSecondary ppS 2 U1_2BadX1 rS1]).isEmpty)
  expect "Secondary i=1 negative: wrong ri salt (hIn mismatch, D62) rejected"
    (!(secC.check { advS1 with ri := rS0 + 1 } pubS1).isEmpty)
  expect "Secondary i=1 negative: wrong rNext salt (hOut mismatch, D62) rejected"
    (!(secC.check { advS1 with rNext := rS1 + 1 } pubS1).isEmpty)
  expect "Secondary i=1 negative: wrong pubIO[0] rejected"
    (!(secC.check advS1 #[PallasFp.ofNat hP1.toNat + 1, hS1]).isEmpty)
  expect "Secondary i=1 negative: wrong pubIO[1] rejected"
    (!(secC.check advS1 #[PallasFp.ofNat hP1.toNat, hS1 + 1]).isEmpty)
  let offCurvePal : CurvePoint PallasFp := ⟨PallasFp.ofNat 1, PallasFp.ofNat 1, 0⟩
  expect "Secondary i=1 negative: off-curve u1.commW rejected"
    (!(secC.check { advS1 with u1 := { u1_1 with commW := offCurvePal } } pubS1).isEmpty)
  expect "Secondary i=1 negative: off-curve commT1 rejected"
    (!(secC.check { advS1 with commT1 := offCurvePal } pubS1).isEmpty)

  -- 7. Advice-carrying step circuit (`StepCircuitWithAdvice 1 VestaFp`).
  let hintC ← unwrap! (compilePrimaryAugmented sqrtHintStep)
  let z0Hint : Vector VestaFp 1 := #v[VestaFp.ofNat 49]
  let z1Hint : Vector VestaFp 1 := #v[VestaFp.ofNat 8]
  let hHint := ivcHashPrimary ppP 1 z0Hint z1Hint U2_0
  expect "Primary (StepCircuitWithAdvice): 0 blowupWarnings, valid hint accepted, bad hint rejected"
    (hintC.blowupWarnings.isEmpty &&
     (hintC.check (PrimaryAdvice.mkBase (VestaFp.ofNat 7) ppP z0Hint) #[hHint, 0]).isEmpty &&
     !(hintC.check (PrimaryAdvice.mkBase (VestaFp.ofNat 6) ppP z0Hint) #[hHint, 0]).isEmpty)

  failed.get

end Tests.NovaAugmented
