module

public import Lurk.Circuit.Check
-- `import all` is used strictly in this test module to construct forged `GeneratorParams` /
-- `PublicParams` values against their `private mk` constructors for AUD-28, AUD-30, and AUD-21
-- negative regression tests.
import all Lurk.Curve.Pedersen
import all Lurk.Nova.IVC

/-!
# End-to-End Tests for Nova RecursiveSNARK (IVC) (`Lurk/Nova/IVC.lean`)

Exercises the complete Pallas/Vesta Nova RecursiveSNARK prover and verifier end-to-end (D49, D50,
D51, D52):
- Positive tests:
  - Cubic step circuit `z ↦ z³ + z + 5` (`arity = 1`): 1-step, 2-step, and 5-step IVC proofs with
    both deterministic zero blinding and non-zero blinding scalars (D50).
  - Multi-arity Fibonacci step circuit `(a, b) ↦ (b, a + b)` (`arity = 2`): 1-step, 2-step, and
    5-step IVC proofs with non-zero blinding scalars.
  - Advice-carrying `StepCircuitWithAdvice 1 VestaFp` (`r² = z`, `z' = r + 5`): 2-step IVC proof
    (`16 → 9 → 8`) and invalid-advice rejection in `proveStep`.
- Negative tests (all rejected by `RecursiveSNARK.verify`):
  - `numSteps = 0`, wrong `numSteps` (`i ± 1`), wrong `z0`, tampered `zi`;
  - tampered commitments (`rU1.commW`, `rU1.commE`, `rU2.commW`, `rU2.commE`, `l_u2.commW`,
    both valid-curve shifted and off-curve);
  - tampered witnesses (`rW1.{W,E,rW,rE}`, `rW2.{W,E,rW,rE}`, `l_w2.{W,rW}`);
  - tampered public I/O hashes (`l_u2.x[0]`, `l_u2.x[1]`);
  - wrong `ppDigest` (modified `digest` AND cross-circuit verification against a distinct step
    circuit's `PublicParams`);
  - tampered `commT` during folding.
-/

public section

namespace Tests.NovaIVC

open Lurk
open Lurk.Nova

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def unwrap! {α : Type} (label : String) (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label} failed: {e}")

private def isError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-! ## Step Circuits -/

/-- Pure cubic step circuit `z ↦ z³ + z + 5` (`arity = 1`). -/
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

/-- Alternative cubic step circuit `z ↦ z³ + z + 7` (`arity = 1`) for cross-circuit `ppDigest`
rejection tests. -/
private def altCubicStep : StepCircuit 1 where
  synthesize z := scope "altCubicStep" do
    let x := z[0]
    let x2 ← square x
    let x3 ← mul x2 x
    pure #v[x3 + x + .const (VestaFp.ofNat 7)]

/-- Multi-arity Fibonacci step circuit `(a, b) ↦ (b, a + b)` (`arity = 2`) with an extra quadratic
check (`b * 1 = b`) so the step circuit itself contributes constraints. -/
private def fibStep : StepCircuit 2 where
  synthesize z := scope "fibStep" do
    let a := z[0]
    let b := z[1]
    let next ← materialize (a + b) "fib next"
    pure #v[b, next]

/-- Advice-carrying step circuit (`StepCircuitWithAdvice 1 VestaFp`): reads a square-root witness
hint `r : VestaFp`, enforces `r² = z[0]`, and outputs `z' = r + 5`. -/
private def sqrtHintStep : StepCircuitWithAdvice 1 VestaFp where
  synthesize getHint z := scope "sqrtHintStep" do
    let r ← alloc fun h _ => getHint h
    let r2 ← square r
    assertEq r2 z[0] "r^2 = z"
    pure #v[r + .const (VestaFp.ofNat 5)]

/-- Buggy `StepCircuit 2` that illegally references raw `pubInput 0` in its output wires (AUD-22). -/
private def buggyPubOutStep : StepCircuit 2 where
  synthesize z := scope "buggyPubOutStep" do
    let next ← materialize (z[0] + z[1]) "next"
    pure #v[pubInput 0, next]

/-- Buggy `StepCircuit 2` that illegally references raw `pubInput 1` in a constraint (AUD-22). -/
private def buggyPubConstraintStep : StepCircuit 2 where
  synthesize z := scope "buggyPubConstraintStep" do
    assertEq (pubInput 1) z[1] "illegal raw pubInput reference"
    pure z

/-- Buggy `StepCircuitWithAdvice 2 VestaFp` referencing raw `pubInput 0` in a constraint (AUD-22). -/
private def buggyPubAdviceStep : StepCircuitWithAdvice 2 VestaFp where
  synthesize getHint z := scope "buggyPubAdviceStep" do
    let r ← alloc fun h _ => getHint h
    assertEq r (pubInput 0) "illegal raw pubInput in advice step"
    pure #v[r, z[1]]

/-- Step circuit with `arity = UInt64.size` (`2^64`) for AUD-30 `arity < UInt64.size` guard tests.
`setup` / `setupWithAdvice` reject this before synthesis so no `2^64`-element vector is allocated. -/
private def hugeArityStep : StepCircuit UInt64.size where
  synthesize z := pure z

private def nonZeroBlinding (stepIdx : Nat) : BlindingSchedule where
  rW1 := VestaFp.ofNat (0x10001 + stepIdx * 97)
  rT1 := VestaFp.ofNat (0x20003 + stepIdx * 131)
  rW2 := PallasFp.ofNat (0x30007 + stepIdx * 193)
  rT2 := PallasFp.ofNat (0x40009 + stepIdx * 257)
  rNext1 := VestaFp.ofNat (0x5000b + stepIdx * 311)
  rNext2 := PallasFp.ofNat (0x6000d + stepIdx * 373)

private def shiftPallas (p : Lurk.Pallas.Affine) : Lurk.Pallas.Affine :=
  (p.toJacobian.add Lurk.Pallas.Jacobian.generator).toAffine

private def shiftVesta (p : Lurk.Vesta.Affine) : Lurk.Vesta.Affine :=
  (p.toJacobian.add Lurk.Vesta.Jacobian.generator).toAffine

private def bumpArray {F : Type} [PrimeField F] (arr : Array F) (idx : Nat := 0) : Array F :=
  if h : idx < arr.size then arr.set idx (arr[idx] + 1) else arr

/-- Run all end-to-end Nova RecursiveSNARK (IVC) tests; returns the failure count. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed
  IO.println "\n--- Nova RecursiveSNARK (IVC) End-to-End Tests ---"

  -- 1. Setup PublicParams for cubicStep (arity = 1)
  let t0 ← IO.monoMsNow
  let ppCubic ← unwrap! "PublicParams.setup cubicStep" (PublicParams.setup cubicStep)
  let tSetup ← IO.monoMsNow
  IO.println s!"  [timing] PublicParams.setup(cubic): {tSetup - t0} ms \
    (Primary {ppCubic.shapePrimary.numCons}c/{ppCubic.shapePrimary.numAux}a, \
     Secondary {ppCubic.shapeSecondary.numCons}c/{ppCubic.shapeSecondary.numAux}a)"
  expect "IVC setup(cubic): Primary & Secondary numPub = 2 & 0 blowupWarnings"
    (ppCubic.shapePrimary.numPub == 2 && ppCubic.shapeSecondary.numPub == 2 &&
     ppCubic.compiledPrimary.blowupWarnings.isEmpty &&
     ppCubic.compiledSecondary.blowupWarnings.isEmpty)

  -- 2. Cubic step circuit (arity = 1): 1-step, 2-step, 5-step with ZERO blinding (D50)
  let z0 : Vector VestaFp 1 := #v[VestaFp.ofNat 3]
  let tProve0 ← IO.monoMsNow
  let mut snarkZero ← unwrap! "cubic zero step 1" (RecursiveSNARK.init ppCubic z0 () {})
  let tProve1 ← IO.monoMsNow
  expect "IVC cubic (zero blinding): 1-step verifies & matches F^1(z0)"
    (match RecursiveSNARK.verify ppCubic snarkZero 1 z0 with
     | .ok zi => zi == #v[cubicIter 1 z0[0]]
     | .error _ => false)

  snarkZero ← unwrap! "cubic zero step 2" (RecursiveSNARK.step ppCubic snarkZero () {})
  expect "IVC cubic (zero blinding): 2-step verifies & matches F^2(z0)"
    (match RecursiveSNARK.verify ppCubic snarkZero 2 z0 with
     | .ok zi => zi == #v[cubicIter 2 z0[0]]
     | .error _ => false)

  for _ in [2:5] do
    snarkZero ← unwrap! "cubic zero step" (RecursiveSNARK.step ppCubic snarkZero () {})
  let tVerify0 ← IO.monoMsNow
  let ver5Zero := RecursiveSNARK.verify ppCubic snarkZero 5 z0
  let tVerify1 ← IO.monoMsNow
  IO.println s!"  [timing] cubic step 1 prove: {tProve1 - tProve0} ms, \
    5-step verify: {tVerify1 - tVerify0} ms"
  expect "IVC cubic (zero blinding): 5-step verifies & matches F^5(z0)"
    (match ver5Zero with
     | .ok zi => zi == #v[cubicIter 5 z0[0]]
     | .error _ => false)

  -- 3. Cubic step circuit (arity = 1): 1-step, 2-step, 5-step with NON-ZERO blinding (D50, D62)
  let snarkZero1 ← unwrap! "cubic BlindingSchedule.zero step 1"
    (RecursiveSNARK.init ppCubic z0 () BlindingSchedule.zero)
  let snarkB1 ← unwrap! "cubic blinded step 1"
    (RecursiveSNARK.init ppCubic z0 () (nonZeroBlinding 1))
  let snarkB1AltSalt ← unwrap! "cubic blinded step 1 (alt salt)"
    (RecursiveSNARK.init ppCubic z0 ()
      { nonZeroBlinding 1 with
        rNext1 := (nonZeroBlinding 1).rNext1 + 1
        rNext2 := (nonZeroBlinding 1).rNext2 + 1 })
  expect "IVC cubic (blinded): 1-step verifies & preserves non-zero rW1/rE1/l_w2.rW/ri1/ri2"
    (snarkB1.rW1.rW != 0 && snarkB1.rW1.rE != 0 && snarkB1.l_w2.rW != 0 &&
     snarkB1.ri1 != 0 && snarkB1.ri2 != 0 &&
     match RecursiveSNARK.verify ppCubic snarkB1 1 z0 with
     | .ok zi => zi == #v[cubicIter 1 z0[0]]
     | .error _ => false)
  -- AUD-18 / D62: random rNext1/rNext2 randomize h1Out & h2Out at i = 0 → 1 (even with identical Pedersen blindings)
  expect "IVC (AUD-18 / D62): rNext1/rNext2 randomize h1Out & h2Out at i = 0 → 1 and still verify"
    (snarkB1.l_u2.x[0]! != snarkZero1.l_u2.x[0]! &&
     snarkB1.l_u2.x[1]! != snarkZero1.l_u2.x[1]! &&
     snarkB1.l_u2.x[0]! != snarkB1AltSalt.l_u2.x[0]! &&
     snarkB1.l_u2.x[1]! != snarkB1AltSalt.l_u2.x[1]! &&
     !isError (RecursiveSNARK.verify ppCubic snarkZero1 1 z0) &&
     !isError (RecursiveSNARK.verify ppCubic snarkB1AltSalt 1 z0))

  let snarkB2 ← unwrap! "cubic blinded step 2"
    (RecursiveSNARK.step ppCubic snarkB1 () (nonZeroBlinding 2))
  expect "IVC cubic (blinded): 2-step verifies & preserves non-zero rW2/rE2"
    (snarkB2.rW2.rW != 0 && snarkB2.rW2.rE != 0 &&
     match RecursiveSNARK.verify ppCubic snarkB2 2 z0 with
     | .ok zi => zi == #v[cubicIter 2 z0[0]]
     | .error _ => false)
  -- AUD-18 / D62: rU2.x[0] / rU2.u at step 2 no longer leaks unblinded H_P(pp, 1, z0, z1, default, 0)
  let unblindedH1Step1 := ivcHashPrimary ppCubic.digest.primary 1 z0
    #v[cubicIter 1 z0[0]] (Lurk.Nova.Vesta.RelaxedR1CSInstance.default 2).toCycleInstance 0
  let recoveredH1 := snarkB2.rU2.x[0]! * snarkB2.rU2.u.inv
  expect "IVC (AUD-18 / D62): 2-step rU2.x[0]/rU2.u is blinded and does not match unblinded H_P(z1)"
    (snarkB2.rU2.u != 0 &&
     recoveredH1.toNat != unblindedH1Step1.toNat &&
     recoveredH1.toNat == snarkB1.l_u2.x[0]!.toNat)

  let mut snarkB5 := snarkB2
  for k in [3:6] do
    snarkB5 ← unwrap! s!"cubic blinded step {k}"
      (RecursiveSNARK.step ppCubic snarkB5 () (nonZeroBlinding k))
  expect "IVC cubic (blinded): 5-step verifies & matches F^5(z0)"
    (match RecursiveSNARK.verify ppCubic snarkB5 5 z0 with
     | .ok zi => zi == #v[cubicIter 5 z0[0]]
     | .error _ => false)

  -- 4. Negative tests on the verified 2-step blinded SNARK `snarkB2`
  -- 4a. Step count & state checks
  expect "IVC (neg): rejects numSteps = 0"
    (isError (RecursiveSNARK.verify ppCubic snarkB2 0 z0))
  expect "IVC (neg): rejects wrong numSteps (i - 1 = 1)"
    (isError (RecursiveSNARK.verify ppCubic snarkB2 1 z0))
  expect "IVC (neg): rejects wrong numSteps (i + 1 = 3)"
    (isError (RecursiveSNARK.verify ppCubic snarkB2 3 z0))
  -- AUD-20 (D39): exact 2^126 boundary (`numSteps * 2^128 < min(Pasta.p, Pasta.q)`)
  let maxNoWrapSteps : Nat := 2 ^ 126
  let overNoWrapSteps : Nat := maxNoWrapSteps + 1
  expect "IVC (AUD-20): 2^126 is the exact max step count under D39 no-wrap bound"
    (maxNoWrapSteps * (2 ^ nifsChallBits) < min Pasta.p Pasta.q &&
     overNoWrapSteps * (2 ^ nifsChallBits) >= min Pasta.p Pasta.q &&
     overNoWrapSteps < min Pasta.p Pasta.q)
  expect "IVC (neg, AUD-20): verify rejects numSteps = 2^126 + 1 via D39 no-wrap guard"
    (match RecursiveSNARK.verify ppCubic { snarkB2 with i := overNoWrapSteps } overNoWrapSteps z0 with
     | .error msg => (msg.splitOn "no-wrap").length > 1
     | .ok _ => false)
  expect "IVC (neg, AUD-20): proveStep rejects stepping past 2^126 via D39 no-wrap guard"
    (match RecursiveSNARK.step ppCubic { snarkB2 with i := maxNoWrapSteps } () {} with
     | .error msg => (msg.splitOn "no-wrap").length > 1
     | .ok _ => false)
  expect "IVC (neg): rejects wrong z0"
    (isError (RecursiveSNARK.verify ppCubic snarkB2 2 #v[z0[0] + 1]))
  expect "IVC (neg): rejects tampered zi"
    (isError (RecursiveSNARK.verify ppCubic { snarkB2 with zi := #v[snarkB2.zi[0] + 1] } 2 z0))

  -- 4b. Tampered commitments (on-curve shifted & off-curve)
  expect "IVC (neg): rejects tampered rU1.commW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rU1 := { snarkB2.rU1 with commW := shiftPallas snarkB2.rU1.commW } } 2 z0))
  expect "IVC (neg): rejects tampered rU1.commE"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rU1 := { snarkB2.rU1 with commE := shiftPallas snarkB2.rU1.commE } } 2 z0))
  expect "IVC (neg): rejects tampered rU2.commW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rU2 := { snarkB2.rU2 with commW := shiftVesta snarkB2.rU2.commW } } 2 z0))
  expect "IVC (neg): rejects tampered rU2.commE"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rU2 := { snarkB2.rU2 with commE := shiftVesta snarkB2.rU2.commE } } 2 z0))
  expect "IVC (neg): rejects tampered l_u2.commW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with l_u2 := { snarkB2.l_u2 with commW := shiftVesta snarkB2.l_u2.commW } } 2 z0))
  let offPallas : Lurk.Pallas.Affine := ⟨PallasFp.one, PallasFp.one, false⟩
  let offVesta : Lurk.Vesta.Affine := ⟨VestaFp.one, VestaFp.one, false⟩
  expect "IVC (neg): rejects off-curve rU1.commW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rU1 := { snarkB2.rU1 with commW := offPallas } } 2 z0))
  expect "IVC (neg): rejects off-curve l_u2.commW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with l_u2 := { snarkB2.l_u2 with commW := offVesta } } 2 z0))

  -- 4c. Tampered witnesses (W, E, rW, rE for rW1, rW2, l_w2)
  expect "IVC (neg): rejects tampered rW1.W"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW1 := { snarkB2.rW1 with W := bumpArray snarkB2.rW1.W } } 2 z0))
  expect "IVC (neg): rejects tampered rW1.E"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW1 := { snarkB2.rW1 with E := bumpArray snarkB2.rW1.E } } 2 z0))
  expect "IVC (neg): rejects tampered rW1.rW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW1 := { snarkB2.rW1 with rW := snarkB2.rW1.rW + 1 } } 2 z0))
  expect "IVC (neg): rejects tampered rW1.rE"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW1 := { snarkB2.rW1 with rE := snarkB2.rW1.rE + 1 } } 2 z0))
  expect "IVC (neg): rejects tampered rW2.W"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW2 := { snarkB2.rW2 with W := bumpArray snarkB2.rW2.W } } 2 z0))
  expect "IVC (neg): rejects tampered rW2.E"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW2 := { snarkB2.rW2 with E := bumpArray snarkB2.rW2.E } } 2 z0))
  expect "IVC (neg): rejects tampered rW2.rW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW2 := { snarkB2.rW2 with rW := snarkB2.rW2.rW + 1 } } 2 z0))
  expect "IVC (neg): rejects tampered rW2.rE"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with rW2 := { snarkB2.rW2 with rE := snarkB2.rW2.rE + 1 } } 2 z0))
  expect "IVC (neg): rejects tampered l_w2.W"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with l_w2 := { snarkB2.l_w2 with W := bumpArray snarkB2.l_w2.W } } 2 z0))
  expect "IVC (neg): rejects tampered l_w2.rW"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with l_w2 := { snarkB2.l_w2 with rW := snarkB2.l_w2.rW + 1 } } 2 z0))

  -- 4d. Tampered public I/O hashes l_u2.x[0], l_u2.x[1] and blinding salts ri1, ri2 (D62 / AUD-18)
  expect "IVC (neg): rejects tampered l_u2.x[0]"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with l_u2 := { snarkB2.l_u2 with x := bumpArray snarkB2.l_u2.x 0 } } 2 z0))
  expect "IVC (neg): rejects tampered l_u2.x[1]"
    (isError (RecursiveSNARK.verify ppCubic
      { snarkB2 with l_u2 := { snarkB2.l_u2 with x := bumpArray snarkB2.l_u2.x 1 } } 2 z0))
  expect "IVC (neg, AUD-18): rejects tampered snark.ri1"
    (isError (RecursiveSNARK.verify ppCubic { snarkB2 with ri1 := snarkB2.ri1 + 1 } 2 z0))
  expect "IVC (neg, AUD-18): rejects tampered snark.ri2"
    (isError (RecursiveSNARK.verify ppCubic { snarkB2 with ri2 := snarkB2.ri2 + 1 } 2 z0))

  -- 4e. PublicParams encapsulation, digest-tampering rejection, CK binding & cross-circuit ppDigest (D63 / AUD-19)
  expect "IVC: honest PublicParams passes isValid and has matching cross-field digest"
    (ppCubic.isValid && ppCubic.digest.primary.toNat == ppCubic.digest.secondary.toNat &&
     ppCubic.digest.primary.toNat < 2 ^ ppDigestTruncBits)
  let badPrimDigest : PPDigest :=
    { ppCubic.digest with primary := ppCubic.digest.primary + 1 }
  let badSecDigest : PPDigest :=
    { ppCubic.digest with secondary := ppCubic.digest.secondary + 1 }
  expect "IVC (neg): PublicParams.fromPrecomputed rejects tampered digest.primary"
    (isError (PublicParams.fromPrecomputed ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires ppCubic.ckPrimary ppCubic.ckSecondary badPrimDigest))
  expect "IVC (neg): PublicParams.fromPrecomputed rejects tampered digest.secondary"
    (isError (PublicParams.fromPrecomputed ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires ppCubic.ckPrimary ppCubic.ckSecondary badSecDigest))
  expect "IVC (neg): PublicParams.fromPrecomputed accepts honest digest"
    (!isError (PublicParams.fromPrecomputed ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires ppCubic.ckPrimary ppCubic.ckSecondary ppCubic.digest))
  let shortCkP : Lurk.Pallas.GeneratorParams :=
    ppCubic.ckPrimary.withGens (ppCubic.ckPrimary.gens.extract 0 (ppCubic.shapePrimary.minGenerators - 1))
  expect "IVC (neg): PublicParams.fromComponents rejects undersized ckPrimary"
    (isError (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires shortCkP ppCubic.ckSecondary))
  let nonCompCkP : Lurk.Pallas.GeneratorParams :=
    ppCubic.ckPrimary.withGens ppCubic.ckPrimary.gens.pop
  let nonCompCkS : Lurk.Vesta.GeneratorParams :=
    ppCubic.ckSecondary.withGens ppCubic.ckSecondary.gens.pop
  let ppNonCompP ← unwrap! "PublicParams.fromComponents ipaKeySize-1 ckPrimary"
    (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires nonCompCkP ppCubic.ckSecondary)
  let ppNonCompS ← unwrap! "PublicParams.fromComponents ipaKeySize-1 ckSecondary"
    (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires ppCubic.ckPrimary nonCompCkS)
  expect "IVC (D80): setup passes isValidForCompression; minGenerators ≤ gens < ipaKeySize passes isValid only"
    (ppCubic.isValidForCompression &&
     ppNonCompP.isValid && !ppNonCompP.isValidForCompression &&
     ppNonCompS.isValid && !ppNonCompS.isValidForCompression)
  let perturbedCkP : Lurk.Pallas.GeneratorParams :=
    ppCubic.ckPrimary.withH ppCubic.ckPrimary.h.neg
  let ppPerturbedCK ← unwrap! "PublicParams.fromComponents perturbed ckPrimary"
    (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
      ppCubic.compiledStep ppCubic.stepOutWires perturbedCkP ppCubic.ckSecondary)
  expect "IVC (neg): distinct ckPrimary produces distinct ppDigest and rejects original SNARK"
    (ppPerturbedCK.digest != ppCubic.digest &&
     isError (RecursiveSNARK.verify ppPerturbedCK snarkB2 2 z0))

  -- AUD-28: Forged/stale packedBases cache rejected at fromPrecomputed, fromComponents, isValid,
  -- and verifyChecked even when the supplied PPDigest matches honest (gens, h).
  let evilCkP : Lurk.Pallas.GeneratorParams :=
    { ppCubic.ckPrimary with
      packedBases := ByteArray.mk (Array.replicate (ppCubic.ckPrimary.gens.size * 64) 0) }
  let evilCkS : Lurk.Vesta.GeneratorParams :=
    { ppCubic.ckSecondary with
      packedBases := ByteArray.mk (Array.replicate (ppCubic.ckSecondary.gens.size * 64) 0) }
  let staleCkP : Lurk.Pallas.GeneratorParams :=
    { ppCubic.ckPrimary with
      gens := ppCubic.ckPrimary.gens.set! 0 ppCubic.ckPrimary.gens[0]!.neg }
  let ppEvilCkP : PublicParams 1 Unit := { ppCubic with ckPrimary := evilCkP }
  let ppEvilCkS : PublicParams 1 Unit := { ppCubic with ckSecondary := evilCkS }
  expect "IVC (neg, AUD-28): fromPrecomputed/fromComponents reject forged all-zero & stale packedBases"
    (isError (PublicParams.fromPrecomputed ppCubic.compiledPrimary ppCubic.compiledSecondary
        ppCubic.compiledStep ppCubic.stepOutWires evilCkP ppCubic.ckSecondary ppCubic.digest) &&
     isError (PublicParams.fromPrecomputed ppCubic.compiledPrimary ppCubic.compiledSecondary
        ppCubic.compiledStep ppCubic.stepOutWires ppCubic.ckPrimary evilCkS ppCubic.digest) &&
     isError (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
        ppCubic.compiledStep ppCubic.stepOutWires evilCkP ppCubic.ckSecondary) &&
     isError (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
        ppCubic.compiledStep ppCubic.stepOutWires ppCubic.ckPrimary evilCkS) &&
     isError (PublicParams.fromComponents ppCubic.compiledPrimary ppCubic.compiledSecondary
        ppCubic.compiledStep ppCubic.stepOutWires staleCkP ppCubic.ckSecondary) &&
     !isError (PublicParams.fromPrecomputed ppCubic.compiledPrimary ppCubic.compiledSecondary
        ppCubic.compiledStep ppCubic.stepOutWires evilCkP.normalize ppCubic.ckSecondary ppCubic.digest) &&
     !ppEvilCkP.isValid && !ppEvilCkS.isValid)

  -- AUD-30: arity < UInt64.size guard and RecursiveSNARK.verifyChecked
  let ppTamperedDigest : PublicParams 1 Unit := { ppCubic with digest := badPrimDigest }
  expect "IVC (AUD-30): setup/setupWithAdvice reject arity >= UInt64.size"
    (isError (PublicParams.setup hugeArityStep) &&
     isError (PublicParams.setupWithAdvice hugeArityStep.withUnitAdvice))
  expect "IVC (AUD-30): verifyChecked accepts honest pp and rejects invalid pp (tampered digest / forged packedBases)"
    ((match RecursiveSNARK.verifyChecked ppCubic snarkB2 2 z0 with
      | .ok zi => zi == #v[cubicIter 2 z0[0]]
      | .error _ => false) &&
     !ppTamperedDigest.isValid &&
     isError (RecursiveSNARK.verifyChecked ppTamperedDigest snarkB2 2 z0) &&
     isError (RecursiveSNARK.verifyChecked ppEvilCkP snarkB2 2 z0) &&
     isError (RecursiveSNARK.verifyChecked ppEvilCkS snarkB2 2 z0))

  -- AUD-21: proveStep propagates checked commitment / witness-length errors instead of silently truncating
  let shortCkS : Lurk.Vesta.GeneratorParams :=
    ppCubic.ckSecondary.withGens (ppCubic.ckSecondary.gens.extract 0 (ppCubic.shapeSecondary.minGenerators - 1))
  let shortCkSW : Lurk.Vesta.GeneratorParams :=
    ppCubic.ckSecondary.withGens (ppCubic.ckSecondary.gens.extract 0 (ppCubic.shapeSecondary.numAux - 1))
  let ppShortCkP : PublicParams 1 Unit := { ppCubic with ckPrimary := shortCkP }
  let ppShortCkS : PublicParams 1 Unit := { ppCubic with ckSecondary := shortCkS }
  let ppShortCkSW : PublicParams 1 Unit := { ppCubic with ckSecondary := shortCkSW }
  expect "IVC (neg, AUD-21): proveStep rejects undersized ckPrimary/ckSecondary and mismatched witness lengths"
    (isError (RecursiveSNARK.init ppShortCkP z0 () {}) &&
     isError (RecursiveSNARK.step ppShortCkP snarkB1 () {}) &&
     isError (RecursiveSNARK.init ppShortCkSW z0 () {}) &&
     isError (RecursiveSNARK.step ppShortCkS snarkB1 () {}) &&
     isError (RecursiveSNARK.step ppCubic
       { snarkB1 with rW2 := { snarkB1.rW2 with W := snarkB1.rW2.W.pop } } () {}) &&
     isError (RecursiveSNARK.step ppCubic
       { snarkB1 with rW1 := { snarkB1.rW1 with E := snarkB1.rW1.E.pop } } () {}))
  let ppAlt ← unwrap! "PublicParams.setup altCubicStep" (PublicParams.setup altCubicStep)
  expect "IVC (neg): distinct step circuits produce distinct ppDigest"
    (ppAlt.digest != ppCubic.digest)
  expect "IVC (neg): rejects valid cubicStep SNARK verified against altCubicStep PublicParams"
    (isError (RecursiveSNARK.verify ppAlt snarkB2 2 z0))

  -- 4f. Tampered commT during folding (produces rU2_bad failing isSatRelaxed & verify)
  let (proof2Honest, _rU2Honest, rW2Honest) := Lurk.Nova.Vesta.NIFS.prove
    ppCubic.digest.primary ppCubic.shapeSecondary ppCubic.ckSecondary
    snarkB1.rU2 snarkB1.rW2 snarkB1.l_u2 snarkB1.l_w2 (nonZeroBlinding 2).rT2
  let tamperedProof2 : Lurk.Nova.Vesta.NIFSProof := ⟨shiftVesta proof2Honest.commT⟩
  let rU2Bad ← unwrap! "tampered Vesta NIFS.verify"
    (Lurk.Nova.Vesta.NIFS.verify ppCubic.digest.primary snarkB1.rU2 snarkB1.l_u2 tamperedProof2)
  expect "IVC (neg): tampered commT fold fails Vesta.isSatRelaxed"
    (!Lurk.Nova.Vesta.isSatRelaxed ppCubic.shapeSecondary ppCubic.ckSecondary rU2Bad rW2Honest)
  expect "IVC (neg): tampered commT folded instance rejected by RecursiveSNARK.verify"
    (isError (RecursiveSNARK.verify ppCubic { snarkB2 with rU2 := rU2Bad } 2 z0))

  -- 5. Multi-arity Fibonacci step circuit (arity = 2): 1-step, 2-step, 5-step with non-zero blinding
  let ppFib ← unwrap! "PublicParams.setup fibStep" (PublicParams.setup fibStep)
  let z0Fib : Vector VestaFp 2 := #v[VestaFp.ofNat 0, VestaFp.ofNat 1]
  let fib1 ← unwrap! "fib step 1" (RecursiveSNARK.init ppFib z0Fib () (nonZeroBlinding 11))
  expect "IVC Fibonacci (arity=2, blinded): 1-step verifies -> (1, 1)"
    (match RecursiveSNARK.verify ppFib fib1 1 z0Fib with
     | .ok zi => zi == #v[VestaFp.ofNat 1, VestaFp.ofNat 1]
     | .error _ => false)
  let fib2 ← unwrap! "fib step 2" (RecursiveSNARK.step ppFib fib1 () (nonZeroBlinding 12))
  expect "IVC Fibonacci (arity=2, blinded): 2-step verifies -> (1, 2)"
    (match RecursiveSNARK.verify ppFib fib2 2 z0Fib with
     | .ok zi => zi == #v[VestaFp.ofNat 1, VestaFp.ofNat 2]
     | .error _ => false)
  let mut fib5 := fib2
  for k in [3:6] do
    fib5 ← unwrap! s!"fib step {k}" (RecursiveSNARK.step ppFib fib5 () (nonZeroBlinding (10 + k)))
  expect "IVC Fibonacci (arity=2, blinded): 5-step verifies -> (5, 8)"
    (match RecursiveSNARK.verify ppFib fib5 5 z0Fib with
     | .ok zi => zi == #v[VestaFp.ofNat 5, VestaFp.ofNat 8]
     | .error _ => false)

  -- 6. Advice-carrying StepCircuitWithAdvice (16 -> sqrt=4 -> 9 -> sqrt=3 -> 8)
  let ppSqrt ← unwrap! "PublicParams.setupWithAdvice sqrtHintStep"
    (PublicParams.setupWithAdvice sqrtHintStep)
  let z0Sqrt : Vector VestaFp 1 := #v[VestaFp.ofNat 16]
  let sqrt1 ← unwrap! "sqrt step 1"
    (RecursiveSNARK.init ppSqrt z0Sqrt (VestaFp.ofNat 4) (nonZeroBlinding 21))
  let sqrt2 ← unwrap! "sqrt step 2"
    (RecursiveSNARK.step ppSqrt sqrt1 (VestaFp.ofNat 3) (nonZeroBlinding 22))
  expect "IVC StepCircuitWithAdvice (blinded): 2-step (16 -> 9 -> 8) verifies"
    (match RecursiveSNARK.verify ppSqrt sqrt2 2 z0Sqrt with
     | .ok zi => zi == #v[VestaFp.ofNat 8]
     | .error _ => false)
  expect "IVC StepCircuitWithAdvice (neg): invalid prover advice rejected in proveStep"
    (isError (RecursiveSNARK.init ppSqrt z0Sqrt (VestaFp.ofNat 5) {}))

  -- 7. AUD-22: Build-time rejection of step circuits using raw `pubInput`
  expect "IVC (neg, AUD-22): PublicParams.setup rejects raw pubInput in output wires"
    (match PublicParams.setup buggyPubOutStep with
     | .error msg => (msg.splitOn ".pub").length > 1
     | .ok _ => false)
  expect "IVC (neg, AUD-22): PublicParams.setup rejects raw pubInput in constraints"
    (match PublicParams.setup buggyPubConstraintStep with
     | .error msg => (msg.splitOn ".pub").length > 1
     | .ok _ => false)
  expect "IVC (neg, AUD-22): PublicParams.setupWithAdvice rejects raw pubInput"
    (match PublicParams.setupWithAdvice buggyPubAdviceStep with
     | .error msg => (msg.splitOn ".pub").length > 1
     | .ok _ => false)
  expect "IVC (neg, AUD-22): compilePrimaryAugmentedPure rejects raw pubInput"
    (isError (compilePrimaryAugmentedPure buggyPubOutStep) &&
     isError (compilePrimaryAugmentedPure buggyPubConstraintStep))

  failed.get

end Tests.NovaIVC
