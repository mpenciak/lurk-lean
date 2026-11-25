module

public import Lurk.Circuit.Check
public import Lurk.Nova.CompressedSNARK

/-!
# Nova `RecursiveSNARK` (IVC) and `CompressedSNARK` End-to-End Benchmarks

Benchmarks the full Pallas/Vesta cycle Nova stack (`Lurk/Nova/IVC.lean` and
`Lurk/Nova/CompressedSNARK.lean`) on a concrete cubic step circuit `z ↦ z³ + z + 5` (`arity = 1`):
- `PublicParams.setup` breakdown (augmented circuit compilation, parallel `ipaKeySize` Pedersen
  generator derivation, parallel dual-shape `ppDigest`, and total setup time) + R1CS
  constraint/aux/nnz/generator counts for Primary and Secondary.
- `RecursiveSNARK.proveStep`: base step (`i = 0 → 1`) and 5 recursive steps (`i = 1 → 6`) with
  non-zero blinding scalars (D50), reporting per-step min/avg/max/total time.
- `RecursiveSNARK.verify` on the 5-step and 6-step proofs, asserting verification succeeds and
  matches the native iterated step function.
- `CompressedSNARK.proveIO`, `CompressedSNARK.toBytes` / `ofBytes` wire size & round-trip, and
  `CompressedSNARK.verifyChecked` on the 6-step blinded `RecursiveSNARK`.
-/

public section

namespace Tests.NovaBench

open Lurk
open Lurk.Nova

private def fmtFixed2 (num den : Nat) : String :=
  if den == 0 then "∞"
  else
    let hundredths := (num * 100 + den / 2) / den
    let frac := hundredths % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{hundredths / 100}.{fracStr}"

private def fmtMs (nanos : Nat) : String :=
  fmtFixed2 nanos 1_000_000

private def timeRun {α : Type} (run : Unit → α) : IO (Nat × α) := do
  let t0 ← IO.monoNanosNow
  let r := run ()
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

private def unwrap! {α : Type} (label : String) (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label} failed: {e}")

/-- Concrete cubic step circuit `z ↦ z³ + z + 5` (`arity = 1`). -/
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

private def blindingForStep (k : Nat) : BlindingSchedule where
  rW1 := VestaFp.ofNat (0x10001 + k * 97)
  rT1 := VestaFp.ofNat (0x20003 + k * 131)
  rW2 := PallasFp.ofNat (0x30007 + k * 193)
  rT2 := PallasFp.ofNat (0x40009 + k * 257)
  rNext1 := VestaFp.ofNat (0x5000b + k * 311)
  rNext2 := PallasFp.ofNat (0x6000d + k * 373)

/-- Run Nova `RecursiveSNARK` end-to-end benchmarks. -/
def main : IO Unit := do
  IO.println "\n=== Nova RecursiveSNARK (IVC) Benchmarks (`cubicStep`, arity = 1) ==="
  let mut checksum : UInt64 := 0

  -- 1. Setup breakdown (compile, parallel Pedersen keygen, parallel dual-shape ppDigest)
  let stepWithAdvice := cubicStep.withUnitAdvice
  let (tCompile, compRes) ← timeRun fun _ => do
    let compiledPrimary ← compileWithPubShape (In := Vec 2) (primaryAugmentedBody stepWithAdvice)
    let compiledSecondary ← compileWithPubShape (In := Vec 2) secondaryAugmentedBody
    let stepCircuit := stepWithAdvice.synthesize id (PubShape.pubWires (T := Vec 1) 0)
    let (stepOutWires, stepOps) := stepCircuit.build 0
    let compiledStep ← compileOps 1 stepOps
    pure (compiledPrimary, compiledSecondary, compiledStep, stepOutWires)
  let (compiledPrimary, compiledSecondary, compiledStep, stepOutWires) ←
    unwrap! "compile augmented circuits" compRes
  if !compiledPrimary.blowupWarnings.isEmpty || !compiledSecondary.blowupWarnings.isEmpty then
    throw (IO.userError "unexpected blowupWarnings in augmented circuits")
  let shapePrimary := R1CSShape.ofCompiled compiledPrimary
  let shapeSecondary := R1CSShape.ofCompiled compiledSecondary

  let (tKeygen, (ckPrimary, ckSecondary)) ← timeRun fun _ =>
    let ckPrimaryTask : Task Lurk.Pallas.GeneratorParams :=
      Task.spawn fun _ => Lurk.Pallas.GeneratorParams.generate shapePrimary.ipaKeySize
    let ckSecondary := Lurk.Vesta.GeneratorParams.generate shapeSecondary.ipaKeySize
    (ckPrimaryTask.get, ckSecondary)

  let (tDigest, ppRes) ← timeRun fun _ =>
    PublicParams.fromComponents compiledPrimary compiledSecondary compiledStep
      stepOutWires ckPrimary ckSecondary
  let pp ← unwrap! "assemble PublicParams (ppDigest)" ppRes

  let tSetupTotal := tCompile + tKeygen + tDigest
  checksum := checksum ^^^ pp.digest.primary.val.l0 ^^^ pp.digest.secondary.val.l0

  IO.println s!"Primary R1CS:   {shapePrimary.numCons} constraints, {shapePrimary.numAux} aux, \
    {shapePrimary.numPub} pub, {shapePrimary.r1cs.nnz} nnz, \
    {shapePrimary.ipaKeySize} Pallas gens (min {shapePrimary.minGenerators})"
  IO.println s!"Secondary R1CS: {shapeSecondary.numCons} constraints, {shapeSecondary.numAux} aux, \
    {shapeSecondary.numPub} pub, {shapeSecondary.r1cs.nnz} nnz, \
    {shapeSecondary.ipaKeySize} Vesta gens (min {shapeSecondary.minGenerators})"
  IO.println ""
  IO.println "| Stage | Time (ms) |"
  IO.println "| :--- | ---: |"
  IO.println s!"| Setup: compile Primary + Secondary + step | {fmtMs tCompile} |"
  IO.println s!"| Setup: parallel Pedersen keygen (Pallas + Vesta) | {fmtMs tKeygen} |"
  IO.println s!"| Setup: parallel dual-shape `ppDigest` | {fmtMs tDigest} |"
  IO.println s!"| **Setup total** | **{fmtMs tSetupTotal}** |"

  -- 2. Proving: base step (i = 0 → 1) and 5 recursive steps (i = 1 → 6), blinded (D50)
  let z0 : Vector VestaFp 1 := #v[VestaFp.ofNat 3]
  let (tBase, baseRes) ← timeRun fun _ =>
    RecursiveSNARK.init pp z0 () (blindingForStep 0)
  let mut snark ← unwrap! "base step" baseRes
  checksum := checksum ^^^ snark.zi[0].val.l0

  let numRecSteps := 5
  let mut recTimes : Array Nat := Array.mkEmpty numRecSteps
  let mut snark5Opt : Option (RecursiveSNARK 1) := none
  for k in [1 : numRecSteps + 1] do
    let prev := snark
    let (tk, res) ← timeRun fun _ =>
      RecursiveSNARK.step pp prev () (blindingForStep k)
    snark ← unwrap! s!"recursive step {k}" res
    recTimes := recTimes.push tk
    checksum := checksum ^^^ snark.zi[0].val.l0
    if snark.i == 5 then
      snark5Opt := some snark

  let mut recTotal : Nat := 0
  let mut recMin : Nat := recTimes[0]!
  let mut recMax : Nat := recTimes[0]!
  for t in recTimes do
    recTotal := recTotal + t
    if t < recMin then recMin := t
    if t > recMax then recMax := t
  let recAvg := recTotal / numRecSteps

  -- 3. Verification: 5-step proof and 6-step proof (asserting valid outputs!)
  let snark5 ← match snark5Opt with
    | some s => pure s
    | none => throw (IO.userError "missing 5-step snapshot")
  let (tVer5, ver5Res) ← timeRun fun _ =>
    RecursiveSNARK.verify pp snark5 5 z0
  let z5 ← unwrap! "verify 5-step" ver5Res
  if z5 != #v[cubicIter 5 z0[0]] then
    throw (IO.userError "5-step verified output mismatch")
  checksum := checksum ^^^ z5[0].val.l0

  let (tVer6, ver6Res) ← timeRun fun _ =>
    RecursiveSNARK.verify pp snark 6 z0
  let z6 ← unwrap! "verify 6-step" ver6Res
  if z6 != #v[cubicIter 6 z0[0]] then
    throw (IO.userError "6-step verified output mismatch")
  checksum := checksum ^^^ z6[0].val.l0

  -- Also measure a zero-blinded recursive step for direct comparison
  let (tZeroBase, zBaseRes) ← timeRun fun _ => RecursiveSNARK.init pp z0 () {}
  let zSnark1 ← unwrap! "zero-blinded base step" zBaseRes
  let (tZeroRec, zRecRes) ← timeRun fun _ => RecursiveSNARK.step pp zSnark1 () {}
  let zSnark2 ← unwrap! "zero-blinded recursive step" zRecRes
  let _ ← unwrap! "verify zero-blinded 2-step" (RecursiveSNARK.verify pp zSnark2 2 z0)
  checksum := checksum ^^^ zSnark2.zi[0].val.l0

  -- 4. CompressedSNARK benchmark on the 6-step blinded RecursiveSNARK
  let tComp0 ← IO.monoNanosNow
  let compRes ← CompressedSNARK.proveIO pp snark
  let tComp1 ← IO.monoNanosNow
  let tCompProve := tComp1 - tComp0
  let compProof ← unwrap! "CompressedSNARK.proveIO (6-step)" compRes
  let compBytes := compProof.toBytes
  let compDecoded ← unwrap! "CompressedSNARK.ofBytes (6-step)"
    (CompressedSNARK.ofBytes 1 compBytes)
  if compDecoded != compProof then
    throw (IO.userError "6-step CompressedSNARK binary round-trip mismatch")
  let (tCompVerify, compVerRes) ← timeRun fun _ =>
    CompressedSNARK.verifyChecked pp compDecoded 6 z0
  let zComp6 ← unwrap! "CompressedSNARK.verifyChecked (6-step)" compVerRes
  if zComp6 != #v[cubicIter 6 z0[0]] then
    throw (IO.userError "6-step CompressedSNARK verified output mismatch")
  checksum := checksum ^^^ zComp6[0].val.l0 ^^^ compBytes.size.toUInt64

  IO.println s!"| `proveStep` base (`i = 0 → 1`, blinded) | {fmtMs tBase} |"
  IO.println s!"| `proveStep` recursive (`i = 1 → 6`, blinded, avg of {numRecSteps}) | {fmtMs recAvg} |"
  IO.println s!"| `proveStep` recursive (min / max / total for {numRecSteps}) | {fmtMs recMin} / {fmtMs recMax} / {fmtMs recTotal} |"
  IO.println s!"| `proveStep` base / recursive (zero-blinded) | {fmtMs tZeroBase} / {fmtMs tZeroRec} |"
  IO.println s!"| `verify` (5-step blinded proof) | {fmtMs tVer5} |"
  IO.println s!"| `verify` (6-step blinded proof) | {fmtMs tVer6} |"
  IO.println s!"| `CompressedSNARK.proveIO` (6-step blinded) | {fmtMs tCompProve} |"
  IO.println s!"| `CompressedSNARK.verifyChecked` (6-step decoded) | {fmtMs tCompVerify} |"
  IO.println s!"| `CompressedSNARK.toBytes` size (bytes) | {compBytes.size} B |"
  IO.println s!"  [nova checksum={checksum}]"

end Tests.NovaBench
