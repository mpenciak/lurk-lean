module

public import Lurk.Circuit.PubInput
public import Lurk.Nova.RelaxedR1CS
public import Lurk.Nova.NIFS
public import Lurk.Nova.Digest
public import Lurk.Nova.Augmented

/-!
# Nova RecursiveSNARK (IVC) on the Pallas/Vesta Curve Cycle

Implements the full cycle-of-curves Nova Incrementally Verifiable Computation (IVC) prover and
verifier (Kothapalli–Setty–Tzialla; docs/decisions.md D49, D50, D51, D52):

- **`PublicParams`**: compiles the Primary (`VestaFp`, commits on `Pallas`) and Secondary
  (`PallasFp`, commits on `Vesta`) augmented step circuits using tracked public-input allocation
  (`compileWithPubShape (In := Vec 2)`, D51), derives both Pedersen generator tables in parallel
  via `Task.spawn`, and computes the dual-field `PPDigest` binding both R1CS shapes.
- **`BlindingSchedule`**: carries per-step Pedersen blinding scalars `(rW1, rT1, rW2, rT2)`
  defaulting to `0` for deterministic tests and supporting arbitrary hiding scalars (D50).
- **`RecursiveSNARK`**: maintains the running folded Primary relaxed instance-witness pair
  `(rU1, rW1)`, the running folded Secondary relaxed instance-witness pair `(rU2, rW2)`, the
  latest fresh Secondary instance-witness pair `(l_u2, l_w2)`, initial/current states `(z0, zi)`,
  and step counter `i ≥ 1`.
- **`RecursiveSNARK.proveStep`** (with convenience `init` and `step`): executes one IVC step,
  folding the previous Secondary instance in-circuit inside Primary (`i ≥ 1`), stepping the user
  circuit `F : z_i ↦ z_{i+1}`, folding the fresh Primary instance into `(rU1, rW1)`, and running
  Secondary to verify that fold and emit the updated IVC state hashes.
- **`RecursiveSNARK.verify`**: verifies the step count, initial state, public-input arities,
  curve membership (and canonical infinity) of all 5 commitments, both Primary and Secondary IVC
  state hashes bound to `pp.digest`, and satisfiability of `(rU1, rW1)`, `(rU2, rW2)`, and
  `(l_u2, l_w2)`.
-/

public section

namespace Lurk.Nova

open Lurk

/-! ## Public Parameters (`PublicParams`) -/

/-- Compiled public parameters for a Nova IVC instance over a user step circuit of arity `arity`
with prover-side user advice `UserH`.

The constructor `PublicParams.mk` is `private` (D63 / AUD-19) so callers cannot forge mismatched
`(shape, ck, digest)` records: all `PublicParams` values are constructed via `setup`,
`setupWithAdvice`, `fromComponents`, or `fromPrecomputed`, guaranteeing `arity < 2^64` (AUD-30),
well-formed shapes, sufficiently sized commitment keys with valid `packedBases` caches (AUD-28),
and a `digest` matching `computePPDigest`. -/
structure PublicParams (arity : Nat) (UserH : Type) where
  private mk ::
  /-- Compiled Primary augmented circuit over `VestaFp` (`numPub = 2`). -/
  compiledPrimary : Compiled VestaFp (PrimaryAdvice arity UserH)
  /-- Compiled Secondary augmented circuit over `PallasFp` (`numPub = 2`). -/
  compiledSecondary : Compiled PallasFp SecondaryAdvice
  /-- Standalone compiled user step circuit used to evaluate `z_{i+1} = F(z_i)` consistently with
  in-circuit witness generation. -/
  compiledStep : Compiled VestaFp UserH
  /-- Output wires of `compiledStep` evaluated against `(z_i, aux)` to obtain `z_{i+1}`. -/
  stepOutWires : Vector (Lin VestaFp) arity
  /-- Primary R1CS shape (`VestaFp`). -/
  shapePrimary : R1CSShape VestaFp
  /-- Secondary R1CS shape (`PallasFp`). -/
  shapeSecondary : R1CSShape PallasFp
  /-- Pallas Pedersen commitment key for Primary witnesses/errors (`≥ shapePrimary.minGenerators`;
  `setup*` generates `shapePrimary.ipaKeySize` for `CompressedSNARK`, D80). -/
  ckPrimary : Lurk.Pallas.GeneratorParams
  /-- Vesta Pedersen commitment key for Secondary witnesses/errors (`≥ shapeSecondary.minGenerators`;
  `setup*` generates `shapeSecondary.ipaKeySize` for `CompressedSNARK`, D80). -/
  ckSecondary : Lurk.Vesta.GeneratorParams
  /-- Dual-field cryptographic digest binding `arity`, both shapes, and both commitment keys. -/
  digest : PPDigest

namespace PublicParams

/-- Check internal consistency of a `PublicParams` record: `arity < 2^64` (AUD-30), both shapes
are well-formed, both commitment keys cover `minGenerators` with `< 2^64` generators and valid
`packedBases` caches matching `packBases gens` (AUD-28), and `digest` matches
`computePPDigest`. -/
def isValid {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) : Bool :=
  arity < UInt64.size &&
  pp.shapePrimary.isWellFormed &&
  pp.shapeSecondary.isWellFormed &&
  pp.ckPrimary.gens.size >= pp.shapePrimary.minGenerators &&
  pp.ckPrimary.gens.size < UInt64.size &&
  pp.ckSecondary.gens.size >= pp.shapeSecondary.minGenerators &&
  pp.ckSecondary.gens.size < UInt64.size &&
  pp.ckPrimary.isValidPackedBases &&
  pp.ckSecondary.isValidPackedBases &&
  pp.digest == computePPDigest arity pp.shapePrimary pp.shapeSecondary pp.ckPrimary pp.ckSecondary

/-- Check that `pp` is valid for IVC (`pp.isValid`), `arity < 2^32` (matching
`CompressedSNARK.toBytes`'s `UInt32` arity header, `AUD-42`), AND both commitment keys have
power-of-two size `≥ ipaKeySize` required by Spartan/IPA `CompressedSNARK` (D80). -/
def isValidForCompression {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) : Bool :=
  pp.isValid &&
  arity < UInt32.size &&
  pp.ckPrimary.gens.size >= pp.shapePrimary.ipaKeySize &&
  pp.ckSecondary.gens.size >= pp.shapeSecondary.ipaKeySize

/-- Validated constructor assembling `PublicParams` from precompiled circuits and commitment keys,
enforcing `arity < 2^64` (AUD-30), shape well-formedness, key size and `packedBases` consistency
(AUD-28), and deriving `shapePrimary`, `shapeSecondary`, and `digest := computePPDigest ...`
internally. -/
def fromComponents {arity : Nat} {UserH : Type}
    (compiledPrimary : Compiled VestaFp (PrimaryAdvice arity UserH))
    (compiledSecondary : Compiled PallasFp SecondaryAdvice)
    (compiledStep : Compiled VestaFp UserH)
    (stepOutWires : Vector (Lin VestaFp) arity)
    (ckPrimary : Lurk.Pallas.GeneratorParams)
    (ckSecondary : Lurk.Vesta.GeneratorParams) :
    Except String (PublicParams arity UserH) := do
  if arity >= UInt64.size then
    throw s!"PublicParams.fromComponents: arity ({arity}) exceeds UInt64.size ({UInt64.size})"
  let shapePrimary := R1CSShape.ofCompiled compiledPrimary
  let shapeSecondary := R1CSShape.ofCompiled compiledSecondary
  if !shapePrimary.isWellFormed then
    throw "PublicParams.fromComponents: Primary R1CS shape is not well-formed"
  if !shapeSecondary.isWellFormed then
    throw "PublicParams.fromComponents: Secondary R1CS shape is not well-formed"
  if ckPrimary.gens.size < shapePrimary.minGenerators then
    throw s!"PublicParams.fromComponents: ckPrimary has {ckPrimary.gens.size} generators, \
      need >= {shapePrimary.minGenerators}"
  if ckPrimary.gens.size >= UInt64.size then
    throw s!"PublicParams.fromComponents: ckPrimary generator count ({ckPrimary.gens.size}) \
      exceeds UInt64.size ({UInt64.size})"
  if ckSecondary.gens.size < shapeSecondary.minGenerators then
    throw s!"PublicParams.fromComponents: ckSecondary has {ckSecondary.gens.size} generators, \
      need >= {shapeSecondary.minGenerators}"
  if ckSecondary.gens.size >= UInt64.size then
    throw s!"PublicParams.fromComponents: ckSecondary generator count ({ckSecondary.gens.size}) \
      exceeds UInt64.size ({UInt64.size})"
  if !ckPrimary.isValidPackedBases then
    throw "PublicParams.fromComponents: ckPrimary packedBases cache does not match gens (AUD-28)"
  if !ckSecondary.isValidPackedBases then
    throw "PublicParams.fromComponents: ckSecondary packedBases cache does not match gens (AUD-28)"
  let digest := computePPDigest arity shapePrimary shapeSecondary ckPrimary ckSecondary
  pure {
    compiledPrimary
    compiledSecondary
    compiledStep
    stepOutWires
    shapePrimary
    shapeSecondary
    ckPrimary
    ckSecondary
    digest
  }

/-- Validated constructor checking that `arity < 2^64` (AUD-30), both shapes are well-formed, both
commitment keys have valid `packedBases` caches (AUD-28), and the precomputed `digest` matches
`computePPDigest arity shapePrimary shapeSecondary ckPrimary ckSecondary` (D63 / AUD-19). -/
def fromPrecomputed {arity : Nat} {UserH : Type}
    (compiledPrimary : Compiled VestaFp (PrimaryAdvice arity UserH))
    (compiledSecondary : Compiled PallasFp SecondaryAdvice)
    (compiledStep : Compiled VestaFp UserH)
    (stepOutWires : Vector (Lin VestaFp) arity)
    (ckPrimary : Lurk.Pallas.GeneratorParams)
    (ckSecondary : Lurk.Vesta.GeneratorParams)
    (digest : PPDigest) :
    Except String (PublicParams arity UserH) := do
  let pp ← fromComponents compiledPrimary compiledSecondary compiledStep
    stepOutWires ckPrimary ckSecondary
  if pp.digest != digest then
    throw "PublicParams.fromPrecomputed: supplied PPDigest does not match shapes and commitment keys"
  pure pp

/-- Compile the Primary and Secondary augmented circuits using tracked public-input allocation
(`compileWithPubShape (In := Vec 2)`, D51), check `arity < 2^64` (AUD-30), validate that `step`
emits no raw `.var (.pub _)` references on `.aux` inputs (AUD-22), derive both power-of-two
(`ipaKeySize`, D80) Pedersen commitment keys in parallel via `Task.spawn` using checked derivation
(`generateChecked`, AUD-21 / AUD-25), and compute the dual-field `PPDigest` binding `arity`,
shapes, and commitment keys (D63). -/
def setupWithAdvice {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH) :
    Except String (PublicParams arity UserH) := do
  if arity >= UInt64.size then
    throw s!"PublicParams.setupWithAdvice: arity ({arity}) exceeds UInt64.size ({UInt64.size})"
  step.validateNoPub
  let secTask : Task (Except String (Compiled PallasFp SecondaryAdvice)) :=
    Task.spawn fun _ => compileWithPubShape (In := Vec 2) secondaryAugmentedBody
  let stepTask : Task (Vector (Lin VestaFp) arity × Except String (Compiled VestaFp UserH)) :=
    Task.spawn fun _ =>
      let stepCircuit := step.synthesize id (PubShape.pubWires (T := Vec arity) 0)
      let (stepOutWires, stepOps) := stepCircuit.build 0
      (stepOutWires, compileOps arity stepOps)
  let compiledPrimary ← compileWithPubShape (In := Vec 2) (primaryAugmentedBody step)
  let compiledSecondary ← secTask.get
  let (stepOutWires, compiledStepRes) := stepTask.get
  let compiledStep ← compiledStepRes
  let shapePrimary := R1CSShape.ofCompiled compiledPrimary
  let shapeSecondary := R1CSShape.ofCompiled compiledSecondary
  let ckPrimaryTask : Task (Except String Lurk.Pallas.GeneratorParams) :=
    Task.spawn fun _ => Lurk.Pallas.GeneratorParams.generateChecked shapePrimary.ipaKeySize
  let ckSecondary ← Lurk.Vesta.GeneratorParams.generateChecked shapeSecondary.ipaKeySize
  let ckPrimary ← ckPrimaryTask.get
  fromComponents compiledPrimary compiledSecondary compiledStep stepOutWires ckPrimary ckSecondary

/-- Setup `PublicParams` for a pure `StepCircuit` requiring no external prover advice (`UserH = Unit`). -/
def setup {arity : Nat} (step : StepCircuit arity) :
    Except String (PublicParams arity Unit) :=
  setupWithAdvice step.withUnitAdvice

/-- Evaluate one step `z_i ↦ z_{i+1}` of the user step circuit using its compiled witness program. -/
def evalStep {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (userAdvice : UserH) (zi : Vector VestaFp arity) : Vector VestaFp arity :=
  let pub := zi.toArray
  let aux := pp.compiledStep.witgen userAdvice pub
  let env := Env.ofArrays pub aux
  pp.stepOutWires.map (Lin.eval env)

end PublicParams

/-! ## Blinding Schedule (D50, D62) -/

/-- Per-step Pedersen blinding scalars and IVC state-hash blinding salts for Nova IVC proving
(D50, D62 / AUD-18).
Defaults to all zeros for deterministic tests; supply fresh random scalars for hiding proofs. -/
structure BlindingSchedule where
  /-- Blinding scalar for the fresh Primary witness commitment `u1.commW` (`VestaFp`). -/
  rW1 : VestaFp := 0
  /-- Blinding scalar for the Primary NIFS cross-term commitment `commT1` (`VestaFp`). -/
  rT1 : VestaFp := 0
  /-- Blinding scalar for the fresh Secondary witness commitment `l_u2.commW` (`PallasFp`). -/
  rW2 : PallasFp := 0
  /-- Blinding scalar for the Secondary NIFS cross-term commitment `commT2` (`PallasFp`,
  used during recursive steps `i ≥ 1`). -/
  rT2 : PallasFp := 0
  /-- Per-step blinding salt `r_next` absorbed into Primary's outgoing IVC state hash
  `H_P(ppDigest, i + 1, z_0, z_{i+1}, U_2', r_next)` (`VestaFp`, D62 / AUD-18). -/
  rNext1 : VestaFp := 0
  /-- Per-step blinding salt `r_next` absorbed into Secondary's outgoing IVC state hash
  `H_S(ppDigest, i + 1, U_1', r_next)` (`PallasFp`, D62 / AUD-18). -/
  rNext2 : PallasFp := 0
  deriving DecidableEq, Inhabited

/-- All-zero `BlindingSchedule` for deterministic testing. -/
def BlindingSchedule.zero : BlindingSchedule := {}

/-! ## RecursiveSNARK -/

/-- A Nova RecursiveSNARK attesting to `i ≥ 1` valid iterations of a step circuit `F` from initial
state `z0` to current state `zi`. -/
structure RecursiveSNARK (arity : Nat) where
  /-- Running folded Primary relaxed R1CS instance (committed on Pallas). -/
  rU1 : Lurk.Nova.Pallas.RelaxedR1CSInstance
  /-- Running folded Primary relaxed R1CS witness (`VestaFp`). -/
  rW1 : RelaxedR1CSWitness VestaFp
  /-- Running folded Secondary relaxed R1CS instance (committed on Vesta). -/
  rU2 : Lurk.Nova.Vesta.RelaxedR1CSInstance
  /-- Running folded Secondary relaxed R1CS witness (`PallasFp`). -/
  rW2 : RelaxedR1CSWitness PallasFp
  /-- Latest fresh Secondary R1CS instance (committed on Vesta), carrying the final IVC hashes. -/
  l_u2 : Lurk.Nova.Vesta.R1CSInstance
  /-- Witness for `l_u2` (`PallasFp`). -/
  l_w2 : R1CSWitness PallasFp
  /-- Initial computation state `z_0`. -/
  z0 : Vector VestaFp arity
  /-- Current computation state `z_i = F^i(z_0)`. -/
  zi : Vector VestaFp arity
  /-- Number of steps proved so far (`i ≥ 1`). -/
  i : Nat
  /-- Blinding salt `r_i` absorbed into the latest Primary IVC state hash (`VestaFp`, D62 / AUD-18). -/
  ri1 : VestaFp := 0
  /-- Blinding salt `r_i` absorbed into the latest Secondary IVC state hash (`PallasFp`, D62 / AUD-18). -/
  ri2 : PallasFp := 0

namespace RecursiveSNARK

/-- Execute and prove one Nova IVC step (`i = 0 → 1` when `prev = none`, or `s.i → s.i + 1` when
`prev = some s`).

In the base case (`prev = none`), runs Primary at `i = 0` with dummy Secondary inputs, folds the
resulting Primary instance into the default running Primary instance, and runs Secondary at `i = 0`
to commit the updated IVC state hashes.

In recursive steps (`prev = some s`), folds `s.l_u2` into `s.rU2` on Vesta, runs Primary at `s.i`
verifying that fold and stepping `F`, folds the resulting Primary instance into `s.rU1` on Pallas,
and runs Secondary at `s.i` verifying that fold and emitting the new IVC state hashes. -/
def proveStep {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (prev : Option (RecursiveSNARK arity))
    (z0 : Vector VestaFp arity)
    (userAdvice : UserH)
    (blinding : BlindingSchedule := {})
    (zNext? : Option (Vector VestaFp arity) := none) :
    Except String (RecursiveSNARK arity) := do
  match prev with
  | none =>
    -- Base case: i = 0 → 1
    if 1 * (2 ^ nifsChallBits) >= min Pasta.p Pasta.q then
      throw "RecursiveSNARK.proveStep: step count exceeds cycle no-wrap bound (D39)"
    let rU1 := Lurk.Nova.Pallas.RelaxedR1CSInstance.default 2
    let rW1 := RelaxedR1CSWitness.default (F := VestaFp) pp.shapePrimary
    let rU2 := Lurk.Nova.Vesta.RelaxedR1CSInstance.default 2
    let rW2 := RelaxedR1CSWitness.default (F := PallasFp) pp.shapeSecondary
    let zNext := match zNext? with
      | some z => z
      | none => pp.evalStep userAdvice z0
    let h1Out := ivcHashPrimary pp.digest.primary 1 z0 zNext rU2.toCycleInstance blinding.rNext1
    let pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, VestaFp.zero]
    let adv1 : PrimaryAdvice arity UserH :=
      PrimaryAdvice.mkBase userAdvice pp.digest.primary z0 blinding.rNext1
    let W1 := pp.compiledPrimary.witgen adv1 pub1
    let w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
    -- Overlap Primary sat check with Pallas witness commitment
    let ok1Task : Task Bool :=
      Task.spawn fun _ => Lurk.Nova.Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1
    let u1 ← Lurk.Nova.Pallas.commitWitnessChecked pp.ckPrimary w1 pub1
    if !ok1Task.get then
      throw "RecursiveSNARK.proveStep (base): Primary augmented circuit not satisfied"
    -- Base Primary fold: rU1/rW1 are identically zero so T1 = 0 and commT1 = [rT1] * H
    let (T1, commT1) ← Lurk.Nova.Pallas.commitTChecked
      pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1
    let r1 := Lurk.Nova.Pallas.NIFS.challenge pp.digest.secondary rU1 u1 commT1
    let rU1' ← Lurk.Nova.Pallas.RelaxedR1CSInstance.foldChecked rU1 u1 commT1 r1
    -- Fold Primary witness asynchronously while Secondary runs
    let rW1Task : Task (Except String (RelaxedR1CSWitness VestaFp)) :=
      Task.spawn fun _ => RelaxedR1CSWitness.foldChecked rW1 w1 T1 blinding.rT1 r1
    let h2Out := ivcHashSecondary pp.digest.secondary 1 rU1'.toCycleInstance blinding.rNext2
    let pub2 : Array PallasFp :=
      PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
    let adv2 : SecondaryAdvice :=
      SecondaryAdvice.mkBase pp.digest.secondary u1.toCycleInstance commT1.toCurvePoint
        blinding.rNext2
    let W2 := pp.compiledSecondary.witgen adv2 pub2
    let l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
    -- Overlap Secondary sat check with Vesta witness commitment
    let ok2Task : Task Bool :=
      Task.spawn fun _ => Lurk.Nova.Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2
    let l_u2 ← Lurk.Nova.Vesta.commitWitnessChecked pp.ckSecondary l_w2 pub2
    if !ok2Task.get then
      throw "RecursiveSNARK.proveStep (base): Secondary augmented circuit not satisfied"
    let rW1' ← rW1Task.get
    pure {
      rU1 := rU1'
      rW1 := rW1'
      rU2
      rW2
      l_u2
      l_w2
      z0
      zi := zNext
      i := 1
      ri1 := blinding.rNext1
      ri2 := blinding.rNext2
    }
  | some s =>
    -- Recursive case: i = s.i ≥ 1 → s.i + 1
    if s.i == 0 then
      throw "RecursiveSNARK.proveStep: previous RecursiveSNARK has invalid step count i = 0"
    if (s.i + 1) * (2 ^ nifsChallBits) >= min Pasta.p Pasta.q then
      throw "RecursiveSNARK.proveStep: step count exceeds cycle no-wrap bound (D39)"
    if s.z0 != z0 then
      throw "RecursiveSNARK.proveStep: z0 does not match previous RecursiveSNARK"
    -- Overlap evalStep (when zNext? not supplied) with Secondary NIFS cross-term + commitT
    let zNextTask? : Option (Task (Vector VestaFp arity)) :=
      match zNext? with
      | some _ => none
      | none => some (Task.spawn fun _ => pp.evalStep userAdvice s.zi)
    let (T2, commT2) ← Lurk.Nova.Vesta.commitTChecked
      pp.shapeSecondary pp.ckSecondary s.rU2 s.rW2 s.l_u2 s.l_w2 blinding.rT2
    let r2 := Lurk.Nova.Vesta.NIFS.challenge pp.digest.primary s.rU2 s.l_u2 commT2
    let rU2' ← Lurk.Nova.Vesta.RelaxedR1CSInstance.foldChecked s.rU2 s.l_u2 commT2 r2
    -- Fold Secondary witness asynchronously while Primary runs
    let rW2Task : Task (Except String (RelaxedR1CSWitness PallasFp)) :=
      Task.spawn fun _ => RelaxedR1CSWitness.foldChecked s.rW2 s.l_w2 T2 blinding.rT2 r2
    let zNext := match zNext? with
      | some z => z
      | none => match zNextTask? with
        | some t => t.get
        | none => pp.evalStep userAdvice s.zi
    let h1Out := ivcHashPrimary pp.digest.primary (s.i + 1) s.z0 zNext
      rU2'.toCycleInstance blinding.rNext1
    let secFwd : VestaFp := VestaFp.ofNat (s.l_u2.x.getD 1 PallasFp.zero).toNat
    let pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, secFwd]
    let adv1 : PrimaryAdvice arity UserH := {
      userAdvice
      ppDigest := pp.digest.primary
      i := VestaFp.ofNat s.i
      z0 := s.z0
      zi := s.zi
      U2 := s.rU2.toCycleInstance
      u2 := s.l_u2.toCycleInstance
      commT2 := commT2.toCurvePoint
      ri := s.ri1
      rNext := blinding.rNext1
    }
    let W1 := pp.compiledPrimary.witgen adv1 pub1
    if !pp.shapePrimary.isWellFormed ||
        W1.size != pp.shapePrimary.numAux || pub1.size != pp.shapePrimary.numPub then
      throw s!"RecursiveSNARK.proveStep (step {s.i}): Primary augmented circuit not satisfied"
    if s.rW1.W.size != pp.shapePrimary.numAux ||
        s.rW1.E.size != pp.shapePrimary.numCons ||
        s.rU1.x.size != pp.shapePrimary.numPub then
      throw s!"RecursiveSNARK.proveStep (step {s.i}): running Primary witness/instance shape mismatch"
    let w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
    -- Twin-MSM + fused sat/cross-term: u1.commW depends only on W1, while T1/ok1/commT1 depend
    -- only on (s.rW1, s.rU1, W1, pub1) — run both Pallas commitments concurrently!
    let u1Task : Task (Except String Lurk.Nova.Pallas.R1CSInstance) :=
      Task.spawn fun _ => Lurk.Nova.Pallas.commitWitnessChecked pp.ckPrimary w1 pub1
    let z1 := R1CSShape.assembleRelaxed s.rW1.W s.rU1.u s.rU1.x
    let z2 := R1CSShape.assemble W1 pub1
    let (T1, ok1) := Lurk.Nova.Pallas.computeCrossTermAndSatFast pp.shapePrimary s.rU1.u z1 z2
    if !ok1 then
      throw s!"RecursiveSNARK.proveStep (step {s.i}): Primary augmented circuit not satisfied"
    let commT1 ← Lurk.Pallas.commitBlindedAffineChecked pp.ckPrimary T1 blinding.rT1
    let u1 ← u1Task.get
    let r1 := Lurk.Nova.Pallas.NIFS.challenge pp.digest.secondary s.rU1 u1 commT1
    let rU1' ← Lurk.Nova.Pallas.RelaxedR1CSInstance.foldChecked s.rU1 u1 commT1 r1
    -- Fold Primary witness asynchronously while Secondary runs
    let rW1Task : Task (Except String (RelaxedR1CSWitness VestaFp)) :=
      Task.spawn fun _ => RelaxedR1CSWitness.foldChecked s.rW1 w1 T1 blinding.rT1 r1
    let h2Out := ivcHashSecondary pp.digest.secondary (s.i + 1)
      rU1'.toCycleInstance blinding.rNext2
    let pub2 : Array PallasFp :=
      PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
    let adv2 : SecondaryAdvice := {
      ppDigest := pp.digest.secondary
      i := PallasFp.ofNat s.i
      U1 := s.rU1.toCycleInstance
      u1 := u1.toCycleInstance
      commT1 := commT1.toCurvePoint
      ri := s.ri2
      rNext := blinding.rNext2
    }
    let W2 := pp.compiledSecondary.witgen adv2 pub2
    let l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
    -- Overlap Secondary sat check with Vesta witness commitment
    let ok2Task : Task Bool :=
      Task.spawn fun _ => Lurk.Nova.Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2
    let l_u2 ← Lurk.Nova.Vesta.commitWitnessChecked pp.ckSecondary l_w2 pub2
    if !ok2Task.get then
      throw s!"RecursiveSNARK.proveStep (step {s.i}): Secondary augmented circuit not satisfied"
    let rW1' ← rW1Task.get
    let rW2' ← rW2Task.get
    pure {
      rU1 := rU1'
      rW1 := rW1'
      rU2 := rU2'
      rW2 := rW2'
      l_u2
      l_w2
      z0 := s.z0
      zi := zNext
      i := s.i + 1
      ri1 := blinding.rNext1
      ri2 := blinding.rNext2
    }

/-- Prove the base IVC step (`i = 0 → 1`) starting from `z0`. -/
def init {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (z0 : Vector VestaFp arity)
    (userAdvice : UserH) (blinding : BlindingSchedule := {})
    (zNext? : Option (Vector VestaFp arity) := none) :
    Except String (RecursiveSNARK arity) :=
  proveStep pp none z0 userAdvice blinding zNext?

/-- Extend an existing `RecursiveSNARK` by one additional step (`snark.i → snark.i + 1`). -/
def step {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (userAdvice : UserH) (blinding : BlindingSchedule := {})
    (zNext? : Option (Vector VestaFp arity) := none) :
    Except String (RecursiveSNARK arity) :=
  proveStep pp (some snark) snark.z0 userAdvice blinding zNext?

/-- Verify a Nova `RecursiveSNARK` claiming `numSteps` valid iterations starting from `z0`.

**Precondition (`AUD-30`)**: `pp` must come from a trusted `PublicParams.setup`,
`PublicParams.setupWithAdvice`, `PublicParams.fromComponents`, or `PublicParams.fromPrecomputed`
call (guaranteeing `pp.isValid = true`). Callers verifying against untrusted or externally
constructed parameters should call `RecursiveSNARK.verifyChecked`, which re-validates `pp.isValid`
before running `verify`.

Checks:
1. `0 < numSteps` and `numSteps * 2 ^ nifsChallBits < min(Pasta.p, Pasta.q)` (D39 cycle no-wrap
   bound), `snark.i == numSteps`, and `snark.z0 == z0`.
2. Public-input arities of `rU1`, `rU2`, and `l_u2` all equal `2`, and `rU1.u.toNat < Pasta.p`
   (preventing cross-field `u` wraparound when encoding `rU1.toCycleInstance`).
3. All five curve commitments (`rU1.commW`, `rU1.commE`, `rU2.commW`, `rU2.commE`, `l_u2.commW`)
   lie on their respective Pasta curves with canonical infinity encoding.
4. `l_u2.x[0]` matches `ivcHashPrimary pp.digest.primary numSteps z0 snark.zi snark.rU2 snark.ri1`
   and `l_u2.x[1]` matches `ivcHashSecondary pp.digest.secondary numSteps snark.rU1 snark.ri2`.
5. Direct satisfiability of the final folded relaxed instances `(rU1, rW1)` on Pallas and
   `(rU2, rW2)` on Vesta, plus the latest fresh Secondary pair `(l_u2, l_w2)` on Vesta.

Returns `.ok snark.zi` upon success. -/
def verify {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    Except String (Vector VestaFp arity) := do
  if numSteps == 0 then
    throw "RecursiveSNARK.verify: numSteps must be > 0"
  if numSteps * (2 ^ nifsChallBits) >= min Pasta.p Pasta.q then
    throw "RecursiveSNARK.verify: numSteps exceeds cycle no-wrap bound (D39)"
  if snark.i != numSteps then
    throw s!"RecursiveSNARK.verify: step count mismatch (proof has {snark.i}, expected {numSteps})"
  if snark.z0 != z0 then
    throw "RecursiveSNARK.verify: initial state z0 mismatch"
  if snark.l_u2.x.size != 2 then
    throw s!"RecursiveSNARK.verify: invalid Secondary public IO arity ({snark.l_u2.x.size})"
  if snark.rU1.x.size != 2 || snark.rU2.x.size != 2 then
    throw "RecursiveSNARK.verify: invalid relaxed instance public IO arity"
  if snark.rU1.u.toNat >= Pasta.p then
    throw "RecursiveSNARK.verify: Primary running scalar u violates cycle no-wrap bound"
  if !snark.rU1.commW.isOnCurve then
    throw "RecursiveSNARK.verify: rU1.commW is not a valid Pallas curve point"
  if !snark.rU1.commE.isOnCurve then
    throw "RecursiveSNARK.verify: rU1.commE is not a valid Pallas curve point"
  if !snark.rU2.commW.isOnCurve then
    throw "RecursiveSNARK.verify: rU2.commW is not a valid Vesta curve point"
  if !snark.rU2.commE.isOnCurve then
    throw "RecursiveSNARK.verify: rU2.commE is not a valid Vesta curve point"
  if !snark.l_u2.commW.isOnCurve then
    throw "RecursiveSNARK.verify: l_u2.commW is not a valid Vesta curve point"
  let expectedH1 := ivcHashPrimary pp.digest.primary numSteps z0 snark.zi
    snark.rU2.toCycleInstance snark.ri1
  let expectedH2 := ivcHashSecondary pp.digest.secondary numSteps
    snark.rU1.toCycleInstance snark.ri2
  if snark.l_u2.x[0]!.toNat != expectedH1.toNat then
    throw "RecursiveSNARK.verify: Primary IVC state hash mismatch"
  if snark.l_u2.x[1]! != expectedH2 then
    throw "RecursiveSNARK.verify: Secondary IVC state hash mismatch"
  let satPrimTask : Task Bool :=
    Task.spawn fun _ => Lurk.Nova.Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1
  let satSecRelaxedTask : Task Bool :=
    Task.spawn fun _ => Lurk.Nova.Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
  let satSecFresh := Lurk.Nova.Vesta.isSat pp.shapeSecondary pp.ckSecondary snark.l_u2 snark.l_w2
  if !satPrimTask.get then
    throw "RecursiveSNARK.verify: Primary relaxed R1CS witness is not satisfied"
  if !satSecRelaxedTask.get then
    throw "RecursiveSNARK.verify: Secondary relaxed R1CS witness is not satisfied"
  if !satSecFresh then
    throw "RecursiveSNARK.verify: Secondary fresh R1CS witness is not satisfied"
  pure snark.zi

/-- Re-validate `pp.isValid` (`arity < 2^64`, well-formed shapes, generator counts, `packedBases`
cache consistency, and `pp.digest` recomputation) before verifying `snark` (AUD-30). -/
def verifyChecked {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    Except String (Vector VestaFp arity) := do
  if !pp.isValid then
    throw "RecursiveSNARK.verifyChecked: PublicParams failed validity check (pp.isValid = false)"
  verify pp snark numSteps z0

end RecursiveSNARK

end Lurk.Nova
