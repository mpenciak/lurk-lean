module

public import Lurk.Nova.RelaxedR1CS
public import Lurk.Nova.Transcript

/-!
# Zero-Knowledge General Relaxed+Relaxed NIFS Folding (`Pallas.RelaxedNIFS` & `Vesta.RelaxedNIFS`)

Implements general Relaxed+Relaxed R1CS folding over `ByteTranscript` (`docs/compressed-snark-design.md`
§5, decisions `D79`, `D81`):

- **`RandomRelaxedSeed`**: explicit prover randomness `(W, u, x, rW, rE, rT)` with `.zero` for
  deterministic tests and `SeededRNG`-backed `.sampleVesta` / `.samplePallas`.
- **`sampleRandomSatisfyingRelaxed`**: constructs a satisfying `(U_rand, W_rand)` where
  `ERand[i] = (A z_rand)[i] * (B z_rand)[i] - u_rand * (C z_rand)[i]`, parallelizing row
  evaluation (`computeRandE`) and Pedersen commitments via `Task.spawn` (and fast-pathing `.zero`).
- **`RelaxedNIFS.{foldInstance, foldWitness, challenge, prove, verify}`**: folds two Relaxed R1CS
  pairs `(U1, W1)` and `(U2, W2)` with `E* = E1 + ρ · T + ρ² · E2` and
  `commE* = commE1 + [ρ] · commT + [ρ²] · commE2` under non-zero `ByteTranscript` challenge `ρ`.
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Randomness & Proof Structures -/

/-- Explicit randomness seed for sampling a random satisfying Relaxed R1CS pair `(U_rand, W_rand)`
and cross-term blinding `rT` (`D79`). -/
structure RandomRelaxedSeed (F : Type) [Zero F] where
  W : Array F := #[]
  u : F := 0
  x : Array F := #[]
  rW : F := 0
  rE : F := 0
  rT : F := 0
  deriving BEq, DecidableEq, Inhabited

namespace RandomRelaxedSeed

/-- Deterministic all-zero seed (`W = #[]`, `u = 0`, `x = #[]`, `rW = 0`, `rE = 0`, `rT = 0`). -/
def zero {F : Type} [Zero F] : RandomRelaxedSeed F := {}

/-- Sample a full `RandomRelaxedSeed VestaFp` of lengths `(numAux, numPub)` from `SeededRNG`. -/
def sampleVesta (rng : SeededRNG) (numAux numPub : Nat) :
    RandomRelaxedSeed VestaFp × SeededRNG :=
  let (W, rng1) := rng.nextVestaArray numAux
  let (u, rng2) := rng1.nextVesta
  let (x, rng3) := rng2.nextVestaArray numPub
  let (rW, rng4) := rng3.nextVesta
  let (rE, rng5) := rng4.nextVesta
  let (rT, rng6) := rng5.nextVesta
  ({ W, u, x, rW, rE, rT }, rng6)

/-- Sample a full `RandomRelaxedSeed PallasFp` of lengths `(numAux, numPub)` from `SeededRNG`. -/
def samplePallas (rng : SeededRNG) (numAux numPub : Nat) :
    RandomRelaxedSeed PallasFp × SeededRNG :=
  let (W, rng1) := rng.nextPallasArray numAux
  let (u, rng2) := rng1.nextPallas
  let (x, rng3) := rng2.nextPallasArray numPub
  let (rW, rng4) := rng3.nextPallas
  let (rE, rng5) := rng4.nextPallas
  let (rT, rng6) := rng5.nextPallas
  ({ W, u, x, rW, rE, rT }, rng6)

end RandomRelaxedSeed

/-- Proof of a general Relaxed+Relaxed NIFS fold: the second relaxed instance `U2` (masking
instance `U_rand` in ZK Spartan) and the blinded cross-term commitment `commT`. -/
structure RelaxedNIFSProof (Inst Point : Type) where
  U2 : Inst
  commT : Point
  deriving BEq, DecidableEq, Inhabited

/-! ## Shared Parallel Row Helper & Generic RelaxedNIFS Core -/

/-- Execute a row-wise function `f : Nat → α` across `[0, m)`, parallelizing across up to 16 chunks
via `Task.spawn` when `m ≥ 512`. -/
@[inline] def parallelRows {α : Type} (m : Nat) (f : Nat → α) : Array α := Id.run do
  let computeRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      chunk := chunk.push (f i)
    return chunk
  if m < 512 then
    return computeRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task (Array α)) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => computeRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let lastChunk := computeRange lastLo lastHi
  let mut out := Array.emptyWithCapacity m
  for task in tasks do
    out := out ++ task.get
  out := out ++ lastChunk
  return out

/-- Curve/transcript/commit operations dictionary shared by `Pallas.RelaxedNIFS` and
`Vesta.RelaxedNIFS`. -/
structure RelaxedNIFSOps (Scalar Affine Jacobian GeneratorParams Inst : Type) where
  instCommW : Inst → Affine
  instCommE : Inst → Affine
  instU : Inst → Scalar
  instX : Inst → Array Scalar
  mkInst : Affine → Affine → Scalar → Array Scalar → Inst
  defaultInst : Nat → Inst
  affineInf : Affine
  affineIsOnCurve : Affine → Bool
  affineToJac : Affine → Jacobian
  affineScalarMul : Affine → Scalar → Jacobian
  jacAdd : Jacobian → Jacobian → Jacobian
  jacToAffine : Jacobian → Affine
  batchToAffine : Array Jacobian → Array Affine
  ckGensSize : GeneratorParams → Nat
  ckH : GeneratorParams → Affine
  commitBlindedAffineChecked : GeneratorParams → Array Scalar → Scalar → Except String Affine
  computeCrossTermFast : R1CSShape Scalar → Scalar → Scalar → Array Scalar → Array Scalar → Array Scalar
  computeRandE : R1CSShape Scalar → Scalar → Array Scalar → Array Scalar
  absorbScalar : ByteTranscript → String → Scalar → ByteTranscript
  absorbScalarArray : ByteTranscript → String → Array Scalar → ByteTranscript
  absorbPoint : ByteTranscript → String → Affine → ByteTranscript
  squeezeNonZero : ByteTranscript → String → Scalar × ByteTranscript

namespace RelaxedNIFSCore

/-- Fold two relaxed instances `U1` and `U2` with cross-term commitment `commT` and challenge `rho`:
- `commW* = U1.commW + [rho] · U2.commW`
- `commE* = U1.commE + [rho] · commT + [rho^2] · U2.commE`
- `u* = U1.u + rho · U2.u`
- `x* = U1.x + rho · U2.x` -/
@[inline] def foldInstance {Scalar Affine Jacobian GeneratorParams Inst : Type} [PrimeField Scalar]
    (ops : RelaxedNIFSOps Scalar Affine Jacobian GeneratorParams Inst)
    (U1 U2 : Inst) (commT : Affine) (rho : Scalar) : Inst :=
  let rho2 := rho * rho
  let u1W := ops.instCommW U1
  let u2W := ops.instCommW U2
  let u1E := ops.instCommE U1
  let u2E := ops.instCommE U2
  let commWStarJ :=
    if rho == 0 then ops.affineToJac u1W
    else ops.jacAdd (ops.affineToJac u1W) (ops.affineScalarMul u2W rho)
  let commEStarJ :=
    let base :=
      if rho == 0 then ops.affineToJac u1E
      else ops.jacAdd (ops.affineToJac u1E) (ops.affineScalarMul commT rho)
    if rho2 == 0 then base
    else ops.jacAdd base (ops.affineScalarMul u2E rho2)
  let aff := ops.batchToAffine #[commWStarJ, commEStarJ]
  ops.mkInst
    (aff.getD 0 ops.affineInf)
    (aff.getD 1 ops.affineInf)
    (ops.instU U1 + rho * ops.instU U2)
    (vecAddScaled (ops.instX U1) (ops.instX U2) rho)

/-- Fold two relaxed witnesses `W1` and `W2` with cross-term `T`, blinding `rT`, and challenge `rho`:
- `W* = W1.W + rho · W2.W`, `rW* = W1.rW + rho · W2.rW`
- `E* = W1.E + rho · T + rho^2 · W2.E`, `rE* = W1.rE + rho · rT + rho^2 · W2.rE` -/
@[inline] def foldWitness {Scalar : Type} [PrimeField Scalar]
    (W1 W2 : RelaxedR1CSWitness Scalar) (T : Array Scalar) (rT rho : Scalar) :
    RelaxedR1CSWitness Scalar :=
  let rho2 := rho * rho
  if max W1.W.size W2.W.size < 4096 then
    { W := vecAddScaled W1.W W2.W rho
      E := vecAddScaled (vecAddScaled W1.E T rho) W2.E rho2
      rW := W1.rW + rho * W2.rW
      rE := W1.rE + rho * rT + rho2 * W2.rE }
  else
    let wTask : Task (Array Scalar) := Task.spawn fun _ => vecAddScaled W1.W W2.W rho
    let eStar := vecAddScaled (vecAddScaled W1.E T rho) W2.E rho2
    { W := wTask.get
      E := eStar
      rW := W1.rW + rho * W2.rW
      rE := W1.rE + rho * rT + rho2 * W2.rE }

/-- Derive the non-zero general RelaxedNIFS folding challenge `rho` by absorbing `U1`, `U2`, and
`commT` into `tr` (`docs/compressed-snark-design.md` §5.2). -/
@[inline] def challenge {Scalar Affine Jacobian GeneratorParams Inst : Type}
    (ops : RelaxedNIFSOps Scalar Affine Jacobian GeneratorParams Inst)
    (tr : ByteTranscript) (U1 U2 : Inst) (commT : Affine) : Scalar × ByteTranscript :=
  let tr1 := ops.absorbPoint tr "rnifs_U1_commW" (ops.instCommW U1)
  let tr2 := ops.absorbPoint tr1 "rnifs_U1_commE" (ops.instCommE U1)
  let tr3 := ops.absorbScalar tr2 "rnifs_U1_u" (ops.instU U1)
  let tr4 := ops.absorbScalarArray tr3 "rnifs_U1_x" (ops.instX U1)
  let tr5 := ops.absorbPoint tr4 "rnifs_U2_commW" (ops.instCommW U2)
  let tr6 := ops.absorbPoint tr5 "rnifs_U2_commE" (ops.instCommE U2)
  let tr7 := ops.absorbScalar tr6 "rnifs_U2_u" (ops.instU U2)
  let tr8 := ops.absorbScalarArray tr7 "rnifs_U2_x" (ops.instX U2)
  let tr9 := ops.absorbPoint tr8 "rnifs_commT" commT
  ops.squeezeNonZero tr9 "rnifs_rho"

/-- Sample a satisfying `(U_rand, W_rand)` pair from `rnd` (`docs/compressed-snark-design.md` §5.1).
Fast-paths `RandomRelaxedSeed.zero` (`W = #[], x = #[], u = rW = rE = rT = 0`) and explicitly sized
all-zero seeds to `(default, default)`. -/
@[inline] def sampleRandomSatisfyingRelaxed {Scalar Affine Jacobian GeneratorParams Inst : Type}
    [PrimeField Scalar] (prefix_ : String)
    (ops : RelaxedNIFSOps Scalar Affine Jacobian GeneratorParams Inst)
    (shape : R1CSShape Scalar) (ck : GeneratorParams) (rnd : RandomRelaxedSeed Scalar) :
    Except String (Inst × RelaxedR1CSWitness Scalar) := do
  if !shape.isWellFormed then
    throw s!"{prefix_}.sampleRandomSatisfyingRelaxed: R1CS shape is not well-formed"
  if shape.minGenerators > ops.ckGensSize ck then
    throw s!"{prefix_}.sampleRandomSatisfyingRelaxed: undersized commitment key ({ops.ckGensSize ck} < {shape.minGenerators})"
  let isEmptyZero :=
    rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 && rnd.rT == 0
  let isSizedZero :=
    rnd.W.size == shape.numAux && rnd.x.size == shape.numPub &&
    rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
    rnd.W.all (· == 0) && rnd.x.all (· == 0)
  if isEmptyZero || isSizedZero then
    pure (ops.defaultInst shape.numPub, RelaxedR1CSWitness.default shape)
  else
    if rnd.W.size != shape.numAux then
      throw s!"{prefix_}.sampleRandomSatisfyingRelaxed: W length mismatch ({rnd.W.size} vs {shape.numAux})"
    if rnd.x.size != shape.numPub then
      throw s!"{prefix_}.sampleRandomSatisfyingRelaxed: x length mismatch ({rnd.x.size} vs {shape.numPub})"
    let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
    let commWTask : Task (Except String Affine) :=
      Task.spawn fun _ => ops.commitBlindedAffineChecked ck rnd.W rnd.rW
    let eRand := ops.computeRandE shape rnd.u zRand
    let commE ← ops.commitBlindedAffineChecked ck eRand rnd.rE
    let commW ← commWTask.get
    pure (ops.mkInst commW commE rnd.u rnd.x,
      { W := rnd.W, E := eRand, rW := rnd.rW, rE := rnd.rE })

/-- Prove a general Relaxed+Relaxed NIFS fold between `(U1, W1)` and `(U2, W2)`. -/
@[inline] def prove {Scalar Affine Jacobian GeneratorParams Inst : Type} [PrimeField Scalar]
    (prefix_ : String) (ops : RelaxedNIFSOps Scalar Affine Jacobian GeneratorParams Inst)
    (shape : R1CSShape Scalar) (ck : GeneratorParams) (tr : ByteTranscript)
    (U1 : Inst) (W1 : RelaxedR1CSWitness Scalar)
    (U2 : Inst) (W2 : RelaxedR1CSWitness Scalar) (rT : Scalar := 0) :
    Except String (RelaxedNIFSProof Inst Affine × Inst × RelaxedR1CSWitness Scalar × ByteTranscript) := do
  if !shape.isWellFormed then
    throw s!"{prefix_}.RelaxedNIFS.prove: R1CS shape is not well-formed"
  if shape.minGenerators > ops.ckGensSize ck then
    throw s!"{prefix_}.RelaxedNIFS.prove: undersized commitment key ({ops.ckGensSize ck} < {shape.minGenerators})"
  if W1.W.size != shape.numAux then
    throw s!"{prefix_}.RelaxedNIFS.prove: W1.W length mismatch ({W1.W.size} vs {shape.numAux})"
  if W1.E.size != shape.numCons then
    throw s!"{prefix_}.RelaxedNIFS.prove: W1.E length mismatch ({W1.E.size} vs {shape.numCons})"
  if W2.W.size != shape.numAux then
    throw s!"{prefix_}.RelaxedNIFS.prove: W2.W length mismatch ({W2.W.size} vs {shape.numAux})"
  if W2.E.size != shape.numCons then
    throw s!"{prefix_}.RelaxedNIFS.prove: W2.E length mismatch ({W2.E.size} vs {shape.numCons})"
  if (ops.instX U1).size != shape.numPub then
    throw s!"{prefix_}.RelaxedNIFS.prove: U1.x length mismatch ({(ops.instX U1).size} vs {shape.numPub})"
  if (ops.instX U2).size != shape.numPub then
    throw s!"{prefix_}.RelaxedNIFS.prove: U2.x length mismatch ({(ops.instX U2).size} vs {shape.numPub})"
  let u1Zero := ops.instU U1 == 0 && (ops.instX U1).all (· == 0) && W1.W.all (· == 0)
  let u2Zero := ops.instU U2 == 0 && (ops.instX U2).all (· == 0) && W2.W.all (· == 0)
  let (T, commT) ←
    if u1Zero || u2Zero then
      let T := Array.replicate shape.numCons (0 : Scalar)
      let commT :=
        if rT == 0 then ops.affineInf
        else ops.jacToAffine (ops.affineScalarMul (ops.ckH ck) rT)
      pure (T, commT)
    else
      let z1 := R1CSShape.assembleRelaxed W1.W (ops.instU U1) (ops.instX U1)
      let z2 := R1CSShape.assembleRelaxed W2.W (ops.instU U2) (ops.instX U2)
      let T := ops.computeCrossTermFast shape (ops.instU U1) (ops.instU U2) z1 z2
      let commT ← ops.commitBlindedAffineChecked ck T rT
      pure (T, commT)
  let (rho, tr') := challenge ops tr U1 U2 commT
  let uTask : Task Inst := Task.spawn fun _ => foldInstance ops U1 U2 commT rho
  let wStar := foldWitness W1 W2 T rT rho
  pure ({ U2, commT }, uTask.get, wStar, tr')

/-- Verify a general Relaxed+Relaxed NIFS fold, enforcing curve membership (`isOnCurve`) on all 5
commitments, public-input arity match, and `rho ≠ 0`. -/
@[inline] def verify {Scalar Affine Jacobian GeneratorParams Inst : Type} [PrimeField Scalar]
    (prefix_ : String) (ops : RelaxedNIFSOps Scalar Affine Jacobian GeneratorParams Inst)
    (tr : ByteTranscript) (U1 : Inst) (proof : RelaxedNIFSProof Inst Affine) :
    Except String (Inst × ByteTranscript) := do
  if !ops.affineIsOnCurve (ops.instCommW U1) then
    throw s!"{prefix_}.RelaxedNIFS.verify: U1.commW is not a valid curve point"
  if !ops.affineIsOnCurve (ops.instCommE U1) then
    throw s!"{prefix_}.RelaxedNIFS.verify: U1.commE is not a valid curve point"
  if !ops.affineIsOnCurve (ops.instCommW proof.U2) then
    throw s!"{prefix_}.RelaxedNIFS.verify: proof.U2.commW is not a valid curve point"
  if !ops.affineIsOnCurve (ops.instCommE proof.U2) then
    throw s!"{prefix_}.RelaxedNIFS.verify: proof.U2.commE is not a valid curve point"
  if !ops.affineIsOnCurve proof.commT then
    throw s!"{prefix_}.RelaxedNIFS.verify: proof.commT is not a valid curve point"
  if (ops.instX U1).size != (ops.instX proof.U2).size then
    throw s!"{prefix_}.RelaxedNIFS.verify: public input arity mismatch ({(ops.instX U1).size} vs {(ops.instX proof.U2).size})"
  let (rho, tr') := challenge ops tr U1 proof.U2 proof.commT
  if rho == 0 then
    throw s!"{prefix_}.RelaxedNIFS.verify: derived zero challenge"
  pure (foldInstance ops U1 proof.U2 proof.commT rho, tr')

end RelaxedNIFSCore

/-! ## Pallas-Committed General RelaxedNIFS (Primary Circuits over `VestaFp`) -/

namespace Pallas

/-- Fast parallel unboxed general cross-term vector `T`:
`T[i] = (A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - u2 * (C z1)[i]`
over `VestaFp`. -/
def computeCrossTermGeneralFast (shape : R1CSShape VestaFp) (u1 u2 : VestaFp)
    (z1 z2 : Array VestaFp) : Array VestaFp :=
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-VestaFp.one).val
  parallelRows shape.numCons fun i =>
    let (az1, az2) :=
      if ha : i < aSz then evalRowDualVestaLoop matA[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
      else (VestaFp.zero, VestaFp.zero)
    let (bz1, bz2) :=
      if hb : i < bSz then evalRowDualVestaLoop matB[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
      else (VestaFp.zero, VestaFp.zero)
    let (cz1, cz2) :=
      if hc : i < cSz then evalRowDualVestaLoop matC[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
      else (VestaFp.zero, VestaFp.zero)
    az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1

/-- Fast parallel unboxed computation of the random relaxed error vector
`ERand[i] = (A z)[i] * (B z)[i] - u * (C z)[i]` over `VestaFp`. -/
def computeRandE (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp) :
    Array VestaFp :=
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-VestaFp.one).val
  parallelRows shape.numCons fun i =>
    let aVal := if ha : i < aSz then evalRowVestaLoop matA[i] z negOne 0 0 0 0 0 else VestaFp.zero
    let bVal := if hb : i < bSz then evalRowVestaLoop matB[i] z negOne 0 0 0 0 0 else VestaFp.zero
    let cVal := if hc : i < cSz then evalRowVestaLoop matC[i] z negOne 0 0 0 0 0 else VestaFp.zero
    aVal * bVal - u * cVal

/-- Operations dictionary binding `Pallas` curves, `VestaFp` scalars, and `ByteTranscript`. -/
def relaxedNIFSOps :
    RelaxedNIFSOps VestaFp Lurk.Pallas.Affine Lurk.Pallas.Jacobian
      Lurk.Pallas.GeneratorParams RelaxedR1CSInstance where
  instCommW := RelaxedR1CSInstance.commW
  instCommE := RelaxedR1CSInstance.commE
  instU := RelaxedR1CSInstance.u
  instX := RelaxedR1CSInstance.x
  mkInst := RelaxedR1CSInstance.mk
  defaultInst := RelaxedR1CSInstance.default
  affineInf := Lurk.Pallas.Affine.inf
  affineIsOnCurve := Lurk.Pallas.Affine.isOnCurve
  affineToJac := Lurk.Pallas.Affine.toJacobian
  affineScalarMul := Lurk.Pallas.Affine.scalarMul
  jacAdd := Lurk.Pallas.Jacobian.add
  jacToAffine := Lurk.Pallas.Jacobian.toAffine
  batchToAffine := Lurk.Pallas.batchToAffine
  ckGensSize := fun ck => ck.gens.size
  ckH := Lurk.Pallas.GeneratorParams.h
  commitBlindedAffineChecked := Lurk.Pallas.commitBlindedAffineChecked
  computeCrossTermFast := computeCrossTermGeneralFast
  computeRandE := computeRandE
  absorbScalar := ByteTranscript.absorbVesta
  absorbScalarArray := ByteTranscript.absorbVestaArray
  absorbPoint := ByteTranscript.absorbPallasPoint
  squeezeNonZero := ByteTranscript.squeezeNonZeroVesta

/-- Sample a satisfying Pallas-committed `(U_rand, W_rand)` pair from `rnd : RandomRelaxedSeed VestaFp`. -/
def sampleRandomSatisfyingRelaxed (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (rnd : RandomRelaxedSeed VestaFp) :
    Except String (RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) :=
  RelaxedNIFSCore.sampleRandomSatisfyingRelaxed "Pallas" relaxedNIFSOps shape ck rnd

namespace RelaxedNIFS

/-- Fold two Pallas `RelaxedR1CSInstance`s with cross-term commitment `commT` and scalar `rho`. -/
def foldInstance (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine)
    (rho : VestaFp) : RelaxedR1CSInstance :=
  RelaxedNIFSCore.foldInstance relaxedNIFSOps U1 U2 commT rho

/-- Fold two `RelaxedR1CSWitness VestaFp`s with cross-term `T`, blinding `rT`, and scalar `rho`. -/
def foldWitness (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp)
    (rT rho : VestaFp) : RelaxedR1CSWitness VestaFp :=
  RelaxedNIFSCore.foldWitness W1 W2 T rT rho

/-- Derive the non-zero Pallas RelaxedNIFS challenge `rho : VestaFp` from `tr`, `U1`, `U2`, and `commT`. -/
def challenge (tr : ByteTranscript) (U1 U2 : RelaxedR1CSInstance)
    (commT : Lurk.Pallas.Affine) : VestaFp × ByteTranscript :=
  RelaxedNIFSCore.challenge relaxedNIFSOps tr U1 U2 commT

/-- Prove a general Relaxed+Relaxed NIFS fold on Pallas (`VestaFp` witnesses). -/
def prove (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams) (tr : ByteTranscript)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : RelaxedR1CSInstance) (W2 : RelaxedR1CSWitness VestaFp)
    (rT : VestaFp := 0) :
    Except String (RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine ×
      RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp × ByteTranscript) :=
  RelaxedNIFSCore.prove "Pallas" relaxedNIFSOps shape ck tr U1 W1 U2 W2 rT

/-- Verify a general Relaxed+Relaxed NIFS fold on Pallas. -/
def verify (tr : ByteTranscript) (U1 : RelaxedR1CSInstance)
    (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine) :
    Except String (RelaxedR1CSInstance × ByteTranscript) :=
  RelaxedNIFSCore.verify "Pallas" relaxedNIFSOps tr U1 proof

end RelaxedNIFS

end Pallas

/-! ## Vesta-Committed General RelaxedNIFS (Secondary Circuits over `PallasFp`) -/

namespace Vesta

/-- Fast parallel unboxed general cross-term vector `T`:
`T[i] = (A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - u2 * (C z1)[i]`
over `PallasFp`. -/
def computeCrossTermGeneralFast (shape : R1CSShape PallasFp) (u1 u2 : PallasFp)
    (z1 z2 : Array PallasFp) : Array PallasFp :=
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-PallasFp.one).val
  parallelRows shape.numCons fun i =>
    let (az1, az2) :=
      if ha : i < aSz then evalRowDualPallasLoop matA[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
      else (PallasFp.zero, PallasFp.zero)
    let (bz1, bz2) :=
      if hb : i < bSz then evalRowDualPallasLoop matB[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
      else (PallasFp.zero, PallasFp.zero)
    let (cz1, cz2) :=
      if hc : i < cSz then evalRowDualPallasLoop matC[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
      else (PallasFp.zero, PallasFp.zero)
    az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1

/-- Fast parallel unboxed computation of the random relaxed error vector
`ERand[i] = (A z)[i] * (B z)[i] - u * (C z)[i]` over `PallasFp`. -/
def computeRandE (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp) :
    Array PallasFp :=
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-PallasFp.one).val
  parallelRows shape.numCons fun i =>
    let aVal := if ha : i < aSz then evalRowPallasLoop matA[i] z negOne 0 0 0 0 0 else PallasFp.zero
    let bVal := if hb : i < bSz then evalRowPallasLoop matB[i] z negOne 0 0 0 0 0 else PallasFp.zero
    let cVal := if hc : i < cSz then evalRowPallasLoop matC[i] z negOne 0 0 0 0 0 else PallasFp.zero
    aVal * bVal - u * cVal

/-- Operations dictionary binding `Vesta` curves, `PallasFp` scalars, and `ByteTranscript`. -/
def relaxedNIFSOps :
    RelaxedNIFSOps PallasFp Lurk.Vesta.Affine Lurk.Vesta.Jacobian
      Lurk.Vesta.GeneratorParams RelaxedR1CSInstance where
  instCommW := RelaxedR1CSInstance.commW
  instCommE := RelaxedR1CSInstance.commE
  instU := RelaxedR1CSInstance.u
  instX := RelaxedR1CSInstance.x
  mkInst := RelaxedR1CSInstance.mk
  defaultInst := RelaxedR1CSInstance.default
  affineInf := Lurk.Vesta.Affine.inf
  affineIsOnCurve := Lurk.Vesta.Affine.isOnCurve
  affineToJac := Lurk.Vesta.Affine.toJacobian
  affineScalarMul := Lurk.Vesta.Affine.scalarMul
  jacAdd := Lurk.Vesta.Jacobian.add
  jacToAffine := Lurk.Vesta.Jacobian.toAffine
  batchToAffine := Lurk.Vesta.batchToAffine
  ckGensSize := fun ck => ck.gens.size
  ckH := Lurk.Vesta.GeneratorParams.h
  commitBlindedAffineChecked := Lurk.Vesta.commitBlindedAffineChecked
  computeCrossTermFast := computeCrossTermGeneralFast
  computeRandE := computeRandE
  absorbScalar := ByteTranscript.absorbPallas
  absorbScalarArray := ByteTranscript.absorbPallasArray
  absorbPoint := ByteTranscript.absorbVestaPoint
  squeezeNonZero := ByteTranscript.squeezeNonZeroPallas

/-- Sample a satisfying Vesta-committed `(U_rand, W_rand)` pair from `rnd : RandomRelaxedSeed PallasFp`. -/
def sampleRandomSatisfyingRelaxed (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (rnd : RandomRelaxedSeed PallasFp) :
    Except String (RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) :=
  RelaxedNIFSCore.sampleRandomSatisfyingRelaxed "Vesta" relaxedNIFSOps shape ck rnd

namespace RelaxedNIFS

/-- Fold two Vesta `RelaxedR1CSInstance`s with cross-term commitment `commT` and scalar `rho`. -/
def foldInstance (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine)
    (rho : PallasFp) : RelaxedR1CSInstance :=
  RelaxedNIFSCore.foldInstance relaxedNIFSOps U1 U2 commT rho

/-- Fold two `RelaxedR1CSWitness PallasFp`s with cross-term `T`, blinding `rT`, and scalar `rho`. -/
def foldWitness (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp)
    (rT rho : PallasFp) : RelaxedR1CSWitness PallasFp :=
  RelaxedNIFSCore.foldWitness W1 W2 T rT rho

/-- Derive the non-zero Vesta RelaxedNIFS challenge `rho : PallasFp` from `tr`, `U1`, `U2`, and `commT`. -/
def challenge (tr : ByteTranscript) (U1 U2 : RelaxedR1CSInstance)
    (commT : Lurk.Vesta.Affine) : PallasFp × ByteTranscript :=
  RelaxedNIFSCore.challenge relaxedNIFSOps tr U1 U2 commT

/-- Prove a general Relaxed+Relaxed NIFS fold on Vesta (`PallasFp` witnesses). -/
def prove (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams) (tr : ByteTranscript)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : RelaxedR1CSInstance) (W2 : RelaxedR1CSWitness PallasFp)
    (rT : PallasFp := 0) :
    Except String (RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine ×
      RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp × ByteTranscript) :=
  RelaxedNIFSCore.prove "Vesta" relaxedNIFSOps shape ck tr U1 W1 U2 W2 rT

/-- Verify a general Relaxed+Relaxed NIFS fold on Vesta. -/
def verify (tr : ByteTranscript) (U1 : RelaxedR1CSInstance)
    (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine) :
    Except String (RelaxedR1CSInstance × ByteTranscript) :=
  RelaxedNIFSCore.verify "Vesta" relaxedNIFSOps tr U1 proof

end RelaxedNIFS

end Vesta

end Lurk.Nova
