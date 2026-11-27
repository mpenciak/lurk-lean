module

public import Lurk.Nova.RelaxedR1CS
public import Lurk.Nova.Transcript
public import Lurk.Nova.MLE
public import Lurk.Nova.Sumcheck
public import Lurk.Nova.IPA

/-!
# Relaxed-R1CS Spartan SNARK (`Pallas.RelaxedR1CSSNARK` and `Vesta.RelaxedR1CSSNARK`)

Implements the four-stage Relaxed-R1CS Spartan SNARK with shared-point evaluation batching
(`docs/compressed-snark-design.md` §3.1–§3.3, §6.2–§6.4, decisions `D79`, `D80`, `D81`):

1. **Statement binding & Stage 1 (Outer, degree-3, `s_x` rounds)**: absorbs O(1) shape dimensions
   (`"spartan_numCons"`, `"spartan_numAux"`, `"spartan_numPub"`) and public instance `U`
   (`"spartan_U_commW"`, `"spartan_U_commE"`, `"spartan_U_u"`, `"spartan_U_x"`), squeezes
   `τ ∈ F^{s_x}` (`"outer_tau"`), runs
   `Sumcheck.proveOuterDeg3` / `verifyDeg3` (`"outer"`) on `∑ eq~(τ, x) · (Az[x] · Bz[x] - u · Cz[x] - E[x]) = 0`,
   and absorbs `(v_A, v_B, v_C, v_E)` (`"outer_evals"`).
2. **Stage 2 (Inner, degree-2, `s_y = s_w + 1` rounds)**: squeezes `r_in` (`"inner_r"`), runs
   `Sumcheck.proveProductDeg2` / `verifyDeg2` (`"inner"`) over the split-`Z` layout
   `Z_pad = W_pad ++ UX_pad` with bound row-combination table `M_{r_x}`, absorbs `v_W`
   (`"inner_vW"`), and verifies against sparse `evalSparseABC` + `evalUX`.
3. **Stage 3 (Batch, degree-2, `k = max s_x s_w` rounds)**: lifts `r'_y` and `r_x` via
   `MLE.liftPointMSB`, squeezes `β` (`"batch_beta"`), runs `Sumcheck.proveBatchDeg2` / `verifyDeg2`
   (`"batch"`) combining `W_pad~(r̂_W) = v_W` and `E_pad~(r̂_E) = v_E` at a shared point `r_u`, and
   absorbs `(w_u, e_u)` (`"batch_evals"`).
4. **Stage 4 (Combined IPA)**: squeezes `α` (`"ipa_alpha"`), forms combined commitment
   `C := U.commW + [α] · U.commE` and evaluation `v_u := w_u + α · e_u`, and proves/verifies
   one blinded Schnorr ZK-IPA opening (`Pallas.IPA` / `Vesta.IPA`) at `r_u`.
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Proof Object and Shared Curve/Transcript Dictionary -/

/-- Relaxed-R1CS Spartan SNARK proof carrying the three compressed Sumcheck proofs, claimed
intermediate multilinear evaluations, and the single combined ZK-IPA opening proof. -/
structure RelaxedR1CSSNARK (Point F : Type) where
  outerProof : SumcheckProofDeg3 F
  vA : F
  vB : F
  vC : F
  vE : F
  innerProof : SumcheckProofDeg2 F
  vW : F
  batchProof : SumcheckProofDeg2 F
  wU : F
  eU : F
  ipaProof : IPAProof Point F
  deriving BEq, DecidableEq, Inhabited

/-- Curve, instance-projection, and transcript dictionary shared between
`Pallas.RelaxedR1CSSNARK` and `Vesta.RelaxedR1CSSNARK`. -/
structure SpartanOps (Affine Jacobian Scalar CK Inst : Type) [Zero Scalar] where
  ipaOps : IPACurveOps Affine Jacobian Scalar
  instCommW : Inst → Affine
  instCommE : Inst → Affine
  instU : Inst → Scalar
  instX : Inst → Array Scalar
  ckGensSize : CK → Nat
  squeezeArray : ByteTranscript → String → Nat → Array Scalar × ByteTranscript
  ipaProve : CK → ByteTranscript → Affine → Array Scalar → Scalar →
    Array Scalar → Scalar → IPARandomness Scalar →
    Except String (IPAProof Affine Scalar × ByteTranscript)
  ipaVerify : CK → ByteTranscript → Affine → Array Scalar → Scalar →
    IPAProof Affine Scalar → Except String ByteTranscript

/-! ## Generic Spartan Prover & Verifier Core (`SpartanCore`) -/

namespace SpartanCore

/-- Combine two Pedersen commitments as `commW + [alpha] · commE`. -/
@[inline] def combineCommitments {Affine Jacobian Scalar : Type}
    (ipaOps : IPACurveOps Affine Jacobian Scalar)
    (commW commE : Affine) (alpha : Scalar) : Affine :=
  ipaOps.jacToAffine
    (ipaOps.jacAdd (ipaOps.affineToJac commW) (ipaOps.affineScalarMul commE alpha))

/-- Validate prover shape, commitment key, instance, and witness dimensions. -/
@[specialize] def checkProveInputs {Affine Jacobian Scalar CK Inst : Type} [Zero Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) (W : RelaxedR1CSWitness Scalar) :
    Except String Unit := do
  if !shape.isWellFormed then
    throw s!"{side}.RelaxedR1CSSNARK.prove: R1CS shape is not well-formed"
  let x := ops.instX U
  if x.size != shape.numPub then
    throw s!"{side}.RelaxedR1CSSNARK.prove: public input length mismatch ({x.size} vs {shape.numPub})"
  let gensSize := ops.ckGensSize ck
  if gensSize < shape.ipaKeySize then
    throw s!"{side}.RelaxedR1CSSNARK.prove: undersized commitment key ({gensSize} < {shape.ipaKeySize})"
  if W.W.size != shape.numAux then
    throw s!"{side}.RelaxedR1CSSNARK.prove: W.W length mismatch ({W.W.size} vs {shape.numAux})"
  if W.E.size != shape.numCons then
    throw s!"{side}.RelaxedR1CSSNARK.prove: W.E length mismatch ({W.E.size} vs {shape.numCons})"

/-- Validate verifier shape, commitment key, public input arity, and curve membership. -/
@[specialize] def checkVerifyInputs {Affine Jacobian Scalar CK Inst : Type} [Zero Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) :
    Except String Unit := do
  if !shape.isWellFormed then
    throw s!"{side}.RelaxedR1CSSNARK.verify: R1CS shape is not well-formed"
  let x := ops.instX U
  if x.size != shape.numPub then
    throw s!"{side}.RelaxedR1CSSNARK.verify: public input length mismatch ({x.size} vs {shape.numPub})"
  let gensSize := ops.ckGensSize ck
  if gensSize < shape.ipaKeySize then
    throw s!"{side}.RelaxedR1CSSNARK.verify: undersized commitment key ({gensSize} < {shape.ipaKeySize})"
  if !ops.ipaOps.affineIsOnCurve (ops.instCommW U) then
    throw s!"{side}.RelaxedR1CSSNARK.verify: U.commW is not a valid curve point"
  if !ops.ipaOps.affineIsOnCurve (ops.instCommE U) then
    throw s!"{side}.RelaxedR1CSSNARK.verify: U.commE is not a valid curve point"

/-- Absorb O(1) R1CS shape dimensions and public Relaxed R1CS instance `U` into `tr` before
squeezing `tau`, binding standalone Spartan proofs to `(shape, U)`. -/
@[inline] def initTranscript {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    (shape : R1CSShape Scalar) (tr : ByteTranscript) (U : Inst) : ByteTranscript :=
  let tr1 := tr.absorbU64 "spartan_numCons" shape.numCons.toUInt64
  let tr2 := tr1.absorbU64 "spartan_numAux" shape.numAux.toUInt64
  let tr3 := tr2.absorbU64 "spartan_numPub" shape.numPub.toUInt64
  let tr4 := ops.ipaOps.absorbPoint tr3 "spartan_U_commW" (ops.instCommW U)
  let tr5 := ops.ipaOps.absorbPoint tr4 "spartan_U_commE" (ops.instCommE U)
  let tr6 := TranscriptField.absorb tr5 "spartan_U_u" (ops.instU U)
  TranscriptField.absorbArray tr6 "spartan_U_x" (ops.instX U)

/-- Alias for `initTranscript` kept for backwards compatibility with existing callers/tests. -/
@[inline] abbrev absorbStatement {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    (shape : R1CSShape Scalar) (tr : ByteTranscript) (U : Inst) : ByteTranscript :=
  initTranscript ops shape tr U

/-- Stage 1 verifier: replay the outer degree-3 sumcheck and check `eOuter` against `eq~(tau, r_x)`. -/
@[specialize] def verifyOuterStage {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (tr : ByteTranscript) (u : Scalar)
    (proof : RelaxedR1CSSNARK Affine Scalar) :
    Except String (Array Scalar × ByteTranscript) := do
  let sX := shape.numRoundsX
  let (tau, tr1) := ops.squeezeArray tr "outer_tau" sX
  let (rX, eOuter, tr2) ← Sumcheck.verifyDeg3 tr1 "outer" sX 0 proof.outerProof
  let tr2' := TranscriptField.absorbArray tr2 "outer_evals"
    #[proof.vA, proof.vB, proof.vC, proof.vE]
  let expectedOuter := EqPoly.eval tau rX * (proof.vA * proof.vB - u * proof.vC - proof.vE)
  if eOuter != expectedOuter then
    throw s!"{side}.RelaxedR1CSSNARK.verify: outer sumcheck check failed"
  pure (rX, tr2')

/-- Stage 2 verifier: replay the inner degree-2 sumcheck and check `eInner` via `evalSparseABC` + `evalUX`. -/
@[specialize] def verifyInnerStage {Affine Scalar : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (side : String) (shape : R1CSShape Scalar) (tr2' : ByteTranscript)
    (u : Scalar) (x : Array Scalar) (rX : Array Scalar)
    (proof : RelaxedR1CSSNARK Affine Scalar) :
    Except String (Array Scalar × ByteTranscript) := do
  let sY := shape.numRoundsY
  let (rIn, tr3) := TranscriptField.squeeze tr2' "inner_r"
  let sIn0 := proof.vA + rIn * proof.vB + rIn * rIn * proof.vC
  let (rY, eInner, tr4) ← Sumcheck.verifyDeg2 tr3 "inner" sY sIn0 proof.innerProof
  let tr4' := TranscriptField.absorb tr4 "inner_vW" proof.vW
  if hry : 0 < rY.size then
    let rY0 := rY[0]
    let r'Y := rY.extract 1 rY.size
    let (eA, eB, eC) := MLE.evalSparseABC shape rX rY
    let vUX := MLE.evalUX u x r'Y
    let vZ := (1 - rY0) * proof.vW + rY0 * vUX
    let expectedInner := (eA + rIn * eB + rIn * rIn * eC) * vZ
    if eInner != expectedInner then
      throw s!"{side}.RelaxedR1CSSNARK.verify: inner sumcheck check failed"
    pure (r'Y, tr4')
  else
    throw s!"{side}.RelaxedR1CSSNARK.verify: empty inner challenge vector"

/-- Stage 3 verifier: lift `r'Y` and `rX` to `k` variables, replay the batching degree-2 sumcheck,
and check `eBatch` against `wU * eq~(rHatW, r_u) + beta * eU * eq~(rHatE, r_u)`. -/
@[specialize] def verifyBatchStage {Affine Scalar : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (side : String) (shape : R1CSShape Scalar) (tr4' : ByteTranscript)
    (rX r'Y : Array Scalar) (proof : RelaxedR1CSSNARK Affine Scalar) :
    Except String (Array Scalar × ByteTranscript) := do
  let k := shape.numRoundsK
  let rHatW := MLE.liftPointMSB k r'Y
  let rHatE := MLE.liftPointMSB k rX
  let (beta, tr5) := TranscriptField.squeeze tr4' "batch_beta"
  let sBat0 := proof.vW + beta * proof.vE
  let (rU, eBatch, tr6) ← Sumcheck.verifyDeg2 tr5 "batch" k sBat0 proof.batchProof
  let tr6' := TranscriptField.absorbArray tr6 "batch_evals" #[proof.wU, proof.eU]
  let expectedBatch :=
    proof.wU * EqPoly.eval rHatW rU + beta * proof.eU * EqPoly.eval rHatE rU
  if eBatch != expectedBatch then
    throw s!"{side}.RelaxedR1CSSNARK.verify: batch sumcheck check failed"
  pure (rU, tr6')

/-- Stage 4 verifier: squeeze `alpha`, combine `U.commW + [alpha] · U.commE`, and verify one IPA opening. -/
@[specialize] def verifyIPAStage {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst)
    (ck : CK) (tr6' : ByteTranscript) (U : Inst) (rU : Array Scalar)
    (proof : RelaxedR1CSSNARK Affine Scalar) : Except String ByteTranscript := do
  let (alpha, tr7) := TranscriptField.squeeze tr6' "ipa_alpha"
  let c := combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
  let vU := proof.wU + alpha * proof.eU
  ops.ipaVerify ck tr7 c rU vU proof.ipaProof

/-- Generic Relaxed-R1CS Spartan prover parameterized by `SpartanOps`. -/
@[specialize] def proveWith {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ByteTranscript)
    (U : Inst) (W : RelaxedR1CSWitness Scalar)
    (ipaRand : IPARandomness Scalar := {}) :
    Except String (RelaxedR1CSSNARK Affine Scalar × ByteTranscript) := do
  checkProveInputs ops side shape ck U W
  let sX := shape.numRoundsX
  let sY := shape.numRoundsY
  let k := shape.numRoundsK
  let mPow := shape.paddedCons
  let nW := shape.paddedVarsHalf
  let kPow := shape.ipaKeySize
  let u := ops.instU U
  let x := ops.instX U

  -- Bind O(1) shape dimensions and public instance U before squeezing tau
  let tr0 := initTranscript ops shape tr U

  -- Stage 1: Outer degree-3 sumcheck (s_x rounds)
  let (tau, tr1) := ops.squeezeArray tr0 "outer_tau" sX
  let eqTau := EqPoly.evals tau
  let z := R1CSShape.assembleRelaxed W.W u x
  let (azRaw, bzRaw, czRaw) := shape.mulVecABC z
  let az := MLE.padPow2Zero azRaw mPow
  let bz := MLE.padPow2Zero bzRaw mPow
  let cz := MLE.padPow2Zero czRaw mPow
  let ePadM := MLE.padPow2Zero W.E mPow
  let (outerProof, rX, vA, vB, vC, vE, tr2) ←
    Sumcheck.proveOuterDeg3 tr1 "outer" sX eqTau az bz cz ePadM u
  let tr2' := TranscriptField.absorbArray tr2 "outer_evals" #[vA, vB, vC, vE]

  -- Stage 2: Inner degree-2 sumcheck (s_y = s_w + 1 rounds) over split-Z
  let (rIn, tr3) := TranscriptField.squeeze tr2' "inner_r"
  let eqRx := EqPoly.evals rX
  let mRx := MLE.buildBoundMatrixRowComb shape eqRx rIn
  let zPad := MLE.assembleSplitZ shape W.W u x
  let (innerProof, rY, _, _, tr4) ← Sumcheck.proveProductDeg2 tr3 "inner" sY mRx zPad
  let r'Y := rY.extract 1 rY.size
  let wPadNW := MLE.padPow2Zero W.W nW
  let vW := MLE.eval wPadNW r'Y
  let tr4' := TranscriptField.absorb tr4 "inner_vW" vW

  -- Stage 3: Shared-point evaluation-batching degree-2 sumcheck (k rounds)
  let rHatW := MLE.liftPointMSB k r'Y
  let rHatE := MLE.liftPointMSB k rX
  let (beta, tr5) := TranscriptField.squeeze tr4' "batch_beta"
  let wPadK := MLE.padPow2Zero W.W kPow
  let ePadK := MLE.padPow2Zero W.E kPow
  let bW := EqPoly.evals rHatW
  let bE := EqPoly.evals rHatE
  let (batchProof, rU, wU, eU, tr6) ←
    Sumcheck.proveBatchDeg2 tr5 "batch" k wPadK ePadK bW bE beta
  let tr6' := TranscriptField.absorbArray tr6 "batch_evals" #[wU, eU]

  -- Stage 4: Single combined blinded Schnorr ZK-IPA opening
  let (alpha, tr7) := TranscriptField.squeeze tr6' "ipa_alpha"
  let c := combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
  let vU := wU + alpha * eU
  let aVec := vecAddScaled wPadK ePadK alpha
  let rA := W.rW + alpha * W.rE
  let (ipaProof, tr8) ← ops.ipaProve ck tr7 c rU vU aVec rA ipaRand
  pure ({
    outerProof
    vA, vB, vC, vE
    innerProof
    vW
    batchProof
    wU, eU
    ipaProof
  }, tr8)

/-- Generic Relaxed-R1CS Spartan verifier parameterized by `SpartanOps`. -/
@[specialize] def verifyWith {Affine Jacobian Scalar CK Inst : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ByteTranscript)
    (U : Inst) (proof : RelaxedR1CSSNARK Affine Scalar) :
    Except String ByteTranscript := do
  checkVerifyInputs ops side shape ck U
  let tr0 := initTranscript ops shape tr U
  let u := ops.instU U
  let x := ops.instX U
  let (rX, tr2') ← verifyOuterStage ops side shape tr0 u proof
  let (r'Y, tr4') ← verifyInnerStage side shape tr2' u x rX proof
  let (rU, tr6') ← verifyBatchStage side shape tr4' rX r'Y proof
  verifyIPAStage ops ck tr6' U rU proof

end SpartanCore

/-! ## Pallas Relaxed-R1CS Spartan (`VestaFp` witnesses, `Lurk.Pallas` commitments) -/

namespace Pallas.RelaxedR1CSSNARK

/-- `SpartanOps` dictionary for `Pallas.RelaxedR1CSSNARK`. -/
def ops : SpartanOps Lurk.Pallas.Affine Lurk.Pallas.Jacobian VestaFp
    Lurk.Pallas.GeneratorParams Pallas.RelaxedR1CSInstance where
  ipaOps := Pallas.IPA.ops
  instCommW := Pallas.RelaxedR1CSInstance.commW
  instCommE := Pallas.RelaxedR1CSInstance.commE
  instU := Pallas.RelaxedR1CSInstance.u
  instX := Pallas.RelaxedR1CSInstance.x
  ckGensSize ck := ck.gens.size
  squeezeArray := ByteTranscript.squeezeVestaArray
  ipaProve := fun ck tr c r v a rA rand => Pallas.IPA.prove ck tr c r v a rA rand
  ipaVerify := Pallas.IPA.verify

/-- Prove satisfaction of a Pallas-committed Relaxed R1CS instance-witness pair `(U, W)`. -/
def prove (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (tr : ByteTranscript) (U : Pallas.RelaxedR1CSInstance)
    (W : RelaxedR1CSWitness VestaFp) (ipaRand : IPARandomness VestaFp := {}) :
    Except String (RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp × ByteTranscript) :=
  SpartanCore.proveWith ops "Pallas" shape ck tr U W ipaRand

/-- Verify a Pallas Relaxed-R1CS Spartan proof against `(shape, ck, tr, U)`. -/
def verify (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (tr : ByteTranscript) (U : Pallas.RelaxedR1CSInstance)
    (proof : RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp) :
    Except String ByteTranscript :=
  SpartanCore.verifyWith ops "Pallas" shape ck tr U proof

end Pallas.RelaxedR1CSSNARK

/-! ## Vesta Relaxed-R1CS Spartan (`PallasFp` witnesses, `Lurk.Vesta` commitments) -/

namespace Vesta.RelaxedR1CSSNARK

/-- `SpartanOps` dictionary for `Vesta.RelaxedR1CSSNARK`. -/
def ops : SpartanOps Lurk.Vesta.Affine Lurk.Vesta.Jacobian PallasFp
    Lurk.Vesta.GeneratorParams Vesta.RelaxedR1CSInstance where
  ipaOps := Vesta.IPA.ops
  instCommW := Vesta.RelaxedR1CSInstance.commW
  instCommE := Vesta.RelaxedR1CSInstance.commE
  instU := Vesta.RelaxedR1CSInstance.u
  instX := Vesta.RelaxedR1CSInstance.x
  ckGensSize ck := ck.gens.size
  squeezeArray := ByteTranscript.squeezePallasArray
  ipaProve := fun ck tr c r v a rA rand => Vesta.IPA.prove ck tr c r v a rA rand
  ipaVerify := Vesta.IPA.verify

/-- Prove satisfaction of a Vesta-committed Relaxed R1CS instance-witness pair `(U, W)`. -/
def prove (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (tr : ByteTranscript) (U : Vesta.RelaxedR1CSInstance)
    (W : RelaxedR1CSWitness PallasFp) (ipaRand : IPARandomness PallasFp := {}) :
    Except String (RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp × ByteTranscript) :=
  SpartanCore.proveWith ops "Vesta" shape ck tr U W ipaRand

/-- Verify a Vesta Relaxed-R1CS Spartan proof against `(shape, ck, tr, U)`. -/
def verify (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (tr : ByteTranscript) (U : Vesta.RelaxedR1CSInstance)
    (proof : RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp) :
    Except String ByteTranscript :=
  SpartanCore.verifyWith ops "Vesta" shape ck tr U proof

end Vesta.RelaxedR1CSSNARK

end Lurk.Nova
