module

public import Lurk.Nova.MLE
public import Lurk.Nova.Transcript
public import Lurk.Curve.Pedersen
public import Lurk.Gadgets.DomainTag

/-!
# Blinded Schnorr Zero-Knowledge Inner-Product Argument (`Pallas.IPA` and `Vesta.IPA`)

Implements the blinded Schnorr ZK-IPA for multilinear polynomial openings `⟨a, eq~(r_point)⟩ = v`
under Pedersen commitments `C = ⟨a, G[0..2^k)⟩ + r_a · H` (`docs/compressed-snark-design.md` §7,
decisions `D79`, `D80`):

- **`batchInvert`**: Montgomery batch inversion in 1 field inversion (preserving `0 ↦ 0`).
- **`IPARandomness`**: explicit round blindings `(rL, rR)` and Schnorr nonces `(schnorrD, schnorrS)`
  with `.zero` for deterministic tests and `SeededRNG`-backed `.sampleVesta`/`.samplePallas`.
- **`IPAProof`**: compact `(2k + 1)`-point + 2-scalar proof `{ L, R, rSchnorr, z1, z2 }`.
- **`Pallas.IPA` & `Vesta.IPA`**:
  - `deriveU?` / `deriveU`: domain-separated inner-product scaling generator `U_ipa` via
    `DomainTag.ipaInnerProd{Pallas,Vesta}Tag`.
  - `foldGenScalars` / `computeFinalB`: MSB-first folded generator scalars and final equality
    polynomial scalar `b_0`.
  - `prove`: `O(N)` halving prover with parallelized MSM/generator folding (`Task.spawn` +
    `batchToAffine` for `m ≥ 64`) and Schnorr base opening.
  - `verify`: full curve-membership / canonical-infinity validation, `ByteTranscript` challenge
    replay, 1-inversion `batchInvert`, and single-`msmPrepacked` verification via `ck.commitChecked`.
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Montgomery Batch Inversion & MSB-First Scalar Folding Helpers -/

/-- Prefix product pass for `batchInvert`, skipping `0` entries so zeros map to `0`. -/
@[specialize] def batchInvertPrefix {F : Type} [PrimeField F] (xs : Array F)
    (i : Nat) (acc : F) (prefixes : Array F) : F × Array F :=
  if h : i < xs.size then
    let xi := xs[i]
    let prefixes' := prefixes.push acc
    let acc' := if xi == 0 then acc else acc * xi
    batchInvertPrefix xs (i + 1) acc' prefixes'
  else
    (acc, prefixes)
termination_by xs.size - i

/-- Backward suffix pass for `batchInvert`, recovering `xs[i]⁻¹` for each non-zero entry. -/
@[specialize] def batchInvertSuffix {F : Type} [PrimeField F] (xs prefixes : Array F)
    (rem : Nat) (invAcc : F) (out : Array F) : Array F :=
  match rem with
  | 0 => out
  | i + 1 =>
    let xi := xs.getD i 0
    if xi == 0 then
      batchInvertSuffix xs prefixes i invAcc out
    else
      let pi := prefixes.getD i 0
      let invXi := invAcc * pi
      let out' := if hOut : i < out.size then out.set i invXi else out
      batchInvertSuffix xs prefixes i (invAcc * xi) out'

/-- Montgomery batch inversion in **1 field inversion**. Zeros are preserved (`0 ↦ 0`). -/
@[specialize] def batchInvert {F : Type} [PrimeField F] (xs : Array F) : Array F :=
  let (total, prefixes) := batchInvertPrefix xs 0 1 (Array.emptyWithCapacity xs.size)
  let invTotal := total⁻¹
  batchInvertSuffix xs prefixes xs.size invTotal (Array.replicate xs.size 0)

/-- Tail-recursive MSB-first generator-scalar expansion starting from `#[z1]`: at each round `j`,
replaces every `x` with `[x * uInv[j], x * u[j]]`. -/
@[specialize] def foldGenScalarsLoop {F : Type} [PrimeField F]
    (u uInv : Array F) (j : Nat) (acc : Array F) : Array F :=
  if hj : j < min u.size uInv.size then
    let uj := u[j]
    let uInvj := uInv[j]
    let next := acc.foldl (init := Array.emptyWithCapacity (acc.size * 2)) fun out x =>
      (out.push (x * uInvj)).push (x * uj)
    foldGenScalarsLoop u uInv (j + 1) next
  else
    acc
termination_by min u.size uInv.size - j

/-- Expand the `2^k` folded generator scalars `s'[i] = z1 * ∏_{j=0}^{k-1} u_j^{±1}` in MSB-first
order (`[0]` receives `z1 * ∏ u_j⁻¹`, `[2^k - 1]` receives `z1 * ∏ u_j`). -/
@[specialize] def foldGenScalars {F : Type} [PrimeField F]
    (z1 : F) (u uInv : Array F) : Array F :=
  foldGenScalarsLoop u uInv 0 #[z1]

/-- Tail-recursive product loop for `computeFinalB`. -/
@[specialize] def computeFinalBLoop {F : Type} [PrimeField F]
    (rPoint u uInv : Array F) (j : Nat) (acc : F) : F :=
  if hj : j < min rPoint.size (min u.size uInv.size) then
    let rj := rPoint[j]
    let uj := u[j]
    let uInvj := uInv[j]
    let factor := uInvj * (1 - rj) + uj * rj
    computeFinalBLoop rPoint u uInv (j + 1) (acc * factor)
  else
    acc
termination_by min rPoint.size (min u.size uInv.size) - j

/-- Compute the folded multilinear equality evaluation `b_0 = ∏_{j=0}^{k-1} (uInv[j]*(1 - r[j]) + u[j]*r[j])`
matching MSB-first `EqPoly.evals rPoint` folded under `(uInv[j], u[j])`. -/
@[specialize] def computeFinalB {F : Type} [PrimeField F]
    (rPoint u uInv : Array F) : F :=
  computeFinalBLoop rPoint u uInv 0 1

/-! ## IPA Randomness & Proof Structures -/

/-- Explicit randomness bundle for blinded Schnorr ZK-IPA (`k` round blindings `rL, rR` and
Schnorr base nonces `schnorrD, schnorrS`). Missing round entries default to `0`. -/
structure IPARandomness (F : Type) [Zero F] where
  rL : Array F := #[]
  rR : Array F := #[]
  schnorrD : F := 0
  schnorrS : F := 0
  deriving BEq, DecidableEq, Inhabited

namespace IPARandomness

/-- Deterministic all-zero IPA randomness for unit tests. -/
def zero {F : Type} [Zero F] : IPARandomness F := {}

/-- Sample `k` round blindings `(rL, rR)` and Schnorr base nonces `(schnorrD, schnorrS)` over
`VestaFp` from `SeededRNG`. -/
def sampleVesta (rng : SeededRNG) (k : Nat) : IPARandomness VestaFp × SeededRNG :=
  let (rL, rng1) := rng.nextVestaArray k
  let (rR, rng2) := rng1.nextVestaArray k
  let (schnorrD, rng3) := rng2.nextVesta
  let (schnorrS, rng4) := rng3.nextVesta
  ({ rL, rR, schnorrD, schnorrS }, rng4)

/-- Sample `k` round blindings `(rL, rR)` and Schnorr base nonces `(schnorrD, schnorrS)` over
`PallasFp` from `SeededRNG`. -/
def samplePallas (rng : SeededRNG) (k : Nat) : IPARandomness PallasFp × SeededRNG :=
  let (rL, rng1) := rng.nextPallasArray k
  let (rR, rng2) := rng1.nextPallasArray k
  let (schnorrD, rng3) := rng2.nextPallas
  let (schnorrS, rng4) := rng3.nextPallas
  ({ rL, rR, schnorrD, schnorrS }, rng4)

end IPARandomness

/-- Blinded Schnorr ZK-IPA proof carrying `(L, R)` round commitments, Schnorr commitment
`rSchnorr`, and base scalars `(z1, z2)`. -/
structure IPAProof (Point F : Type) where
  L : Array Point
  R : Array Point
  rSchnorr : Point
  z1 : F
  z2 : F
  deriving BEq, DecidableEq, Inhabited

/-! ## Generic Curve-Cycle IPA Core (`IPACore`) -/

/-- Curve-operation dictionary shared between `Pallas.IPA` and `Vesta.IPA`. -/
structure IPACurveOps (Affine Jacobian Scalar : Type) where
  affineInf : Affine
  msm : Array Affine → Array Scalar → Jacobian
  affineScalarMul : Affine → Scalar → Jacobian
  affineToJac : Affine → Jacobian
  affineIsOnCurve : Affine → Bool
  jacAdd : Jacobian → Jacobian → Jacobian
  jacToAffine : Jacobian → Affine
  jacEq : Jacobian → Jacobian → Bool
  batchToAffine : Array Jacobian → Array Affine
  absorbPoint : ByteTranscript → String → Affine → ByteTranscript

namespace IPACore

/-- Fold two equal-length scalar halves as `cL * left[i] + cR * right[i]`. -/
@[specialize] def foldScalarHalves {F : Type} [PrimeField F]
    (left right : Array F) (cL cR : F) : Array F :=
  let m := min left.size right.size
  Array.ofFn (n := m) fun i : Fin m =>
    cL * left[i.val]'(by omega) + cR * right[i.val]'(by omega)

/-- Fold two equal-length affine generator halves into Jacobian then batch-convert to affine
(`(gL[i].scalarMul uInv).add (gR[i].scalarMul u)`), parallelized via `Task.spawn` for `m ≥ 64`. -/
@[specialize] def foldGenHalves {Affine Jacobian Scalar : Type}
    (ops : IPACurveOps Affine Jacobian Scalar)
    (gL gR : Array Affine) (uInv u : Scalar) : Array Affine :=
  let m := min gL.size gR.size
  let foldRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      if h : i < gL.size ∧ i < gR.size then
        chunk := chunk.push
          (ops.jacAdd (ops.affineScalarMul gL[i] uInv) (ops.affineScalarMul gR[i] u))
    return chunk
  let jacPts :=
    if m < 64 then
      foldRange 0 m
    else
      let numChunks := min 16 ((m + 15) / 16)
      let chunkSize := (m + numChunks - 1) / numChunks
      let tasks := Array.ofFn (n := numChunks) fun t : Fin numChunks =>
        let lo := t.val * chunkSize
        let hi := min m (lo + chunkSize)
        Task.spawn fun _ => if lo < hi then foldRange lo hi else #[]
      tasks.foldl (init := Array.emptyWithCapacity m) fun acc task => acc ++ task.get
  ops.batchToAffine jacPts

/-- Execute the `k` IPA halving rounds recursively from round `j` to `k - 1`. -/
@[specialize] def proveRoundsLoop {Affine Jacobian Scalar : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar)
    (uScaled ckH : Affine) (rand : IPARandomness Scalar) (k j : Nat)
    (tr : ByteTranscript) (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
    (ls rs : Array Affine) :
    Except String (Array Affine × Array Affine × Array Scalar × Array Scalar × Array Affine × Scalar × ByteTranscript) :=
  if _hj : j < k then
    let half := aCur.size / 2
    if half == 0 || aCur.size != 2 * half || bCur.size != 2 * half || gCur.size != 2 * half then
      throw s!"IPA.prove: invalid round {j} halving sizes (a={aCur.size}, b={bCur.size}, g={gCur.size})"
    else
      let aL := aCur.extract 0 half
      let aR := aCur.extract half (2 * half)
      let bL := bCur.extract 0 half
      let bR := bCur.extract half (2 * half)
      let gL := gCur.extract 0 half
      let gR := gCur.extract half (2 * half)
      let cL := MLE.innerProd aL bR
      let cR := MLE.innerProd aR bL
      let rLj := rand.rL.getD j 0
      let rRj := rand.rR.getD j 0
      let (msmL, msmR) :=
        if half >= 64 then
          let tL := Task.spawn fun _ => ops.msm gR aL
          let mR := ops.msm gL aR
          (tL.get, mR)
        else
          (ops.msm gR aL, ops.msm gL aR)
      let ljJ := ops.jacAdd (ops.jacAdd msmL (ops.affineScalarMul uScaled cL))
        (ops.affineScalarMul ckH rLj)
      let rjJ := ops.jacAdd (ops.jacAdd msmR (ops.affineScalarMul uScaled cR))
        (ops.affineScalarMul ckH rRj)
      let lrAff := ops.batchToAffine #[ljJ, rjJ]
      let lj := lrAff.getD 0 ops.affineInf
      let rj := lrAff.getD 1 ops.affineInf
      let tr1 := ops.absorbPoint tr "ipa_L" lj
      let tr2 := ops.absorbPoint tr1 "ipa_R" rj
      let (uj, tr3) := TranscriptField.squeezeNonZero tr2 "ipa_round"
      if uj == 0 then
        throw s!"IPA.prove: squeezed zero challenge at round {j}"
      else
        let uInvj := uj⁻¹
        let aNext := foldScalarHalves aL aR uj uInvj
        let bNext := foldScalarHalves bL bR uInvj uj
        let gNext := foldGenHalves ops gL gR uInvj uj
        let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
        proveRoundsLoop ops uScaled ckH rand k (j + 1) tr3 aNext bNext gNext rANext
          (ls.push lj) (rs.push rj)
  else
    pure (ls, rs, aCur, bCur, gCur, rACur, tr)
termination_by k - j

/-- Generic blinded Schnorr ZK-IPA prover parameterized by `IPACurveOps`. -/
@[specialize] def proveWith {Affine Jacobian Scalar : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (side : String)
    (deriveU? : Option Affine) (gens : Array Affine) (ckH : Affine)
    (tr : ByteTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (a : Array Scalar) (rA : Scalar) (rand : IPARandomness Scalar := {}) :
    Except String (IPAProof Affine Scalar × ByteTranscript) := do
  let k := rPoint.size
  if k == 0 then
    throw s!"{side}.IPA.prove: rPoint must be non-empty (k ≥ 1)"
  if k > 62 then
    throw s!"{side}.IPA.prove: rPoint size ({k}) exceeds 62"
  let bigK := 2 ^ k
  if a.size != bigK then
    throw s!"{side}.IPA.prove: witness length mismatch ({a.size} vs {bigK})"
  if bigK > gens.size then
    throw s!"{side}.IPA.prove: undersized commitment key ({gens.size} < {bigK})"
  let some U := deriveU?
    | throw s!"{side}.IPA.prove: failed to derive U_ipa"
  if !ops.affineIsOnCurve ckH then
    throw s!"{side}.IPA.prove: ck.h is not on curve"
  let tr1 := ops.absorbPoint tr "ipa_U" U
  let tr2 := ops.absorbPoint tr1 "ipa_C" C
  let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
  let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
  let (w, tr5) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
  if w == 0 then
    throw s!"{side}.IPA.prove: squeezed zero generator scaling w"
  let uScaled := ops.jacToAffine (ops.affineScalarMul U w)
  let b := EqPoly.evals rPoint
  let g := gens.extract 0 bigK
  let (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) ←
    proveRoundsLoop ops uScaled ckH rand k 0 tr5 a b g rA
      (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
  if ha : 0 < aFinal.size then
    if hb : 0 < bFinal.size then
      if hg : 0 < gFinal.size then
        let a0 := aFinal[0]
        let b0 := bFinal[0]
        let g0 := gFinal[0]
        let g0PlusB0U := ops.jacToAffine (ops.jacAdd (ops.affineToJac g0) (ops.affineScalarMul uScaled b0))
        let rSchnorr := ops.jacToAffine
          (ops.jacAdd (ops.affineScalarMul g0PlusB0U rand.schnorrD) (ops.affineScalarMul ckH rand.schnorrS))
        let tr7 := ops.absorbPoint tr6 "ipa_schnorr" rSchnorr
        let (c, tr8) := TranscriptField.squeeze tr7 "ipa_schnorr"
        let z1 := c * a0 + rand.schnorrD
        let z2 := c * rAFinal + rand.schnorrS
        pure ({ L := ls, R := rs, rSchnorr, z1, z2 }, tr8)
      else
        throw s!"{side}.IPA.prove: empty generator vector after folding"
    else
      throw s!"{side}.IPA.prove: empty b vector after folding"
  else
    throw s!"{side}.IPA.prove: empty witness vector after folding"

/-- Tail-recursive verifier transcript replay over `j = 0 .. proof.L.size - 1`. -/
@[specialize] def replayRoundsLoop {Affine Scalar : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (absorbPoint : ByteTranscript → String → Affine → ByteTranscript)
    (side : String) (ls rs : Array Affine) (j : Nat) (tr : ByteTranscript) (us : Array Scalar) :
    Except String (Array Scalar × ByteTranscript) :=
  if hj : j < ls.size then
    if hrj : j < rs.size then
      let tr1 := absorbPoint tr "ipa_L" ls[j]
      let tr2 := absorbPoint tr1 "ipa_R" rs[j]
      let (uj, tr3) := TranscriptField.squeezeNonZero tr2 "ipa_round"
      if uj == 0 then
        throw s!"{side}.IPA.verify: squeezed zero challenge at round {j}"
      else
        replayRoundsLoop absorbPoint side ls rs (j + 1) tr3 (us.push uj)
    else
      throw s!"{side}.IPA.verify: proof.R length mismatch"
  else
    pure (us, tr)
termination_by ls.size - j

/-- Replay the complete IPA Fiat-Shamir transcript and return `(w, us, c, tr')`. -/
@[specialize] def replayVerifyTranscript {Affine Scalar : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (absorbPoint : ByteTranscript → String → Affine → ByteTranscript)
    (side : String) (tr : ByteTranscript) (U C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) :
    Except String (Scalar × Array Scalar × Scalar × ByteTranscript) := do
  let tr1 := absorbPoint tr "ipa_U" U
  let tr2 := absorbPoint tr1 "ipa_C" C
  let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
  let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
  let (w, tr5) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
  if w == 0 then
    throw s!"{side}.IPA.verify: squeezed zero generator scaling w"
  let (us, tr6) ← replayRoundsLoop absorbPoint side proof.L proof.R 0 tr5
    (Array.emptyWithCapacity proof.L.size)
  let tr7 := absorbPoint tr6 "ipa_schnorr" proof.rSchnorr
  let (c, tr8) := TranscriptField.squeeze tr7 "ipa_schnorr"
  pure (w, us, c, tr8)

/-- Accumulate `∑_{j=0}^{k-1} ([c * u_j^2] L_j + [c * uInv_j^2] R_j)` onto `acc`. -/
@[specialize] def verifyLhsLoop {Affine Jacobian Scalar : Type} [PrimeField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar)
    (ls rs : Array Affine) (us uInvs : Array Scalar) (c : Scalar)
    (j : Nat) (acc : Jacobian) : Jacobian :=
  if hj : j < min ls.size (min rs.size (min us.size uInvs.size)) then
    let uj := us[j]
    let uInvj := uInvs[j]
    let termL := ops.affineScalarMul ls[j] (c * (uj * uj))
    let termR := ops.affineScalarMul rs[j] (c * (uInvj * uInvj))
    verifyLhsLoop ops ls rs us uInvs c (j + 1) (ops.jacAdd (ops.jacAdd acc termL) termR)
  else
    acc
termination_by min ls.size (min rs.size (min us.size uInvs.size)) - j

/-- Generic blinded Schnorr ZK-IPA verifier parameterized by `IPACurveOps`. -/
@[specialize] def verifyWith {Affine Jacobian Scalar : Type} [PrimeField Scalar] [TranscriptField Scalar]
    (ops : IPACurveOps Affine Jacobian Scalar) (side : String)
    (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) : Except String ByteTranscript := do
  let k := rPoint.size
  if k == 0 then
    throw s!"{side}.IPA.verify: rPoint must be non-empty (k ≥ 1)"
  if k > 62 then
    throw s!"{side}.IPA.verify: rPoint size ({k}) exceeds 62"
  let bigK := 2 ^ k
  if bigK > gensCount then
    throw s!"{side}.IPA.verify: undersized commitment key ({gensCount} < {bigK})"
  if proof.L.size != k then
    throw s!"{side}.IPA.verify: proof.L length mismatch ({proof.L.size} vs {k})"
  if proof.R.size != k then
    throw s!"{side}.IPA.verify: proof.R length mismatch ({proof.R.size} vs {k})"
  let some U := deriveU?
    | throw s!"{side}.IPA.verify: failed to derive U_ipa"
  if !ops.affineIsOnCurve U then
    throw s!"{side}.IPA.verify: U_ipa is not a valid curve point"
  if !ops.affineIsOnCurve ckH then
    throw s!"{side}.IPA.verify: ck.h is not a valid curve point"
  if !ops.affineIsOnCurve C then
    throw s!"{side}.IPA.verify: commitment C is not a valid curve point"
  if !ops.affineIsOnCurve proof.rSchnorr then
    throw s!"{side}.IPA.verify: rSchnorr is not a valid curve point"
  if !proof.L.all ops.affineIsOnCurve then
    throw s!"{side}.IPA.verify: proof.L contains a point not on curve"
  if !proof.R.all ops.affineIsOnCurve then
    throw s!"{side}.IPA.verify: proof.R contains a point not on curve"
  let (w, us, c, tr') ← replayVerifyTranscript ops.absorbPoint side tr U C rPoint vEval proof
  let uInvs := batchInvert us
  let b0 := computeFinalB rPoint us uInvs
  let s' := foldGenScalars proof.z1 us uInvs
  let gAcc ← commitChecked s'
  let uScaled := ops.jacToAffine (ops.affineScalarMul U w)
  let lhsBase := ops.jacAdd (ops.affineScalarMul C c) (ops.affineScalarMul uScaled (c * vEval))
  let lhs := ops.jacAdd (verifyLhsLoop ops proof.L proof.R us uInvs c 0 lhsBase)
    (ops.affineToJac proof.rSchnorr)
  let rhs := ops.jacAdd (ops.jacAdd gAcc (ops.affineScalarMul uScaled (proof.z1 * b0)))
    (ops.affineScalarMul ckH proof.z2)
  if !ops.jacEq lhs rhs then
    throw s!"{side}.IPA.verify: Schnorr IPA verification equation failed"
  pure tr'

end IPACore

/-! ## Pallas Blinded Schnorr ZK-IPA (base `Lurk.Pallas.Affine`, scalar `VestaFp`) -/

namespace Pallas.IPA

/-- `IPACurveOps` instance for Pallas. -/
def ops : IPACurveOps Lurk.Pallas.Affine Lurk.Pallas.Jacobian VestaFp where
  affineInf := Lurk.Pallas.Affine.inf
  msm := Lurk.Pallas.msm
  affineScalarMul := Lurk.Pallas.Affine.scalarMul
  affineToJac := Lurk.Pallas.Affine.toJacobian
  affineIsOnCurve := Lurk.Pallas.Affine.isOnCurve
  jacAdd := Lurk.Pallas.Jacobian.add
  jacToAffine := Lurk.Pallas.Jacobian.toAffine
  jacEq := Lurk.Pallas.Jacobian.eq
  batchToAffine := Lurk.Pallas.batchToAffine
  absorbPoint := ByteTranscript.absorbPallasPoint

/-- Checked derivation of Pallas's inner-product generator `U_ipa` (`DomainTag.ipaInnerProdPallasTag`). -/
def deriveU? : Option Lurk.Pallas.Affine :=
  Lurk.Pallas.hashToCurveWithParams Lurk.Pallas.poseidonT3Params DomainTag.ipaInnerProdPallasTag 0

/-- Pallas inner-product generator `U_ipa` (falling back to `Affine.inf` if derivation failed). -/
def deriveU : Lurk.Pallas.Affine :=
  deriveU?.getD Lurk.Pallas.Affine.inf

/-- Expand the `2^k` folded Pallas generator scalars in MSB-first order (`[0]` gets `z1 * ∏ u_j⁻¹`). -/
def foldGenScalars (z1 : VestaFp) (u uInv : Array VestaFp) : Array VestaFp :=
  Lurk.Nova.foldGenScalars z1 u uInv

/-- Compute the folded multilinear equality evaluation `b_0 = ∏_{j} (uInv[j]*(1 - rPoint[j]) + u[j]*rPoint[j])`. -/
def computeFinalB (rPoint u uInv : Array VestaFp) : VestaFp :=
  Lurk.Nova.computeFinalB rPoint u uInv

/-- Prove an IPA opening `⟨a, eq~(rPoint)⟩ = vEval` for `C = ⟨a, G[0..2^k)⟩ + rA · H` on Pallas. -/
def prove (ck : Lurk.Pallas.GeneratorParams) (tr : ByteTranscript)
    (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp) (vEval : VestaFp)
    (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp := {}) :
    Except String (IPAProof Lurk.Pallas.Affine VestaFp × ByteTranscript) :=
  IPACore.proveWith ops "Pallas" deriveU? ck.gens ck.h tr C rPoint vEval a rA rand

/-- Verify a blinded Schnorr ZK-IPA opening on Pallas using a single `ck.commitChecked s'` MSM. -/
def verify (ck : Lurk.Pallas.GeneratorParams) (tr : ByteTranscript)
    (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp) (vEval : VestaFp)
    (proof : IPAProof Lurk.Pallas.Affine VestaFp) : Except String ByteTranscript :=
  IPACore.verifyWith ops "Pallas" deriveU? ck.gens.size ck.h (Lurk.Pallas.commitChecked ck)
    tr C rPoint vEval proof

end Pallas.IPA

/-! ## Vesta Blinded Schnorr ZK-IPA (base `Lurk.Vesta.Affine`, scalar `PallasFp`) -/

namespace Vesta.IPA

/-- `IPACurveOps` instance for Vesta. -/
def ops : IPACurveOps Lurk.Vesta.Affine Lurk.Vesta.Jacobian PallasFp where
  affineInf := Lurk.Vesta.Affine.inf
  msm := Lurk.Vesta.msm
  affineScalarMul := Lurk.Vesta.Affine.scalarMul
  affineToJac := Lurk.Vesta.Affine.toJacobian
  affineIsOnCurve := Lurk.Vesta.Affine.isOnCurve
  jacAdd := Lurk.Vesta.Jacobian.add
  jacToAffine := Lurk.Vesta.Jacobian.toAffine
  jacEq := Lurk.Vesta.Jacobian.eq
  batchToAffine := Lurk.Vesta.batchToAffine
  absorbPoint := ByteTranscript.absorbVestaPoint

/-- Checked derivation of Vesta's inner-product generator `U_ipa` (`DomainTag.ipaInnerProdVestaTag`). -/
def deriveU? : Option Lurk.Vesta.Affine :=
  Lurk.Vesta.hashToCurveWithParams Lurk.Vesta.poseidonT3Params DomainTag.ipaInnerProdVestaTag 0

/-- Vesta inner-product generator `U_ipa` (falling back to `Affine.inf` if derivation failed). -/
def deriveU : Lurk.Vesta.Affine :=
  deriveU?.getD Lurk.Vesta.Affine.inf

/-- Expand the `2^k` folded Vesta generator scalars in MSB-first order (`[0]` gets `z1 * ∏ u_j⁻¹`). -/
def foldGenScalars (z1 : PallasFp) (u uInv : Array PallasFp) : Array PallasFp :=
  Lurk.Nova.foldGenScalars z1 u uInv

/-- Compute the folded multilinear equality evaluation `b_0 = ∏_{j} (uInv[j]*(1 - rPoint[j]) + u[j]*rPoint[j])`. -/
def computeFinalB (rPoint u uInv : Array PallasFp) : PallasFp :=
  Lurk.Nova.computeFinalB rPoint u uInv

/-- Prove an IPA opening `⟨a, eq~(rPoint)⟩ = vEval` for `C = ⟨a, G[0..2^k)⟩ + rA · H` on Vesta. -/
def prove (ck : Lurk.Vesta.GeneratorParams) (tr : ByteTranscript)
    (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp) (vEval : PallasFp)
    (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp := {}) :
    Except String (IPAProof Lurk.Vesta.Affine PallasFp × ByteTranscript) :=
  IPACore.proveWith ops "Vesta" deriveU? ck.gens ck.h tr C rPoint vEval a rA rand

/-- Verify a blinded Schnorr ZK-IPA opening on Vesta using a single `ck.commitChecked s'` MSM. -/
def verify (ck : Lurk.Vesta.GeneratorParams) (tr : ByteTranscript)
    (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp) (vEval : PallasFp)
    (proof : IPAProof Lurk.Vesta.Affine PallasFp) : Except String ByteTranscript :=
  IPACore.verifyWith ops "Vesta" deriveU? ck.gens.size ck.h (Lurk.Vesta.commitChecked ck)
    tr C rPoint vEval proof

end Vesta.IPA

end Lurk.Nova
