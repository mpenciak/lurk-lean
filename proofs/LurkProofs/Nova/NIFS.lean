module

public import LurkProofs.Curve.Pasta
public import LurkProofs.Nova.RelaxedR1CS
public import LurkProofs.Nova.Augmented
public import Lurk.Nova.NIFS

/-!
# Formal Verification of Native Nova NIFS & Native ↔ In-Circuit Equivalence (AUD-23)

Formally verifies `Lurk/Nova/NIFS.lean` on both sides of the Pallas/Vesta cycle (`Lurk.Nova.Pallas`
and `Lurk.Nova.Vesta`) with zero `sorry` and standard Lean axioms only:

1. **Unconditional native ↔ in-circuit NIFS equivalence (`Pallas` & `Vesta`)**:
   - Proves Fiat-Shamir challenge equality (`NIFS.challengeFull` ↔ `cycleNovaNIFSChallengeWith`),
     128-bit truncation bounds (`NIFS.challenge_toNat`, `NIFS.challenge_lt`), and `toCycleInstanceWith`
     compatibility with `default` and `CycleRunningValid`.
   - Proves `toCycleInstanceWith arity (RelaxedR1CSInstance.fold U1 u2 commT r) =
     cycleNovaNIFSVerifyWith ... (toCycleNIFSInputWith arity ppDigest U1 u2 commT)` bit-for-bit on
     both Pallas and Vesta under `isOnCurve`, matching arity, and the `D39` cycle `u` no-wrap bound
     (discharged via `LawfulCommitmentCurve` without any group-order hypothesis).
2. **Native `NIFS.prove`, `NIFS.proveChecked`, and `NIFS.verify` completeness (`Pallas` & `Vesta`)**:
   - Exact `= .ok` iff characterizations via `Std.WP` `vcgen` for `NIFS.proveChecked` and `NIFS.verify`.
   - Full `NIFS.prove_verify_complete`: under `PedersenHomomorphic ck` (`LawfulCommitmentKey`),
     `isSatRelaxed`, `isSat`, and the `D39` no-wrap bound, `NIFS.prove` / `NIFS.proveChecked` /
     `NIFS.verify` succeed, preserve `isSatRelaxed`, advance `u` without wrapping, preserve
     `isOnCurve`, and match `cycleNovaNIFSVerifyWith` bit-for-bit.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk
open scoped Std.WP

/-! ## Section 1: Polymorphic Helpers for Bits, Limbs, and Curve Folding -/

section PolymorphicHelpers

private theorem getD_of_lt {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem pallasFp_ofNat_toNat (x : PallasFp) : PallasFp.ofNat x.toNat = x := by
  apply FieldModel.toNat_injective (F := PallasFp)
  change (PallasFp.ofNat x.toNat).toNat = x.toNat
  have hlt : x.toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) x
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hlt]

private theorem vestaFp_ofNat_toNat (x : VestaFp) : VestaFp.ofNat x.toNat = x := by
  apply FieldModel.toNat_injective (F := VestaFp)
  change (VestaFp.ofNat x.toNat).toNat = x.toNat
  have hlt : x.toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) x
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt]

private theorem bitsToNat_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    bitsToNat (Vector.ofFn fun i : Fin k => if n.testBit i.val then (1 : F) else 0) =
      n % 2 ^ k := by
  have hmod : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
  refine bitsToNat_of_testBit (F := F) (n % 2 ^ k) hmod _ (fun i hi => ?_)
  simp only [Vector.getElem_ofFn, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

private theorem isBool_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    ∀ (i : Nat) (hi : i < k),
      IsBool ((Vector.ofFn fun j : Fin k => if n.testBit j.val then (1 : F) else 0)[i]) := by
  intro i hi
  simp only [Vector.getElem_ofFn]
  by_cases h : n.testBit i = true
  · simp only [h]; exact Or.inr rfl
  · simp only [h]; exact Or.inl rfl

private theorem natToLimbs_zero_eq_default {F : Type} [FieldModel F] (k w : Nat) :
    natToLimbs (F := F) k w 0 = defaultZeroLimbs k := by
  unfold natToLimbs defaultZeroLimbs
  congr 1; ext i hi
  simp only [Vector.getElem_ofFn, Vector.getElem_replicate, Nat.zero_div, Nat.zero_mod]
  exact Nat.cast_zero

private theorem fold_curvePoint_eq_inCircuit {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p q res : CurvePoint F}
    (hp : onCurve b p) (hq : onCurve b q) (hres : onCurve b res)
    {chBits : Nat} (rBits : Vector F chBits) (hbits : ∀ (i : Nat) (hi : i < chBits), IsBool rBits[i])
    (rNat : Nat) (hr : rNat = bitsToNat rBits)
    (hmath : toWeierstrassPoint h3 hb res hres =
      toWeierstrassPoint h3 hb p hp + rNat • toWeierstrassPoint h3 hb q hq) :
    res = pointAdd p (scalarMulBits q rBits) := by
  have hsc : onCurve b (scalarMulBits q rBits) := onCurve_scalarMulBits hq
  have hadd : onCurve b (pointAdd p (scalarMulBits q rBits)) := onCurve_pointAdd hp hsc
  apply toWeierstrassPoint_injective h3 hb hres hadd
  rw [hmath, hr, toWeierstrassPoint_add h3 hb hp hsc,
    toWeierstrassPoint_scalarMulBits h3 hb q hq rBits hbits]

private theorem foldPair_spec_generic {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (P1 Q1 P2 Q2 : Comm) (r : F)
    (hP1 : C.ipaOps.affineIsOnCurve P1 = true) (hQ1 : C.ipaOps.affineIsOnCurve Q1 = true)
    (hP2 : C.ipaOps.affineIsOnCurve P2 = true) (hQ2 : C.ipaOps.affineIsOnCurve Q2 = true) :
    let j1 := if r == 0 then C.ipaOps.affineToJac P1
              else C.ipaOps.jacAdd (C.ipaOps.affineToJac P1) (C.ipaOps.affineScalarMul Q1 r)
    let j2 := if r == 0 then C.ipaOps.affineToJac P2
              else C.ipaOps.jacAdd (C.ipaOps.affineToJac P2) (C.ipaOps.affineScalarMul Q2 r)
    let aff := C.ipaOps.batchToAffine #[j1, j2]
    C.ipaOps.affineIsOnCurve (aff.getD 0 C.ipaOps.affineInf) = true ∧
    C.ipaOps.affineIsOnCurve (aff.getD 1 C.ipaOps.affineInf) = true ∧
    C.toG (aff.getD 0 C.ipaOps.affineInf) = C.toG P1 + (FieldModel.toNat r) • C.toG Q1 ∧
    C.toG (aff.getD 1 C.ipaOps.affineInf) = C.toG P2 + (FieldModel.toNat r) • C.toG Q2 := by
  intro j1 j2 aff
  have h1 := CommitmentModel.foldSingle_spec (C := C) P1 Q1 r hP1 hQ1
  have h2 := CommitmentModel.foldSingle_spec (C := C) P2 Q2 r hP2 hQ2
  have hsz : aff.size = 2 := C.batchToAffine_size #[j1, j2]
  have ha0 : aff.getD 0 C.ipaOps.affineInf = C.ipaOps.jacToAffine j1 := by
    rw [getD_of_lt _ _ (by omega)]
    simpa [aff] using C.batchToAffine_getElem #[j1, j2] 0 (by simp)
  have ha1 : aff.getD 1 C.ipaOps.affineInf = C.ipaOps.jacToAffine j2 := by
    rw [getD_of_lt _ _ (by omega)]
    simpa [aff] using C.batchToAffine_getElem #[j1, j2] 1 (by simp)
  rw [ha0, ha1]
  exact ⟨C.jacToAffine_onCurve j1 h1.1, C.jacToAffine_onCurve j2 h2.1, h1.2, h2.2⟩

private theorem two_pow_128_lt_p : 2 ^ nifsChallBits < Pasta.p := by
  change 2 ^ 128 < Pasta.p; decide

private theorem two_pow_128_lt_q : 2 ^ nifsChallBits < Pasta.q := by
  change 2 ^ 128 < Pasta.q; decide

private theorem pasta_p_lt_2_256 : Pasta.p < (2 ^ 64) ^ 4 := by decide

private theorem pasta_q_lt_2_256 : Pasta.q < (2 ^ 64) ^ 4 := by decide

end PolymorphicHelpers

/-! ## Section 2: Pallas-Side Native ↔ In-Circuit NIFS & Completeness -/

namespace Pallas

/-- Unconditional 2-point batch folding spec on Pallas via `LawfulCommitmentCurve`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : Lurk.Pallas.Affine) (r : VestaFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == VestaFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == VestaFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Pallas.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Pallas.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Pallas.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 :=
  foldPair_spec_generic (C := instLawfulCommitmentCurvePallas) P1 Q1 P2 Q2 r hP1 hQ1 hP2 hQ2

/-- `Pallas.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := PallasFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith
    defaultCycleRelaxedInstance
  have hinf : Lurk.Pallas.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [Lurk.Pallas.Affine.toCurvePoint, Lurk.Pallas.Affine.inf]
  have hu0 : PallasFp.ofNat VestaFp.zero.toNat = 0 := by
    have h0 : VestaFp.zero.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [h0]; rfl
  have hx :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := PallasFp) 4 64
          ((Array.replicate arity VestaFp.zero).getD j.val VestaFp.zero).toNat) =
      Vector.replicate arity (defaultZeroLimbs (F := PallasFp) 4) := by
    ext j hj
    have hlt : j < (Array.replicate arity VestaFp.zero).size := by simpa using hj
    simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
    rw [getD_of_lt _ _ hlt, Array.getElem_replicate]
    have h0 : VestaFp.zero.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [h0]
    exact natToLimbs_zero_eq_default (F := PallasFp) 4 64
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0) hx

/-- Every on-curve `Pallas.RelaxedR1CSInstance` satisfies `CycleRunningValid Pallas.b 64`. -/
theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid Lurk.Pallas.b 64 (U.toCycleInstanceWith arity) := by
  refine ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun j hj => ?_⟩
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact limbsBounded_natToLimbs pallas_two_pow_64_le _

theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltQ : (u.x.getD j VestaFp.zero).toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) _
  refine ⟨limbsBounded_natToLimbs pallas_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
  exact hltQ

theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltQ : (U.x.getD j VestaFp.zero).toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) _
  refine ⟨limbsBounded_natToLimbs pallas_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
  exact hltQ

theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  congr 1
  · exact Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hW
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltQ : xs[i].toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) xs[i]
      rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
      exact vestaFp_ofNat_toNat xs[i]

theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true)
    (hu : U.u.toNat < Pasta.p) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hu hx ⊢
  congr 1
  · exact Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hW
  · exact Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hE
  · rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hu]
    exact vestaFp_ofNat_toNat u
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltQ : xs[i].toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) xs[i]
      rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
      exact vestaFp_ofNat_toNat xs[i]

namespace NIFS

theorem challengeFull_eq {arity : Nat} (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine)
    (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params)
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx; rfl

theorem challenge_toNat (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat =
      (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge
  rw [VestaFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_q)

theorem challenge_lt (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem fold_x_toCycle_eq {arity : Nat}
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (rFull : PallasFp) (r : VestaFp)
    (hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits) :
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := PallasFp) 4 64 ((vecAddScaled U1.x u2.x r).getD j.val VestaFp.zero).toNat) =
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := PallasFp) 4 64
        ((limbsToNat 64 (U1.toCycleInstanceWith arity).x[j] +
          limbsToNat 64 (natToLimbs (F := PallasFp) 4 64 (PrimeField.toNat rFull % 2 ^ nifsChallBits)) *
          limbsToNat 64 (u2.toCycleInstanceWith arity).x[j]) %
          limbsToNat 64 qLimbsPallas)) := by
  refine Vector.ext fun j hj => ?_
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  unfold RelaxedR1CSInstance.toCycleInstanceWith R1CSInstance.toCycleInstanceWith
  dsimp only
  rw [Fin.getElem_fin, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_ofFn, limbsToNat_qLimbsPallas]
  have hlt1 : (U1.x.getD j VestaFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := VestaFp) _) pasta_q_lt_2_256
  have hlt2 : (u2.x.getD j VestaFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := VestaFp) _) pasta_q_lt_2_256
  have hltR : (PrimeField.toNat rFull % 2 ^ nifsChallBits) < (2 ^ 64) ^ 4 :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (lt_trans two_pow_128_lt_q pasta_q_lt_2_256)
  rw [limbsToNat_natToLimbs pallas_two_pow_64_le hlt1,
      limbsToNat_natToLimbs pallas_two_pow_64_le hlt2,
      limbsToNat_natToLimbs pallas_two_pow_64_le hltR]
  have hval : ((vecAddScaled U1.x u2.x r).getD j VestaFp.zero).toNat =
      ((U1.x.getD j VestaFp.zero).toNat +
        (PrimeField.toNat rFull % 2 ^ nifsChallBits) * (u2.x.getD j VestaFp.zero).toNat) % Pasta.q := by
    have hxget : (vecAddScaled U1.x u2.x r).getD j VestaFp.zero =
        U1.x.getD j VestaFp.zero + r * u2.x.getD j VestaFp.zero :=
      vecAddScaled_getD U1.x u2.x r j
    rw [hxget]
    have h1 : FieldModel.toNat (U1.x.getD j VestaFp.zero + r * u2.x.getD j VestaFp.zero) =
        ((U1.x.getD j VestaFp.zero).toNat + (r * u2.x.getD j VestaFp.zero).toNat) % Pasta.q :=
      FieldModel.toNat_add _ _
    have h2 : (r * u2.x.getD j VestaFp.zero).toNat =
        (r.toNat * (u2.x.getD j VestaFp.zero).toNat) % Pasta.q :=
      FieldModel.toNat_mul (F := VestaFp) r (u2.x.getD j VestaFp.zero)
    change FieldModel.toNat (U1.x.getD j VestaFp.zero + r * u2.x.getD j VestaFp.zero) = _
    rw [h1, h2, Nat.add_mod_mod, hrNat]; rfl
  rw [hval]

theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Pallas.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only
  set r := challenge ppDigest U1 u2 commT
  set rFull := challengeFull ppDigest U1 u2 commT
  set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits := challenge_toNat ppDigest U1 u2 commT
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hW'_on : U'.commW.isOnCurve = true := hPair.1
  have hE'_on : U'.commE.isOnCurve = true := hPair.2.1
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    change (U1.u + r).toNat = U1.u.toNat + r.toNat
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.q := FieldModel.toNat_add U1.u r
    rw [hadd, Nat.mod_eq_of_lt (by omega)]
  have hU'_x : U'.x.size = arity := by
    change (vecAddScaled U1.x u2.x r).size = arity
    rw [vecAddScaled_size, hX1, hX2, max_self]
  refine ⟨hW'_on, hE'_on, hU'_u, hU'_x, ?_⟩
  unfold cycleNovaNIFSVerifyWith cycleNovaFold
  rw [(challengeFull_eq ppDigest U1 u2 commT hX1).symm]
  set rBits : Vector PallasFp nifsChallBits :=
    Vector.ofFn fun i : Fin nifsChallBits => if (PrimeField.toNat rFull).testBit i.val then 1 else 0
  have hbitsNat : bitsToNat rBits = r.toNat := by
    rw [hrNat]; exact bitsToNat_ofFn_testBit (F := PallasFp) rFull.toNat nifsChallBits
  have hbitsBool : ∀ (i : Nat) (hi : i < nifsChallBits), IsBool rBits[i] :=
    isBool_ofFn_testBit (F := PallasFp) rFull.toNat nifsChallBits
  have hcommW_eq : U'.commW.toCurvePoint = pointAdd U1.commW.toCurvePoint (scalarMulBits u2.commW.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit pallas_three_lt_p pallas_b_ne_zero
      (onCurve_toCurvePoint hW1) (onCurve_toCurvePoint hW2) (onCurve_toCurvePoint hW'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have h : toMathlib U'.commW = toMathlib U1.commW + r.toNat • toMathlib u2.commW := hPair.2.2.1
    unfold toMathlib toWeierstrassOrZero at h
    simpa only [hW'_on, hW1, hW2, ↓reduceDIte] using h
  have hcommE_eq : U'.commE.toCurvePoint = pointAdd U1.commE.toCurvePoint (scalarMulBits commT.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit pallas_three_lt_p pallas_b_ne_zero
      (onCurve_toCurvePoint hE1) (onCurve_toCurvePoint hT) (onCurve_toCurvePoint hE'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have h : toMathlib U'.commE = toMathlib U1.commE + r.toNat • toMathlib commT := hPair.2.2.2
    unfold toMathlib toWeierstrassOrZero at h
    simpa only [hE'_on, hE1, hT, ↓reduceDIte] using h
  have hu_eq : PallasFp.ofNat U'.u.toNat =
      PallasFp.ofNat U1.u.toNat + ((bitsToNat rBits : Nat) : PallasFp) := by
    rw [hU'_u, hbitsNat]; exact Nat.cast_add (R := PallasFp) U1.u.toNat r.toNat
  unfold RelaxedR1CSInstance.toCycleInstanceWith; dsimp only
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hcommW_eq) hcommE_eq) hu_eq)
    (fold_x_toCycle_eq U1 u2 rFull r hrNat)

/-- Exact iff characterization of `Pallas.NIFS.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧
      U1.commE.isOnCurve = true ∧
      u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧
      U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  refine except_eq_ok_iff_of_triples (prog := verify ppDigest U1 u2 proof)
    (Q := fun v => U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      v = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)) ?_ ?_ U'
  · unfold verify; vcgen <;> simp_all
  · rintro _ ⟨hW1, hE1, hW2, hT, hX, hU, rfl⟩
    unfold verify; vcgen <;> simp_all; omega

theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : PallasFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

/-- Exact iff characterization of `Pallas.NIFS.proveChecked` (via `Std.WP` `vcgen`). -/
theorem proveChecked_eq_ok_iff (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧
      shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧
      W1.E.size = shape.numCons ∧
      W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧
      u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  have hpre_eq :
      shape.isWellFormed = true → shape.minGenerators ≤ ck.gens.size →
      W1.W.size = shape.numAux → W1.E.size = shape.numCons → W2.W.size = shape.numAux →
      U1.x.size = shape.numPub → u2.x.size = shape.numPub →
      proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (prove ppDigest shape ck U1 W1 u2 W2 rT) := by
    intro hwf hck hW1 hE1 hW2 hX1 hX2
    have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
    have hCT : commitTChecked shape ck U1 W1 u2 W2 rT = .ok (commitT shape ck U1 W1 u2 W2 rT) :=
      (commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩
    have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
      unfold commitT
      split_ifs
      · simp
      · dsimp only; rw [computeCrossTermFast_eq, computeCrossTerm_size]
    have hFoldW := (RelaxedR1CSWitness.foldChecked_eq_ok_iff W1 W2
      (commitT shape ck U1 W1 u2 W2 rT).1 rT
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr
      ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
    have hFoldU := (RelaxedR1CSInstance.foldChecked_eq_ok_iff U1 u2
      (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr
      ⟨hX1.trans hX2.symm, rfl⟩
    unfold proveChecked prove
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ shape.minGenerators > ck.gens.size by omega,
      hW1, hE1, hW2, hX1, hX2, bne_self_eq_false, bind, Except.bind, pure, Except.pure, hCT]
    have ht1 : (Task.spawn fun _ => U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
      U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
        (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
    have ht2 : (Task.spawn fun _ => U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
      U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
        (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
    rw [ht1, ht2, hFoldW, hFoldU]
  constructor
  · intro hok
    have hpre : shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
        W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
        U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub := by
      refine except_of_triple_top (prog := proveChecked ppDigest shape ck U1 W1 u2 W2 rT) (P := True)
        (Q := fun _ => shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
          W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
          U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub) ?_ trivial hok
      have hct : Std.WP.Triple (commitTChecked shape ck U1 W1 u2 W2 rT) True (fun _ => True) ⊤ :=
        ⟨fun _ => by cases commitTChecked shape ck U1 W1 u2 W2 rT <;> trivial⟩
      have hfw : ∀ T' r', Std.WP.Triple (W1.foldChecked W2 T' rT r') True (fun _ => True) ⊤ :=
        fun T' r' => ⟨fun _ => by cases W1.foldChecked W2 T' rT r' <;> trivial⟩
      have hfu : ∀ t : Task (Except String RelaxedR1CSInstance), Std.WP.Triple t.get True (fun _ => True) ⊤ :=
        fun t => ⟨fun _ => by cases t.get <;> trivial⟩
      unfold proveChecked; vcgen [hct, hfw, hfu] <;> simp_all
    obtain ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2⟩ := hpre
    have heq := hpre_eq hwf hck hW1 hE1 hW2 hX1 hX2
    rw [hok] at heq; cases heq
    exact ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩
  · rintro ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩
    exact hpre_eq hwf hck hW1 hE1 hW2 hX1 hX2

theorem prove_verify_complete {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true)
    (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rT : VestaFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧
    isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := (isSat_eq_true_iff shape ck u2 W2).mp h2
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1
  set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTaskU : (Task.spawn fun _ => U1.fold u2 commT r).get = U1.fold u2 commT r := rfl
  rw [hTaskU]
  have hfold := isSatRelaxed_fold hPed shape h1 h2 rT r
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hT1 : T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assemble W2.W u2.x) := hTspec.1
  have hT2 : commT = Lurk.Pallas.commitBlindedAffine ck T rT := hTspec.2
  have hTsz : T.size = shape.numCons := by rw [hT1, computeCrossTerm_size]
  have hpW1 : U1.commW.isOnCurve = true := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux)
  have hpE1 : U1.commE.isOnCurve = true := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons)
  have hpW2 : u2.commW.isOnCurve = true := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux)
  have hpT : commT.isOnCurve = true := hT2 ▸ hPed.commitBlindedAffine_isOnCurve T rT (hTsz ▸ hCons)
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) :=
    (verify_eq_ok_iff ..).mpr ⟨hpW1, hpE1, hpW2, hpT, hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  have hprovChk : proveChecked ppDigest shape ck U1 W1 u2 W2 rT =
      .ok (⟨commT⟩, U1.fold u2 commT r, W1.fold W2 T rT r) :=
    (proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩
  exact ⟨hprovChk, hver, hfold.2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS

end Pallas

/-! ## Section 3: Vesta-Side Native ↔ In-Circuit NIFS & Completeness -/

namespace Vesta

/-- Unconditional 2-point batch folding spec on Vesta via `LawfulCommitmentCurve`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : Lurk.Vesta.Affine) (r : PallasFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == PallasFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == PallasFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Vesta.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Vesta.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Vesta.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 :=
  foldPair_spec_generic (C := instLawfulCommitmentCurveVesta) P1 Q1 P2 Q2 r hP1 hQ1 hP2 hQ2

/-- `Vesta.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := VestaFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith
    defaultCycleRelaxedInstance
  have hinf : Lurk.Vesta.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [Lurk.Vesta.Affine.toCurvePoint, Lurk.Vesta.Affine.inf]
  have hu0 : VestaFp.ofNat PallasFp.zero.toNat = 0 := by
    have h0 : PallasFp.zero.toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
    rw [h0]; rfl
  have hx :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := VestaFp) 4 64
          ((Array.replicate arity PallasFp.zero).getD j.val PallasFp.zero).toNat) =
      Vector.replicate arity (defaultZeroLimbs (F := VestaFp) 4) := by
    ext j hj
    have hlt : j < (Array.replicate arity PallasFp.zero).size := by simpa using hj
    simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
    rw [getD_of_lt _ _ hlt, Array.getElem_replicate]
    have h0 : PallasFp.zero.toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
    rw [h0]
    exact natToLimbs_zero_eq_default (F := VestaFp) 4 64
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0) hx

theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid Lurk.Vesta.b 64 (U.toCycleInstanceWith arity) := by
  refine ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun j hj => ?_⟩
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact limbsBounded_natToLimbs vesta_two_pow_64_le _

theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltP : (u.x.getD j PallasFp.zero).toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) _
  refine ⟨limbsBounded_natToLimbs vesta_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
  exact hltP

theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltP : (U.x.getD j PallasFp.zero).toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) _
  refine ⟨limbsBounded_natToLimbs vesta_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
  exact hltP

theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  congr 1
  · exact Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hW
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltP : xs[i].toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) xs[i]
      rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
      exact pallasFp_ofNat_toNat xs[i]

theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hx ⊢
  congr 1
  · exact Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hW
  · exact Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hE
  · have huQ : u.toNat < Pasta.q :=
      lt_trans (FieldModel.toNat_lt (F := PallasFp) u) pasta_p_lt_vesta_modulus
    rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt huQ]
    exact pallasFp_ofNat_toNat u
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltP : xs[i].toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) xs[i]
      rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
      exact pallasFp_ofNat_toNat xs[i]

namespace NIFS

theorem challengeFull_eq {arity : Nat} (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine)
    (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params)
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx; rfl

theorem challenge_toNat (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat =
      (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge
  rw [PallasFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_p)

theorem challenge_lt (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem fold_x_toCycle_eq {arity : Nat}
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (rFull : VestaFp) (r : PallasFp)
    (hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits) :
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := VestaFp) 4 64 ((vecAddScaled U1.x u2.x r).getD j.val PallasFp.zero).toNat) =
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := VestaFp) 4 64
        ((limbsToNat 64 (U1.toCycleInstanceWith arity).x[j] +
          limbsToNat 64 (natToLimbs (F := VestaFp) 4 64 (PrimeField.toNat rFull % 2 ^ nifsChallBits)) *
          limbsToNat 64 (u2.toCycleInstanceWith arity).x[j]) %
          limbsToNat 64 pLimbsVesta)) := by
  refine Vector.ext fun j hj => ?_
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  unfold RelaxedR1CSInstance.toCycleInstanceWith R1CSInstance.toCycleInstanceWith
  dsimp only
  rw [Fin.getElem_fin, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_ofFn, limbsToNat_pLimbsVesta]
  have hlt1 : (U1.x.getD j PallasFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := PallasFp) _) pasta_p_lt_2_256
  have hlt2 : (u2.x.getD j PallasFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := PallasFp) _) pasta_p_lt_2_256
  have hltR : (PrimeField.toNat rFull % 2 ^ nifsChallBits) < (2 ^ 64) ^ 4 :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (lt_trans two_pow_128_lt_p pasta_p_lt_2_256)
  rw [limbsToNat_natToLimbs vesta_two_pow_64_le hlt1,
      limbsToNat_natToLimbs vesta_two_pow_64_le hlt2,
      limbsToNat_natToLimbs vesta_two_pow_64_le hltR]
  have hval : ((vecAddScaled U1.x u2.x r).getD j PallasFp.zero).toNat =
      ((U1.x.getD j PallasFp.zero).toNat +
        (PrimeField.toNat rFull % 2 ^ nifsChallBits) * (u2.x.getD j PallasFp.zero).toNat) % Pasta.p := by
    have hxget : (vecAddScaled U1.x u2.x r).getD j PallasFp.zero =
        U1.x.getD j PallasFp.zero + r * u2.x.getD j PallasFp.zero :=
      vecAddScaled_getD U1.x u2.x r j
    rw [hxget]
    have h1 : FieldModel.toNat (U1.x.getD j PallasFp.zero + r * u2.x.getD j PallasFp.zero) =
        ((U1.x.getD j PallasFp.zero).toNat + (r * u2.x.getD j PallasFp.zero).toNat) % Pasta.p :=
      FieldModel.toNat_add _ _
    have h2 : (r * u2.x.getD j PallasFp.zero).toNat =
        (r.toNat * (u2.x.getD j PallasFp.zero).toNat) % Pasta.p :=
      FieldModel.toNat_mul (F := PallasFp) r (u2.x.getD j PallasFp.zero)
    change FieldModel.toNat (U1.x.getD j PallasFp.zero + r * u2.x.getD j PallasFp.zero) = _
    rw [h1, h2, Nat.add_mod_mod, hrNat]; rfl
  rw [hval]

theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Vesta.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only
  set r := challenge ppDigest U1 u2 commT
  set rFull := challengeFull ppDigest U1 u2 commT
  set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits := challenge_toNat ppDigest U1 u2 commT
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hW'_on : U'.commW.isOnCurve = true := hPair.1
  have hE'_on : U'.commE.isOnCurve = true := hPair.2.1
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    change (U1.u + r).toNat = U1.u.toNat + r.toNat
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.p := FieldModel.toNat_add U1.u r
    rw [hadd, Nat.mod_eq_of_lt (by omega)]
  have hU'_x : U'.x.size = arity := by
    change (vecAddScaled U1.x u2.x r).size = arity
    rw [vecAddScaled_size, hX1, hX2, max_self]
  refine ⟨hW'_on, hE'_on, hU'_u, hU'_x, ?_⟩
  unfold cycleNovaNIFSVerifyWith cycleNovaFold
  rw [(challengeFull_eq ppDigest U1 u2 commT hX1).symm]
  set rBits : Vector VestaFp nifsChallBits :=
    Vector.ofFn fun i : Fin nifsChallBits => if (PrimeField.toNat rFull).testBit i.val then 1 else 0
  have hbitsNat : bitsToNat rBits = r.toNat := by
    rw [hrNat]; exact bitsToNat_ofFn_testBit (F := VestaFp) rFull.toNat nifsChallBits
  have hbitsBool : ∀ (i : Nat) (hi : i < nifsChallBits), IsBool rBits[i] :=
    isBool_ofFn_testBit (F := VestaFp) rFull.toNat nifsChallBits
  have hcommW_eq : U'.commW.toCurvePoint = pointAdd U1.commW.toCurvePoint (scalarMulBits u2.commW.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit vesta_three_lt_q vesta_b_ne_zero
      (onCurve_toCurvePoint hW1) (onCurve_toCurvePoint hW2) (onCurve_toCurvePoint hW'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have h : toMathlib U'.commW = toMathlib U1.commW + r.toNat • toMathlib u2.commW := hPair.2.2.1
    unfold toMathlib toWeierstrassOrZero at h
    simpa only [hW'_on, hW1, hW2, ↓reduceDIte] using h
  have hcommE_eq : U'.commE.toCurvePoint = pointAdd U1.commE.toCurvePoint (scalarMulBits commT.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit vesta_three_lt_q vesta_b_ne_zero
      (onCurve_toCurvePoint hE1) (onCurve_toCurvePoint hT) (onCurve_toCurvePoint hE'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have h : toMathlib U'.commE = toMathlib U1.commE + r.toNat • toMathlib commT := hPair.2.2.2
    unfold toMathlib toWeierstrassOrZero at h
    simpa only [hE'_on, hE1, hT, ↓reduceDIte] using h
  have hu_eq : VestaFp.ofNat U'.u.toNat =
      VestaFp.ofNat U1.u.toNat + ((bitsToNat rBits : Nat) : VestaFp) := by
    rw [hU'_u, hbitsNat]; exact Nat.cast_add (R := VestaFp) U1.u.toNat r.toNat
  unfold RelaxedR1CSInstance.toCycleInstanceWith; dsimp only
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hcommW_eq) hcommE_eq) hu_eq)
    (fold_x_toCycle_eq U1 u2 rFull r hrNat)

/-- Exact iff characterization of `Vesta.NIFS.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧
      U1.commE.isOnCurve = true ∧
      u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧
      U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  refine except_eq_ok_iff_of_triples (prog := verify ppDigest U1 u2 proof)
    (Q := fun v => U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      v = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)) ?_ ?_ U'
  · unfold verify; vcgen <;> simp_all
  · rintro _ ⟨hW1, hE1, hW2, hT, hX, hU, rfl⟩
    unfold verify; vcgen <;> simp_all; omega

theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : VestaFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

/-- Exact iff characterization of `Vesta.NIFS.proveChecked` (via `Std.WP` `vcgen`). -/
theorem proveChecked_eq_ok_iff (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧
      shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧
      W1.E.size = shape.numCons ∧
      W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧
      u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  have hpre_eq :
      shape.isWellFormed = true → shape.minGenerators ≤ ck.gens.size →
      W1.W.size = shape.numAux → W1.E.size = shape.numCons → W2.W.size = shape.numAux →
      U1.x.size = shape.numPub → u2.x.size = shape.numPub →
      proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (prove ppDigest shape ck U1 W1 u2 W2 rT) := by
    intro hwf hck hW1 hE1 hW2 hX1 hX2
    have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
    have hCT : commitTChecked shape ck U1 W1 u2 W2 rT = .ok (commitT shape ck U1 W1 u2 W2 rT) :=
      (commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩
    have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
      unfold commitT
      split_ifs
      · simp
      · dsimp only; rw [computeCrossTermFast_eq, computeCrossTerm_size]
    have hFoldW := (RelaxedR1CSWitness.foldChecked_eq_ok_iff W1 W2
      (commitT shape ck U1 W1 u2 W2 rT).1 rT
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr
      ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
    have hFoldU := (RelaxedR1CSInstance.foldChecked_eq_ok_iff U1 u2
      (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr
      ⟨hX1.trans hX2.symm, rfl⟩
    unfold proveChecked prove
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ shape.minGenerators > ck.gens.size by omega,
      hW1, hE1, hW2, hX1, hX2, bne_self_eq_false, bind, Except.bind, pure, Except.pure, hCT]
    have ht1 : (Task.spawn fun _ => U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
      U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
        (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
    have ht2 : (Task.spawn fun _ => U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
      U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
        (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
    rw [ht1, ht2, hFoldW, hFoldU]
  constructor
  · intro hok
    have hpre : shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
        W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
        U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub := by
      refine except_of_triple_top (prog := proveChecked ppDigest shape ck U1 W1 u2 W2 rT) (P := True)
        (Q := fun _ => shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
          W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
          U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub) ?_ trivial hok
      have hct : Std.WP.Triple (commitTChecked shape ck U1 W1 u2 W2 rT) True (fun _ => True) ⊤ :=
        ⟨fun _ => by cases commitTChecked shape ck U1 W1 u2 W2 rT <;> trivial⟩
      have hfw : ∀ T' r', Std.WP.Triple (W1.foldChecked W2 T' rT r') True (fun _ => True) ⊤ :=
        fun T' r' => ⟨fun _ => by cases W1.foldChecked W2 T' rT r' <;> trivial⟩
      have hfu : ∀ t : Task (Except String RelaxedR1CSInstance), Std.WP.Triple t.get True (fun _ => True) ⊤ :=
        fun t => ⟨fun _ => by cases t.get <;> trivial⟩
      unfold proveChecked; vcgen [hct, hfw, hfu] <;> simp_all
    obtain ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2⟩ := hpre
    have heq := hpre_eq hwf hck hW1 hE1 hW2 hX1 hX2
    rw [hok] at heq; cases heq
    exact ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩
  · rintro ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩
    exact hpre_eq hwf hck hW1 hE1 hW2 hX1 hX2

theorem prove_verify_complete {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true)
    (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rT : PallasFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧
    isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := (isSat_eq_true_iff shape ck u2 W2).mp h2
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1
  set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTaskU : (Task.spawn fun _ => U1.fold u2 commT r).get = U1.fold u2 commT r := rfl
  rw [hTaskU]
  have hfold := isSatRelaxed_fold hPed shape h1 h2 rT r
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hT1 : T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assemble W2.W u2.x) := hTspec.1
  have hT2 : commT = Lurk.Vesta.commitBlindedAffine ck T rT := hTspec.2
  have hTsz : T.size = shape.numCons := by rw [hT1, computeCrossTerm_size]
  have hpW1 : U1.commW.isOnCurve = true := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux)
  have hpE1 : U1.commE.isOnCurve = true := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons)
  have hpW2 : u2.commW.isOnCurve = true := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux)
  have hpT : commT.isOnCurve = true := hT2 ▸ hPed.commitBlindedAffine_isOnCurve T rT (hTsz ▸ hCons)
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) :=
    (verify_eq_ok_iff ..).mpr ⟨hpW1, hpE1, hpW2, hpT, hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  have hprovChk : proveChecked ppDigest shape ck U1 W1 u2 W2 rT =
      .ok (⟨commT⟩, U1.fold u2 commT r, W1.fold W2 T rT r) :=
    (proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩
  exact ⟨hprovChk, hver, hfold.2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS

end Vesta

end Lurk.Nova
