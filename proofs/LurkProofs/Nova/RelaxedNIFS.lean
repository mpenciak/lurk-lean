module

public import Lurk.Nova.RelaxedNIFS
public import LurkProofs.Nova.PedersenBridge
public import LurkProofs.Util.Parallel

/-!
# Formal Verification of General Relaxed+Relaxed NIFS (`Lurk/Nova/RelaxedNIFS.lean`)

Verifies the general Relaxed+Relaxed folding scheme used by Nova's zero-knowledge
`CompressedSNARK` (`docs/compressed-snark-design.md` §5, `D51`, `D87`):
1. `parallelRows`, cross-term, and relaxed+relaxed folding algebra.
2. 2×2 & 3×3 Vandermonde inversion and OTP masking bijection.
3. Unified generic `RelaxedNIFS` completeness & `(wLen, eLen)`-parameterized 3-challenge
   extraction over `[LawfulCommitmentCurve]`.
4. Thin Pallas & Vesta specializations (including encapsulated Section 6 extraction entrypoints).
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk ArrayLemmas
open scoped Std.WP

/-! ## Section 1: `parallelRows`, Cross-Term, & Relaxed+Relaxed Folding Algebra -/

section ParallelRowsAndCrossTerm

/-- `parallelRows m f` produces the exact list `[f 0, f 1, ..., f (m - 1)]`. -/
theorem parallelRows_toList {α : Type} (m : Nat) (f : Nat → α) :
    (parallelRows m f).toList = (List.range' 0 m).map f := by
  unfold parallelRows
  rw [Lurk.Util.parallelMap_eq_ofFn, Array.toList_ofFn]
  exact List.ext_getElem (by simp) (by simp)

@[simp] theorem parallelRows_size {α : Type} (m : Nat) (f : Nat → α) :
    (parallelRows m f).size = m := by
  rw [← Array.length_toList, parallelRows_toList, List.length_map, List.length_range']

theorem parallelRows_getElem {α : Type} (m : Nat) (f : Nat → α) {i : Nat}
    (hi : i < (parallelRows m f).size) :
    (parallelRows m f)[i] = f i := by
  change (parallelRows m f).toList[i]'(by simpa using hi) = f i
  simp [parallelRows_toList]

theorem parallelRows_getD {α : Type} (m : Nat) (f : Nat → α) (d : α) {i : Nat} (hi : i < m) :
    (parallelRows m f).getD i d = f i := by
  rw [array_getD_eq_getElem _ _ _ (by rw [parallelRows_size]; exact hi), parallelRows_getElem]

section PolymorphicAlgebra

variable {F : Type} [FieldModel F]

@[simp] theorem computeCrossTermGeneral_size (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F) :
    (computeCrossTermGeneral shape u1 u2 z1 z2).size = shape.numCons := by
  rw [← Array.length_toList, computeCrossTermGeneral_toList, List.length_map, List.length_range']

theorem computeCrossTermGeneral_getElem (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F)
    {i : Nat} (hi : i < (computeCrossTermGeneral shape u1 u2 z1 z2).size) :
    (computeCrossTermGeneral shape u1 u2 z1 z2)[i] = shape.CrossTermAt u1 u2 z1 z2 i := by
  change (computeCrossTermGeneral shape u1 u2 z1 z2).toList[i]'(by simpa using hi) = _
  simp [computeCrossTermGeneral_toList]

theorem computeCrossTermGeneral_getD (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F)
    {i : Nat} (hi : i < shape.numCons) :
    (computeCrossTermGeneral shape u1 u2 z1 z2).getD i 0 = shape.CrossTermAt u1 u2 z1 z2 i := by
  rw [array_getD_eq_getElem _ _ _ (by rw [computeCrossTermGeneral_size]; exact hi),
    computeCrossTermGeneral_getElem]

theorem computeCrossTermGeneral_zero_left (shape : R1CSShape F) (u2 : F) {z1 : Array F}
    (hz1 : ∀ j (hj : j < z1.size), z1[j] = 0) (z2 : Array F) :
    computeCrossTermGeneral shape 0 u2 z1 z2 = Array.replicate shape.numCons 0 := by
  refine Array.ext (by simp) fun i hi1 _ => ?_
  rw [computeCrossTermGeneral_getElem _ _ _ _ _ hi1, Array.getElem_replicate]
  simp [R1CSShape.CrossTermAt, Row.eval_zero_of_forall _ hz1]

theorem computeCrossTermGeneral_zero_right (shape : R1CSShape F) (u1 : F) (z1 : Array F)
    {z2 : Array F} (hz2 : ∀ j (hj : j < z2.size), z2[j] = 0) :
    computeCrossTermGeneral shape u1 0 z1 z2 = Array.replicate shape.numCons 0 := by
  refine Array.ext (by simp) fun i hi1 _ => ?_
  rw [computeCrossTermGeneral_getElem _ _ _ _ _ hi1, Array.getElem_replicate]
  simp [R1CSShape.CrossTermAt, Row.eval_zero_of_forall _ hz2]

/-- Any `(W, u, x)` with `E[i] = (A z)[i] * (B z)[i] - u * (C z)[i]` satisfies
`shape.SatRelaxedConstraints W E u x`. -/
theorem satRelaxedConstraints_of_randE (shape : R1CSShape F)
    (hwf : shape.isWellFormed = true) (W : Array F) (u : F) (x E : Array F)
    (hW : W.size = shape.numAux) (hX : x.size = shape.numPub) (hE_sz : E.size = shape.numCons)
    (hE_get : ∀ i (hi : i < shape.numCons),
      E[i]'(hE_sz.symm ▸ hi) = shape.RandEAt u (R1CSShape.assembleRelaxed W u x) i) :
    shape.SatRelaxedConstraints W E u x := by
  refine ⟨hwf, hW, hE_sz, hX, fun i hi => ?_⟩
  unfold R1CSShape.RowSatRelaxed
  rw [array_getD_eq_getElem E i 0 (hE_sz.symm ▸ hi), hE_get i hi]; unfold R1CSShape.RandEAt; ring

/-- Folding two satisfying relaxed constraint tuples with `T = computeCrossTermGeneral` preserves
`SatRelaxedConstraints`. -/
theorem satRelaxedConstraints_fold_relaxed (shape : R1CSShape F)
    {W1 E1 x1 W2 E2 x2 : Array F} {u1 u2 : F}
    (h1 : shape.SatRelaxedConstraints W1 E1 u1 x1)
    (h2 : shape.SatRelaxedConstraints W2 E2 u2 x2) (rho : F) :
    let z1 := R1CSShape.assembleRelaxed W1 u1 x1
    let z2 := R1CSShape.assembleRelaxed W2 u2 x2
    let T := computeCrossTermGeneral shape u1 u2 z1 z2
    shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 rho)
      (vecAddScaled (vecAddScaled E1 T rho) E2 (rho * rho))
      (u1 + rho * u2)
      (vecAddScaled x1 x2 rho) := by
  obtain ⟨hwf, hW1, hE1, hX1, hrows1⟩ := h1
  obtain ⟨_, hW2, hE2, hX2, hrows2⟩ := h2
  refine ⟨hwf, by simp [vecAddScaled_size, hW1, hW2], by simp [vecAddScaled_size, hE1, hE2],
    by simp [vecAddScaled_size, hX1, hX2], fun i hi => ?_⟩
  unfold R1CSShape.RowSatRelaxed
  have hz := R1CSShape.assembleRelaxed_vecAddScaled (W1 := W1) (W2 := W2) (X1 := x1) (X2 := x2)
    (u1 := u1) (u2 := u2) (r := rho) (hW1.trans hW2.symm) (hX1.trans hX2.symm)
  have hquad := row_fold_relaxed_quadratic_identity shape u1 u2 rho
    (R1CSShape.assembleRelaxed W1 u1 x1) (R1CSShape.assembleRelaxed W2 u2 x2) i
  have hr1 := hrows1 i hi; have hr2 := hrows2 i hi
  unfold R1CSShape.RowSatRelaxed at hr1 hr2
  rw [vecAddScaled_getD, vecAddScaled_getD, computeCrossTermGeneral_getD _ _ _ _ _ hi]
  dsimp only at hquad; rw [← hz] at hquad
  grind

end PolymorphicAlgebra

end ParallelRowsAndCrossTerm

/-! ## Section 2: 2×2 and 3×3 Vandermonde Inversion & OTP Bijection -/

section VandermondeAndOTP

section FieldVandermonde

variable {F : Type} [FieldModel F]

/-- 2×2 Vandermonde inverse solving `a + r0*b = y0`, `a + r1*b = y1`. -/
def vdm2Coeff (r0 r1 y0 y1 : F) : F × F :=
  let b := (y1 - y0) * (r1 - r0)⁻¹
  (y0 - r0 * b, b)

theorem vdm2Coeff_eval0 {r0 r1 : F} (_h01 : r0 ≠ r1) (y0 y1 : F) :
    let (a, b) := vdm2Coeff r0 r1 y0 y1; a + r0 * b = y0 := by dsimp only [vdm2Coeff]; ring

theorem vdm2Coeff_eval1 {r0 r1 : F} (h01 : r0 ≠ r1) (y0 y1 : F) :
    let (a, b) := vdm2Coeff r0 r1 y0 y1; a + r1 * b = y1 := by
  dsimp only [vdm2Coeff]; have hne : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm; field_simp [hne]; ring

def vdm3Alpha (r0 r1 r2 : F) : F × F × F :=
  ((r1 * r2) * ((r0 - r1) * (r0 - r2))⁻¹, (r0 * r2) * ((r1 - r0) * (r1 - r2))⁻¹,
   (r0 * r1) * ((r2 - r0) * (r2 - r1))⁻¹)

def vdm3Beta (r0 r1 r2 : F) : F × F × F :=
  (-(r1 + r2) * ((r0 - r1) * (r0 - r2))⁻¹, -(r0 + r2) * ((r1 - r0) * (r1 - r2))⁻¹,
   -(r0 + r1) * ((r2 - r0) * (r2 - r1))⁻¹)

def vdm3Gamma (r0 r1 r2 : F) : F × F × F :=
  (((r0 - r1) * (r0 - r2))⁻¹, ((r1 - r0) * (r1 - r2))⁻¹, ((r2 - r0) * (r2 - r1))⁻¹)

def vdm3Coeff (r0 r1 r2 y0 y1 y2 : F) : F × F × F :=
  let (a0, a1, a2) := vdm3Alpha r0 r1 r2; let (b0, b1, b2) := vdm3Beta r0 r1 r2
  let (c0, c1, c2) := vdm3Gamma r0 r1 r2
  (a0 * y0 + a1 * y1 + a2 * y2, b0 * y0 + b1 * y1 + b2 * y2, c0 * y0 + c1 * y1 + c2 * y2)

private theorem vdm3_denoms_ne {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    (r0 - r1) * (r0 - r2) ≠ 0 ∧ (r1 - r0) * (r1 - r2) ≠ 0 ∧ (r2 - r0) * (r2 - r1) ≠ 0 :=
  ⟨mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02),
   mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h12),
   mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)⟩

theorem vdm3Coeff_eval0 {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) (y0 y1 y2 : F) :
    let (a, b, c) := vdm3Coeff r0 r1 r2 y0 y1 y2; a + r0 * b + (r0 * r0) * c = y0 := by
  have ⟨hd0, hd1, hd2⟩ := vdm3_denoms_ne h01 h02 h12; dsimp only [vdm3Coeff, vdm3Alpha, vdm3Beta, vdm3Gamma]; field_simp [hd0, hd1, hd2]; ring

theorem vdm3Coeff_eval1 {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) (y0 y1 y2 : F) :
    let (a, b, c) := vdm3Coeff r0 r1 r2 y0 y1 y2; a + r1 * b + (r1 * r1) * c = y1 := by
  have ⟨hd0, hd1, hd2⟩ := vdm3_denoms_ne h01 h02 h12; dsimp only [vdm3Coeff, vdm3Alpha, vdm3Beta, vdm3Gamma]; field_simp [hd0, hd1, hd2]; ring

theorem vdm3Coeff_eval2 {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) (y0 y1 y2 : F) :
    let (a, b, c) := vdm3Coeff r0 r1 r2 y0 y1 y2; a + r2 * b + (r2 * r2) * c = y2 := by
  have ⟨hd0, hd1, hd2⟩ := vdm3_denoms_ne h01 h02 h12; dsimp only [vdm3Coeff, vdm3Alpha, vdm3Beta, vdm3Gamma]; field_simp [hd0, hd1, hd2]; ring

def extractVec2 (n : Nat) (r0 r1 : F) (y0 y1 : Array F) : Array F × Array F :=
  (Array.ofFn fun i : Fin n => (vdm2Coeff r0 r1 (y0.getD i.val 0) (y1.getD i.val 0)).1,
   Array.ofFn fun i : Fin n => (vdm2Coeff r0 r1 (y0.getD i.val 0) (y1.getD i.val 0)).2)

@[simp] theorem extractVec2_fst_size (n : Nat) (r0 r1 : F) (y0 y1 : Array F) : (extractVec2 n r0 r1 y0 y1).1.size = n := by simp [extractVec2]
@[simp] theorem extractVec2_snd_size (n : Nat) (r0 r1 : F) (y0 y1 : Array F) : (extractVec2 n r0 r1 y0 y1).2.size = n := by simp [extractVec2]

private theorem extractVec2_eval_aux {n : Nat} {r0 r1 r : F} {y0 y1 y : Array F} (hy : y.size = n)
    (hev : ∀ i (_hi : i < n), (vdm2Coeff r0 r1 (y0.getD i 0) (y1.getD i 0)).1 +
      r * (vdm2Coeff r0 r1 (y0.getD i 0) (y1.getD i 0)).2 = y.getD i 0) :
    vecAddScaled (extractVec2 n r0 r1 y0 y1).1 (extractVec2 n r0 r1 y0 y1).2 r = y := by
  refine Array.ext (by simp [vecAddScaled_size, extractVec2, hy]) fun i _ hi2 => ?_
  have hin : i < n := hy ▸ hi2
  rw [vecAddScaled_getElem, array_getD_eq_getElem _ _ _ (by simp [extractVec2, hin]),
    array_getD_eq_getElem _ _ _ (by simp [extractVec2, hin])]
  simp only [extractVec2, Array.getElem_ofFn]; rw [hev i hin, array_getD_eq_getElem _ _ _ hi2]

theorem extractVec2_eval0 {n : Nat} {r0 r1 : F} (h01 : r0 ≠ r1) {y0 y1 : Array F} (h0 : y0.size = n) :
    vecAddScaled (extractVec2 n r0 r1 y0 y1).1 (extractVec2 n r0 r1 y0 y1).2 r0 = y0 :=
  extractVec2_eval_aux h0 fun i _ => vdm2Coeff_eval0 h01 (y0.getD i 0) (y1.getD i 0)

theorem extractVec2_eval1 {n : Nat} {r0 r1 : F} (h01 : r0 ≠ r1) {y0 y1 : Array F} (h1 : y1.size = n) :
    vecAddScaled (extractVec2 n r0 r1 y0 y1).1 (extractVec2 n r0 r1 y0 y1).2 r1 = y1 :=
  extractVec2_eval_aux h1 fun i _ => vdm2Coeff_eval1 h01 (y0.getD i 0) (y1.getD i 0)

def extractVec3 (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) : Array F × Array F × Array F :=
  (Array.ofFn fun i : Fin n => (vdm3Coeff r0 r1 r2 (y0.getD i.val 0) (y1.getD i.val 0) (y2.getD i.val 0)).1,
   Array.ofFn fun i : Fin n => (vdm3Coeff r0 r1 r2 (y0.getD i.val 0) (y1.getD i.val 0) (y2.getD i.val 0)).2.1,
   Array.ofFn fun i : Fin n => (vdm3Coeff r0 r1 r2 (y0.getD i.val 0) (y1.getD i.val 0) (y2.getD i.val 0)).2.2)

@[simp] theorem extractVec3_fst_size (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) : (extractVec3 n r0 r1 r2 y0 y1 y2).1.size = n := by simp [extractVec3]
@[simp] theorem extractVec3_snd_size (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) : (extractVec3 n r0 r1 r2 y0 y1 y2).2.1.size = n := by simp [extractVec3]
@[simp] theorem extractVec3_thd_size (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) : (extractVec3 n r0 r1 r2 y0 y1 y2).2.2.size = n := by simp [extractVec3]

private theorem extractVec3_eval_aux {n : Nat} {r0 r1 r2 r : F} {y0 y1 y2 y : Array F} (hy : y.size = n)
    (hev : ∀ i (_hi : i < n), let t := vdm3Coeff r0 r1 r2 (y0.getD i 0) (y1.getD i 0) (y2.getD i 0)
      t.1 + r * t.2.1 + (r * r) * t.2.2 = y.getD i 0) :
    let (a, b, c) := extractVec3 n r0 r1 r2 y0 y1 y2
    vecAddScaled (vecAddScaled a b r) c (r * r) = y := by
  dsimp only; refine Array.ext (by simp [vecAddScaled_size, extractVec3, hy]) fun i _ hi2 => ?_
  have hin : i < n := hy ▸ hi2
  rw [vecAddScaled_getElem, vecAddScaled_getD,
    array_getD_eq_getElem _ _ _ (by simp [extractVec3, hin]),
    array_getD_eq_getElem _ _ _ (by simp [extractVec3, hin]),
    array_getD_eq_getElem _ _ _ (by simp [extractVec3, hin])]
  simp only [extractVec3, Array.getElem_ofFn]; rw [hev i hin, array_getD_eq_getElem _ _ _ hi2]

theorem extractVec3_eval0 {n : Nat} {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {y0 y1 y2 : Array F} (h0 : y0.size = n) :
    let (a, b, c) := extractVec3 n r0 r1 r2 y0 y1 y2; vecAddScaled (vecAddScaled a b r0) c (r0 * r0) = y0 :=
  extractVec3_eval_aux h0 fun i _ => vdm3Coeff_eval0 h01 h02 h12 (y0.getD i 0) (y1.getD i 0) (y2.getD i 0)

theorem extractVec3_eval1 {n : Nat} {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {y0 y1 y2 : Array F} (h1 : y1.size = n) :
    let (a, b, c) := extractVec3 n r0 r1 r2 y0 y1 y2; vecAddScaled (vecAddScaled a b r1) c (r1 * r1) = y1 :=
  extractVec3_eval_aux h1 fun i _ => vdm3Coeff_eval1 h01 h02 h12 (y0.getD i 0) (y1.getD i 0) (y2.getD i 0)

theorem extractVec3_eval2 {n : Nat} {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {y0 y1 y2 : Array F} (h2 : y2.size = n) :
    let (a, b, c) := extractVec3 n r0 r1 r2 y0 y1 y2; vecAddScaled (vecAddScaled a b r2) c (r2 * r2) = y2 :=
  extractVec3_eval_aux h2 fun i _ => vdm3Coeff_eval2 h01 h02 h12 (y0.getD i 0) (y1.getD i 0) (y2.getD i 0)

end FieldVandermonde

/-- Alias for `pedersen_extract_two_challenges` from `CommitmentModel`. -/
theorem pedersen_extract_two_challenges_rnifs {F G : Type} [FieldModel F] [AddCommGroup G]
    (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (gen : Nat → G) (H A B : G) {r0 r1 : F} (h01 : r0 ≠ r1)
    {v0 v1 : Array F} {s0 s1 : F} {n : Nat} (hv0 : v0.size = n) (hv1 : v1.size = n)
    (h0 : A + (FieldModel.toNat r0) • B =
      (∑ i ∈ Finset.range n, (FieldModel.toNat (v0.getD i 0)) • gen i) + (FieldModel.toNat s0) • H)
    (h1 : A + (FieldModel.toNat r1) • B =
      (∑ i ∈ Finset.range n, (FieldModel.toNat (v1.getD i 0)) • gen i) + (FieldModel.toNat s1) • H) :
    A = (∑ i ∈ Finset.range n, (FieldModel.toNat ((extractVec2 n r0 r1 v0 v1).1.getD i 0)) • gen i) +
        (FieldModel.toNat (vdm2Coeff r0 r1 s0 s1).1) • H ∧
    B = (∑ i ∈ Finset.range n, (FieldModel.toNat ((extractVec2 n r0 r1 v0 v1).2.getD i 0)) • gen i) +
        (FieldModel.toNat (vdm2Coeff r0 r1 s0 s1).2) • H := by
  let aV := (extractVec2 n r0 r1 v0 v1).1; let bV := (extractVec2 n r0 r1 v0 v1).2
  let aS := (vdm2Coeff r0 r1 s0 s1).1; let bS := (vdm2Coeff r0 r1 s0 s1).2
  have haSz : aV.size = n := extractVec2_fst_size ..; have hbSz : bV.size = n := extractVec2_snd_size ..
  have expandLin : ∀ (r : F) (v : Array F) (s : F),
      v.size = n → vecAddScaled aV bV r = v → aS + r * bS = s →
      (∑ i ∈ Finset.range n, (FieldModel.toNat (v.getD i 0)) • gen i) + (FieldModel.toNat s) • H =
        ((∑ i ∈ Finset.range n, (FieldModel.toNat (aV.getD i 0)) • gen i) + (FieldModel.toNat aS) • H) +
        (FieldModel.toNat r) •
          ((∑ i ∈ Finset.range n, (FieldModel.toNat (bV.getD i 0)) • gen i) + (FieldModel.toNat bS) • H) := by
    intro r v s hvsz hv hs
    have hp := pedersen_sum_vecAddScaled gen H (fun i => hord (gen i)) (hord H)
      (a := aV) (b := bV) (haSz.trans hbSz.symm) aS bS r
    rwa [hv, hs, hvsz, haSz, hbSz] at hp
  exact pedersen_extract_two_challenges hord h01
    (h0.trans (expandLin r0 v0 s0 hv0 (extractVec2_eval0 h01 hv0) (vdm2Coeff_eval0 h01 s0 s1)))
    (h1.trans (expandLin r1 v1 s1 hv1 (extractVec2_eval1 h01 hv1) (vdm2Coeff_eval1 h01 s0 s1)))

/-- Alias for `pedersen_extract_three_challenges_quad` from `CommitmentModel`. -/
theorem pedersen_extract_three_challenges_rnifs {F G : Type} [FieldModel F] [AddCommGroup G]
    (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (gen : Nat → G) (H A B C : G) {r0 r1 r2 : F}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {v0 v1 v2 : Array F} {s0 s1 s2 : F} {n : Nat}
    (hv0 : v0.size = n) (hv1 : v1.size = n) (hv2 : v2.size = n)
    (h0 : A + (FieldModel.toNat r0) • B + (FieldModel.toNat (r0 * r0)) • C =
      (∑ i ∈ Finset.range n, (FieldModel.toNat (v0.getD i 0)) • gen i) + (FieldModel.toNat s0) • H)
    (h1 : A + (FieldModel.toNat r1) • B + (FieldModel.toNat (r1 * r1)) • C =
      (∑ i ∈ Finset.range n, (FieldModel.toNat (v1.getD i 0)) • gen i) + (FieldModel.toNat s1) • H)
    (h2 : A + (FieldModel.toNat r2) • B + (FieldModel.toNat (r2 * r2)) • C =
      (∑ i ∈ Finset.range n, (FieldModel.toNat (v2.getD i 0)) • gen i) + (FieldModel.toNat s2) • H) :
    A = (∑ i ∈ Finset.range n, (FieldModel.toNat ((extractVec3 n r0 r1 r2 v0 v1 v2).1.getD i 0)) • gen i) +
        (FieldModel.toNat (vdm3Coeff r0 r1 r2 s0 s1 s2).1) • H ∧
    B = (∑ i ∈ Finset.range n, (FieldModel.toNat ((extractVec3 n r0 r1 r2 v0 v1 v2).2.1.getD i 0)) • gen i) +
        (FieldModel.toNat (vdm3Coeff r0 r1 r2 s0 s1 s2).2.1) • H ∧
    C = (∑ i ∈ Finset.range n, (FieldModel.toNat ((extractVec3 n r0 r1 r2 v0 v1 v2).2.2.getD i 0)) • gen i) +
        (FieldModel.toNat (vdm3Coeff r0 r1 r2 s0 s1 s2).2.2) • H := by
  let aV := (extractVec3 n r0 r1 r2 v0 v1 v2).1
  let bV := (extractVec3 n r0 r1 r2 v0 v1 v2).2.1
  let cV := (extractVec3 n r0 r1 r2 v0 v1 v2).2.2
  let aS := (vdm3Coeff r0 r1 r2 s0 s1 s2).1
  let bS := (vdm3Coeff r0 r1 r2 s0 s1 s2).2.1
  let cS := (vdm3Coeff r0 r1 r2 s0 s1 s2).2.2
  have haSz : aV.size = n := extractVec3_fst_size ..
  have hbSz : bV.size = n := extractVec3_snd_size ..
  have hcSz : cV.size = n := extractVec3_thd_size ..
  have expandQuad : ∀ (r : F) (v : Array F) (s : F),
      v.size = n → vecAddScaled (vecAddScaled aV bV r) cV (r * r) = v →
      aS + r * bS + (r * r) * cS = s →
      (∑ i ∈ Finset.range n, (FieldModel.toNat (v.getD i 0)) • gen i) + (FieldModel.toNat s) • H =
        ((∑ i ∈ Finset.range n, (FieldModel.toNat (aV.getD i 0)) • gen i) + (FieldModel.toNat aS) • H) +
        (FieldModel.toNat r) •
          ((∑ i ∈ Finset.range n, (FieldModel.toNat (bV.getD i 0)) • gen i) + (FieldModel.toNat bS) • H) +
        (FieldModel.toNat (r * r)) •
          ((∑ i ∈ Finset.range n, (FieldModel.toNat (cV.getD i 0)) • gen i) + (FieldModel.toNat cS) • H) := by
    intro r v s hvsz hv hs
    have hab : (vecAddScaled aV bV r).size = n := by simp [vecAddScaled_size, haSz, hbSz]
    have hp1 := pedersen_sum_vecAddScaled gen H (fun i => hord (gen i)) (hord H)
      (a := vecAddScaled aV bV r) (b := cV) (hab.trans hcSz.symm) (aS + r * bS) cS (r * r)
    have hp2 := pedersen_sum_vecAddScaled gen H (fun i => hord (gen i)) (hord H)
      (a := aV) (b := bV) (haSz.trans hbSz.symm) aS bS r
    rw [hv, hs, hvsz, hab, hcSz] at hp1; rw [hab, haSz, hbSz] at hp2; rw [hp1, hp2]
  exact pedersen_extract_three_challenges_quad hord h01 h02 h12
    (h0.trans (expandQuad r0 v0 s0 hv0 (extractVec3_eval0 h01 h02 h12 hv0) (vdm3Coeff_eval0 h01 h02 h12 s0 s1 s2)))
    (h1.trans (expandQuad r1 v1 s1 hv1 (extractVec3_eval1 h01 h02 h12 hv1) (vdm3Coeff_eval1 h01 h02 h12 s0 s1 s2)))
    (h2.trans (expandQuad r2 v2 s2 hv2 (extractVec3_eval2 h01 h02 h12 hv2) (vdm3Coeff_eval2 h01 h02 h12 s0 s1 s2)))

section PolymorphicOTP

variable {F : Type} [FieldModel F]

/-- Sized array OTP masking map over `[FieldModel F]`. -/
def otpMaskMap {nAux nPub : Nat}
    (W1 : Array F) (u1 : F) (x1 : Array F) (rW1 rE1 : F)
    (hW1 : W1.size = nAux) (hX1 : x1.size = nPub) (ρ rE2 : F)
    (s : {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F) :
    {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F :=
  let (W2, u2, x2, rW2, rT) := s
  (⟨vecAddScaled W1 W2.1 ρ, by rw [vecAddScaled_size, hW1, W2.2, max_self]⟩,
   u1 + ρ * u2,
   ⟨vecAddScaled x1 x2.1 ρ, by rw [vecAddScaled_size, hX1, x2.2, max_self]⟩,
   rW1 + ρ * rW2,
   rE1 + ρ * rT + (ρ * ρ) * rE2)

/-- Explicit inverse of `otpMaskMap` when `ρ ≠ 0`. -/
def otpUnmaskMap {nAux nPub : Nat}
    (W1 : Array F) (u1 : F) (x1 : Array F) (rW1 rE1 : F)
    (hW1 : W1.size = nAux) (hX1 : x1.size = nPub) (ρ rE2 : F)
    (t : {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F) :
    {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F :=
  let (WStar, uStar, xStar, rWStar, rEStar) := t
  (⟨Array.ofFn fun i : Fin nAux =>
      ρ⁻¹ * (WStar.1[i.val]'(Nat.lt_of_lt_of_eq i.isLt WStar.2.symm) -
        W1[i.val]'(Nat.lt_of_lt_of_eq i.isLt hW1.symm)), by simp⟩,
   ρ⁻¹ * (uStar - u1),
   ⟨Array.ofFn fun i : Fin nPub =>
      ρ⁻¹ * (xStar.1[i.val]'(Nat.lt_of_lt_of_eq i.isLt xStar.2.symm) -
        x1[i.val]'(Nat.lt_of_lt_of_eq i.isLt hX1.symm)), by simp⟩,
   ρ⁻¹ * (rWStar - rW1),
   ρ⁻¹ * (rEStar - rE1 - (ρ * ρ) * rE2))

private theorem vecAddScaled_unmask_left {n : Nat} {a b : Array F}
    (ha : a.size = n) (hb : b.size = n) {ρ : F} (hρ : ρ ≠ 0) :
    (Array.ofFn fun i : Fin n =>
      ρ⁻¹ * ((vecAddScaled a b ρ)[i.val]'(by rw [vecAddScaled_size, ha, hb, max_self]; exact i.isLt) -
        a[i.val]'(Nat.lt_of_lt_of_eq i.isLt ha.symm))) = b := by
  refine Array.ext (by simp [hb]) fun i hi1 _ => ?_
  have hin : i < n := by simpa using hi1
  simp only [Array.getElem_ofFn]
  rw [vecAddScaled_getElem, array_getD_eq_getElem _ _ _ (ha ▸ hin),
    array_getD_eq_getElem _ _ _ (hb ▸ hin)]
  field_simp [hρ]; ring

private theorem vecAddScaled_unmask_right {n : Nat} {a c : Array F}
    (ha : a.size = n) (hc : c.size = n) {ρ : F} (hρ : ρ ≠ 0) :
    vecAddScaled a
      (Array.ofFn fun i : Fin n =>
        ρ⁻¹ * (c[i.val]'(Nat.lt_of_lt_of_eq i.isLt hc.symm) -
          a[i.val]'(Nat.lt_of_lt_of_eq i.isLt ha.symm))) ρ = c := by
  refine Array.ext (by simp [vecAddScaled_size, ha, hc]) fun i _ hi2 => ?_
  have hin : i < n := hc ▸ hi2
  rw [vecAddScaled_getElem, array_getD_eq_getElem _ _ _ (ha ▸ hin),
    array_getD_eq_getElem _ _ _ (by simp [hin]), Array.getElem_ofFn]
  field_simp [hρ]; ring

/-- **Generic OTP witness-hiding bijection**. -/
theorem otpMaskMap_bijective {nAux nPub : Nat}
    (W1 : Array F) (u1 : F) (x1 : Array F) (rW1 rE1 : F)
    (hW1 : W1.size = nAux) (hX1 : x1.size = nPub) {ρ : F} (hρ : ρ ≠ 0) (rE2 : F) :
    Function.Bijective (otpMaskMap W1 u1 x1 rW1 rE1 hW1 hX1 ρ rE2) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨otpUnmaskMap W1 u1 x1 rW1 rE1 hW1 hX1 ρ rE2, ?_, ?_⟩
  · rintro ⟨⟨W2, hW2⟩, u2, ⟨x2, hX2⟩, rW2, rT⟩
    simp only [otpMaskMap, otpUnmaskMap, Prod.mk.injEq, Subtype.mk.injEq]
    refine ⟨vecAddScaled_unmask_left hW1 hW2 hρ, ?_, vecAddScaled_unmask_left hX1 hX2 hρ, ?_, ?_⟩ <;>
      (field_simp [hρ]; ring)
  · rintro ⟨⟨WStar, hWStar⟩, uStar, ⟨xStar, hXStar⟩, rWStar, rEStar⟩
    simp only [otpMaskMap, otpUnmaskMap, Prod.mk.injEq, Subtype.mk.injEq]
    refine ⟨vecAddScaled_unmask_right hW1 hWStar hρ, ?_, vecAddScaled_unmask_right hX1 hXStar hρ, ?_, ?_⟩ <;>
      (field_simp [hρ]; ring)

/-- `Vector`-typed variant of `otpMaskMap_bijective`. -/
theorem otpMaskVec_bijective {nAux nPub : Nat}
    (W1 : Vector F nAux) (u1 : F) (x1 : Vector F nPub) (rW1 rE1 : F)
    {ρ : F} (hρ : ρ ≠ 0) (rE2 : F) :
    Function.Bijective (fun (s : Vector F nAux × F × Vector F nPub × F × F) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Vector.mk (vecAddScaled W1.toArray W2.toArray ρ)
          (by rw [vecAddScaled_size, W1.size_toArray, W2.size_toArray, max_self]) : Vector F nAux),
       u1 + ρ * u2,
       (Vector.mk (vecAddScaled x1.toArray x2.toArray ρ)
          (by rw [vecAddScaled_size, x1.size_toArray, x2.size_toArray, max_self]) : Vector F nPub),
       rW1 + ρ * rW2, rE1 + ρ * rT + (ρ * ρ) * rE2)) := by
  let toSub : Vector F nAux × F × Vector F nPub × F × F →
      {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F :=
    fun (W, u, x, rW, rT) => (⟨W.toArray, W.size_toArray⟩, u, ⟨x.toArray, x.size_toArray⟩, rW, rT)
  let ofSub : {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F →
      Vector F nAux × F × Vector F nPub × F × F :=
    fun (W, u, x, rW, rT) => (Vector.mk W.1 W.2, u, Vector.mk x.1 x.2, rW, rT)
  have hTo : Function.Bijective toSub := Function.bijective_iff_has_inverse.mpr ⟨ofSub, fun _ => rfl, fun _ => rfl⟩
  have hOf : Function.Bijective ofSub := Function.bijective_iff_has_inverse.mpr ⟨toSub, fun _ => rfl, fun _ => rfl⟩
  exact hOf.comp ((otpMaskMap_bijective W1.toArray u1 x1.toArray rW1 rE1 W1.size_toArray x1.size_toArray hρ rE2).comp hTo)

end PolymorphicOTP

end VandermondeAndOTP

/-! ## Section 3: Unified Generic `RelaxedNIFS` over `[LawfulCommitmentCurve]` (`D87`) -/

section GenericRelaxedNIFS

private theorem parallelRows_crossTerm_congr {F : Type} [FieldModel F]
    (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F) (evalA evalB evalC : Nat → F × F)
    (hA : ∀ i, evalA i = ((shape.r1cs.a.getD i #[]).eval z1, (shape.r1cs.a.getD i #[]).eval z2))
    (hB : ∀ i, evalB i = ((shape.r1cs.b.getD i #[]).eval z1, (shape.r1cs.b.getD i #[]).eval z2))
    (hC : ∀ i, evalC i = ((shape.r1cs.c.getD i #[]).eval z1, (shape.r1cs.c.getD i #[]).eval z2)) :
    parallelRows shape.numCons (fun i =>
      let (az1, az2) := evalA i; let (bz1, bz2) := evalB i; let (cz1, cz2) := evalC i
      az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1) =
      computeCrossTermGeneral shape u1 u2 z1 z2 := by
  apply Array.toList_inj.mp
  rw [parallelRows_toList, computeCrossTermGeneral_toList]
  exact List.map_congr_left fun i _ => by rw [hA i, hB i, hC i]; rfl

private theorem parallelRows_randE_congr {F : Type} [FieldModel F]
    (shape : R1CSShape F) (u : F) (z : Array F) (evalA evalB evalC : Nat → F)
    (hA : ∀ i, evalA i = (shape.r1cs.a.getD i #[]).eval z)
    (hB : ∀ i, evalB i = (shape.r1cs.b.getD i #[]).eval z)
    (hC : ∀ i, evalC i = (shape.r1cs.c.getD i #[]).eval z) :
    parallelRows shape.numCons (fun i => evalA i * evalB i - u * evalC i) =
      Array.ofFn fun i : Fin shape.numCons =>
        (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z -
          u * (shape.r1cs.c.getD i.val #[]).eval z :=
  Array.ext (by simp) fun i hi1 _ => by
    rw [parallelRows_getElem _ _ hi1, Array.getElem_ofFn, hA i, hB i, hC i]

private theorem extract_vecAddScaled {F : Type} [FieldModel F]
    {a b : Array F} {n len : Nat} (ha : a.size = n) (hb : b.size = n) (hle : len ≤ n) (r : F) :
    (vecAddScaled a b r).extract 0 len = vecAddScaled (a.extract 0 len) (b.extract 0 len) r := by
  refine Array.ext (by simp [vecAddScaled_size, ha, hb, Nat.min_eq_left hle]) fun i hi1 _ => ?_
  have hil : i < len := by simpa [vecAddScaled_size, ha, hb, Nat.min_eq_left hle] using hi1
  have hin : i < n := lt_of_lt_of_le hil hle
  simp only [Array.getElem_extract, Nat.zero_add]
  rw [vecAddScaled_getElem, vecAddScaled_getElem,
    array_getD_eq_getElem _ _ _ (ha ▸ hin), array_getD_eq_getElem _ _ _ (hb ▸ hin),
    array_getD_eq_getElem _ _ _ (by simp [ha, Nat.min_eq_left hle, hil]),
    array_getD_eq_getElem _ _ _ (by simp [hb, Nat.min_eq_left hle, hil])]
  simp

private theorem generic_foldWitness_eq {F : Type} [FieldModel F]
    (W1 W2 : RelaxedR1CSWitness F) (T : Array F) (rT rho : F) :
    RelaxedNIFSCore.foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho
        E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
        rW := W1.rW + rho * W2.rW
        rE := W1.rE + rho * rT + (rho * rho) * W2.rE } := by
  unfold RelaxedNIFSCore.foldWitness; split_ifs <;> rfl

section WithCurve

variable {F Comm Jac CK StdInst RelInst G : Type}
  [FieldModel F] [TranscriptField F] [AddCommGroup G]
  [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]

/-- Transparent `abbrev` for `sampleRandomSatisfyingRelaxed` iff specification. -/
abbrev SampleRandomSatisfyingSpec (shape : R1CSShape F) (ck : CK) (rnd : RandomRelaxedSeed F)
    (res : RelInst × RelaxedR1CSWitness F) : Prop :=
  shape.isWellFormed = true ∧
  shape.minGenerators ≤ (C.ckGens ck).size ∧
  ((rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧ rnd.rW = 0 ∧ rnd.rE = 0 ∧ rnd.rT = 0) ∨
   (rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub)) ∧
  res =
    (if (rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 && rnd.rT == 0) ||
        (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
          rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0)) then
      (C.rnifsOps.defaultInst shape.numPub, RelaxedR1CSWitness.default shape)
    else
      let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
      let eRand := C.rnifsOps.computeRandE shape rnd.u zRand
      (C.rnifsOps.mkInst
         (C.commitBlindedAffine ck rnd.W rnd.rW)
         (C.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x,
       { W := rnd.W, E := eRand, rW := rnd.rW, rE := rnd.rE }))

/-- Transparent `abbrev` for `RelaxedNIFS.prove_complete` existential conclusion. -/
abbrev RNIFSProveCompleteSpec (prefix_ : String) (shape : R1CSShape F) (ck : CK) (tr : ByteTranscript)
    (U1 U2 : RelInst) (W1 W2 : RelaxedR1CSWitness F) (rT : F) : Prop :=
  ∃ (proof : RelaxedNIFSProof RelInst Comm)
    (uStar : RelInst) (wStar : RelaxedR1CSWitness F) (tr' : ByteTranscript),
    RelaxedNIFSCore.prove prefix_ C.rnifsOps shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
    RelaxedNIFSCore.verify prefix_ C.rnifsOps tr U1 proof = .ok (uStar, tr') ∧
    C.isSatRelaxed shape ck uStar wStar = true

private theorem generic_challenge_ne_zero (tr : ByteTranscript) (U1 U2 : RelInst) (commT : Comm) :
    (RelaxedNIFSCore.challenge C.rnifsOps tr U1 U2 commT).1 ≠ 0 := by
  unfold RelaxedNIFSCore.challenge; rw [C.rnifsOps_squeezeNonZero]
  exact C.squeezeNonZero_ne_zero _ "rnifs_rho"

private theorem jacAddScaled_spec (j : Jac) (P : Comm) (s : F)
    (hj : C.isOnJac j) (hP : C.ipaOps.affineIsOnCurve P = true) :
    let j' := if (s == 0) = true then j else C.ipaOps.jacAdd j (C.ipaOps.affineScalarMul P s)
    C.isOnJac j' ∧ C.toGJ j' = C.toGJ j + (FieldModel.toNat s) • C.toG P := by
  dsimp only; split_ifs with hs
  · have hs0 : s = 0 := by simpa [beq_iff_eq] using hs
    rw [hs0, FieldModel.toNat_zero, zero_smul, add_zero]; exact ⟨hj, rfl⟩
  · exact ⟨C.jacAdd_onCurve _ _ hj (C.affineScalarMul_onCurve P s hP),
      by rw [C.jacAdd_toG _ _ hj (C.affineScalarMul_onCurve P s hP), C.affineScalarMul_toG P s hP]⟩

private theorem generic_foldInstance_spec (U1 U2 : RelInst) (commT : Comm) (rho : F)
    (hW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hW2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true)
    (hE2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true)
    (hT : C.ipaOps.affineIsOnCurve commT = true) :
    let UStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho
    C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW UStar) = true ∧
    C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE UStar) = true ∧
    C.rnifsOps.instU UStar = C.rnifsOps.instU U1 + rho * C.rnifsOps.instU U2 ∧
    C.rnifsOps.instX UStar = vecAddScaled (C.rnifsOps.instX U1) (C.rnifsOps.instX U2) rho ∧
    C.toG (C.rnifsOps.instCommW UStar) =
      C.toG (C.rnifsOps.instCommW U1) + (FieldModel.toNat rho) • C.toG (C.rnifsOps.instCommW U2) ∧
    C.toG (C.rnifsOps.instCommE UStar) =
      C.toG (C.rnifsOps.instCommE U1) + (FieldModel.toNat rho) • C.toG commT +
        (FieldModel.toNat (rho * rho)) • C.toG (C.rnifsOps.instCommE U2) := by
  dsimp only [RelaxedNIFSCore.foldInstance]
  rw [C.rnifsOps_affineToJac, C.rnifsOps_jacAdd, C.rnifsOps_affineScalarMul,
      C.rnifsOps_batchToAffine, C.rnifsOps_affineInf,
      C.relCommW_mk, C.relCommE_mk, C.relU_mk, C.relX_mk]
  have ⟨hjW1, hjW2⟩ := jacAddScaled_spec (C := C) (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
    (C.rnifsOps.instCommW U2) rho (C.affineToJac_onCurve _ hW1) hW2
  have ⟨hjEb1, hjEb2⟩ := jacAddScaled_spec (C := C) (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
    commT rho (C.affineToJac_onCurve _ hE1) hT
  have ⟨hjE1, hjE2⟩ := jacAddScaled_spec (C := C) _ (C.rnifsOps.instCommE U2) (rho * rho) hjEb1 hE2
  rw [C.affineToJac_toG _ hW1] at hjW2
  rw [C.affineToJac_toG _ hE1] at hjEb2; rw [hjEb2] at hjE2
  rw [array_getD_eq_getElem _ 0 _ (by simp [C.batchToAffine_size]), C.batchToAffine_getElem _ 0 (by simp),
      array_getD_eq_getElem _ 1 _ (by simp [C.batchToAffine_size]), C.batchToAffine_getElem _ 1 (by simp)]
  exact ⟨C.jacToAffine_onCurve _ hjW1, C.jacToAffine_onCurve _ hjE1, rfl, rfl,
    (C.jacToAffine_toG _ hjW1).trans hjW2, (C.jacToAffine_toG _ hjE1).trans hjE2⟩

private theorem generic_verify_eq_ok_iff (prefix_ : String) (tr : ByteTranscript)
    (U1 : RelInst) (proof : RelaxedNIFSProof RelInst Comm) (res : RelInst × ByteTranscript) :
    RelaxedNIFSCore.verify prefix_ C.rnifsOps tr U1 proof = .ok res ↔
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW proof.U2) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE proof.U2) = true ∧
      C.ipaOps.affineIsOnCurve proof.commT = true ∧
      (C.rnifsOps.instX U1).size = (C.rnifsOps.instX proof.U2).size ∧
      res = (RelaxedNIFSCore.foldInstance C.rnifsOps U1 proof.U2 proof.commT
          (RelaxedNIFSCore.challenge C.rnifsOps tr U1 proof.U2 proof.commT).1,
        (RelaxedNIFSCore.challenge C.rnifsOps tr U1 proof.U2 proof.commT).2) := by
  have hne := generic_challenge_ne_zero (C := C) tr U1 proof.U2 proof.commT
  refine except_eq_ok_iff_of_triples (prog := RelaxedNIFSCore.verify prefix_ C.rnifsOps tr U1 proof)
    (Q := fun v => C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW proof.U2) = true ∧
      C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE proof.U2) = true ∧
      C.ipaOps.affineIsOnCurve proof.commT = true ∧
      (C.rnifsOps.instX U1).size = (C.rnifsOps.instX proof.U2).size ∧
      v = (RelaxedNIFSCore.foldInstance C.rnifsOps U1 proof.U2 proof.commT
          (RelaxedNIFSCore.challenge C.rnifsOps tr U1 proof.U2 proof.commT).1,
        (RelaxedNIFSCore.challenge C.rnifsOps tr U1 proof.U2 proof.commT).2)) ?_ ?_ res
  · unfold RelaxedNIFSCore.verify; rw [C.rnifsOps_affineIsOnCurve]; vcgen <;> simp_all
  · rintro _ ⟨h1, h2, h3, h4, h5, h6, rfl⟩
    unfold RelaxedNIFSCore.verify; rw [C.rnifsOps_affineIsOnCurve]; vcgen <;> simp_all

private theorem generic_sampleRandomSatisfyingRelaxed_eq_ok_iff (prefix_ : String)
    (shape : R1CSShape F) (ck : CK) (rnd : RandomRelaxedSeed F)
    (hRE_sz : ∀ z, (C.rnifsOps.computeRandE shape rnd.u z).size = shape.numCons)
    (res : RelInst × RelaxedR1CSWitness F) :
    RelaxedNIFSCore.sampleRandomSatisfyingRelaxed prefix_ C.rnifsOps shape ck rnd = .ok res ↔
      SampleRandomSatisfyingSpec (C := C) shape ck rnd res := by
  unfold RelaxedNIFSCore.sampleRandomSatisfyingRelaxed SampleRandomSatisfyingSpec
  rw [← C.ckGens_size ck]
  cases hwf : shape.isWellFormed
  · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind]
  · by_cases hle : shape.minGenerators ≤ (C.ckGens ck).size
    · have hgt : ¬ shape.minGenerators > (C.ckGens ck).size := by omega
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt, hle, true_and]
      set isEmptyZero := rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 && rnd.rT == 0
      set isSizedZero := rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
        rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0)
      cases hfast : (isEmptyZero || isSizedZero)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotEmpty : ¬ (rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧
            rnd.rW = 0 ∧ rnd.rE = 0 ∧ rnd.rT = 0) := by
          rintro ⟨h1, h2, h3, h4, h5, h6⟩; simp [isEmptyZero, h1, h2, h3, h4, h5, h6] at hfast
        by_cases hW : rnd.W.size = shape.numAux
        · by_cases hX : rnd.x.size = shape.numPub
          · simp only [hW, hX, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, and_self, or_true, true_and]
            have hcW : C.rnifsOps.commitBlindedAffineChecked ck rnd.W rnd.rW =
                .ok (C.commitBlindedAffine ck rnd.W rnd.rW) :=
              (C.commitBlindedAffineChecked_iff ..).mpr ⟨hW ▸ le_trans (Nat.le_max_left _ _) hle, rfl⟩
            have hcE : C.rnifsOps.commitBlindedAffineChecked ck
                (C.rnifsOps.computeRandE shape rnd.u (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x)) rnd.rE =
                .ok (C.commitBlindedAffine ck
                  (C.rnifsOps.computeRandE shape rnd.u (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x)) rnd.rE) :=
              (C.commitBlindedAffineChecked_iff ..).mpr
                ⟨(hRE_sz _).symm ▸ le_trans (Nat.le_max_right _ _) hle, rfl⟩
            have htask : (Task.spawn fun _ => C.rnifsOps.commitBlindedAffineChecked ck rnd.W rnd.rW).get =
                .ok (C.commitBlindedAffine ck rnd.W rnd.rW) := hcW
            simp only [hcE, htask, bind, Except.bind, pure, Except.pure, Except.ok.injEq, eq_comm]
          · have hXne : (rnd.x.size != shape.numPub) = true := by simp [hX]
            simp only [hW, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hXne, hnotEmpty,
              hX, and_false, or_self, false_and, iff_false]
            intro h; simp [throw, throwThe, MonadExceptOf.throw, except_error_bind] at h
        · have hWne : (rnd.W.size != shape.numAux) = true := by simp [hW]
          simp only [hWne, ↓reduceIte, hnotEmpty, hW, false_and, or_self, iff_false]
          intro h; simp [throw, throwThe, MonadExceptOf.throw, except_error_bind] at h
      · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq]
        have hdisj : (rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧ rnd.rW = 0 ∧
            rnd.rE = 0 ∧ rnd.rT = 0) ∨ (rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub) := by
          simp only [isEmptyZero, isSizedZero, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfast
          grind
        exact ⟨fun h => ⟨hdisj, h.symm⟩, fun h => h.2.symm⟩
    · have hgt : shape.minGenerators > (C.ckGens ck).size := by omega
      simp [hgt, hle, throw, throwThe, MonadExceptOf.throw, except_error_bind]

private theorem generic_sampleRandomSatisfyingRelaxed_complete (prefix_ : String)
    {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ (C.ckGens ck).size)
    (rnd : RandomRelaxedSeed F) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub)
    (hRE_eq : ∀ z, C.rnifsOps.computeRandE shape rnd.u z =
      Array.ofFn fun i : Fin shape.numCons =>
        (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z -
          rnd.u * (shape.r1cs.c.getD i.val #[]).eval z) :
    ∃ (uRand : RelInst) (wRand : RelaxedR1CSWitness F),
      RelaxedNIFSCore.sampleRandomSatisfyingRelaxed prefix_ C.rnifsOps shape ck rnd = .ok (uRand, wRand) ∧
      C.isSatRelaxed shape ck uRand wRand = true := by
  have hRE_sz : ∀ z, (C.rnifsOps.computeRandE shape rnd.u z).size = shape.numCons := fun z => by
    rw [hRE_eq z, Array.size_ofFn]
  by_cases hfast :
      ((rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 && rnd.rT == 0) ||
       (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 && rnd.rW == 0 &&
         rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0))) = true
  · refine ⟨C.rnifsOps.defaultInst shape.numPub, RelaxedR1CSWitness.default shape,
      (generic_sampleRandomSatisfyingRelaxed_eq_ok_iff prefix_ shape ck rnd hRE_sz _).mpr
        ⟨hwf, hck, Or.inr ⟨hW, hX⟩, by simp [hfast]⟩,
      (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr
        (CommitmentModel.SatRelaxedAt.default hPed shape hwf (by simpa [R1CSShape.minGenerators] using hck))⟩
  · let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
    let eRand := C.rnifsOps.computeRandE shape rnd.u zRand
    refine ⟨C.rnifsOps.mkInst (C.commitBlindedAffine ck rnd.W rnd.rW)
        (C.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x,
      { W := rnd.W, E := eRand, rW := rnd.rW, rE := rnd.rE },
      (generic_sampleRandomSatisfyingRelaxed_eq_ok_iff prefix_ shape ck rnd hRE_sz _).mpr
        ⟨hwf, hck, Or.inr ⟨hW, hX⟩, by simp [hfast, eRand, zRand]⟩, ?_⟩
    rw [CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed]
    refine ⟨by simpa [R1CSShape.minGenerators] using hck, le_refl _, le_refl _, hW, hRE_sz zRand, ?_,
      by simp [C.relCommW_mk], by simp [C.relCommE_mk]⟩
    rw [extract_zero_of_size_eq rnd.W hW, extract_zero_of_size_eq eRand (hRE_sz zRand), C.relU_mk, C.relX_mk]
    exact satRelaxedConstraints_of_randE shape hwf rnd.W rnd.u rnd.x eRand hW hX (hRE_sz zRand)
      fun i _ => by simp only [eRand, hRE_eq zRand, Array.getElem_ofFn]; rfl

private theorem generic_sampleRandomSatisfyingRelaxed_zero_complete (prefix_ : String)
    {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ (C.ckGens ck).size)
    (hRE_sz : ∀ z, (C.rnifsOps.computeRandE shape 0 z).size = shape.numCons) :
    RelaxedNIFSCore.sampleRandomSatisfyingRelaxed prefix_ C.rnifsOps shape ck RandomRelaxedSeed.zero =
      .ok (C.rnifsOps.defaultInst shape.numPub, RelaxedR1CSWitness.default shape) ∧
    C.isSatRelaxed shape ck (C.rnifsOps.defaultInst shape.numPub)
      (RelaxedR1CSWitness.default shape) = true :=
  ⟨(generic_sampleRandomSatisfyingRelaxed_eq_ok_iff prefix_ shape ck RandomRelaxedSeed.zero hRE_sz _).mpr
      ⟨hwf, hck, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [RandomRelaxedSeed.zero]⟩,
   (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr
      (CommitmentModel.SatRelaxedAt.default hPed shape hwf (by simpa [R1CSShape.minGenerators] using hck))⟩

private theorem generic_fold_preserves_commitments {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck)
    {U1 U2 : RelInst} {W1 W2 : RelaxedR1CSWitness F} {T : Array F} {commT : Comm} {rT rho : F}
    (hW : W1.W.size = W2.W.size) (hE1T : W1.E.size = T.size) (hE2T : T.size = W2.E.size)
    (hWle : W1.W.size ≤ (C.ckGens ck).size) (hEle : W1.E.size ≤ (C.ckGens ck).size)
    (hcW1 : C.rnifsOps.instCommW U1 = C.commitBlindedAffine ck W1.W W1.rW)
    (hcE1 : C.rnifsOps.instCommE U1 = C.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : C.rnifsOps.instCommW U2 = C.commitBlindedAffine ck W2.W W2.rW)
    (hcE2 : C.rnifsOps.instCommE U2 = C.commitBlindedAffine ck W2.E W2.rE)
    (hcT : commT = C.commitBlindedAffine ck T rT) :
    let UStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT rho
    let WStar := RelaxedNIFSCore.foldWitness W1 W2 T rT rho
    C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW UStar) = true ∧
    C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE UStar) = true ∧
    C.rnifsOps.instCommW UStar = C.commitBlindedAffine ck WStar.W WStar.rW ∧
    C.rnifsOps.instCommE UStar = C.commitBlindedAffine ck WStar.E WStar.rE := by
  have hspec := generic_foldInstance_spec U1 U2 commT rho
    (hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW hWle)
    (hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE hEle)
    (hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW ▸ hWle))
    (hcE2 ▸ hPed.commitBlindedAffine_isOnCurve W2.E W2.rE (hE2T ▸ hE1T ▸ hEle))
    (hcT ▸ hPed.commitBlindedAffine_isOnCurve T rT (hE1T ▸ hEle))
  have hE1Tsz : (vecAddScaled W1.E T rho).size = W2.E.size := by rw [vecAddScaled_size, hE1T, max_self, hE2T]
  refine ⟨hspec.1, hspec.2.1, ?_, ?_⟩ <;> rw [generic_foldWitness_eq] <;> dsimp only
  · refine C.toG_injective hspec.1 (hPed.commitBlindedAffine_isOnCurve _ _ (by simp [vecAddScaled_size, ← hW, hWle])) ?_
    rw [hspec.2.2.2.2.1, hcW1, hcW2, CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W1.rW W2.rW rho hW hWle]
  · refine C.toG_injective hspec.2.1 (hPed.commitBlindedAffine_isOnCurve _ _
        (by rw [vecAddScaled_size, hE1Tsz, max_self]; exact hE2T ▸ hE1T ▸ hEle)) ?_
    rw [hspec.2.2.2.2.2, hcE1, hcT, hcE2,
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed (W1.rE + rho * rT) W2.rE (rho * rho)
        hE1Tsz (hE1Tsz ▸ hE2T ▸ hE1T ▸ hEle),
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W1.rE rT rho hE1T hEle]

private theorem generic_prove_complete (prefix_ : String) {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (tr : ByteTranscript)
    (hCT_eq : ∀ u1 u2 z1 z2,
      C.rnifsOps.computeCrossTermFast shape u1 u2 z1 z2 = computeCrossTermGeneral shape u1 u2 z1 z2)
    {U1 U2 : RelInst} {W1 W2 : RelaxedR1CSWitness F}
    (h1 : C.isSatRelaxed shape ck U1 W1 = true)
    (h2 : C.isSatRelaxed shape ck U2 W2 = true) (rT : F := 0) :
    RNIFSProveCompleteSpec (C := C) prefix_ shape ck tr U1 U2 W1 W2 rT := by
  obtain ⟨hck, _, _, hW1, hE1, hsatC1, hcW1, hcE1⟩ := (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp h1
  obtain ⟨_, _, _, hW2, hE2, hsatC2, hcW2, hcE2⟩ := (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp h2
  rw [extract_zero_of_size_eq W1.W hW1, extract_zero_of_size_eq W1.E hE1] at hsatC1
  rw [extract_zero_of_size_eq W2.W hW2, extract_zero_of_size_eq W2.E hE2] at hsatC2
  have ⟨hwf, _, _, hX1, _⟩ := hsatC1; have ⟨_, _, _, hX2, _⟩ := hsatC2
  have hmin : shape.minGenerators ≤ (C.ckGens ck).size := by simpa [R1CSShape.minGenerators] using hck
  have hAuxLe : shape.numAux ≤ (C.ckGens ck).size := le_trans (Nat.le_max_left _ _) hmin
  have hConsLe : shape.numCons ≤ (C.ckGens ck).size := le_trans (Nat.le_max_right _ _) hmin
  let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
  let z2 := R1CSShape.assembleRelaxed W2.W (C.rnifsOps.instU U2) (C.rnifsOps.instX U2)
  let T := computeCrossTermGeneral shape (C.rnifsOps.instU U1) (C.rnifsOps.instU U2) z1 z2
  let commT := C.commitBlindedAffine ck T rT
  let ch := RelaxedNIFSCore.challenge C.rnifsOps tr U1 U2 commT
  let uStar := RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT ch.1
  let wStar := RelaxedNIFSCore.foldWitness W1 W2 T rT ch.1
  have hTsz : T.size = shape.numCons := computeCrossTermGeneral_size ..
  have honW1 := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAuxLe)
  have honE1 := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hConsLe)
  have honW2 := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAuxLe)
  have honE2 := hcE2 ▸ hPed.commitBlindedAffine_isOnCurve W2.E W2.rE (hE2 ▸ hConsLe)
  have honT := hPed.commitBlindedAffine_isOnCurve T rT (hTsz ▸ hConsLe)
  refine ⟨⟨U2, commT⟩, uStar, wStar, ch.2, ?_,
    (generic_verify_eq_ok_iff ..).mpr ⟨honW1, honE1, honW2, honE2, honT, hX1.trans hX2.symm, rfl⟩, ?_⟩
  · unfold RelaxedNIFSCore.prove; rw [← C.ckGens_size ck]
    have hgt : ¬ shape.minGenerators > (C.ckGens ck).size := by omega
    have hW1b : (W1.W.size != shape.numAux) = false := by simp [hW1]
    have hE1b : (W1.E.size != shape.numCons) = false := by simp [hE1]
    have hW2b : (W2.W.size != shape.numAux) = false := by simp [hW2]
    have hE2b : (W2.E.size != shape.numCons) = false := by simp [hE2]
    have hX1b : ((C.rnifsOps.instX U1).size != shape.numPub) = false := by simp [hX1]
    have hX2b : ((C.rnifsOps.instX U2).size != shape.numPub) = false := by simp [hX2]
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt,
      hW1b, hE1b, hW2b, hE2b, hX1b, hX2b]
    split
    · rename_i hzero
      have hTzero : T = Array.replicate shape.numCons 0 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hzero
        have allZero : ∀ (W : Array F) (u : F) (X : Array F),
            W.all (· == 0) = true → u = 0 → X.all (· == 0) = true →
            ∀ j (hj : j < (R1CSShape.assembleRelaxed W u X).size),
              (R1CSShape.assembleRelaxed W u X)[j] = 0 := by
          intro W u X hW0 hu0 hX0 j hj
          have hWz := (array_all_beq_zero_iff W).mp hW0
          have hXz := (array_all_beq_zero_iff X).mp hX0
          unfold R1CSShape.assembleRelaxed at hj ⊢
          rw [Array.getElem_append]; split
          · rw [Array.getElem_push]; split <;> [exact hWz j ‹_›; exact hu0]
          · exact hXz _ (by simp only [Array.size_append] at hj; omega)
        rcases hzero with ⟨⟨hu0, hx0⟩, hw0⟩ | ⟨⟨hu0, hx0⟩, hw0⟩
        · dsimp only [T]; rw [hu0]; exact computeCrossTermGeneral_zero_left shape _ (allZero _ _ _ hw0 hu0 hx0) z2
        · dsimp only [T]; rw [hu0]; exact computeCrossTermGeneral_zero_right shape _ z1 (allZero _ _ _ hw0 hu0 hx0)
      have hcommT_eq : (if (rT == 0) = true then C.rnifsOps.affineInf
          else C.rnifsOps.jacToAffine (C.rnifsOps.affineScalarMul (C.rnifsOps.ckH ck) rT)) = commT := by
        dsimp only [commT]
        rw [hTzero, C.rnifsOps_affineInf, C.rnifsOps_jacToAffine, C.rnifsOps_affineScalarMul, C.rnifsOps_ckH]
        exact CommitmentModel.commitBlindedAffine_all_zero_ite hPed (v := Array.replicate shape.numCons 0)
          rT (by simpa using hConsLe) (by rw [array_all_beq_zero_iff]; simp)
      simp only [bind, Except.bind, pure, Except.pure, hcommT_eq, ← hTzero]; rfl
    · have hcT : C.rnifsOps.commitBlindedAffineChecked ck T rT = .ok commT :=
        (C.commitBlindedAffineChecked_iff ck T rT commT).mpr ⟨hTsz ▸ hConsLe, rfl⟩
      simp only [hCT_eq]; change Except.bind (C.rnifsOps.commitBlindedAffineChecked ck T rT) _ = _
      rw [hcT]; rfl
  · have hfc := generic_fold_preserves_commitments hPed (U1 := U1) (U2 := U2) (T := T)
      (commT := commT) (rT := rT) (rho := ch.1)
      (hW1.trans hW2.symm) (hE1.trans hTsz.symm) (hTsz.trans hE2.symm)
      (hW1 ▸ hAuxLe) (hE1 ▸ hConsLe) hcW1 hcE1 hcW2 hcE2 rfl
    have hfs := generic_foldInstance_spec U1 U2 commT ch.1 honW1 honE1 honW2 honE2 honT
    have hfw := generic_foldWitness_eq W1 W2 T rT ch.1
    have hWStarSz : wStar.W.size = shape.numAux := by
      dsimp only [wStar]; rw [hfw]; simp [vecAddScaled_size, hW1, hW2]
    have hEStarSz : wStar.E.size = shape.numCons := by
      dsimp only [wStar]; rw [hfw]; simp [vecAddScaled_size, hE1, hTsz, hE2]
    rw [CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed]
    refine ⟨hck, le_refl _, le_refl _, hWStarSz, hEStarSz, ?_, hfc.2.2.1, hfc.2.2.2⟩
    rw [extract_zero_of_size_eq wStar.W hWStarSz, extract_zero_of_size_eq wStar.E hEStarSz,
      hfs.2.2.1, hfs.2.2.2.1]
    dsimp only [wStar]; rw [hfw]; exact satRelaxedConstraints_fold_relaxed shape hsatC1 hsatC2 ch.1

omit [TranscriptField F] in
private theorem extract_crossTerm_of_getD (shape : R1CSShape F) (u1 u2 : F) (z1 z2 T : Array F)
    {eLen : Nat} (hT : T.size = eLen) (hConsLe : shape.numCons ≤ eLen)
    (hCT_at : ∀ i < shape.numCons, (T.extract 0 shape.numCons).getD i 0 = shape.CrossTermAt u1 u2 z1 z2 i) :
    T.extract 0 shape.numCons = computeCrossTermGeneral shape u1 u2 z1 z2 := by
  refine Array.ext (by simp [hT, hConsLe]) fun i hi1 hi2 => ?_
  rw [computeCrossTermGeneral_getElem _ _ _ _ _ hi2, ← array_getD_eq_getElem _ i 0 hi1]
  exact hCT_at i (by simpa using hi2)

/-- **Unified `(wLen, eLen)`-parameterized 3-challenge Vandermonde extraction (`D87`)**. -/
private noncomputable def generic_extract_of_three_challenges_at
    {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F) (wLen eLen : Nat)
    {U1 U2 : RelInst} {commT : Comm}
    (hpW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hpE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hpW2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true)
    (hpE2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true)
    (hpT : C.ipaOps.affineIsOnCurve commT = true)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub) (hX2 : (C.rnifsOps.instX U2).size = shape.numPub)
    {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness F}
    (hsat0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r0) WStar0)
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r1) WStar1)
    (hsat2 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r2) WStar2) :
    { res : RelaxedR1CSWitness F × RelaxedR1CSWitness F × Array F × F //
      CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 res.1 ∧
      CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U2 res.2.1 ∧
      res.2.2.1.size = eLen ∧
      res.2.2.1.extract 0 shape.numCons = computeCrossTermGeneral shape
        (C.rnifsOps.instU U1) (C.rnifsOps.instU U2)
        (R1CSShape.assembleRelaxed (res.1.W.extract 0 shape.numAux) (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
        (R1CSShape.assembleRelaxed (res.2.1.W.extract 0 shape.numAux) (C.rnifsOps.instU U2) (C.rnifsOps.instX U2)) ∧
      commT = C.commitBlindedAffine ck res.2.2.1 res.2.2.2 } ⊕
    { col : Array F × F × Array F × F //
      col.1.size = col.2.2.1.size ∧ col.1.size ≤ (C.ckGens ck).size ∧
      (col.1, col.2.1) ≠ (col.2.2.1, col.2.2.2) ∧
      C.commitBlindedAffine ck col.1 col.2.1 = C.commitBlindedAffine ck col.2.2.1 col.2.2.2 } := by
  classical
  obtain ⟨hck, hAuxLe, hConsLe, hW0sz, hE0sz, hsatC0, hcW0, hcE0⟩ := hsat0
  obtain ⟨_, _, _, hW1sz, hE1sz, hsatC1, hcW1, hcE1⟩ := hsat1
  obtain ⟨_, _, _, hW2sz, hE2sz, hsatC2, hcW2, hcE2⟩ := hsat2
  have hwLe : wLen ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hck
  have heLe : eLen ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hck
  have hf0 := generic_foldInstance_spec U1 U2 commT r0 hpW1 hpE1 hpW2 hpE2 hpT
  have hf1 := generic_foldInstance_spec U1 U2 commT r1 hpW1 hpE1 hpW2 hpE2 hpT
  have hf2 := generic_foldInstance_spec U1 U2 commT r2 hpW1 hpE1 hpW2 hpE2 hpT
  let gen : Nat → G := fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)
  let H : G := C.toG (C.ckH ck)
  let W1W := (extractVec2 wLen r0 r1 WStar0.W WStar1.W).1
  let W2W := (extractVec2 wLen r0 r1 WStar0.W WStar1.W).2
  let rW1 := (vdm2Coeff r0 r1 WStar0.rW WStar1.rW).1
  let rW2 := (vdm2Coeff r0 r1 WStar0.rW WStar1.rW).2
  have hW1sz' : W1W.size = wLen := extractVec2_fst_size ..; have hW2sz' : W2W.size = wLen := extractVec2_snd_size ..
  have ⟨hGW1, hGW2⟩ := pedersen_extract_two_challenges_rnifs hPed.order_dvd gen H
    (C.toG (C.rnifsOps.instCommW U1)) (C.toG (C.rnifsOps.instCommW U2)) h01 (s0 := WStar0.rW) (s1 := WStar1.rW) hW0sz hW1sz
    (by rw [← hf0.2.2.2.2.1, hcW0, hPed.commitBlindedAffine_toG _ _ (hW0sz ▸ hwLe), hW0sz])
    (by rw [← hf1.2.2.2.2.1, hcW1, hPed.commitBlindedAffine_toG _ _ (hW1sz ▸ hwLe), hW1sz])
  have mkComm : ∀ {P : Comm} {v : Array F} {r : F} {len : Nat},
      C.ipaOps.affineIsOnCurve P = true → v.size = len → len ≤ (C.ckGens ck).size →
      C.toG P = (∑ i ∈ Finset.range len, (FieldModel.toNat (v.getD i 0)) • gen i) + (FieldModel.toNat r) • H →
      P = C.commitBlindedAffine ck v r := fun {P v r len} hP hv hle hG =>
    C.toG_injective hP (hPed.commitBlindedAffine_isOnCurve v r (hv ▸ hle))
      (by rw [hPed.commitBlindedAffine_toG v r (hv ▸ hle), hv]; exact hG)
  have hCommW1 := mkComm hpW1 hW1sz' hwLe hGW1; have hCommW2 := mkComm hpW2 hW2sz' hwLe hGW2
  let W2pred := vecAddScaled W1W W2W r2; let rW2pred := rW1 + r2 * rW2
  have hW2predSz : W2pred.size = wLen := by simp [W2pred, vecAddScaled_size, hW1sz', hW2sz']
  have hW2predComm : C.commitBlindedAffine ck W2pred rW2pred = C.commitBlindedAffine ck WStar2.W WStar2.rW := by
    refine C.toG_injective (hPed.commitBlindedAffine_isOnCurve _ _ (hW2predSz ▸ hwLe))
      (hPed.commitBlindedAffine_isOnCurve _ _ (hW2sz ▸ hwLe)) ?_
    rw [CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed rW1 rW2 r2
      (hW1sz'.trans hW2sz'.symm) (hW1sz' ▸ hwLe), ← hCommW1, ← hCommW2, ← hf2.2.2.2.2.1, hcW2]
  by_cases hW2eq : (W2pred, rW2pred) = (WStar2.W, WStar2.rW)
  · have hW2vec : W2pred = WStar2.W := congrArg Prod.fst hW2eq
    let E1 := (extractVec3 eLen r0 r1 r2 WStar0.E WStar1.E WStar2.E).1
    let T := (extractVec3 eLen r0 r1 r2 WStar0.E WStar1.E WStar2.E).2.1
    let E2 := (extractVec3 eLen r0 r1 r2 WStar0.E WStar1.E WStar2.E).2.2
    let rE1 := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).1
    let rT := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).2.1
    let rE2 := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).2.2
    have hE1sz' : E1.size = eLen := extractVec3_fst_size ..
    have hTsz' : T.size = eLen := extractVec3_snd_size ..
    have hE2sz' : E2.size = eLen := extractVec3_thd_size ..
    have ⟨hGE1, hGT, hGE2⟩ := pedersen_extract_three_challenges_rnifs hPed.order_dvd gen H
      (C.toG (C.rnifsOps.instCommE U1)) (C.toG commT) (C.toG (C.rnifsOps.instCommE U2))
      h01 h02 h12 (s0 := WStar0.rE) (s1 := WStar1.rE) (s2 := WStar2.rE) hE0sz hE1sz hE2sz
      (by rw [← hf0.2.2.2.2.2, hcE0, hPed.commitBlindedAffine_toG _ _ (hE0sz ▸ heLe), hE0sz])
      (by rw [← hf1.2.2.2.2.2, hcE1, hPed.commitBlindedAffine_toG _ _ (hE1sz ▸ heLe), hE1sz])
      (by rw [← hf2.2.2.2.2.2, hcE2, hPed.commitBlindedAffine_toG _ _ (hE2sz ▸ heLe), hE2sz])
    have hEev : ∀ (r : F) (Estar : Array F),
        vecAddScaled (vecAddScaled E1 T r) E2 (r * r) = Estar →
        Estar.extract 0 shape.numCons =
          vecAddScaled (vecAddScaled (E1.extract 0 shape.numCons) (T.extract 0 shape.numCons) r)
            (E2.extract 0 shape.numCons) (r * r) := fun r _ hev => by
      have hsz1 : (vecAddScaled E1 T r).size = eLen := by simp [vecAddScaled_size, hE1sz', hTsz']
      rw [← hev, extract_vecAddScaled hsz1 hE2sz' hConsLe (r * r), extract_vecAddScaled hE1sz' hTsz' hConsLe r]
    rw [hf0.2.2.1, hf0.2.2.2.1, ← extractVec2_eval0 h01 hW0sz, extract_vecAddScaled hW1sz' hW2sz' hAuxLe r0,
      hEev r0 WStar0.E (extractVec3_eval0 h01 h02 h12 hE0sz)] at hsatC0
    rw [hf1.2.2.1, hf1.2.2.2.1, ← extractVec2_eval1 h01 hW1sz, extract_vecAddScaled hW1sz' hW2sz' hAuxLe r1,
      hEev r1 WStar1.E (extractVec3_eval1 h01 h02 h12 hE1sz)] at hsatC1
    rw [hf2.2.2.1, hf2.2.2.2.1, ← hW2vec, extract_vecAddScaled hW1sz' hW2sz' hAuxLe r2,
      hEev r2 WStar2.E (extractVec3_eval2 h01 h02 h12 hE2sz)] at hsatC2
    have ⟨hC1, hC2, hCT_at⟩ := satRelaxedConstraints_extract_three_challenges shape h01 h02 h12
      (by simp [hW1sz', hAuxLe]) (by simp [hW2sz', hAuxLe])
      (by simp [hE1sz', hConsLe]) (by simp [hE2sz', hConsLe]) (by simp [hTsz', hConsLe])
      hX1 hX2 hsatC0 hsatC1 hsatC2
    exact .inl ⟨({ W := W1W, E := E1, rW := rW1, rE := rE1 },
        { W := W2W, E := E2, rW := rW2, rE := rE2 }, T, rT),
      ⟨hck, hAuxLe, hConsLe, hW1sz', hE1sz', hC1, hCommW1, mkComm hpE1 hE1sz' heLe hGE1⟩,
      ⟨hck, hAuxLe, hConsLe, hW2sz', hE2sz', hC2, hCommW2, mkComm hpE2 hE2sz' heLe hGE2⟩,
      hTsz', extract_crossTerm_of_getD shape _ _ _ _ T hTsz' hConsLe hCT_at,
      mkComm hpT hTsz' heLe hGT⟩
  · exact .inr ⟨(W2pred, rW2pred, WStar2.W, WStar2.rW),
      hW2predSz.trans hW2sz.symm, hW2predSz ▸ hwLe, hW2eq, hW2predComm⟩

/-- **Unified `(wLen, eLen)`-parameterized fixed-witness 3-challenge extraction (`D87`)**. -/
private theorem generic_extract_of_three_challenges_at_folded
    {ck : CK} (hPed : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F) (wLen eLen : Nat)
    {U1 U2 : RelInst} {W1 W2 : RelaxedR1CSWitness F} {T : Array F} {commT : Comm} {rT r0 r1 r2 : F}
    (hpW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hpE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hpW2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U2) = true)
    (hpE2 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U2) = true)
    (hpT : C.ipaOps.affineIsOnCurve commT = true)
    (hW1 : W1.W.size = wLen) (hW2 : W2.W.size = wLen)
    (hE1 : W1.E.size = eLen) (hT : T.size = eLen) (hE2 : W2.E.size = eLen)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub) (hX2 : (C.rnifsOps.instX U2).size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r0) (RelaxedNIFSCore.foldWitness W1 W2 T rT r0))
    (hsat1 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r1) (RelaxedNIFSCore.foldWitness W1 W2 T rT r1))
    (hsat2 : CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck
      (RelaxedNIFSCore.foldInstance C.rnifsOps U1 U2 commT r2) (RelaxedNIFSCore.foldWitness W1 W2 T rT r2)) :
    CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
    CommitmentModel.SatRelaxedAt (C := C) wLen eLen shape ck U2 W2 ∧
    T.extract 0 shape.numCons = computeCrossTermGeneral shape
      (C.rnifsOps.instU U1) (C.rnifsOps.instU U2)
      (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
      (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) (C.rnifsOps.instU U2) (C.rnifsOps.instX U2)) ∧
    commT = C.commitBlindedAffine ck T rT := by
  obtain ⟨hck, hAuxLe, hConsLe, _, _, hsatC0, hcW0, hcE0⟩ := hsat0
  obtain ⟨_, _, _, _, _, hsatC1, hcW1, hcE1⟩ := hsat1
  obtain ⟨_, _, _, _, _, hsatC2, hcW2, hcE2⟩ := hsat2
  have hwLe : wLen ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hck
  have heLe : eLen ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hck
  have hf0 := generic_foldInstance_spec U1 U2 commT r0 hpW1 hpE1 hpW2 hpE2 hpT
  have hf1 := generic_foldInstance_spec U1 U2 commT r1 hpW1 hpE1 hpW2 hpE2 hpT
  have hf2 := generic_foldInstance_spec U1 U2 commT r2 hpW1 hpE1 hpW2 hpE2 hpT
  rw [generic_foldWitness_eq] at hsatC0 hcW0 hcE0 hsatC1 hcW1 hcE1 hsatC2 hcW2 hcE2
  dsimp only at hsatC0 hcW0 hcE0 hsatC1 hcW1 hcE1 hsatC2 hcW2 hcE2
  have ⟨hGW1, hGW2⟩ : C.toG (C.rnifsOps.instCommW U1) = C.toG (C.commitBlindedAffine ck W1.W W1.rW) ∧
      C.toG (C.rnifsOps.instCommW U2) = C.toG (C.commitBlindedAffine ck W2.W W2.rW) :=
    pedersen_extract_two_challenges hPed.order_dvd h01
      (by rw [← hf0.2.2.2.2.1, hcW0, CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W1.rW W2.rW r0 (hW1.trans hW2.symm) (hW1 ▸ hwLe)])
      (by rw [← hf1.2.2.2.2.1, hcW1, CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W1.rW W2.rW r1 (hW1.trans hW2.symm) (hW1 ▸ hwLe)])
  have hEg : ∀ (r : F),
      C.toG (C.commitBlindedAffine ck (vecAddScaled (vecAddScaled W1.E T r) W2.E (r * r)) (W1.rE + r * rT + (r * r) * W2.rE)) =
      C.toG (C.commitBlindedAffine ck W1.E W1.rE) + (FieldModel.toNat r) • C.toG (C.commitBlindedAffine ck T rT) +
      (FieldModel.toNat (r * r)) • C.toG (C.commitBlindedAffine ck W2.E W2.rE) := fun r => by
    have hsz : (vecAddScaled W1.E T r).size = W2.E.size := by simp [vecAddScaled_size, hE1, hT, hE2]
    rw [CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed (W1.rE + r * rT) W2.rE (r * r) hsz (hsz ▸ hE2 ▸ heLe),
      CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed W1.rE rT r (hE1.trans hT.symm) (hE1 ▸ heLe)]
  have ⟨hGE1, hGT, hGE2⟩ : C.toG (C.rnifsOps.instCommE U1) = C.toG (C.commitBlindedAffine ck W1.E W1.rE) ∧
      C.toG commT = C.toG (C.commitBlindedAffine ck T rT) ∧
      C.toG (C.rnifsOps.instCommE U2) = C.toG (C.commitBlindedAffine ck W2.E W2.rE) :=
    pedersen_extract_three_challenges_quad hPed.order_dvd h01 h02 h12
      (by rw [← hf0.2.2.2.2.2, hcE0]; exact hEg r0)
      (by rw [← hf1.2.2.2.2.2, hcE1]; exact hEg r1)
      (by rw [← hf2.2.2.2.2.2, hcE2]; exact hEg r2)
  have hE1T : ∀ r, (vecAddScaled W1.E T r).size = eLen := fun r => by simp [vecAddScaled_size, hE1, hT]
  rw [hf0.2.2.1, hf0.2.2.2.1, extract_vecAddScaled hW1 hW2 hAuxLe r0,
    extract_vecAddScaled (hE1T r0) hE2 hConsLe (r0 * r0), extract_vecAddScaled hE1 hT hConsLe r0] at hsatC0
  rw [hf1.2.2.1, hf1.2.2.2.1, extract_vecAddScaled hW1 hW2 hAuxLe r1,
    extract_vecAddScaled (hE1T r1) hE2 hConsLe (r1 * r1), extract_vecAddScaled hE1 hT hConsLe r1] at hsatC1
  rw [hf2.2.2.1, hf2.2.2.2.1, extract_vecAddScaled hW1 hW2 hAuxLe r2,
    extract_vecAddScaled (hE1T r2) hE2 hConsLe (r2 * r2), extract_vecAddScaled hE1 hT hConsLe r2] at hsatC2
  have ⟨hC1, hC2, hCT_at⟩ := satRelaxedConstraints_extract_three_challenges shape h01 h02 h12
    (by simp [hW1, hAuxLe]) (by simp [hW2, hAuxLe])
    (by simp [hE1, hConsLe]) (by simp [hE2, hConsLe]) (by simp [hT, hConsLe])
    hX1 hX2 hsatC0 hsatC1 hsatC2
  exact ⟨⟨hck, hAuxLe, hConsLe, hW1, hE1, hC1,
      C.toG_injective hpW1 (hPed.commitBlindedAffine_isOnCurve _ _ (hW1 ▸ hwLe)) hGW1,
      C.toG_injective hpE1 (hPed.commitBlindedAffine_isOnCurve _ _ (hE1 ▸ heLe)) hGE1⟩,
    ⟨hck, hAuxLe, hConsLe, hW2, hE2, hC2,
      C.toG_injective hpW2 (hPed.commitBlindedAffine_isOnCurve _ _ (hW2 ▸ hwLe)) hGW2,
      C.toG_injective hpE2 (hPed.commitBlindedAffine_isOnCurve _ _ (hE2 ▸ heLe)) hGE2⟩,
    extract_crossTerm_of_getD shape _ _ _ _ T hT hConsLe hCT_at,
    C.toG_injective hpT (hPed.commitBlindedAffine_isOnCurve _ _ (hT ▸ heLe)) hGT⟩

end WithCurve

end GenericRelaxedNIFS

/-! ## Section 4: Pallas-Committed General `RelaxedNIFS` (`VestaFp`, `Lurk.Pallas`) -/

namespace Pallas

private theorem evalRowDualVesta_or_zero (m : Array (Row VestaFp)) (z1 z2 : Array VestaFp) (i : Nat) :
    (if ha : i < m.size then evalRowDualVestaLoop m[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
      else (VestaFp.zero, VestaFp.zero)) = ((m.getD i #[]).eval z1, (m.getD i #[]).eval z2) := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, array_getD_eq_getElem _ _ _ h, evalRowDualVestaLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, array_getD_eq_default _ _ _ (Nat.le_of_not_lt h)]
    exact Prod.ext (by rw [Row.eval_eq_list]; rfl) (by rw [Row.eval_eq_list]; rfl)

private theorem evalRowVesta_or_zero (m : Array (Row VestaFp)) (z : Array VestaFp) (i : Nat) :
    (if ha : i < m.size then evalRowVestaLoop m[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
      (m.getD i #[]).eval z := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, array_getD_eq_getElem _ _ _ h, evalRowVestaLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, array_getD_eq_default _ _ _ (Nat.le_of_not_lt h)]
    exact (by rw [Row.eval_eq_list]; rfl : Row.eval (#[] : Row VestaFp) z = 0).symm

/-- `Pallas.computeCrossTermGeneralFast` agrees identically with `computeCrossTermGeneral`. -/
theorem computeCrossTermGeneralFast_eq (shape : R1CSShape VestaFp) (u1 u2 : VestaFp) (z1 z2 : Array VestaFp) :
    computeCrossTermGeneralFast shape u1 u2 z1 z2 = computeCrossTermGeneral shape u1 u2 z1 z2 :=
  parallelRows_crossTerm_congr shape u1 u2 z1 z2 _ _ _
    (evalRowDualVesta_or_zero shape.r1cs.a z1 z2) (evalRowDualVesta_or_zero shape.r1cs.b z1 z2)
    (evalRowDualVesta_or_zero shape.r1cs.c z1 z2)

theorem computeCrossTermGeneralFast_toList (shape : R1CSShape VestaFp) (u1 u2 : VestaFp) (z1 z2 : Array VestaFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).toList = (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 u2 z1 z2) := by
  rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_toList]

@[simp] theorem computeCrossTermGeneralFast_size (shape : R1CSShape VestaFp) (u1 u2 : VestaFp) (z1 z2 : Array VestaFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).size = shape.numCons := by rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_size]

theorem computeCrossTermGeneralFast_getElem (shape : R1CSShape VestaFp) (u1 u2 : VestaFp) (z1 z2 : Array VestaFp)
    {i : Nat} (hi : i < (computeCrossTermGeneralFast shape u1 u2 z1 z2).size) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2)[i] = shape.CrossTermAt u1 u2 z1 z2 i := by
  simp only [computeCrossTermGeneralFast_eq]; exact computeCrossTermGeneral_getElem ..

theorem computeRandE_eq (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp) :
    computeRandE shape u z = Array.ofFn fun i : Fin shape.numCons =>
      (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z - u * (shape.r1cs.c.getD i.val #[]).eval z :=
  parallelRows_randE_congr shape u z _ _ _
    (evalRowVesta_or_zero shape.r1cs.a z) (evalRowVesta_or_zero shape.r1cs.b z) (evalRowVesta_or_zero shape.r1cs.c z)

theorem computeRandE_toList (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp) :
    (computeRandE shape u z).toList = (List.range' 0 shape.numCons).map (shape.RandEAt u z) := by
  rw [computeRandE_eq, Array.toList_ofFn]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]; rfl

@[simp] theorem computeRandE_size (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp) :
    (computeRandE shape u z).size = shape.numCons := by rw [computeRandE_eq, Array.size_ofFn]

theorem computeRandE_getElem (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp)
    {i : Nat} (hi : i < (computeRandE shape u z).size) : (computeRandE shape u z)[i] = shape.RandEAt u z i := by
  simp only [computeRandE_eq, Array.getElem_ofFn]; rfl

abbrev SampleCompleteProp (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams) (rnd : RandomRelaxedSeed VestaFp) : Prop :=
  ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness VestaFp),
    sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧ isSatRelaxed shape ck uRand wRand = true

theorem sampleRandomSatisfyingRelaxed_eq_ok_iff (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (rnd : RandomRelaxedSeed VestaFp) (res : RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) :
    sampleRandomSatisfyingRelaxed shape ck rnd = .ok res ↔
      SampleRandomSatisfyingSpec (C := instLawfulCommitmentCurvePallas) shape ck rnd res :=
  generic_sampleRandomSatisfyingRelaxed_eq_ok_iff (C := instLawfulCommitmentCurvePallas) "Pallas" shape ck rnd (fun z => computeRandE_size shape rnd.u z) res

theorem sampleRandomSatisfyingRelaxed_complete {ck : Lurk.Pallas.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape VestaFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed VestaFp) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    SampleCompleteProp shape ck rnd :=
  generic_sampleRandomSatisfyingRelaxed_complete "Pallas" hPed shape hwf hck rnd hW hX (fun z => computeRandE_eq shape rnd.u z)

theorem sampleRandomSatisfyingRelaxed_zero_complete {ck : Lurk.Pallas.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape VestaFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    sampleRandomSatisfyingRelaxed shape ck RandomRelaxedSeed.zero =
      .ok (RelaxedR1CSInstance.default shape.numPub, RelaxedR1CSWitness.default shape) ∧
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub) (RelaxedR1CSWitness.default shape) = true :=
  generic_sampleRandomSatisfyingRelaxed_zero_complete "Pallas" hPed shape hwf hck (fun z => computeRandE_size shape 0 z)

theorem sampleRandomSatisfyingRelaxed_complete_of_generators (ck : Lurk.Pallas.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true) (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed VestaFp) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    SampleCompleteProp shape ck rnd :=
  sampleRandomSatisfyingRelaxed_complete (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape hwf hck rnd hW hX

theorem sampleRandomSatisfyingRelaxed_complete_of_valid (ck : Lurk.Pallas.GeneratorParams)
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed VestaFp) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    SampleCompleteProp shape ck rnd :=
  sampleRandomSatisfyingRelaxed_complete (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape hwf hck rnd hW hX

def PedersenCollision (ck : Lurk.Pallas.GeneratorParams) : Prop :=
  ∃ (v1 : Array VestaFp) (r1 : VestaFp) (v2 : Array VestaFp) (r2 : VestaFp),
    v1.size = v2.size ∧ v1.size ≤ ck.gens.size ∧ (v1, r1) ≠ (v2, r2) ∧
    Lurk.Pallas.commitBlindedAffine ck v1 r1 = Lurk.Pallas.commitBlindedAffine ck v2 r2

namespace RelaxedNIFS

theorem challenge_ne_zero (tr : ByteTranscript) (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine) :
    (challenge tr U1 U2 commT).1 ≠ 0 := generic_challenge_ne_zero (C := instLawfulCommitmentCurvePallas) tr U1 U2 commT

theorem foldWitness_eq (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT rho : VestaFp) :
    foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho, E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho),
        rW := W1.rW + rho * W2.rW, rE := W1.rE + rho * rT + (rho * rho) * W2.rE } := generic_foldWitness_eq W1 W2 T rT rho

theorem foldInstance_spec (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine) (rho : VestaFp)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : U2.commW.isOnCurve = true) (hE2 : U2.commE.isOnCurve = true) (hT : commT.isOnCurve = true) :
    let UStar := foldInstance U1 U2 commT rho
    UStar.commW.isOnCurve = true ∧ UStar.commE.isOnCurve = true ∧
    UStar.u = U1.u + rho * U2.u ∧ UStar.x = vecAddScaled U1.x U2.x rho ∧
    toMathlib UStar.commW = toMathlib U1.commW + rho.toNat • toMathlib U2.commW ∧
    toMathlib UStar.commE = toMathlib U1.commE + rho.toNat • toMathlib commT + (rho * rho).toNat • toMathlib U2.commE :=
  generic_foldInstance_spec (C := instLawfulCommitmentCurvePallas) U1 U2 commT rho hW1 hE1 hW2 hE2 hT

theorem verify_eq_ok_iff (tr : ByteTranscript) (U1 : RelaxedR1CSInstance)
    (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine) (res : RelaxedR1CSInstance × ByteTranscript) :
    verify tr U1 proof = .ok res ↔
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ proof.U2.commW.isOnCurve = true ∧
      proof.U2.commE.isOnCurve = true ∧ proof.commT.isOnCurve = true ∧ U1.x.size = proof.U2.x.size ∧
      res = (foldInstance U1 proof.U2 proof.commT (challenge tr U1 proof.U2 proof.commT).1, (challenge tr U1 proof.U2 proof.commT).2) :=
  generic_verify_eq_ok_iff (C := instLawfulCommitmentCurvePallas) "Pallas" tr U1 proof res

theorem fold_preserves_commitments {ck : Lurk.Pallas.GeneratorParams} (hPed : PedersenHomomorphic ck)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp} {T : Array VestaFp} {commT : Lurk.Pallas.Affine} {rT rho : VestaFp}
    (hW : W1.W.size = W2.W.size) (hE1T : W1.E.size = T.size) (hE2T : T.size = W2.E.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size)
    (hcW1 : U1.commW = Lurk.Pallas.commitBlindedAffine ck W1.W W1.rW) (hcE1 : U1.commE = Lurk.Pallas.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : U2.commW = Lurk.Pallas.commitBlindedAffine ck W2.W W2.rW) (hcE2 : U2.commE = Lurk.Pallas.commitBlindedAffine ck W2.E W2.rE)
    (hcT : commT = Lurk.Pallas.commitBlindedAffine ck T rT) :
    let UStar := foldInstance U1 U2 commT rho; let WStar := foldWitness W1 W2 T rT rho
    UStar.commW.isOnCurve = true ∧ UStar.commE.isOnCurve = true ∧
    UStar.commW = Lurk.Pallas.commitBlindedAffine ck WStar.W WStar.rW ∧ UStar.commE = Lurk.Pallas.commitBlindedAffine ck WStar.E WStar.rE :=
  generic_fold_preserves_commitments hPed hW hE1T hE2T hWle hEle hcW1 hcE1 hcW2 hcE2 hcT

abbrev ProveCompleteProp (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams) (tr : ByteTranscript)
    (U1 U2 : RelaxedR1CSInstance) (W1 W2 : RelaxedR1CSWitness VestaFp) (rT : VestaFp) : Prop :=
  ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine) (UStar : RelaxedR1CSInstance)
    (WStar : RelaxedR1CSWitness VestaFp) (tr' : ByteTranscript),
    prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, UStar, WStar, tr') ∧ verify tr U1 proof = .ok (UStar, tr') ∧
    Pallas.isSatRelaxed shape ck UStar WStar = true

theorem prove_complete {ck : Lurk.Pallas.GeneratorParams} (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (tr : ByteTranscript) {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    (h1 : Pallas.isSatRelaxed shape ck U1 W1 = true) (h2 : Pallas.isSatRelaxed shape ck U2 W2 = true) (rT : VestaFp := 0) :
    ProveCompleteProp shape ck tr U1 U2 W1 W2 rT :=
  generic_prove_complete "Pallas" hPed shape tr (computeCrossTermGeneralFast_eq shape) h1 h2 rT

theorem prove_complete_of_generators (ck : Lurk.Pallas.GeneratorParams) (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (tr : ByteTranscript) {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    (h1 : Pallas.isSatRelaxed shape ck U1 W1 = true) (h2 : Pallas.isSatRelaxed shape ck U2 W2 = true) (rT : VestaFp := 0) :
    ProveCompleteProp shape ck tr U1 U2 W1 W2 rT :=
  prove_complete (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape tr h1 h2 rT

theorem prove_complete_of_valid (ck : Lurk.Pallas.GeneratorParams) (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (tr : ByteTranscript) {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    (h1 : Pallas.isSatRelaxed shape ck U1 W1 = true) (h2 : Pallas.isSatRelaxed shape ck U2 W2 = true) (rT : VestaFp := 0) :
    ProveCompleteProp shape ck tr U1 U2 W1 W2 rT :=
  prove_complete (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape tr h1 h2 rT

inductive ExtractOutcome (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp)
      (hsat1 : Pallas.isSatRelaxed shape ck U1 W1 = true) (hsat2 : Pallas.isSatRelaxed shape ck U2 W2 = true)
      (hT : T = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x) (R1CSShape.assembleRelaxed W2.W U2.u U2.x))
      (hcommT : commT = Lurk.Pallas.commitBlindedAffine ck T rT)
  | collision (v1 : Array VestaFp) (r1 : VestaFp) (v2 : Array VestaFp) (r2 : VestaFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size) (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Pallas.commitBlindedAffine ck v1 r1 = Lurk.Pallas.commitBlindedAffine ck v2 r2)

inductive ExtractOutcomePadded (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp)
      (hsat1 : Pallas.isSatRelaxedPadded shape ck U1 W1) (hsat2 : Pallas.isSatRelaxedPadded shape ck U2 W2)
      (hTsz : T.size = shape.ipaKeySize)
      (hT : T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x))
      (hcommT : commT = Lurk.Pallas.commitBlindedAffine ck T rT)
  | collision (v1 : Array VestaFp) (r1 : VestaFp) (v2 : Array VestaFp) (r2 : VestaFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size) (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Pallas.commitBlindedAffine ck v1 r1 = Lurk.Pallas.commitBlindedAffine ck v2 r2)

theorem otp_bijection {nAux nPub : Nat}
    (W1 : RelaxedR1CSWitness VestaFp) (U1 : RelaxedR1CSInstance)
    (hW1 : W1.W.size = nAux) (hX1 : U1.x.size = nPub) {ρ : VestaFp} (hρ : ρ ≠ 0) (rE2 : VestaFp) :
    Function.Bijective (otpMaskMap W1.W U1.u U1.x W1.rW W1.rE hW1 hX1 ρ rE2) :=
  otpMaskMap_bijective W1.W U1.u U1.x W1.rW W1.rE hW1 hX1 hρ rE2

theorem otp_bijection_vec {nAux nPub : Nat}
    (W1 : Vector VestaFp nAux) (u1 : VestaFp) (x1 : Vector VestaFp nPub) (rW1 rE1 : VestaFp)
    {ρ : VestaFp} (hρ : ρ ≠ 0) (rE2 : VestaFp) :
    Function.Bijective (fun (s : Vector VestaFp nAux × VestaFp × Vector VestaFp nPub × VestaFp × VestaFp) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Vector.mk (vecAddScaled W1.toArray W2.toArray ρ)
          (by rw [vecAddScaled_size, W1.size_toArray, W2.size_toArray, max_self]) : Vector VestaFp nAux),
       u1 + ρ * u2,
       (Vector.mk (vecAddScaled x1.toArray x2.toArray ρ)
          (by rw [vecAddScaled_size, x1.size_toArray, x2.size_toArray, max_self]) : Vector VestaFp nPub),
       rW1 + ρ * rW2, rE1 + ρ * rT + (ρ * ρ) * rE2)) :=
  otpMaskVec_bijective W1 u1 x1 rW1 rE1 hρ rE2

end RelaxedNIFS

end Pallas

/-! ## Section 5: Vesta-Committed General `RelaxedNIFS` (`PallasFp`, `Lurk.Vesta`) -/

namespace Vesta

private theorem evalRowDualPallas_or_zero (m : Array (Row PallasFp)) (z1 z2 : Array PallasFp) (i : Nat) :
    (if ha : i < m.size then evalRowDualPallasLoop m[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
      else (PallasFp.zero, PallasFp.zero)) = ((m.getD i #[]).eval z1, (m.getD i #[]).eval z2) := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, array_getD_eq_getElem _ _ _ h, evalRowDualPallasLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, array_getD_eq_default _ _ _ (Nat.le_of_not_lt h)]
    exact Prod.ext (by rw [Row.eval_eq_list]; rfl) (by rw [Row.eval_eq_list]; rfl)

private theorem evalRowPallas_or_zero (m : Array (Row PallasFp)) (z : Array PallasFp) (i : Nat) :
    (if ha : i < m.size then evalRowPallasLoop m[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
      (m.getD i #[]).eval z := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, array_getD_eq_getElem _ _ _ h, evalRowPallasLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, array_getD_eq_default _ _ _ (Nat.le_of_not_lt h)]
    exact (by rw [Row.eval_eq_list]; rfl : Row.eval (#[] : Row PallasFp) z = 0).symm

theorem computeCrossTermGeneralFast_eq (shape : R1CSShape PallasFp) (u1 u2 : PallasFp) (z1 z2 : Array PallasFp) :
    computeCrossTermGeneralFast shape u1 u2 z1 z2 = computeCrossTermGeneral shape u1 u2 z1 z2 :=
  parallelRows_crossTerm_congr shape u1 u2 z1 z2 _ _ _
    (evalRowDualPallas_or_zero shape.r1cs.a z1 z2) (evalRowDualPallas_or_zero shape.r1cs.b z1 z2)
    (evalRowDualPallas_or_zero shape.r1cs.c z1 z2)

theorem computeCrossTermGeneralFast_toList (shape : R1CSShape PallasFp) (u1 u2 : PallasFp) (z1 z2 : Array PallasFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).toList = (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 u2 z1 z2) := by
  rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_toList]

@[simp] theorem computeCrossTermGeneralFast_size (shape : R1CSShape PallasFp) (u1 u2 : PallasFp) (z1 z2 : Array PallasFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).size = shape.numCons := by rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_size]

theorem computeCrossTermGeneralFast_getElem (shape : R1CSShape PallasFp) (u1 u2 : PallasFp) (z1 z2 : Array PallasFp)
    {i : Nat} (hi : i < (computeCrossTermGeneralFast shape u1 u2 z1 z2).size) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2)[i] = shape.CrossTermAt u1 u2 z1 z2 i := by
  simp only [computeCrossTermGeneralFast_eq]; exact computeCrossTermGeneral_getElem ..

theorem computeRandE_eq (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp) :
    computeRandE shape u z = Array.ofFn fun i : Fin shape.numCons =>
      (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z - u * (shape.r1cs.c.getD i.val #[]).eval z :=
  parallelRows_randE_congr shape u z _ _ _
    (evalRowPallas_or_zero shape.r1cs.a z) (evalRowPallas_or_zero shape.r1cs.b z) (evalRowPallas_or_zero shape.r1cs.c z)

theorem computeRandE_toList (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp) :
    (computeRandE shape u z).toList = (List.range' 0 shape.numCons).map (shape.RandEAt u z) := by
  rw [computeRandE_eq, Array.toList_ofFn]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]; rfl

@[simp] theorem computeRandE_size (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp) :
    (computeRandE shape u z).size = shape.numCons := by rw [computeRandE_eq, Array.size_ofFn]

theorem computeRandE_getElem (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp)
    {i : Nat} (hi : i < (computeRandE shape u z).size) : (computeRandE shape u z)[i] = shape.RandEAt u z i := by
  simp only [computeRandE_eq, Array.getElem_ofFn]; rfl

abbrev SampleCompleteProp (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams) (rnd : RandomRelaxedSeed PallasFp) : Prop :=
  ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness PallasFp),
    sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧ isSatRelaxed shape ck uRand wRand = true

theorem sampleRandomSatisfyingRelaxed_eq_ok_iff (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (rnd : RandomRelaxedSeed PallasFp) (res : RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) :
    sampleRandomSatisfyingRelaxed shape ck rnd = .ok res ↔
      SampleRandomSatisfyingSpec (C := instLawfulCommitmentCurveVesta) shape ck rnd res :=
  generic_sampleRandomSatisfyingRelaxed_eq_ok_iff (C := instLawfulCommitmentCurveVesta) "Vesta" shape ck rnd (fun z => computeRandE_size shape rnd.u z) res

theorem sampleRandomSatisfyingRelaxed_complete {ck : Lurk.Vesta.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape PallasFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed PallasFp) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    SampleCompleteProp shape ck rnd :=
  generic_sampleRandomSatisfyingRelaxed_complete "Vesta" hPed shape hwf hck rnd hW hX (fun z => computeRandE_eq shape rnd.u z)

theorem sampleRandomSatisfyingRelaxed_zero_complete {ck : Lurk.Vesta.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape PallasFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    sampleRandomSatisfyingRelaxed shape ck RandomRelaxedSeed.zero =
      .ok (RelaxedR1CSInstance.default shape.numPub, RelaxedR1CSWitness.default shape) ∧
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub) (RelaxedR1CSWitness.default shape) = true :=
  generic_sampleRandomSatisfyingRelaxed_zero_complete "Vesta" hPed shape hwf hck (fun z => computeRandE_size shape 0 z)

theorem sampleRandomSatisfyingRelaxed_complete_of_generators (ck : Lurk.Vesta.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true) (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed PallasFp) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    SampleCompleteProp shape ck rnd :=
  sampleRandomSatisfyingRelaxed_complete (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape hwf hck rnd hW hX

theorem sampleRandomSatisfyingRelaxed_complete_of_valid (ck : Lurk.Vesta.GeneratorParams)
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed PallasFp) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    SampleCompleteProp shape ck rnd :=
  sampleRandomSatisfyingRelaxed_complete (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape hwf hck rnd hW hX

def PedersenCollision (ck : Lurk.Vesta.GeneratorParams) : Prop :=
  ∃ (v1 : Array PallasFp) (r1 : PallasFp) (v2 : Array PallasFp) (r2 : PallasFp),
    v1.size = v2.size ∧ v1.size ≤ ck.gens.size ∧ (v1, r1) ≠ (v2, r2) ∧
    Lurk.Vesta.commitBlindedAffine ck v1 r1 = Lurk.Vesta.commitBlindedAffine ck v2 r2

namespace RelaxedNIFS

theorem challenge_ne_zero (tr : ByteTranscript) (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine) :
    (challenge tr U1 U2 commT).1 ≠ 0 := generic_challenge_ne_zero (C := instLawfulCommitmentCurveVesta) tr U1 U2 commT

theorem foldWitness_eq (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT rho : PallasFp) :
    foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho, E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho),
        rW := W1.rW + rho * W2.rW, rE := W1.rE + rho * rT + (rho * rho) * W2.rE } := generic_foldWitness_eq W1 W2 T rT rho

theorem foldInstance_spec (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine) (rho : PallasFp)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : U2.commW.isOnCurve = true) (hE2 : U2.commE.isOnCurve = true) (hT : commT.isOnCurve = true) :
    let UStar := foldInstance U1 U2 commT rho
    UStar.commW.isOnCurve = true ∧ UStar.commE.isOnCurve = true ∧
    UStar.u = U1.u + rho * U2.u ∧ UStar.x = vecAddScaled U1.x U2.x rho ∧
    toMathlib UStar.commW = toMathlib U1.commW + rho.toNat • toMathlib U2.commW ∧
    toMathlib UStar.commE = toMathlib U1.commE + rho.toNat • toMathlib commT + (rho * rho).toNat • toMathlib U2.commE :=
  generic_foldInstance_spec (C := instLawfulCommitmentCurveVesta) U1 U2 commT rho hW1 hE1 hW2 hE2 hT

theorem verify_eq_ok_iff (tr : ByteTranscript) (U1 : RelaxedR1CSInstance)
    (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine) (res : RelaxedR1CSInstance × ByteTranscript) :
    verify tr U1 proof = .ok res ↔
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ proof.U2.commW.isOnCurve = true ∧
      proof.U2.commE.isOnCurve = true ∧ proof.commT.isOnCurve = true ∧ U1.x.size = proof.U2.x.size ∧
      res = (foldInstance U1 proof.U2 proof.commT (challenge tr U1 proof.U2 proof.commT).1, (challenge tr U1 proof.U2 proof.commT).2) :=
  generic_verify_eq_ok_iff (C := instLawfulCommitmentCurveVesta) "Vesta" tr U1 proof res

theorem fold_preserves_commitments {ck : Lurk.Vesta.GeneratorParams} (hPed : PedersenHomomorphic ck)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp} {T : Array PallasFp} {commT : Lurk.Vesta.Affine} {rT rho : PallasFp}
    (hW : W1.W.size = W2.W.size) (hE1T : W1.E.size = T.size) (hE2T : T.size = W2.E.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size)
    (hcW1 : U1.commW = Lurk.Vesta.commitBlindedAffine ck W1.W W1.rW) (hcE1 : U1.commE = Lurk.Vesta.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : U2.commW = Lurk.Vesta.commitBlindedAffine ck W2.W W2.rW) (hcE2 : U2.commE = Lurk.Vesta.commitBlindedAffine ck W2.E W2.rE)
    (hcT : commT = Lurk.Vesta.commitBlindedAffine ck T rT) :
    let UStar := foldInstance U1 U2 commT rho; let WStar := foldWitness W1 W2 T rT rho
    UStar.commW.isOnCurve = true ∧ UStar.commE.isOnCurve = true ∧
    UStar.commW = Lurk.Vesta.commitBlindedAffine ck WStar.W WStar.rW ∧ UStar.commE = Lurk.Vesta.commitBlindedAffine ck WStar.E WStar.rE :=
  generic_fold_preserves_commitments hPed hW hE1T hE2T hWle hEle hcW1 hcE1 hcW2 hcE2 hcT

abbrev ProveCompleteProp (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams) (tr : ByteTranscript)
    (U1 U2 : RelaxedR1CSInstance) (W1 W2 : RelaxedR1CSWitness PallasFp) (rT : PallasFp) : Prop :=
  ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine) (UStar : RelaxedR1CSInstance)
    (WStar : RelaxedR1CSWitness PallasFp) (tr' : ByteTranscript),
    prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, UStar, WStar, tr') ∧ verify tr U1 proof = .ok (UStar, tr') ∧
    Vesta.isSatRelaxed shape ck UStar WStar = true

theorem prove_complete {ck : Lurk.Vesta.GeneratorParams} (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (tr : ByteTranscript) {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    (h1 : Vesta.isSatRelaxed shape ck U1 W1 = true) (h2 : Vesta.isSatRelaxed shape ck U2 W2 = true) (rT : PallasFp := 0) :
    ProveCompleteProp shape ck tr U1 U2 W1 W2 rT :=
  generic_prove_complete "Vesta" hPed shape tr (computeCrossTermGeneralFast_eq shape) h1 h2 rT

theorem prove_complete_of_generators (ck : Lurk.Vesta.GeneratorParams) (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (tr : ByteTranscript) {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    (h1 : Vesta.isSatRelaxed shape ck U1 W1 = true) (h2 : Vesta.isSatRelaxed shape ck U2 W2 = true) (rT : PallasFp := 0) :
    ProveCompleteProp shape ck tr U1 U2 W1 W2 rT :=
  prove_complete (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape tr h1 h2 rT

theorem prove_complete_of_valid (ck : Lurk.Vesta.GeneratorParams) (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (tr : ByteTranscript) {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    (h1 : Vesta.isSatRelaxed shape ck U1 W1 = true) (h2 : Vesta.isSatRelaxed shape ck U2 W2 = true) (rT : PallasFp := 0) :
    ProveCompleteProp shape ck tr U1 U2 W1 W2 rT :=
  prove_complete (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape tr h1 h2 rT

inductive ExtractOutcome (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp)
      (hsat1 : Vesta.isSatRelaxed shape ck U1 W1 = true) (hsat2 : Vesta.isSatRelaxed shape ck U2 W2 = true)
      (hT : T = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x) (R1CSShape.assembleRelaxed W2.W U2.u U2.x))
      (hcommT : commT = Lurk.Vesta.commitBlindedAffine ck T rT)
  | collision (v1 : Array PallasFp) (r1 : PallasFp) (v2 : Array PallasFp) (r2 : PallasFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size) (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Vesta.commitBlindedAffine ck v1 r1 = Lurk.Vesta.commitBlindedAffine ck v2 r2)

inductive ExtractOutcomePadded (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp)
      (hsat1 : Vesta.isSatRelaxedPadded shape ck U1 W1) (hsat2 : Vesta.isSatRelaxedPadded shape ck U2 W2)
      (hTsz : T.size = shape.ipaKeySize)
      (hT : T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x))
      (hcommT : commT = Lurk.Vesta.commitBlindedAffine ck T rT)
  | collision (v1 : Array PallasFp) (r1 : PallasFp) (v2 : Array PallasFp) (r2 : PallasFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size) (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Vesta.commitBlindedAffine ck v1 r1 = Lurk.Vesta.commitBlindedAffine ck v2 r2)

theorem otp_bijection {nAux nPub : Nat}
    (W1 : RelaxedR1CSWitness PallasFp) (U1 : RelaxedR1CSInstance)
    (hW1 : W1.W.size = nAux) (hX1 : U1.x.size = nPub) {ρ : PallasFp} (hρ : ρ ≠ 0) (rE2 : PallasFp) :
    Function.Bijective (otpMaskMap W1.W U1.u U1.x W1.rW W1.rE hW1 hX1 ρ rE2) :=
  otpMaskMap_bijective W1.W U1.u U1.x W1.rW W1.rE hW1 hX1 hρ rE2

theorem otp_bijection_vec {nAux nPub : Nat}
    (W1 : Vector PallasFp nAux) (u1 : PallasFp) (x1 : Vector PallasFp nPub) (rW1 rE1 : PallasFp)
    {ρ : PallasFp} (hρ : ρ ≠ 0) (rE2 : PallasFp) :
    Function.Bijective (fun (s : Vector PallasFp nAux × PallasFp × Vector PallasFp nPub × PallasFp × PallasFp) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Vector.mk (vecAddScaled W1.toArray W2.toArray ρ)
          (by rw [vecAddScaled_size, W1.size_toArray, W2.size_toArray, max_self]) : Vector PallasFp nAux),
       u1 + ρ * u2,
       (Vector.mk (vecAddScaled x1.toArray x2.toArray ρ)
          (by rw [vecAddScaled_size, x1.size_toArray, x2.size_toArray, max_self]) : Vector PallasFp nPub),
       rW1 + ρ * rW2, rE1 + ρ * rT + (ρ * ρ) * rE2)) :=
  otpMaskVec_bijective W1 u1 x1 rW1 rE1 hρ rE2

end RelaxedNIFS

end Vesta

end Lurk.Nova

end

/-! ## Section 6: Constructive 3-Challenge Extraction Entrypoints (Encapsulated Public Section) -/

public section

namespace Lurk.Nova

namespace Pallas.RelaxedNIFS

abbrev ExtractedSpec (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine)
    (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp) : Prop :=
  Pallas.isSatRelaxed shape ck U1 W1 = true ∧ Pallas.isSatRelaxed shape ck U2 W2 = true ∧
  T = computeCrossTermGeneral shape U1.u U2.u
    (R1CSShape.assembleRelaxed W1.W U1.u U1.x) (R1CSShape.assembleRelaxed W2.W U2.u U2.x) ∧
  commT = Lurk.Pallas.commitBlindedAffine ck T rT

abbrev ExtractedPaddedSpec (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine)
    (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp) : Prop :=
  Pallas.isSatRelaxedPadded shape ck U1 W1 ∧ Pallas.isSatRelaxedPadded shape ck U2 W2 ∧
  T.size = shape.ipaKeySize ∧
  T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
    (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
    (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
  commT = Lurk.Pallas.commitBlindedAffine ck T rT

section Common
variable {ck : Lurk.Pallas.GeneratorParams} (shape : R1CSShape VestaFp)
  {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
  (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
  (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true) (hpT : commT.isOnCurve = true)
  (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
  {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
include hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12

section Unpadded
variable {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
  (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
  (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
  (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true)
include hsat0 hsat1 hsat2

noncomputable def extract_of_three_challenges (hPed : PedersenHomomorphic ck) (_hck : shape.minGenerators ≤ ck.gens.size) :
    ExtractOutcome shape ck U1 U2 commT :=
  match generic_extract_of_three_challenges_at hPed shape shape.numAux shape.numCons
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat0)
      ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat1)
      ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat2) with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩ =>
    .extracted W1 W2 T rT ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs1)
      ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs2)
      (by rwa [extract_zero_of_size_eq T hTsz, extract_zero_of_size_eq W1.W hs1.2.2.2.1, extract_zero_of_size_eq W2.W hs2.2.2.2.1] at hT) hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

noncomputable def extract_of_three_challenges_of_binding (hPed : PedersenHomomorphic ck)
    (hBind : ¬ Pallas.PedersenCollision ck) (hck : shape.minGenerators ≤ ck.gens.size) :
    { res : RelaxedR1CSWitness VestaFp × RelaxedR1CSWitness VestaFp × Array VestaFp × VestaFp //
      ExtractedSpec shape ck U1 U2 commT res.1 res.2.1 res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed hck with
  | .extracted W1 W2 T rT hs1 hs2 hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq => False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

theorem extract_of_three_challenges_prop (hPed : PedersenHomomorphic ck) (hck : shape.minGenerators ≤ ck.gens.size) :
    (∃ W1 W2 T rT, ExtractedSpec shape ck U1 U2 commT W1 W2 T rT) ∨ Pallas.PedersenCollision ck := by
  cases extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed hck with
  | extracted W1 W2 T rT hs1 hs2 hT hcT => exact .inl ⟨W1, W2, T, rT, hs1, hs2, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact .inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

noncomputable def extract_of_three_challenges_of_generators (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hck : shape.minGenerators ≤ ck.gens.size) : ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hck

noncomputable def extract_of_three_challenges_of_valid (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hck : shape.minGenerators ≤ ck.gens.size) : ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic_of_valid ck hv hUS hord) hck
end Unpadded

theorem extract_of_three_challenges_folded (hPed : PedersenHomomorphic ck)
    {W1 W2 : RelaxedR1CSWitness VestaFp} {T : Array VestaFp} {rT : VestaFp}
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons) (hE2 : W2.E.size = shape.numCons)
    (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0) = true)
    (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1) = true)
    (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2) = true) :
    ExtractedSpec shape ck U1 U2 commT W1 W2 T rT := by
  have ⟨hs1, hs2, hCT, hcT⟩ := generic_extract_of_three_challenges_at_folded hPed shape
    shape.numAux shape.numCons hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat0)
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat1)
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat2)
  rw [extract_zero_of_size_eq T hT, extract_zero_of_size_eq W1.W hW1, extract_zero_of_size_eq W2.W hW2] at hCT
  exact ⟨(CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs1, (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs2, hCT, hcT⟩

section Padded
variable {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
  (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
  (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
  (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2)
include hsat0 hsat1 hsat2

noncomputable def extract_of_three_challenges_padded (hPed : PedersenHomomorphic ck) : ExtractOutcomePadded shape ck U1 U2 commT :=
  match generic_extract_of_three_challenges_at hPed shape shape.ipaKeySize shape.ipaKeySize
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩ => .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

noncomputable def extract_of_three_challenges_padded_of_binding (hPed : PedersenHomomorphic ck) (hBind : ¬ Pallas.PedersenCollision ck) :
    { res : RelaxedR1CSWitness VestaFp × RelaxedR1CSWitness VestaFp × Array VestaFp × VestaFp //
      ExtractedPaddedSpec shape ck U1 U2 commT res.1 res.2.1 res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed with
  | .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq => False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

theorem extract_of_three_challenges_padded_prop (hPed : PedersenHomomorphic ck) :
    (∃ W1 W2 T rT, ExtractedPaddedSpec shape ck U1 U2 commT W1 W2 T rT) ∨ Pallas.PedersenCollision ck := by
  cases extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed with
  | extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => exact .inl ⟨W1, W2, T, rT, hs1, hs2, hTsz, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact .inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

noncomputable def extract_of_three_challenges_padded_of_generators (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic ck hpacked hgens hh hUS hord)

noncomputable def extract_of_three_challenges_padded_of_valid (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic_of_valid ck hv hUS hord)
end Padded

theorem extract_of_three_challenges_padded_folded (hPed : PedersenHomomorphic ck)
    {W1 W2 : RelaxedR1CSWitness VestaFp} {T : Array VestaFp} {rT : VestaFp}
    (hW1 : W1.W.size = shape.ipaKeySize) (hW2 : W2.W.size = shape.ipaKeySize)
    (hE1 : W1.E.size = shape.ipaKeySize) (hT : T.size = shape.ipaKeySize) (hE2 : W2.E.size = shape.ipaKeySize)
    (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0))
    (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1))
    (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2)) :
    Pallas.isSatRelaxedPadded shape ck U1 W1 ∧ Pallas.isSatRelaxedPadded shape ck U2 W2 ∧
    T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
      (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
      (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
    commT = Lurk.Pallas.commitBlindedAffine ck T rT :=
  generic_extract_of_three_challenges_at_folded hPed shape shape.ipaKeySize shape.ipaKeySize
    hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2
end Common
end Pallas.RelaxedNIFS

namespace Vesta.RelaxedNIFS

abbrev ExtractedSpec (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine)
    (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp) : Prop :=
  Vesta.isSatRelaxed shape ck U1 W1 = true ∧ Vesta.isSatRelaxed shape ck U2 W2 = true ∧
  T = computeCrossTermGeneral shape U1.u U2.u
    (R1CSShape.assembleRelaxed W1.W U1.u U1.x) (R1CSShape.assembleRelaxed W2.W U2.u U2.x) ∧
  commT = Lurk.Vesta.commitBlindedAffine ck T rT

abbrev ExtractedPaddedSpec (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine)
    (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp) : Prop :=
  Vesta.isSatRelaxedPadded shape ck U1 W1 ∧ Vesta.isSatRelaxedPadded shape ck U2 W2 ∧
  T.size = shape.ipaKeySize ∧
  T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
    (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
    (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
  commT = Lurk.Vesta.commitBlindedAffine ck T rT

section Common
variable {ck : Lurk.Vesta.GeneratorParams} (shape : R1CSShape PallasFp)
  {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
  (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
  (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true) (hpT : commT.isOnCurve = true)
  (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
  {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
include hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12

section Unpadded
variable {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
  (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
  (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
  (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true)
include hsat0 hsat1 hsat2

noncomputable def extract_of_three_challenges (hPed : PedersenHomomorphic ck) (_hck : shape.minGenerators ≤ ck.gens.size) :
    ExtractOutcome shape ck U1 U2 commT :=
  match generic_extract_of_three_challenges_at hPed shape shape.numAux shape.numCons
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat0)
      ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat1)
      ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat2) with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩ =>
    .extracted W1 W2 T rT ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs1)
      ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs2)
      (by rwa [extract_zero_of_size_eq T hTsz, extract_zero_of_size_eq W1.W hs1.2.2.2.1, extract_zero_of_size_eq W2.W hs2.2.2.2.1] at hT) hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

noncomputable def extract_of_three_challenges_of_binding (hPed : PedersenHomomorphic ck)
    (hBind : ¬ Vesta.PedersenCollision ck) (hck : shape.minGenerators ≤ ck.gens.size) :
    { res : RelaxedR1CSWitness PallasFp × RelaxedR1CSWitness PallasFp × Array PallasFp × PallasFp //
      ExtractedSpec shape ck U1 U2 commT res.1 res.2.1 res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed hck with
  | .extracted W1 W2 T rT hs1 hs2 hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq => False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

theorem extract_of_three_challenges_prop (hPed : PedersenHomomorphic ck) (hck : shape.minGenerators ≤ ck.gens.size) :
    (∃ W1 W2 T rT, ExtractedSpec shape ck U1 U2 commT W1 W2 T rT) ∨ Vesta.PedersenCollision ck := by
  cases extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed hck with
  | extracted W1 W2 T rT hs1 hs2 hT hcT => exact .inl ⟨W1, W2, T, rT, hs1, hs2, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact .inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

noncomputable def extract_of_three_challenges_of_generators (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hck : shape.minGenerators ≤ ck.gens.size) : ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hck

noncomputable def extract_of_three_challenges_of_valid (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hck : shape.minGenerators ≤ ck.gens.size) : ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic_of_valid ck hv hUS hord) hck
end Unpadded

theorem extract_of_three_challenges_folded (hPed : PedersenHomomorphic ck)
    {W1 W2 : RelaxedR1CSWitness PallasFp} {T : Array PallasFp} {rT : PallasFp}
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons) (hE2 : W2.E.size = shape.numCons)
    (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0) = true)
    (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1) = true)
    (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2) = true) :
    ExtractedSpec shape ck U1 U2 commT W1 W2 T rT := by
  have ⟨hs1, hs2, hCT, hcT⟩ := generic_extract_of_three_challenges_at_folded hPed shape
    shape.numAux shape.numCons hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat0)
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat1)
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mp hsat2)
  rw [extract_zero_of_size_eq T hT, extract_zero_of_size_eq W1.W hW1, extract_zero_of_size_eq W2.W hW2] at hCT
  exact ⟨(CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs1, (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr hs2, hCT, hcT⟩

section Padded
variable {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
  (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
  (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
  (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2)
include hsat0 hsat1 hsat2

noncomputable def extract_of_three_challenges_padded (hPed : PedersenHomomorphic ck) : ExtractOutcomePadded shape ck U1 U2 commT :=
  match generic_extract_of_three_challenges_at hPed shape shape.ipaKeySize shape.ipaKeySize
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩ => .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

noncomputable def extract_of_three_challenges_padded_of_binding (hPed : PedersenHomomorphic ck) (hBind : ¬ Vesta.PedersenCollision ck) :
    { res : RelaxedR1CSWitness PallasFp × RelaxedR1CSWitness PallasFp × Array PallasFp × PallasFp //
      ExtractedPaddedSpec shape ck U1 U2 commT res.1 res.2.1 res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed with
  | .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq => False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

theorem extract_of_three_challenges_padded_prop (hPed : PedersenHomomorphic ck) :
    (∃ W1 W2 T rT, ExtractedPaddedSpec shape ck U1 U2 commT W1 W2 T rT) ∨ Vesta.PedersenCollision ck := by
  cases extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 hPed with
  | extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => exact .inl ⟨W1, W2, T, rT, hs1, hs2, hTsz, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact .inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

noncomputable def extract_of_three_challenges_padded_of_generators (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic ck hpacked hgens hh hUS hord)

noncomputable def extract_of_three_challenges_padded_of_valid (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded shape hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 (mkPedersenHomomorphic_of_valid ck hv hUS hord)
end Padded

theorem extract_of_three_challenges_padded_folded (hPed : PedersenHomomorphic ck)
    {W1 W2 : RelaxedR1CSWitness PallasFp} {T : Array PallasFp} {rT : PallasFp}
    (hW1 : W1.W.size = shape.ipaKeySize) (hW2 : W2.W.size = shape.ipaKeySize)
    (hE1 : W1.E.size = shape.ipaKeySize) (hT : T.size = shape.ipaKeySize) (hE2 : W2.E.size = shape.ipaKeySize)
    (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0))
    (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1))
    (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2)) :
    Vesta.isSatRelaxedPadded shape ck U1 W1 ∧ Vesta.isSatRelaxedPadded shape ck U2 W2 ∧
    T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
      (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
      (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
    commT = Lurk.Vesta.commitBlindedAffine ck T rT :=
  generic_extract_of_three_challenges_at_folded hPed shape shape.ipaKeySize shape.ipaKeySize
    hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2
end Common
end Vesta.RelaxedNIFS

end Lurk.Nova
