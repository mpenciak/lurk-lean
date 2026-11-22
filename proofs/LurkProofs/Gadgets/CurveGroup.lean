module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.Bits

/-!
# Homomorphism from `CurvePoint` to Mathlib's `WeierstrassCurve.Affine.Point`

Implements D20 / AUD-7: ties Lurk's native elliptic curve operations (`pointNeg`, `pointDouble`,
`pointAdd`, `scalarMulBits`) on short Weierstrass curves `Y² = X³ + b` (`3 < modulus F`,
`b ≠ 0`) to Mathlib's abelian group `WeierstrassCurve.Affine.Point`, proving `pointAdd ↦ +`,
`pointAdd_assoc`, and `scalarMulBits p bits ↦ bitsToNat bits • toWeierstrassPoint p`.
-/

@[expose] public section

namespace Lurk

/-- The short Weierstrass curve `Y² = X³ + b` (`a₁ = a₂ = a₃ = a₄ = 0, a₆ = b`). -/
def shortWeierstrass {F : Type} [Zero F] (b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, 0, b⟩

section WeierstrassEqs

variable {F : Type} [FieldModel F] (b : F)

@[simp] theorem shortWeierstrass_negY (x y : F) :
    (shortWeierstrass b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortWeierstrass]

theorem shortWeierstrass_equation_iff (x y : F) :
    (shortWeierstrass b).toAffine.Equation x y ↔ y * y = x * x * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [shortWeierstrass, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- Every affine point `(x, y)` on `Y² = X³ + b` is nonsingular when `char F > 3` and `b ≠ 0`. -/
theorem shortWeierstrass_nonsingular {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {x y : F} (hxy : y * y = x * x * x + b) :
    (shortWeierstrass b).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨(shortWeierstrass_equation_iff b x y).mpr hxy, ?_⟩
  simp only [shortWeierstrass, zero_mul, add_zero, zero_sub]
  by_cases hy : 2 * y = 0
  · left
    have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left (FieldModel.two_ne_zero (by omega))
    intro h3x
    simp only [mul_zero, zero_mul, add_zero, neg_eq_zero] at h3x
    have hx2 : x ^ 2 = 0 :=
      (mul_eq_zero.mp h3x).resolve_left (FieldModel.three_ne_zero h3)
    have hx0 : x = 0 := mul_self_eq_zero.mp (by simpa [sq] using hx2)
    rw [hx0, hy0] at hxy
    simp only [zero_mul, zero_add] at hxy
    exact hb hxy.symm
  · right
    exact hy

end WeierstrassEqs

section Homomorphism

variable {F : Type} [FieldModel F] {b : F}

/-- Map a valid canonical `CurvePoint F` (`onCurve b p`) to Mathlib's
`(shortWeierstrass b).toAffine.Point`. -/
def toWeierstrassPoint (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) : (shortWeierstrass b).toAffine.Point :=
  if h : p.isInf = 0 then
    .some p.x p.y (shortWeierstrass_nonsingular h3 hb (hp.2.1 h))
  else
    0

/-- Map a Mathlib `(shortWeierstrass b).toAffine.Point` back to a canonical `CurvePoint F`. -/
def ofWeierstrassPoint : (shortWeierstrass b).toAffine.Point → CurvePoint F
  | .zero => CurvePoint.inf
  | .some x y _ => ⟨x, y, 0⟩

theorem toWeierstrassPoint_of_isInf_eq_zero (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p : CurvePoint F} (hp : onCurve b p) (h : p.isInf = 0) :
    toWeierstrassPoint h3 hb p hp =
      .some p.x p.y (shortWeierstrass_nonsingular h3 hb (hp.2.1 h)) := by
  simp [toWeierstrassPoint, h]

theorem toWeierstrassPoint_of_isInf_ne_zero (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p : CurvePoint F} (hp : onCurve b p) (h : p.isInf ≠ 0) :
    toWeierstrassPoint h3 hb p hp = 0 := by
  simp [toWeierstrassPoint, h]

@[simp] theorem toWeierstrassPoint_inf (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) :
    toWeierstrassPoint h3 hb (CurvePoint.inf (F := F)) (onCurve_inf b) = 0 := by
  simp [toWeierstrassPoint, CurvePoint.inf]

theorem onCurve_ofWeierstrassPoint (P : (shortWeierstrass b).toAffine.Point) :
    onCurve b (ofWeierstrassPoint P) := by
  cases P with
  | zero => exact onCurve_inf b
  | some x y h =>
    refine ⟨Or.inl rfl, fun _ => (shortWeierstrass_equation_iff b x y).mp h.1, ?_⟩
    intro h1
    exact absurd h1 zero_ne_one

@[simp] theorem ofWeierstrassPoint_toWeierstrassPoint (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) :
    ofWeierstrassPoint (toWeierstrassPoint h3 hb p hp) = p := by
  by_cases h : p.isInf = 0
  · simp [toWeierstrassPoint, h, ofWeierstrassPoint]
    exact CurvePoint.ext rfl rfl h.symm
  · simp [toWeierstrassPoint, h, ofWeierstrassPoint]
    exact (hp.eq_inf_of_isInf_ne_zero h).symm

@[simp] theorem toWeierstrassPoint_ofWeierstrassPoint (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (P : (shortWeierstrass b).toAffine.Point) :
    toWeierstrassPoint h3 hb (ofWeierstrassPoint P) (onCurve_ofWeierstrassPoint P) = P := by
  cases P with
  | zero =>
    simp [ofWeierstrassPoint, toWeierstrassPoint_inf]
    rfl
  | some x y h =>
    simp [ofWeierstrassPoint, toWeierstrassPoint]

theorem toWeierstrassPoint_injective (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2)
    (h : toWeierstrassPoint h3 hb p1 hp1 = toWeierstrassPoint h3 hb p2 hp2) : p1 = p2 := by
  have h' := congrArg ofWeierstrassPoint h
  simpa [ofWeierstrassPoint_toWeierstrassPoint] using h'

@[simp] theorem toWeierstrassPoint_neg (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) :
    toWeierstrassPoint h3 hb (pointNeg p) (onCurve_pointNeg hp) =
      -(toWeierstrassPoint h3 hb p hp) := by
  by_cases h : p.isInf = 0
  · simp only [toWeierstrassPoint, pointNeg, h, ↓reduceDIte,
      WeierstrassCurve.Affine.Point.neg_some, shortWeierstrass_negY]
  · simp [toWeierstrassPoint, pointNeg, h]

private theorem shortWeierstrass_add_coords {F : Type} [FieldModel F] (b : F)
    {x1 y1 x2 lam : F} :
    lam * lam - x1 - x2 = (shortWeierstrass b).toAffine.addX x1 x2 lam ∧
    lam * (x1 - (lam * lam - x1 - x2)) - y1 = (shortWeierstrass b).toAffine.addY x1 x2 y1 lam := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, shortWeierstrass,
    zero_mul, add_zero, sub_zero]
  constructor <;> ring

/-- Homomorphism property: `toWeierstrassPoint` sends `pointAdd` to `+` in Mathlib's
`WeierstrassCurve.Affine.Point` group. -/
theorem toWeierstrassPoint_add (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2) :
    toWeierstrassPoint h3 hb (pointAdd p1 p2) (onCurve_pointAdd hp1 hp2) =
      toWeierstrassPoint h3 hb p1 hp1 + toWeierstrassPoint h3 hb p2 hp2 := by
  by_cases h1 : p1.isInf ≠ 0
  · have hAdd : pointAdd p1 p2 = p2 := by simp [pointAdd, h1]
    have hInf1 : toWeierstrassPoint h3 hb p1 hp1 = 0 :=
      toWeierstrassPoint_of_isInf_ne_zero h3 hb hp1 h1
    rw [hInf1, zero_add]
    simp [hAdd]
  · have h1_0 : p1.isInf = 0 := Classical.not_not.mp h1
    by_cases h2 : p2.isInf ≠ 0
    · have hAdd : pointAdd p1 p2 = p1 := by simp [pointAdd, h1, h2]
      have hInf2 : toWeierstrassPoint h3 hb p2 hp2 = 0 :=
        toWeierstrassPoint_of_isInf_ne_zero h3 hb hp2 h2
      rw [hInf2, add_zero]
      simp [hAdd]
    · have h2_0 : p2.isInf = 0 := Classical.not_not.mp h2
      rw [toWeierstrassPoint_of_isInf_eq_zero h3 hb hp1 h1_0,
          toWeierstrassPoint_of_isInf_eq_zero h3 hb hp2 h2_0]
      by_cases hx : p1.x = p2.x
      · by_cases hy : p1.y + p2.y = 0
        · have hyNeg : p1.y = (shortWeierstrass b).toAffine.negY p2.x p2.y := by
            rw [shortWeierstrass_negY]
            exact eq_neg_of_add_eq_zero_left hy
          have hAdd : pointAdd p1 p2 = CurvePoint.inf := by
            simp [pointAdd, h1, h2, hx, hy]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hyNeg]
          simp [hAdd]
        · have hyNe : p1.y ≠ (shortWeierstrass b).toAffine.negY p2.x p2.y := by
            rw [shortWeierstrass_negY]
            intro hEq
            apply hy
            rw [hEq, neg_add_cancel]
          have hc1 : p1.y * p1.y = p1.x * p1.x * p1.x + b := hp1.2.1 h1_0
          have hc2 : p2.y * p2.y = p2.x * p2.x * p2.x + b := hp2.2.1 h2_0
          have hy_sq : (p1.y - p2.y) * (p1.y + p2.y) = 0 := by
            rw [← hx] at hc2
            linear_combination hc1 - hc2
          have hy_eq : p1.y = p2.y := sub_eq_zero.mp ((mul_eq_zero.mp hy_sq).resolve_right hy)
          have hSlope : (shortWeierstrass b).toAffine.slope p1.x p2.x p1.y p2.y =
              ((3 : Nat) : F) * p1.x * p1.x * (p1.y + p2.y)⁻¹ := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hyNe]
            simp only [shortWeierstrass, WeierstrassCurve.Affine.negY, zero_mul, add_zero,
              sub_zero, mul_zero, Nat.cast_ofNat]
            rw [hy_eq, sub_neg_eq_add, div_eq_mul_inv]
            ring
          rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hyNe]
          simp only [pointAdd, h1, h2, hx, hy, ↓reduceIte]
          rw [toWeierstrassPoint_of_isInf_eq_zero h3 hb _ rfl]
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          rw [← hx] at hSlope
          rw [← hx, hSlope]
          exact shortWeierstrass_add_coords b
      · have hSlope : (shortWeierstrass b).toAffine.slope p1.x p2.x p1.y p2.y =
            (p2.y - p1.y) * (p2.x - p1.x)⁻¹ := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, div_eq_mul_inv]
          have hnx : p1.x - p2.x = -(p2.x - p1.x) := by ring
          have hny : p1.y - p2.y = -(p2.y - p1.y) := by ring
          rw [hnx, hny, inv_neg, neg_mul, mul_neg, neg_neg]
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        simp only [pointAdd, h1, h2, hx, ↓reduceIte]
        rw [toWeierstrassPoint_of_isInf_eq_zero h3 hb _ rfl]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        rw [hSlope]
        exact shortWeierstrass_add_coords b

theorem toWeierstrassPoint_double (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) :
    toWeierstrassPoint h3 hb (pointDouble p) (onCurve_pointDouble hp) =
      toWeierstrassPoint h3 hb p hp + toWeierstrassPoint h3 hb p hp := by
  by_cases h0 : p.isInf = 0
  · have hEq : pointDouble p = pointAdd p p := (pointAdd_self h0).symm
    have hadd := toWeierstrassPoint_add h3 hb hp hp
    simp only [hEq]
    exact hadd
  · have hDbl : pointDouble p = CurvePoint.inf := by simp [pointDouble, h0]
    have hInf : toWeierstrassPoint h3 hb p hp = 0 :=
      toWeierstrassPoint_of_isInf_ne_zero h3 hb hp h0
    rw [hInf, add_zero]
    simp [hDbl]

/-- Associativity of `pointAdd` on canonical `onCurve` points (`3 < modulus F`, `b ≠ 0`). -/
theorem pointAdd_assoc (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 p3 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2) (hp3 : onCurve b p3) :
    pointAdd (pointAdd p1 p2) p3 = pointAdd p1 (pointAdd p2 p3) := by
  apply toWeierstrassPoint_injective h3 hb
    (onCurve_pointAdd (onCurve_pointAdd hp1 hp2) hp3)
    (onCurve_pointAdd hp1 (onCurve_pointAdd hp2 hp3))
  rw [toWeierstrassPoint_add h3 hb (onCurve_pointAdd hp1 hp2) hp3,
    toWeierstrassPoint_add h3 hb hp1 hp2,
    toWeierstrassPoint_add h3 hb hp1 (onCurve_pointAdd hp2 hp3),
    toWeierstrassPoint_add h3 hb hp2 hp3, add_assoc]

theorem toWeierstrassPoint_scalarMulBitsAux (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} (p : CurvePoint F) (hp : onCurve b p) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), bits[i] = 0 ∨ bits[i] = 1) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint F) (hacc : onCurve b acc),
      toWeierstrassPoint h3 hb (scalarMulBitsAux p bits m hm acc)
          (onCurve_scalarMulBitsAux p bits hp m hm acc hacc) =
        (2 ^ m) • toWeierstrassPoint h3 hb acc hacc +
          (bitsPrefixNat bits m) • toWeierstrassPoint h3 hb p hp
  | 0, _, acc, hacc => by
    simp [scalarMulBitsAux, bitsPrefixNat]
  | m + 1, hm, acc, hacc => by
    set dbl := pointDouble acc
    set added := pointAdd dbl p
    have hdbl : onCurve b dbl := onCurve_pointDouble hacc
    have hadd : onCurve b added := onCurve_pointAdd hdbl hp
    have hDblPt : toWeierstrassPoint h3 hb dbl hdbl = 2 • toWeierstrassPoint h3 hb acc hacc := by
      rw [toWeierstrassPoint_double h3 hb acc hacc, two_nsmul]
    have hAddedPt : toWeierstrassPoint h3 hb added hadd =
        2 • toWeierstrassPoint h3 hb acc hacc + toWeierstrassPoint h3 hb p hp := by
      rw [toWeierstrassPoint_add h3 hb hdbl hp, hDblPt]
    have hget : bits.getD m 0 = bits[m] := by
      simp [Vector.getD, show m < k by omega]
    by_cases hbm : bits[m] = 0
    · have hne1 : bits[m] ≠ 1 := by rw [hbm]; exact zero_ne_one
      have hNext : scalarMulBitsAux p bits (m + 1) hm acc =
          scalarMulBitsAux p bits m (Nat.le_of_succ_le hm) dbl := by
        simp [scalarMulBitsAux, hbm, dbl]
      have ih := toWeierstrassPoint_scalarMulBitsAux h3 hb p hp bits hbits m
        (Nat.le_of_succ_le hm) dbl hdbl
      have hStep : toWeierstrassPoint h3 hb (scalarMulBitsAux p bits (m + 1) hm acc)
          (onCurve_scalarMulBitsAux p bits hp (m + 1) hm acc hacc) =
          (2 ^ m) • toWeierstrassPoint h3 hb dbl hdbl +
            (bitsPrefixNat bits m) • toWeierstrassPoint h3 hb p hp := by
        simpa [hNext] using ih
      rw [hStep, hDblPt, ← mul_nsmul', ← Nat.pow_succ]
      simp [bitsPrefixNat, hget, hne1]
    · have hbm1 : bits[m] = 1 := (hbits m hm).resolve_left hbm
      have hNext : scalarMulBitsAux p bits (m + 1) hm acc =
          scalarMulBitsAux p bits m (Nat.le_of_succ_le hm) added := by
        simp [scalarMulBitsAux, hbm, added, dbl]
      have ih := toWeierstrassPoint_scalarMulBitsAux h3 hb p hp bits hbits m
        (Nat.le_of_succ_le hm) added hadd
      have hStep : toWeierstrassPoint h3 hb (scalarMulBitsAux p bits (m + 1) hm acc)
          (onCurve_scalarMulBitsAux p bits hp (m + 1) hm acc hacc) =
          (2 ^ m) • toWeierstrassPoint h3 hb added hadd +
            (bitsPrefixNat bits m) • toWeierstrassPoint h3 hb p hp := by
        simpa [hNext] using ih
      rw [hStep, hAddedPt, nsmul_add, ← mul_nsmul', ← Nat.pow_succ]
      simp only [bitsPrefixNat, hget, hbm1, ↓reduceIte, one_mul]
      rw [add_assoc, add_comm ((2 ^ m) • toWeierstrassPoint h3 hb p hp), ← add_nsmul]

/-- Scalar multiplication `scalarMulBits p bits` corresponds to scalar multiplication `bitsToNat bits • P`
in Mathlib's elliptic curve group when every bit in `bits` is boolean (`0` or `1`). -/
theorem toWeierstrassPoint_scalarMulBits (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} (p : CurvePoint F) (hp : onCurve b p) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), bits[i] = 0 ∨ bits[i] = 1) :
    toWeierstrassPoint h3 hb (scalarMulBits p bits) (onCurve_scalarMulBits hp) =
      bitsToNat bits • toWeierstrassPoint h3 hb p hp := by
  unfold scalarMulBits bitsToNat
  rw [toWeierstrassPoint_scalarMulBitsAux h3 hb p hp bits hbits k (Nat.le_refl k)
    CurvePoint.inf (onCurve_inf b), toWeierstrassPoint_inf, smul_zero, zero_add]

end Homomorphism

end Lurk
