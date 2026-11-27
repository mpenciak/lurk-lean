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

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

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

@[simp, grind =] theorem toWeierstrassPoint_inf (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) :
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

@[grind →] theorem toWeierstrassPoint_injective (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2)
    (h : toWeierstrassPoint h3 hb p1 hp1 = toWeierstrassPoint h3 hb p2 hp2) : p1 = p2 := by
  have h' := congrArg ofWeierstrassPoint h
  simpa [ofWeierstrassPoint_toWeierstrassPoint] using h'

/-- Subtype-bundled version of `toWeierstrassPoint` for `@[grind inj]` registration. -/
def toWeierstrassPointSub (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : { p : CurvePoint F // onCurve b p }) : (shortWeierstrass b).toAffine.Point :=
  toWeierstrassPoint h3 hb p.1 p.2

@[grind inj] theorem toWeierstrassPointSub_injective (h3 : 3 < FieldModel.modulus F)
    (hb : b ≠ 0) :
    Function.Injective (toWeierstrassPointSub h3 hb) :=
  fun _ _ h => Subtype.ext (toWeierstrassPoint_injective h3 hb _ _ h)

@[simp, grind =] theorem toWeierstrassPoint_neg (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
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
@[grind =] theorem toWeierstrassPoint_add (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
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

@[grind =] theorem toWeierstrassPoint_double (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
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
    (hbits : ∀ i (hi : i < k), IsBool bits[i]) :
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
@[grind =] theorem toWeierstrassPoint_scalarMulBits (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} (p : CurvePoint F) (hp : onCurve b p) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), IsBool bits[i]) :
    toWeierstrassPoint h3 hb (scalarMulBits p bits) (onCurve_scalarMulBits hp) =
      bitsToNat bits • toWeierstrassPoint h3 hb p hp := by
  unfold scalarMulBits bitsToNat
  rw [toWeierstrassPoint_scalarMulBitsAux h3 hb p hp bits hbits k (Nat.le_refl k)
    CurvePoint.inf (onCurve_inf b), toWeierstrassPoint_inf, smul_zero, zero_add]

end Homomorphism

/-! ## Verification of 3-bit signed odd-digit windowed scalar multiplication (`scalarMulBitsFast`) -/

section ScalarMulFast

variable {F H : Type} [FieldModel F]

private theorem toWeierstrassPoint_congr {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2) (heq : p1 = p2) :
    toWeierstrassPoint h3 hb p1 hp1 = toWeierstrassPoint h3 hb p2 hp2 := by
  subst heq; rfl

private def bitVal {k : Nat} (bits : Vector F k) (i : Nat) : Nat :=
  if bits.getD i 0 = 1 then 1 else 0

private def hiBitsNat {k : Nat} (bits : Vector F k) : Nat → Nat
  | 0 => 0
  | m + 1 => hiBitsNat bits m + bitVal bits (m + 1) * 2 ^ m

private theorem bitsPrefixNat_succ_eq_hiBitsNat {k : Nat} (bits : Vector F k) :
    ∀ m, bitsPrefixNat bits (m + 1) = bitVal bits 0 + 2 * hiBitsNat bits m
  | 0 => by simp [bitsPrefixNat, hiBitsNat, bitVal]
  | m + 1 => by
    rw [bitsPrefixNat, bitsPrefixNat_succ_eq_hiBitsNat bits m, hiBitsNat]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
    simp only [bitVal, hpow]
    ring

private theorem hiBitsNat_add_three {k : Nat} (bits : Vector F k) (w : Nat) :
    hiBitsNat bits (3 * (w + 1)) =
      hiBitsNat bits (3 * w) +
        (bitVal bits (3 * w + 1) + 2 * bitVal bits (3 * w + 2) + 4 * bitVal bits (3 * w + 3)) *
          8 ^ w := by
  have h1 : 3 * (w + 1) = 3 * w + 3 := by omega
  rw [h1]
  simp only [hiBitsNat]
  have hpow8 : 2 ^ (3 * w) = 8 ^ w := by rw [Nat.pow_mul]
  have hp1 : 2 ^ (3 * w + 1) = 2 * 8 ^ w := by rw [Nat.pow_succ, hpow8]; ring
  have hp2 : 2 ^ (3 * w + 2) = 4 * 8 ^ w := by rw [Nat.pow_succ, hp1]; ring
  rw [hpow8, hp1, hp2]; ring

private def selectPoint4Native (b0 b1 : F)
    (tbl : CurvePoint F × CurvePoint F × CurvePoint F × CurvePoint F) : CurvePoint F :=
  let lo := if b0 = 1 then tbl.2.1 else tbl.1
  let hi := if b0 = 1 then tbl.2.2.2 else tbl.2.2.1
  if b1 = 1 then hi else lo

private def selectSignedOdd3Native (b0 b1 b2 : F)
    (tbl : CurvePoint F × CurvePoint F × CurvePoint F × CurvePoint F) : CurvePoint F :=
  let s0 := if b2 = 1 then b0 else 1 - b0
  let s1 := if b2 = 1 then b1 else 1 - b1
  let q := selectPoint4Native s0 s1 tbl
  if b2 = 1 then q else pointNeg q

private theorem selectPoint4_triple
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (b0 b1 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectPoint4 selectPt' b0 b1 tbl)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env =>
              IsBool (b0.eval env) ∧ IsBool (b1.eval env)
          | .causal noPub =>
              b0.wfBelow noPub n ∧ b1.wfBelow noPub n ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.1 ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.2.1 ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.2.2.1 ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.2.2.2) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := CurvePoint) env r =
                  selectPoint4Native (b0.eval env) (b1.eval env)
                    (evalShape (In := CurvePoint) env tbl.1,
                     evalShape (In := CurvePoint) env tbl.2.1,
                     evalShape (In := CurvePoint) env tbl.2.2.1,
                     evalShape (In := CurvePoint) env tbl.2.2.2)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) →
          post r mode m)
      post eposts := by
  have hsS := hs.spec
  unfold selectPoint4
  sym =>
    vcgen [hsS]
    all_goals tactic =>
      clear hsS
      split_cmode
      all_goals (
        simp only [selectPointSpec] at *
        first
        | solve_wfBelow
        | (rename_i hpre _ _ hlast; exact hpre.2 _ _ (by omega) (by grind [selectPoint4Native]))
        | grind)

private theorem selectSignedOdd3_triple
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (b0 b1 b2 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectSignedOdd3 selectPt' b0 b1 b2 tbl)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env =>
              IsBool (b0.eval env) ∧ IsBool (b1.eval env) ∧ IsBool (b2.eval env)
          | .causal noPub =>
              b0.wfBelow noPub n ∧ b1.wfBelow noPub n ∧ b2.wfBelow noPub n ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.1 ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.2.1 ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.2.2.1 ∧
              AllWires.all (Lin.wfBelow noPub n) tbl.2.2.2) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := CurvePoint) env r =
                  selectSignedOdd3Native (b0.eval env) (b1.eval env) (b2.eval env)
                    (evalShape (In := CurvePoint) env tbl.1,
                     evalShape (In := CurvePoint) env tbl.2.1,
                     evalShape (In := CurvePoint) env tbl.2.2.1,
                     evalShape (In := CurvePoint) env tbl.2.2.2)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) →
          post r mode m)
      post eposts := by
  have h4S := selectPoint4_triple hs
  unfold selectSignedOdd3
  sym =>
    vcgen [h4S]
    all_goals tactic =>
      clear h4S
      split_cmode
      all_goals first
        | solve_wfBelow
        | grind
        | ( rename_i env hpre hs0 hs1 hq hy
            refine hpre.2 _ _ (by omega) ?_
            unfold selectSignedOdd3Native
            have hqx := congrArg CurvePoint.x hq
            have hqy := congrArg CurvePoint.y hq
            have hqi := congrArg CurvePoint.isInf hq
            dsimp only at hqx hqy hqi
            rcases hpre.1.2.2 with h2 | h2
            · simp only [h2, zero_ne_one, ↓reduceIte] at hs0 hs1 hy ⊢
              ext
              · simpa [pointNeg, hs0, hs1] using hqx
              · simpa [pointNeg, hs0, hs1, hqy] using hy
              · simpa [pointNeg, hs0, hs1] using hqi
            · simp only [h2, ↓reduceIte] at hs0 hs1 hy ⊢
              ext
              · simpa [hs0, hs1] using hqx
              · simpa [hs0, hs1, hqy] using hy
              · simpa [hs0, hs1] using hqi)

private theorem onCurve_selectPoint4Native {b : F} {b0 b1 : F}
    {tbl : CurvePoint F × CurvePoint F × CurvePoint F × CurvePoint F}
    (h1 : onCurve b tbl.1) (h3 : onCurve b tbl.2.1)
    (h5 : onCurve b tbl.2.2.1) (h7 : onCurve b tbl.2.2.2) :
    onCurve b (selectPoint4Native b0 b1 tbl) := by
  unfold selectPoint4Native
  by_cases hb1 : b1 = 1 <;> by_cases hb0 : b0 = 1 <;> simp [hb1, hb0, h1, h3, h5, h7]

private theorem onCurve_selectSignedOdd3Native {b : F} {b0 b1 b2 : F}
    {tbl : CurvePoint F × CurvePoint F × CurvePoint F × CurvePoint F}
    (h1 : onCurve b tbl.1) (h3 : onCurve b tbl.2.1)
    (h5 : onCurve b tbl.2.2.1) (h7 : onCurve b tbl.2.2.2) :
    onCurve b (selectSignedOdd3Native b0 b1 b2 tbl) := by
  unfold selectSignedOdd3Native
  by_cases hb2 : b2 = 1
  · simp only [hb2, ↓reduceIte]
    exact onCurve_selectPoint4Native h1 h3 h5 h7
  · simp only [hb2, ↓reduceIte]
    exact onCurve_pointNeg (onCurve_selectPoint4Native h1 h3 h5 h7)

private theorem toWeierstrassPoint_selectSignedOdd3Native {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p)
    (p3 p5 p7 : CurvePoint F)
    (hp3 : onCurve b p3) (hp5 : onCurve b p5) (hp7 : onCurve b p7)
    (hW3 : toWeierstrassPoint h3 hb p3 hp3 = (3 : Nat) • toWeierstrassPoint h3 hb p hp)
    (hW5 : toWeierstrassPoint h3 hb p5 hp5 = (5 : Nat) • toWeierstrassPoint h3 hb p hp)
    (hW7 : toWeierstrassPoint h3 hb p7 hp7 = (7 : Nat) • toWeierstrassPoint h3 hb p hp)
    {b0 b1 b2 : F} (hb0 : IsBool b0) (hb1 : IsBool b1) (hb2 : IsBool b2) :
    toWeierstrassPoint h3 hb (selectSignedOdd3Native b0 b1 b2 (p, p3, p5, p7))
        (onCurve_selectSignedOdd3Native hp hp3 hp5 hp7) =
      (((2 * ((if b0 = 1 then 1 else 0) + 2 * (if b1 = 1 then 1 else 0) +
          4 * (if b2 = 1 then 1 else 0)) : Int) - 7)) • toWeierstrassPoint h3 hb p hp := by
  set W := toWeierstrassPoint h3 hb p hp
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
  · -- b0=0, b1=0, b2=0 => -7P
    have hEq : selectSignedOdd3Native (0 : F) 0 0 (p, p3, p5, p7) = pointNeg p7 := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointNeg hp7) hEq,
      toWeierstrassPoint_neg h3 hb p7 hp7, hW7]
    simp only [zero_ne_one, ↓reduceIte, ← natCast_zsmul, ← neg_zsmul]; norm_num
  · -- b0=0, b1=0, b2=1 => +1P
    have hEq : selectSignedOdd3Native (0 : F) 0 1 (p, p3, p5, p7) = p := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ hp hEq]
    simp only [zero_ne_one, ↓reduceIte]; norm_num; rfl
  · -- b0=0, b1=1, b2=0 => -3P
    have hEq : selectSignedOdd3Native (0 : F) 1 0 (p, p3, p5, p7) = pointNeg p3 := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointNeg hp3) hEq,
      toWeierstrassPoint_neg h3 hb p3 hp3, hW3]
    simp only [zero_ne_one, ↓reduceIte, ← natCast_zsmul, ← neg_zsmul]; norm_num
  · -- b0=0, b1=1, b2=1 => +5P
    have hEq : selectSignedOdd3Native (0 : F) 1 1 (p, p3, p5, p7) = p5 := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ hp5 hEq, hW5]
    simp only [zero_ne_one, ↓reduceIte, ← natCast_zsmul]; norm_num
  · -- b0=1, b1=0, b2=0 => -5P
    have hEq : selectSignedOdd3Native (1 : F) 0 0 (p, p3, p5, p7) = pointNeg p5 := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointNeg hp5) hEq,
      toWeierstrassPoint_neg h3 hb p5 hp5, hW5]
    simp only [zero_ne_one, ↓reduceIte, ← natCast_zsmul, ← neg_zsmul]; norm_num
  · -- b0=1, b1=0, b2=1 => +3P
    have hEq : selectSignedOdd3Native (1 : F) 0 1 (p, p3, p5, p7) = p3 := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ hp3 hEq, hW3]
    simp only [zero_ne_one, ↓reduceIte, ← natCast_zsmul]; norm_num
  · -- b0=1, b1=1, b2=0 => -1P
    have hEq : selectSignedOdd3Native (1 : F) 1 0 (p, p3, p5, p7) = pointNeg p := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointNeg hp) hEq,
      toWeierstrassPoint_neg h3 hb p hp]
    simp only [zero_ne_one, ↓reduceIte]; norm_num; rfl
  · -- b0=1, b1=1, b2=1 => +7P
    have hEq : selectSignedOdd3Native (1 : F) 1 1 (p, p3, p5, p7) = p7 := by
      simp [selectSignedOdd3Native, selectPoint4Native]
    rw [toWeierstrassPoint_congr h3 hb _ hp7 hEq, hW7]
    simp only [↓reduceIte, ← natCast_zsmul]; norm_num


private structure OddTableValid {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (tbl : CurvePoint F × CurvePoint F × CurvePoint F × CurvePoint F) : Prop where
  hp : onCurve b tbl.1
  hp3 : onCurve b tbl.2.1
  hp5 : onCurve b tbl.2.2.1
  hp7 : onCurve b tbl.2.2.2
  hW3 : toWeierstrassPoint h3 hb tbl.2.1 hp3 = (3 : Nat) • toWeierstrassPoint h3 hb tbl.1 hp
  hW5 : toWeierstrassPoint h3 hb tbl.2.2.1 hp5 = (5 : Nat) • toWeierstrassPoint h3 hb tbl.1 hp
  hW7 : toWeierstrassPoint h3 hb tbl.2.2.2 hp7 = (7 : Nat) • toWeierstrassPoint h3 hb tbl.1 hp

private abbrev evalTbl (env : Env F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F)) :
    CurvePoint F × CurvePoint F × CurvePoint F × CurvePoint F :=
  (evalShape (In := CurvePoint) env tbl.1,
   evalShape (In := CurvePoint) env tbl.2.1,
   evalShape (In := CurvePoint) env tbl.2.2.1,
   evalShape (In := CurvePoint) env tbl.2.2.2)

private theorem oddWindow_step_weierstrass {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k w : Nat} (hw : 3 * (w + 1) + 1 ≤ k)
    {bits : Vector F k} (hbits : ∀ (i : Nat) (hi : i < k), IsBool bits[i])
    {tbl : CurvePoint F × CurvePoint F × CurvePoint F × CurvePoint F}
    (htbl : OddTableValid h3 hb tbl)
    {acc d1 d2 d3 term next : CurvePoint F} {v : Nat}
    (hacc : onCurve b acc)
    (hWacc : toWeierstrassPoint h3 hb acc hacc =
      (2 * v + 1 : Nat) • toWeierstrassPoint h3 hb tbl.1 htbl.hp)
    (hd1 : d1 = pointDouble acc)
    (hd2 : d2 = pointDouble d1)
    (hd3 : d3 = pointDouble d2)
    (hterm : term = selectSignedOdd3Native bits[3 * w + 1] bits[3 * w + 2] bits[3 * w + 3] tbl)
    (hnext : next = pointAdd d3 term) :
    ∃ hnextC : onCurve b next,
      toWeierstrassPoint h3 hb next hnextC =
        (2 * (8 * v + (bitVal bits (3 * w + 1) + 2 * bitVal bits (3 * w + 2) +
          4 * bitVal bits (3 * w + 3))) + 1 : Nat) •
          toWeierstrassPoint h3 hb tbl.1 htbl.hp := by
  have hd1C : onCurve b d1 := hd1 ▸ onCurve_pointDouble hacc
  have hd2C : onCurve b d2 := hd2 ▸ onCurve_pointDouble hd1C
  have hd3C : onCurve b d3 := hd3 ▸ onCurve_pointDouble hd2C
  have htermC : onCurve b term :=
    hterm ▸ onCurve_selectSignedOdd3Native htbl.hp htbl.hp3 htbl.hp5 htbl.hp7
  have hnextC : onCurve b next := hnext ▸ onCurve_pointAdd hd3C htermC
  refine ⟨hnextC, ?_⟩
  set W := toWeierstrassPoint h3 hb tbl.1 htbl.hp
  have hWd3 : toWeierstrassPoint h3 hb d3 hd3C = (8 * (2 * v + 1) : Nat) • W := by
    have h1 : toWeierstrassPoint h3 hb d1 hd1C = 2 • toWeierstrassPoint h3 hb acc hacc := by
      rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hacc) hd1,
        toWeierstrassPoint_double h3 hb _ hacc, two_nsmul]
    have h2 : toWeierstrassPoint h3 hb d2 hd2C = 2 • toWeierstrassPoint h3 hb d1 hd1C := by
      rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hd1C) hd2,
        toWeierstrassPoint_double h3 hb _ hd1C, two_nsmul]
    have h3' : toWeierstrassPoint h3 hb d3 hd3C = 2 • toWeierstrassPoint h3 hb d2 hd2C := by
      rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hd2C) hd3,
        toWeierstrassPoint_double h3 hb _ hd2C, two_nsmul]
    rw [h3', h2, h1, hWacc, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
  have hb0 := hbits (3 * w + 1) (by omega)
  have hb1 := hbits (3 * w + 2) (by omega)
  have hb2 := hbits (3 * w + 3) (by omega)
  have hWterm : toWeierstrassPoint h3 hb term htermC =
      ((2 * (bitVal bits (3 * w + 1) + 2 * bitVal bits (3 * w + 2) +
        4 * bitVal bits (3 * w + 3)) : Int) - 7) • W := by
    have hraw := toWeierstrassPoint_selectSignedOdd3Native h3 hb _ htbl.hp _ _ _
      htbl.hp3 htbl.hp5 htbl.hp7 htbl.hW3 htbl.hW5 htbl.hW7 hb0 hb1 hb2
    have hg0 : bitVal bits (3 * w + 1) = if bits[3 * w + 1] = 1 then 1 else 0 := by
      simp [bitVal, Vector.getD, show 3 * w + 1 < k by omega]
    have hg1 : bitVal bits (3 * w + 2) = if bits[3 * w + 2] = 1 then 1 else 0 := by
      simp [bitVal, Vector.getD, show 3 * w + 2 < k by omega]
    have hg2 : bitVal bits (3 * w + 3) = if bits[3 * w + 3] = 1 then 1 else 0 := by
      simp [bitVal, Vector.getD, show 3 * w + 3 < k by omega]
    rw [hg0, hg1, hg2,
      toWeierstrassPoint_congr h3 hb _
        (onCurve_selectSignedOdd3Native htbl.hp htbl.hp3 htbl.hp5 htbl.hp7) hterm,
      hraw]
    congr 1
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
      simp [h0, h1, h2]
  set dNat := bitVal bits (3 * w + 1) + 2 * bitVal bits (3 * w + 2) + 4 * bitVal bits (3 * w + 3)
  rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hd3C htermC) hnext,
    toWeierstrassPoint_add h3 hb hd3C htermC, hWd3, hWterm,
    show (8 * (2 * v + 1) : Nat) • W = ((8 * (2 * v + 1) : Nat) : Int) • W from
      (natCast_zsmul W _).symm,
    show (2 * (8 * v + dNat) + 1 : Nat) • W = ((2 * (8 * v + dNat) + 1 : Nat) : Int) • W from
      (natCast_zsmul W _).symm,
    ← add_zsmul]
  congr 1; dsimp only [dNat]; push_cast; ring

private theorem scalarMulBitsOddWindowAux_triple {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (bits : Vector (Lin F) k)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F)) :
    ∀ (numWins : Nat) (hw : 3 * numWins + 1 ≤ k) (acc : CurvePoint (Lin F))
      (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (scalarMulBitsOddWindowAux double' add' selectPt' bits tbl numWins hw acc)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env =>
                (∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env)) ∧
                OddTableValid h3 hb (evalTbl env tbl) ∧
                onCurve b (evalShape (In := CurvePoint) env acc)
            | .causal noPub =>
                (∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
                AllWires.all (Lin.wfBelow noPub n) tbl.1 ∧
                AllWires.all (Lin.wfBelow noPub n) tbl.2.1 ∧
                AllWires.all (Lin.wfBelow noPub n) tbl.2.2.1 ∧
                AllWires.all (Lin.wfBelow noPub n) tbl.2.2.2 ∧
                AllWires.all (Lin.wfBelow noPub n) acc) ∧
          ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  ∀ (htbl : OddTableValid h3 hb (evalTbl env tbl))
                    (hacc : onCurve b (evalShape (In := CurvePoint) env acc)) (v : Nat),
                    toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env acc) hacc =
                      (2 * v + 1 : Nat) •
                        toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) htbl.hp →
                    ∃ hout : onCurve b (evalShape (In := CurvePoint) env r),
                      toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env r) hout =
                        (2 * (v * 8 ^ numWins + hiBitsNat (bits.map (Lin.eval env)) (3 * numWins)) +
                          1 : Nat) •
                          toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) htbl.hp
              | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) →
            post r mode m)
        post eposts
  | 0, _, acc, post, eposts => by
      unfold scalarMulBitsOddWindowAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre
              refine hpre.2 acc _ (Nat.le_refl _) (fun htbl hacc v hWacc => ⟨hacc, ?_⟩)
              simpa [hiBitsNat] using hWacc
            case causal.false | causal.true =>
              rename_i hpre
              exact hpre.2 acc _ (Nat.le_refl _) hpre.1.2.2.2.2.2
  | w + 1, hw, acc, post, eposts => by
      have hdS := hd.spec
      have haS := ha.spec
      have hsTerm := selectSignedOdd3_triple hs
      have hih := scalarMulBitsOddWindowAux_triple h3 hb hd ha hs bits tbl w (by omega)
      unfold scalarMulBitsOddWindowAux
      sym =>
        vcgen [hdS, haS, hsTerm, hih]
        · tactic =>
            clear hdS haS hsTerm hih
            split_cmode
            case sound =>
              rename_i env hpre
              exact ⟨hpre.1.2.2.1, fun h => (hpre.1.2.2.2.2 h).2⟩
            case complete =>
              rename_i env hpre
              exact ⟨⟨hpre.1.2.2.1, fun h => (hpre.1.2.2.2.2 h).2⟩, trivial⟩
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hdS haS hsTerm hih
            split_cmode
            case sound =>
              rename_i env hpre hD1
              simp only [pointDoubleCanonSpec] at hD1
              have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
                dsimp only [evalShape, Shape.map]; rw [hD1]; exact onCurve_pointDouble hpre.1.2.2
              exact ⟨h1C.1, fun h => (h1C.2.2 h).2⟩
            case complete =>
              rename_i env hpre hD1
              simp only [pointDoubleCanonSpec] at hD1
              have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
                dsimp only [evalShape, Shape.map]; rw [hD1]; exact onCurve_pointDouble hpre.1.2.2
              exact ⟨⟨h1C.1, fun h => (h1C.2.2 h).2⟩, trivial⟩
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hdS haS hsTerm hih
            split_cmode
            case sound =>
              rename_i env hpre hD1 hD2
              simp only [pointDoubleCanonSpec] at hD1 hD2
              have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
                dsimp only [evalShape, Shape.map]; rw [hD1]; exact onCurve_pointDouble hpre.1.2.2
              have h2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
                dsimp only [evalShape, Shape.map]; rw [hD2]; exact onCurve_pointDouble h1C
              exact ⟨h2C.1, fun h => (h2C.2.2 h).2⟩
            case complete =>
              rename_i env hpre hD1 hD2
              simp only [pointDoubleCanonSpec] at hD1 hD2
              have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
                dsimp only [evalShape, Shape.map]; rw [hD1]; exact onCurve_pointDouble hpre.1.2.2
              have h2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
                dsimp only [evalShape, Shape.map]; rw [hD2]; exact onCurve_pointDouble h1C
              exact ⟨⟨h2C.1, fun h => (h2C.2.2 h).2⟩, trivial⟩
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hdS haS hsTerm hih
            split_cmode
            case sound | complete =>
              rename_i env hpre _ _ _
              exact ⟨hpre.1.1 (3 * w + 1) (by omega),
                     hpre.1.1 (3 * w + 2) (by omega),
                     hpre.1.1 (3 * w + 3) (by omega)⟩
            case causal.false | causal.true =>
              rename_i hpre _ _ _
              refine ⟨(hpre.1.1 (3 * w + 1) (by omega)).mono (by omega),
                      (hpre.1.1 (3 * w + 2) (by omega)).mono (by omega),
                      (hpre.1.1 (3 * w + 3) (by omega)).mono (by omega), ?_⟩
              solve_wfBelow
        · tactic =>
            clear hdS haS hsTerm hih
            split_cmode
            case sound =>
              rename_i env hpre hD1 hD2 hD3 hT
              simp only [pointDoubleCanonSpec, pointAddSpec] at hD1 hD2 hD3 ⊢
              have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
                dsimp only [evalShape, Shape.map]; rw [hD1]; exact onCurve_pointDouble hpre.1.2.2
              have h2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
                dsimp only [evalShape, Shape.map]; rw [hD2]; exact onCurve_pointDouble h1C
              have h3C : onCurve b (evalShape (In := CurvePoint) env d3) := by
                dsimp only [evalShape, Shape.map]; rw [hD3]; exact onCurve_pointDouble h2C
              have hTC : onCurve b (evalShape (In := CurvePoint) env term) := by
                dsimp only [evalShape, Shape.map]; rw [hT]
                exact onCurve_selectSignedOdd3Native hpre.1.2.1.hp hpre.1.2.1.hp3
                  hpre.1.2.1.hp5 hpre.1.2.1.hp7
              exact ⟨h3C.1, hTC.1⟩
            case complete =>
              rename_i env hpre hD1 hD2 hD3 hT
              simp only [pointDoubleCanonSpec, pointAddSpec] at hD1 hD2 hD3 ⊢
              have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
                dsimp only [evalShape, Shape.map]; rw [hD1]; exact onCurve_pointDouble hpre.1.2.2
              have h2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
                dsimp only [evalShape, Shape.map]; rw [hD2]; exact onCurve_pointDouble h1C
              have h3C : onCurve b (evalShape (In := CurvePoint) env d3) := by
                dsimp only [evalShape, Shape.map]; rw [hD3]; exact onCurve_pointDouble h2C
              have hTC : onCurve b (evalShape (In := CurvePoint) env term) := by
                dsimp only [evalShape, Shape.map]; rw [hT]
                exact onCurve_selectSignedOdd3Native hpre.1.2.1.hp hpre.1.2.1.hp3
                  hpre.1.2.1.hp5 hpre.1.2.1.hp7
              exact ⟨⟨h3C.1, hTC.1⟩, trivial⟩
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hdS haS hsTerm hih
            split_cmode
            case sound | complete =>
              rename_i env hpre hD1 hD2 hD3 hT hA
              simp only [pointDoubleCanonSpec, pointAddSpec] at hD1 hD2 hD3 hA
              have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
                dsimp only [evalShape, Shape.map]; rw [hD1]; exact onCurve_pointDouble hpre.1.2.2
              have h2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
                dsimp only [evalShape, Shape.map]; rw [hD2]; exact onCurve_pointDouble h1C
              have h3C : onCurve b (evalShape (In := CurvePoint) env d3) := by
                dsimp only [evalShape, Shape.map]; rw [hD3]; exact onCurve_pointDouble h2C
              have hTC : onCurve b (evalShape (In := CurvePoint) env term) := by
                dsimp only [evalShape, Shape.map]; rw [hT]
                exact onCurve_selectSignedOdd3Native hpre.1.2.1.hp hpre.1.2.1.hp3
                  hpre.1.2.1.hp5 hpre.1.2.1.hp7
              refine ⟨hpre.1.1, hpre.1.2.1, ?_⟩
              rw [hA]; exact onCurve_pointAdd h3C hTC
            case causal.false | causal.true =>
              rename_i hpre _ _ _ _ _
              refine ⟨fun i hi => (hpre.1.1 i hi).mono (by omega), ?_⟩
              solve_wfBelow
        · tactic =>
            clear hdS haS hsTerm hih
            split_cmode
            case sound | complete =>
              rename_i env hpre hD1 hD2 hD3 hT hA hrec
              simp only [pointDoubleCanonSpec, pointAddSpec] at hD1 hD2 hD3 hA
              refine hpre.2 _ _ (by omega) (fun htbl hacc v hWacc => ?_)
              have hstep := oddWindow_step_weierstrass h3 hb hw
                (bits := bits.map (Lin.eval env))
                (fun i hi => by simpa using hpre.1.1 i hi) htbl hacc hWacc hD1 hD2 hD3
                (by simpa [evalTbl] using hT) hA
              obtain ⟨hnextC, hWnext⟩ := hstep
              obtain ⟨hout, hWout⟩ := hrec htbl hnextC _ hWnext
              refine ⟨hout, ?_⟩
              rw [hWout, hiBitsNat_add_three]
              congr 1
              have hp8 : 8 ^ (w + 1) = 8 * 8 ^ w := by rw [Nat.pow_succ]; ring
              rw [hp8]; ring
            case causal.false | causal.true =>
              rename_i hpre _ _ _ _ _ hrec
              exact hpre.2 _ _ (by omega) hrec

private theorem scalarMulBitsAuxWith_canon_triple {b : F} {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint (Lin F))
      (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env =>
                onCurve b (evalShape (In := CurvePoint) env p) ∧
                (∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env)) ∧
                onCurve b (evalShape (In := CurvePoint) env acc)
            | .causal noPub =>
                AllWires.all (Lin.wfBelow noPub n) p ∧
                (∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
                AllWires.all (Lin.wfBelow noPub n) acc) ∧
          ∀ (r : CurvePoint (Lin F)) (s : Nat), n ≤ s →
            (match mode with
              | .sound env | .complete _ env =>
                  evalShape (In := CurvePoint) env r =
                    scalarMulBitsAux (evalShape (In := CurvePoint) env p)
                      (bits.map (Lin.eval env)) m hm (evalShape (In := CurvePoint) env acc)
              | .causal noPub => AllWires.all (Lin.wfBelow noPub s) r) →
            post r mode s)
        post eposts
  | 0, _, acc, post, eposts => by
      unfold scalarMulBitsAuxWith
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 acc _ (Nat.le_refl _) (by grind [scalarMulBitsAux]))
  | m + 1, hm, acc, post, eposts => by
      have hdS := hd.spec
      have haS := ha.spec
      have hsS := hs.spec
      have hih := scalarMulBitsAuxWith_canon_triple (b := b) hd ha hs p bits m (Nat.le_of_succ_le hm)
      unfold scalarMulBitsAuxWith
      sym =>
        vcgen [hdS, haS, hsS, hih]
        · tactic =>
            clear hdS haS hsS hih
            split_cmode
            case sound => rename_i env hpre; exact ⟨hpre.1.2.2.1, fun h => (hpre.1.2.2.2.2 h).2⟩
            case complete => rename_i env hpre; exact ⟨⟨hpre.1.2.2.1, fun h => (hpre.1.2.2.2.2 h).2⟩, trivial⟩
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hdS haS hsS hih
            split_cmode
            case sound =>
              rename_i env hpre hdbl
              simp only [pointDoubleCanonSpec, pointAddSpec] at hdbl ⊢
              have hdblC : onCurve b (evalShape (In := CurvePoint) env dbl) := by
                dsimp only [evalShape, Shape.map]; rw [hdbl]; exact onCurve_pointDouble hpre.1.2.2
              exact ⟨hdblC.1, hpre.1.1.1⟩
            case complete =>
              rename_i env hpre hdbl
              simp only [pointDoubleCanonSpec, pointAddSpec] at hdbl ⊢
              have hdblC : onCurve b (evalShape (In := CurvePoint) env dbl) := by
                dsimp only [evalShape, Shape.map]; rw [hdbl]; exact onCurve_pointDouble hpre.1.2.2
              exact ⟨⟨hdblC.1, hpre.1.1.1⟩, trivial⟩
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hdS haS hsS hih
            split_cmode
            case sound => rename_i env hpre _ _; exact hpre.1.2.1 m hm
            case complete => rename_i env hpre _ _; exact ⟨hpre.1.2.1 m hm, trivial⟩
            case causal.false | causal.true =>
              rename_i hpre _ _
              refine ⟨(hpre.1.2.1 m hm).mono (by omega), ?_⟩
              solve_wfBelow
        · tactic =>
            clear hdS haS hsS hih
            split_cmode
            case sound | complete =>
              rename_i env hpre hdbl hadd hsel
              simp only [pointDoubleCanonSpec, pointAddSpec, selectPointSpec] at hdbl hadd hsel
              refine ⟨hpre.1.1, hpre.1.2.1, ?_⟩
              have hdblC : onCurve b (evalShape (In := CurvePoint) env dbl) := by
                dsimp only [evalShape, Shape.map]; rw [hdbl]; exact onCurve_pointDouble hpre.1.2.2
              have haddC : onCurve b (evalShape (In := CurvePoint) env added) := by
                dsimp only [evalShape, Shape.map]; rw [hadd]; exact onCurve_pointAdd hdblC hpre.1.1
              rw [hsel]; split_ifs
              · exact haddC
              · exact hdblC
            case causal.false | causal.true =>
              rename_i hpre _ _ _
              refine ⟨?_, fun i hi => (hpre.1.2.1 i hi).mono (by omega), ?_⟩ <;> solve_wfBelow
        · tactic =>
            clear hdS haS hsS hih
            split_cmode
            case sound | complete =>
              rename_i env hpre hdbl hadd hsel hrec
              simp only [pointDoubleCanonSpec, pointAddSpec, selectPointSpec] at hdbl hadd hsel
              refine hpre.2 _ _ (by omega) ?_
              rw [hrec]
              simp only [scalarMulBitsAux, Vector.getElem_map]
              have hbm := hpre.1.2.1 m hm
              rw [hsel, hadd, hdbl]
              rcases hbm with h0 | h0 <;> simp [h0]
            case causal.false | causal.true =>
              rename_i hpre _ _ _ hrec
              exact hpre.2 _ _ (by omega) hrec

private theorem fastScalarMul_tail_weierstrass {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat} (hk : 4 ≤ k)
    {p accOdd accSub out : CurvePoint F} {bits : Vector F k}
    (hp : onCurve b p)
    (hbits : ∀ (i : Nat) (hi : i < k), IsBool bits[i])
    (hOddC : onCurve b accOdd)
    (hWOdd : toWeierstrassPoint h3 hb accOdd hOddC =
      (2 * hiBitsNat bits (k - 1) + 1 : Nat) • toWeierstrassPoint h3 hb p hp)
    (hSub : accSub = pointAdd accOdd (pointNeg p))
    (hFinal : out = if bits[0]'(by omega) = 1 then accOdd else accSub) :
    out = scalarMulBits p bits := by
  set W := toWeierstrassPoint h3 hb p hp
  have hNegC : onCurve b (pointNeg p) := onCurve_pointNeg hp
  have hSubC : onCurve b accSub := hSub ▸ onCurve_pointAdd hOddC hNegC
  have hOutC : onCurve b out := by rw [hFinal]; split_ifs <;> assumption
  have hWOut : toWeierstrassPoint h3 hb out hOutC = bitsToNat bits • W := by
    have hbitsEq : bitsToNat bits = bitVal bits 0 + 2 * hiBitsNat bits (k - 1) := by
      unfold bitsToNat
      have hpreEq : bitsPrefixNat bits k = bitsPrefixNat bits ((k - 1) + 1) := by congr 1; omega
      rw [hpreEq, bitsPrefixNat_succ_eq_hiBitsNat]
    have hg0 : bitVal bits 0 = if bits[0]'(by omega) = 1 then 1 else 0 := by
      simp [bitVal, Vector.getD, show 0 < k by omega]
    rw [hbitsEq, hg0]
    rcases hbits 0 (by omega) with h0 | h1
    · have hEq : out = accSub := by rw [hFinal, h0]; simp
      have hWsub : toWeierstrassPoint h3 hb accSub hSubC =
          toWeierstrassPoint h3 hb accOdd hOddC + (-W) := by
        rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hOddC hNegC) hSub,
          toWeierstrassPoint_add h3 hb hOddC hNegC, toWeierstrassPoint_neg h3 hb p hp]
      rw [toWeierstrassPoint_congr h3 hb _ hSubC hEq, hWsub, hWOdd, h0]
      simp only [zero_ne_one, ↓reduceIte, zero_add]
      rw [add_nsmul, one_nsmul, add_neg_cancel_right]
    · have hEq : out = accOdd := by rw [hFinal, h1]; simp
      rw [toWeierstrassPoint_congr h3 hb _ hOddC hEq, hWOdd, h1]
      simp only [↓reduceIte, Nat.add_comm]
  apply toWeierstrassPoint_injective h3 hb hOutC (onCurve_scalarMulBits hp)
  rw [hWOut, toWeierstrassPoint_scalarMulBits h3 hb p hp bits hbits]

private theorem oddTableValid_of_precomp {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p p2 p3 p5 p7 : CurvePoint F}
    (hp : onCurve b p)
    (hp2 : p2 = pointDouble p)
    (hp3 : p3 = pointAdd p2 p)
    (hp5 : p5 = pointAdd p3 p2)
    (hp7 : p7 = pointAdd p5 p2) :
    OddTableValid h3 hb (p, p3, p5, p7) := by
  have hp2C : onCurve b p2 := hp2 ▸ onCurve_pointDouble hp
  have hp3C : onCurve b p3 := hp3 ▸ onCurve_pointAdd hp2C hp
  have hp5C : onCurve b p5 := hp5 ▸ onCurve_pointAdd hp3C hp2C
  have hp7C : onCurve b p7 := hp7 ▸ onCurve_pointAdd hp5C hp2C
  set W := toWeierstrassPoint h3 hb p hp
  have hW2 : toWeierstrassPoint h3 hb p2 hp2C = (2 : Nat) • W := by
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hp) hp2,
      toWeierstrassPoint_double h3 hb _ hp, two_nsmul]
  have hW3 : toWeierstrassPoint h3 hb p3 hp3C = (3 : Nat) • W := by
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hp2C hp) hp3,
      toWeierstrassPoint_add h3 hb hp2C hp, hW2, ← succ_nsmul]
  have hW5 : toWeierstrassPoint h3 hb p5 hp5C = (5 : Nat) • W := by
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hp3C hp2C) hp5,
      toWeierstrassPoint_add h3 hb hp3C hp2C, hW3, hW2, ← add_nsmul]
  have hW7 : toWeierstrassPoint h3 hb p7 hp7C = (7 : Nat) • W := by
    rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hp5C hp2C) hp7,
      toWeierstrassPoint_add h3 hb hp5C hp2C, hW5, hW2, ← add_nsmul]
  exact ⟨hp, hp3C, hp5C, hp7C, hW3, hW5, hW7⟩

private theorem scalarMulBitsFastTail_triple {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat} (hk : 4 ≤ k)
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (inp : ScalarMulInput k (Lin F))
    (p3 p5 p7 acc0 : CurvePoint (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple
      (do
        let accOdd ← scalarMulBitsOddWindowAux double' add' selectPt' inp.bits
          (inp.point, p3, p5, p7) ((k - 1) / 3) (by omega) acc0
        let accSub ← add' (accOdd, pointNegGadget inp.point)
        selectPt' (inp.bits[0]'(by omega), (accOdd, accSub)))
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env =>
              (∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env)) ∧
              ∃ (htbl : OddTableValid h3 hb (evalTbl env (inp.point, p3, p5, p7)))
                (hacc0 : onCurve b (evalShape (In := CurvePoint) env acc0)) (v0 : Nat),
                toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env acc0) hacc0 =
                  (2 * v0 + 1 : Nat) •
                    toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env inp.point) htbl.hp ∧
                v0 * 8 ^ ((k - 1) / 3) +
                    hiBitsNat (inp.bits.map (Lin.eval env)) (3 * ((k - 1) / 3)) =
                  hiBitsNat (inp.bits.map (Lin.eval env)) (k - 1)
          | .causal noPub =>
              (∀ (i : Nat) (hi : i < k), inp.bits[i].wfBelow noPub n) ∧
              AllWires.all (Lin.wfBelow noPub n) inp.point ∧
              AllWires.all (Lin.wfBelow noPub n) p3 ∧
              AllWires.all (Lin.wfBelow noPub n) p5 ∧
              AllWires.all (Lin.wfBelow noPub n) p7 ∧
              AllWires.all (Lin.wfBelow noPub n) acc0) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := CurvePoint) env r =
                  scalarMulBits (evalShape (In := CurvePoint) env inp.point)
                    (inp.bits.map (Lin.eval env))
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) →
          post r mode m)
      post eposts := by
  have haS := ha.spec
  have hsS := hs.spec
  have hOdd := scalarMulBitsOddWindowAux_triple h3 hb hd ha hs inp.bits (inp.point, p3, p5, p7)
    ((k - 1) / 3) (by omega)
  sym =>
    vcgen [haS, hsS, hOdd]
    · tactic =>
        clear haS hsS hOdd
        split_cmode
        case sound | complete =>
          rename_i env hpre
          obtain ⟨hbits, htbl, hacc0, _, _, _⟩ := hpre.1
          exact ⟨hbits, htbl, hacc0⟩
        case causal.false | causal.true =>
          rename_i hpre
          exact hpre.1
    · tactic =>
        clear haS hsS hOdd
        split_cmode
        case sound =>
          rename_i env hpre hOddRes
          obtain ⟨_, htbl, hacc0, v0, hW0, _⟩ := hpre.1
          obtain ⟨hOddC, _⟩ := hOddRes htbl hacc0 v0 hW0
          have hNegC : onCurve b (evalShape (In := CurvePoint) env (pointNegGadget inp.point)) := by
            simpa [pointNegGadget, pointNeg] using onCurve_pointNeg htbl.hp
          exact ⟨hOddC.1, hNegC.1⟩
        case complete =>
          rename_i env hpre hOddRes
          obtain ⟨_, htbl, hacc0, v0, hW0, _⟩ := hpre.1
          obtain ⟨hOddC, _⟩ := hOddRes htbl hacc0 v0 hW0
          have hNegC : onCurve b (evalShape (In := CurvePoint) env (pointNegGadget inp.point)) := by
            simpa [pointNegGadget, pointNeg] using onCurve_pointNeg htbl.hp
          exact ⟨⟨hOddC.1, hNegC.1⟩, trivial⟩
        case causal.false | causal.true =>
          simp only [pointNegGadget, Lin.wfBelow_neg]
          solve_wfBelow
    · tactic =>
        clear haS hsS hOdd
        split_cmode
        case sound => rename_i env hpre _ _; exact hpre.1.1 0 (by omega)
        case complete => rename_i env hpre _ _; exact ⟨hpre.1.1 0 (by omega), trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _
          refine ⟨(hpre.1.1 0 (by omega)).mono (by omega), ?_⟩
          solve_wfBelow
    · tactic =>
        clear haS hsS hOdd
        split_cmode
        case sound | complete =>
          rename_i env hpre hOddRes hSub hFinal
          obtain ⟨hbits, htbl, hacc0, v0, hW0, hv0⟩ := hpre.1
          obtain ⟨hOddC, hWOdd⟩ := hOddRes htbl hacc0 v0 hW0
          rw [hv0] at hWOdd
          simp only [pointAddSpec, selectPointSpec] at hSub hFinal
          refine hpre.2 _ _ (by omega) ?_
          have hSub' : evalShape (In := CurvePoint) env accSub =
              pointAdd (evalShape (In := CurvePoint) env accOdd)
                (pointNeg (evalShape (In := CurvePoint) env inp.point)) := by
            simpa [pointNegGadget, pointNeg] using hSub
          exact fastScalarMul_tail_weierstrass h3 hb hk htbl.hp
            (fun i hi => by simpa using hbits i hi) hOddC hWOdd hSub'
            (by simpa [Vector.getElem_map] using hFinal)
        case causal.false | causal.true =>
          rename_i hpre _ _ hFinal
          exact hpre.2 _ _ (by omega) hFinal

theorem scalarMulBitsFastWith_relocVerified {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt') :
    (scalarMulBitsOnCurveSpec (F := F) (H := H) b (k := k)).RelocVerified
      (scalarMulBitsFastWith (k := k) double' add' selectPt') := by
  apply cwp_to_relocVerified
  intro inp
  unfold scalarMulBitsFastWith scalarMulBitsOnCurveSpec
  by_cases hk : 4 ≤ k
  · simp only [dite_eq_left hk]
    have hdS := hd.spec
    have haS := ha.spec
    have hsS := hs.spec
    have h4S := selectPoint4_triple hs
    have hTailS := scalarMulBitsFastTail_triple h3 hb hk hd ha hs inp
    have hdiv : 3 * ((k - 1) / 3) + (k - 1) % 3 = k - 1 := Nat.div_add_mod (k - 1) 3
    have hrem_lt : (k - 1) % 3 < 3 := Nat.mod_lt (k - 1) (by omega)
    have hpow8 : 2 ^ (3 * ((k - 1) / 3)) = 8 ^ ((k - 1) / 3) := by rw [Nat.pow_mul]
    by_cases hr0 : (k - 1) % 3 = 0
    · simp only [hr0, ↓reduceIte]
      sym =>
        vcgen [hdS, haS, hTailS]
        all_goals tactic =>
          clear hdS haS hsS h4S hTailS
          split_cmode
          case causal.false | causal.true =>
            first
            | solve_wfBelow
            | ( rename_i hpre _ _ _ _
                refine ⟨fun i hi => (hpre.2 i hi).mono (by omega), ?_⟩
                solve_wfBelow)
          all_goals (
            simp only [pointDoubleCanonSpec, pointAddSpec] at *
            first
            | assumption
            | ( rename_i env hpre
                have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                  first | exact hpre.1 | exact hpre.1.1
                first
                | exact ⟨hp.1, fun h => (hp.2.2 h).2⟩
                | exact ⟨⟨hp.1, fun h => (hp.2.2 h).2⟩, trivial⟩)
            | ( rename_i env hpre hP2
                have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                  first | exact hpre.1 | exact hpre.1.1
                have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                  dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                first | exact ⟨hp2C.1, hp.1⟩ | exact ⟨⟨hp2C.1, hp.1⟩, trivial⟩)
            | ( rename_i env hpre hP2 hP3
                have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                  first | exact hpre.1 | exact hpre.1.1
                have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                  dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
                  dsimp only [evalShape, Shape.map]; rw [hP3]; exact onCurve_pointAdd hp2C hp
                first | exact ⟨hp3C.1, hp2C.1⟩ | exact ⟨⟨hp3C.1, hp2C.1⟩, trivial⟩)
            | ( rename_i env hpre hP2 hP3 hP5
                have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                  first | exact hpre.1 | exact hpre.1.1
                have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                  dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
                  dsimp only [evalShape, Shape.map]; rw [hP3]; exact onCurve_pointAdd hp2C hp
                have hp5C : onCurve b (evalShape (In := CurvePoint) env p5) := by
                  dsimp only [evalShape, Shape.map]; rw [hP5]; exact onCurve_pointAdd hp3C hp2C
                first | exact ⟨hp5C.1, hp2C.1⟩ | exact ⟨⟨hp5C.1, hp2C.1⟩, trivial⟩)
            | ( rename_i env hpre hP2 hP3 hP5 hP7
                have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                  first | exact hpre.1 | exact hpre.1.1
                have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by
                  first | exact hpre.2 | exact hpre.1.2
                have hbits : ∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env) :=
                  fun i hi => by simpa using hbits0 ⟨i, hi⟩
                have htbl := oddTableValid_of_precomp h3 hb hp hP2 hP3 hP5 hP7
                have hk1 : 3 * ((k - 1) / 3) = k - 1 := by omega
                exact ⟨hbits, htbl, hp, 0, by simp, by simp [hk1]⟩))
    · by_cases hr1 : (k - 1) % 3 = 1
      · simp only [hr1, Nat.one_ne_zero, ↓reduceIte]
        sym =>
          vcgen [hdS, haS, hsS, hTailS]
          all_goals tactic =>
            clear hdS haS hsS h4S hTailS
            split_cmode
            case causal.false | causal.true =>
              first
              | solve_wfBelow
              | ( rename_i hpre _ _ _ _
                  refine ⟨(hpre.2 (k - 1) (by omega)).mono (by omega), ?_⟩
                  solve_wfBelow)
              | ( rename_i hpre _ _ _ _ _
                  refine ⟨fun i hi => (hpre.2 i hi).mono (by omega), ?_⟩
                  solve_wfBelow)
            all_goals (
              simp only [pointDoubleCanonSpec, pointAddSpec, selectPointSpec] at *
              first
              | assumption
              | ( rename_i env hpre
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  first
                  | exact ⟨hp.1, fun h => (hp.2.2 h).2⟩
                  | exact ⟨⟨hp.1, fun h => (hp.2.2 h).2⟩, trivial⟩)
              | ( rename_i env hpre hP2
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                    dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                  first | exact ⟨hp2C.1, hp.1⟩ | exact ⟨⟨hp2C.1, hp.1⟩, trivial⟩)
              | ( rename_i env hpre hP2 hP3
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                    dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                  have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
                    dsimp only [evalShape, Shape.map]; rw [hP3]; exact onCurve_pointAdd hp2C hp
                  first | exact ⟨hp3C.1, hp2C.1⟩ | exact ⟨⟨hp3C.1, hp2C.1⟩, trivial⟩)
              | ( rename_i env hpre hP2 hP3 hP5
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                    dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                  have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
                    dsimp only [evalShape, Shape.map]; rw [hP3]; exact onCurve_pointAdd hp2C hp
                  have hp5C : onCurve b (evalShape (In := CurvePoint) env p5) := by
                    dsimp only [evalShape, Shape.map]; rw [hP5]; exact onCurve_pointAdd hp3C hp2C
                  first | exact ⟨hp5C.1, hp2C.1⟩ | exact ⟨⟨hp5C.1, hp2C.1⟩, trivial⟩)
              | ( rename_i env hpre _ _ _ _
                  have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by
                    first | exact hpre.2 | exact hpre.1.2
                  have hbm : IsBool ((inp.bits[k - 1]'(by omega)).eval env) := by
                    simpa using hbits0 ⟨k - 1, by omega⟩
                  first | exact hbm | exact ⟨hbm, trivial⟩)
              | ( rename_i env hpre hP2 hP3 hP5 hP7 hSel
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by
                    first | exact hpre.2 | exact hpre.1.2
                  have hbits : ∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env) :=
                    fun i hi => by simpa using hbits0 ⟨i, hi⟩
                  have htbl := oddTableValid_of_precomp h3 hb hp hP2 hP3 hP5 hP7
                  have hk1 : k - 1 = 3 * ((k - 1) / 3) + 1 := by omega
                  have hg : bitVal (inp.bits.map (Lin.eval env)) (k - 1) =
                      if (inp.bits[k - 1]'(by omega)).eval env = 1 then 1 else 0 := by
                    simp [bitVal, Vector.getD, show k - 1 < k by omega]
                  rcases hbits (k - 1) (by omega) with h0 | h1
                  · have hEq : evalShape (In := CurvePoint) env acc0 =
                        evalShape (In := CurvePoint) env inp.point := by
                      dsimp only [evalShape, Shape.map]; rw [hSel, h0]; simp
                    dsimp only [evalShape, Shape.map] at hEq
                    exact ⟨hbits, htbl, hEq ▸ hp, 0,
                      by rw [toWeierstrassPoint_congr h3 hb _ hp hEq]; simp,
                      by (conv_rhs => rw [hk1]); rw [hiBitsNat, ← hk1, hg, h0]; simp⟩
                  · have hEq : evalShape (In := CurvePoint) env acc0 =
                        evalShape (In := CurvePoint) env p3 := by
                      dsimp only [evalShape, Shape.map]; rw [hSel, h1]; simp
                    dsimp only [evalShape, Shape.map] at hEq
                    exact ⟨hbits, htbl, hEq ▸ htbl.hp3, 1,
                      by rw [toWeierstrassPoint_congr h3 hb _ htbl.hp3 hEq, htbl.hW3]; rfl,
                      by (conv_rhs => rw [hk1]); rw [hiBitsNat, ← hk1, hg, h1]; simp [hpow8, Nat.add_comm]⟩))
      · simp only [hr0, hr1, ↓reduceIte]
        sym =>
          vcgen [hdS, haS, h4S, hTailS]
          all_goals tactic =>
            clear hdS haS hsS h4S hTailS
            split_cmode
            case causal.false | causal.true =>
              first
              | solve_wfBelow
              | ( rename_i hpre _ _ _ _
                  refine ⟨(hpre.2 (k - 2) (by omega)).mono (by omega),
                          (hpre.2 (k - 1) (by omega)).mono (by omega), ?_⟩
                  solve_wfBelow)
              | ( rename_i hpre _ _ _ _ _
                  refine ⟨fun i hi => (hpre.2 i hi).mono (by omega), ?_⟩
                  solve_wfBelow)
            all_goals (
              simp only [pointDoubleCanonSpec, pointAddSpec] at *
              first
              | assumption
              | ( rename_i env hpre
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  first
                  | exact ⟨hp.1, fun h => (hp.2.2 h).2⟩
                  | exact ⟨⟨hp.1, fun h => (hp.2.2 h).2⟩, trivial⟩)
              | ( rename_i env hpre hP2
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                    dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                  first | exact ⟨hp2C.1, hp.1⟩ | exact ⟨⟨hp2C.1, hp.1⟩, trivial⟩)
              | ( rename_i env hpre hP2 hP3
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                    dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                  have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
                    dsimp only [evalShape, Shape.map]; rw [hP3]; exact onCurve_pointAdd hp2C hp
                  first | exact ⟨hp3C.1, hp2C.1⟩ | exact ⟨⟨hp3C.1, hp2C.1⟩, trivial⟩)
              | ( rename_i env hpre hP2 hP3 hP5
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
                    dsimp only [evalShape, Shape.map]; rw [hP2]; exact onCurve_pointDouble hp
                  have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
                    dsimp only [evalShape, Shape.map]; rw [hP3]; exact onCurve_pointAdd hp2C hp
                  have hp5C : onCurve b (evalShape (In := CurvePoint) env p5) := by
                    dsimp only [evalShape, Shape.map]; rw [hP5]; exact onCurve_pointAdd hp3C hp2C
                  first | exact ⟨hp5C.1, hp2C.1⟩ | exact ⟨⟨hp5C.1, hp2C.1⟩, trivial⟩)
              | ( rename_i env hpre _ _ _ _
                  have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by
                    first | exact hpre.2 | exact hpre.1.2
                  exact ⟨by simpa using hbits0 ⟨k - 2, by omega⟩,
                         by simpa using hbits0 ⟨k - 1, by omega⟩⟩)
              | ( rename_i env hpre hP2 hP3 hP5 hP7 hSel4
                  have hp : onCurve b (evalShape (In := CurvePoint) env inp.point) := by
                    first | exact hpre.1 | exact hpre.1.1
                  have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by
                    first | exact hpre.2 | exact hpre.1.2
                  have hbits : ∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env) :=
                    fun i hi => by simpa using hbits0 ⟨i, hi⟩
                  have htbl := oddTableValid_of_precomp h3 hb hp hP2 hP3 hP5 hP7
                  have hk1 : k - 1 = 3 * ((k - 1) / 3) + 2 := by omega
                  have hg2 : bitVal (inp.bits.map (Lin.eval env)) (3 * ((k - 1) / 3) + 1) =
                      if (inp.bits[k - 2]'(by omega)).eval env = 1 then 1 else 0 := by
                    have heq : 3 * ((k - 1) / 3) + 1 = k - 2 := by omega
                    simp [bitVal, Vector.getD, heq, show k - 2 < k by omega]
                  have hg1 : bitVal (inp.bits.map (Lin.eval env)) (3 * ((k - 1) / 3) + 2) =
                      if (inp.bits[k - 1]'(by omega)).eval env = 1 then 1 else 0 := by
                    have heq : 3 * ((k - 1) / 3) + 2 = k - 1 := by omega
                    simp [bitVal, Vector.getD, heq, show k - 1 < k by omega]
                  rcases hbits (k - 2) (by omega) with h0 | h0 <;>
                  rcases hbits (k - 1) (by omega) with h1 | h1
                  · have hEq : evalShape (In := CurvePoint) env acc0 =
                        evalShape (In := CurvePoint) env inp.point := by
                      dsimp only [evalShape, Shape.map]; rw [hSel4]; simp [selectPoint4Native, h0, h1]
                    dsimp only [evalShape, Shape.map] at hEq
                    exact ⟨hbits, htbl, hEq ▸ hp, 0,
                      by rw [toWeierstrassPoint_congr h3 hb _ hp hEq]; simp,
                      by (conv_rhs => rw [hk1]); rw [hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]; simp⟩
                  · have hEq : evalShape (In := CurvePoint) env acc0 =
                        evalShape (In := CurvePoint) env p5 := by
                      dsimp only [evalShape, Shape.map]; rw [hSel4]; simp [selectPoint4Native, h0, h1]
                    dsimp only [evalShape, Shape.map] at hEq
                    exact ⟨hbits, htbl, hEq ▸ htbl.hp5, 2,
                      by rw [toWeierstrassPoint_congr h3 hb _ htbl.hp5 hEq, htbl.hW5]; rfl,
                      by (conv_rhs => rw [hk1])
                         rw [hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]
                         simp [hpow8, Nat.pow_succ]; ring⟩
                  · have hEq : evalShape (In := CurvePoint) env acc0 =
                        evalShape (In := CurvePoint) env p3 := by
                      dsimp only [evalShape, Shape.map]; rw [hSel4]; simp [selectPoint4Native, h0, h1]
                    dsimp only [evalShape, Shape.map] at hEq
                    exact ⟨hbits, htbl, hEq ▸ htbl.hp3, 1,
                      by rw [toWeierstrassPoint_congr h3 hb _ htbl.hp3 hEq, htbl.hW3]; rfl,
                      by (conv_rhs => rw [hk1])
                         rw [hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]
                         simp [hpow8, Nat.add_comm]⟩
                  · have hEq : evalShape (In := CurvePoint) env acc0 =
                        evalShape (In := CurvePoint) env p7 := by
                      dsimp only [evalShape, Shape.map]; rw [hSel4]; simp [selectPoint4Native, h0, h1]
                    dsimp only [evalShape, Shape.map] at hEq
                    exact ⟨hbits, htbl, hEq ▸ htbl.hp7, 3,
                      by rw [toWeierstrassPoint_congr h3 hb _ htbl.hp7 hEq, htbl.hW7]; rfl,
                      by (conv_rhs => rw [hk1])
                         rw [hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]
                         simp [hpow8, Nat.pow_succ]; ring⟩))
  · simp only [dite_eq_right hk, scalarMulBitsWith]
    have haux := scalarMulBitsAuxWith_canon_triple (b := b) hd ha hs inp.point inp.bits k (Nat.le_refl k)
    sym =>
      vcgen [haux]
      · tactic =>
          split_cmode
          case sound =>
            rename_i env hpre
            exact ⟨hpre.1, fun i hi => by simpa using hpre.2 ⟨i, hi⟩, onCurve_inf b⟩
          case complete =>
            rename_i env hpre
            exact ⟨hpre.1.1, fun i hi => by simpa using hpre.1.2 ⟨i, hi⟩, onCurve_inf b⟩
          case causal.false | causal.true =>
            rename_i hpre
            exact ⟨hpre.1, hpre.2, by simp [CurvePoint.infLin]⟩
      · tactic =>
          split_cmode
          case sound | complete =>
            rename_i hrec
            simpa [scalarMulBits, CurvePoint.infLin, CurvePoint.inf, evalShape_scalarMulInput] using hrec
          case causal.false | causal.true => exact ‹_›

theorem scalarMulBitsFast_relocVerified {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} :
    (scalarMulBitsOnCurveSpec (F := F) (H := H) b (k := k)).RelocVerified
      (scalarMulBitsFast (F := F) (H := H) (k := k)) :=
  scalarMulBitsFastWith_relocVerified h3 hb pointDoubleCanonGadget_relocVerified
    pointAddGadget_relocVerified selectPointIn_relocVerified

theorem scalarMulBitsFast_causal {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := ScalarMulInput k) (Out := CurvePoint)
      (scalarMulBitsFast (F := F) (H := H) (k := k)) :=
  (scalarMulBitsFast_relocVerified h3 hb).causal

end ScalarMulFast

end Lurk
