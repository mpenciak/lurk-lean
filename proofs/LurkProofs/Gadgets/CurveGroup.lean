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
theorem toWeierstrassPoint_scalarMulBits (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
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

private theorem selectPoint4_sound
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : Sound selectPt' selectPointSpec)
    (n : Nat) (env : Env F) (b0 b1 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hb0 : IsBool (b0.eval env)) (hb1 : IsBool (b1.eval env))
    (hc : ConstraintsHold env ((selectPoint4 selectPt' b0 b1 tbl).ops n)) :
    evalShape (In := CurvePoint) env ((selectPoint4 selectPt' b0 b1 tbl).output n) =
      selectPoint4Native (b0.eval env) (b1.eval env)
        (evalShape (In := CurvePoint) env tbl.1,
         evalShape (In := CurvePoint) env tbl.2.1,
         evalShape (In := CurvePoint) env tbl.2.2.1,
         evalShape (In := CurvePoint) env tbl.2.2.2) := by
  circuit_simp [selectPoint4] at hc ⊢
  obtain ⟨hcLo, hcHi, hcOut⟩ := hc
  have hLo := hs n env (b0, (tbl.2.1, tbl.1)) hb0 hcLo
  simp only [selectPointSpec, evalShape_both, evalShape_single] at hLo
  have hHi := hs _ env (b0, (tbl.2.2.2, tbl.2.2.1)) hb0 hcHi
  simp only [selectPointSpec, evalShape_both, evalShape_single] at hHi
  have hOut := hs _ env (b1, (_, _)) hb1 hcOut
  simp only [selectPointSpec, evalShape_both, evalShape_single] at hOut
  rw [hOut, hHi, hLo]
  rfl

private theorem selectPoint4_complete
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : Implements selectPt' selectPointSpec)
    (n : Nat) (h : H) (env : Env F) (b0 b1 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hb0 : IsBool (b0.eval env)) (hb1 : IsBool (b1.eval env))
    (hh : Honest h env n ((selectPoint4 selectPt' b0 b1 tbl).ops n)) :
    ConstraintsHold env ((selectPoint4 selectPt' b0 b1 tbl).ops n) := by
  circuit_simp [selectPoint4] at hh ⊢
  obtain ⟨hhLo, hhHi, hhOut⟩ := hh
  exact ⟨hs.complete _ h env _ hb0 trivial hhLo,
         hs.complete _ h env _ hb0 trivial hhHi,
         hs.complete _ h env _ hb1 trivial hhOut⟩

private theorem selectSignedOdd3_sound
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : Sound selectPt' selectPointSpec)
    (n : Nat) (env : Env F) (b0 b1 b2 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hb0 : IsBool (b0.eval env)) (hb1 : IsBool (b1.eval env)) (hb2 : IsBool (b2.eval env))
    (hc : ConstraintsHold env ((selectSignedOdd3 selectPt' b0 b1 b2 tbl).ops n)) :
    evalShape (In := CurvePoint) env ((selectSignedOdd3 selectPt' b0 b1 b2 tbl).output n) =
      selectSignedOdd3Native (b0.eval env) (b1.eval env) (b2.eval env)
        (evalShape (In := CurvePoint) env tbl.1,
         evalShape (In := CurvePoint) env tbl.2.1,
         evalShape (In := CurvePoint) env tbl.2.2.1,
         evalShape (In := CurvePoint) env tbl.2.2.2) := by
  circuit_simp [selectSignedOdd3, select] at hc ⊢
  obtain ⟨hS0, hS1, hcQ, hY⟩ := hc
  have hS0Eq : env.aux n = if b2.eval env = 1 then b0.eval env else 1 - b0.eval env := by
    rcases hb2 with h2 | h2
    · rw [h2, zero_mul] at hS0; simp only [h2, zero_ne_one, ↓reduceIte]; linear_combination -hS0
    · rw [h2, one_mul] at hS0; simp only [h2, ↓reduceIte]; linear_combination -hS0
  have hS1Eq : env.aux (n + 1) = if b2.eval env = 1 then b1.eval env else 1 - b1.eval env := by
    rcases hb2 with h2 | h2
    · rw [h2, zero_mul] at hS1; simp only [h2, zero_ne_one, ↓reduceIte]; linear_combination -hS1
    · rw [h2, one_mul] at hS1; simp only [h2, ↓reduceIte]; linear_combination -hS1
  have hs0Bool : IsBool ((Lin.var (.aux n)).eval env) := by
    simp only [Lin.eval, Env.get, hS0Eq]
    rcases hb2 with h2 | h2 <;> rcases hb0 with h0 | h0 <;> simp [IsBool, h2, h0]
  have hs1Bool : IsBool ((Lin.var (.aux (n + 1))).eval env) := by
    simp only [Lin.eval, Env.get, hS1Eq]
    rcases hb2 with h2 | h2 <;> rcases hb1 with h1 | h1 <;> simp [IsBool, h2, h1]
  have hQ := selectPoint4_sound hs (n + 1 + 1) env (.var (.aux n)) (.var (.aux (n + 1))) tbl
    hs0Bool hs1Bool hcQ
  set q := (selectPoint4 selectPt' (.var (.aux n)) (.var (.aux (n + 1))) tbl).output (n + 1 + 1)
  have hYEq : env.aux (n + 1 + 1 + (selectPoint4 selectPt' (.var (.aux n)) (.var (.aux (n + 1))) tbl).size (n + 1 + 1)) =
      if b2.eval env = 1 then q.y.eval env else -q.y.eval env := by
    rcases hb2 with h2 | h2
    · rw [h2, zero_mul] at hY; simp only [h2, zero_ne_one, ↓reduceIte]; linear_combination -hY
    · rw [h2, one_mul] at hY; simp only [h2, ↓reduceIte]; linear_combination -hY
  have hQx : q.x.eval env = (selectPoint4Native (if b2.eval env = 1 then b0.eval env else 1 - b0.eval env)
      (if b2.eval env = 1 then b1.eval env else 1 - b1.eval env)
      (evalShape (In := CurvePoint) env tbl.1, evalShape (In := CurvePoint) env tbl.2.1,
       evalShape (In := CurvePoint) env tbl.2.2.1, evalShape (In := CurvePoint) env tbl.2.2.2)).x := by
    have := congrArg CurvePoint.x hQ
    simpa [Lin.eval, Env.get, hS0Eq, hS1Eq] using this
  have hQy : q.y.eval env = (selectPoint4Native (if b2.eval env = 1 then b0.eval env else 1 - b0.eval env)
      (if b2.eval env = 1 then b1.eval env else 1 - b1.eval env)
      (evalShape (In := CurvePoint) env tbl.1, evalShape (In := CurvePoint) env tbl.2.1,
       evalShape (In := CurvePoint) env tbl.2.2.1, evalShape (In := CurvePoint) env tbl.2.2.2)).y := by
    have := congrArg CurvePoint.y hQ
    simpa [Lin.eval, Env.get, hS0Eq, hS1Eq] using this
  have hQinf : q.isInf.eval env = (selectPoint4Native (if b2.eval env = 1 then b0.eval env else 1 - b0.eval env)
      (if b2.eval env = 1 then b1.eval env else 1 - b1.eval env)
      (evalShape (In := CurvePoint) env tbl.1, evalShape (In := CurvePoint) env tbl.2.1,
       evalShape (In := CurvePoint) env tbl.2.2.1, evalShape (In := CurvePoint) env tbl.2.2.2)).isInf := by
    have := congrArg CurvePoint.isInf hQ
    simpa [Lin.eval, Env.get, hS0Eq, hS1Eq] using this
  unfold selectSignedOdd3Native
  rcases hb2 with h2 | h2
  · simp only [h2, zero_ne_one, ↓reduceIte] at hYEq ⊢
    ext
    · simpa [pointNeg, h2] using hQx
    · simpa [pointNeg, h2, hQy] using hYEq
    · simpa [pointNeg, h2] using hQinf
  · simp only [h2, ↓reduceIte] at hYEq ⊢
    ext
    · simpa [h2] using hQx
    · simpa [h2, hQy] using hYEq
    · simpa [h2] using hQinf

private theorem selectSignedOdd3_complete
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : Implements selectPt' selectPointSpec)
    (n : Nat) (h : H) (env : Env F) (b0 b1 b2 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hb0 : IsBool (b0.eval env)) (hb1 : IsBool (b1.eval env)) (hb2 : IsBool (b2.eval env))
    (hh : Honest h env n ((selectSignedOdd3 selectPt' b0 b1 b2 tbl).ops n)) :
    ConstraintsHold env ((selectSignedOdd3 selectPt' b0 b1 b2 tbl).ops n) := by
  circuit_simp [selectSignedOdd3, select] at hh ⊢
  obtain ⟨hhS0, hhS1, hhQ, hhY⟩ := hh
  have hs0Bool : IsBool ((Lin.var (.aux n)).eval env) := by
    simp only [Lin.eval, Env.get, hhS0]
    rcases hb2 with h2 | h2 <;> rcases hb0 with h0 | h0 <;> simp [IsBool, h2, h0]
  have hs1Bool : IsBool ((Lin.var (.aux (n + 1))).eval env) := by
    simp only [Lin.eval, Env.get, hhS1]
    rcases hb2 with h2 | h2 <;> rcases hb1 with h1 | h1 <;> simp [IsBool, h2, h1]
  have hcQ := selectPoint4_complete hs (n + 1 + 1) h env (.var (.aux n)) (.var (.aux (n + 1))) tbl
    hs0Bool hs1Bool hhQ
  refine ⟨?_, ?_, hcQ, ?_⟩
  · rw [hhS0]; rcases hb2 with h2 | h2 <;> simp [h2]
  · rw [hhS1]; rcases hb2 with h2 | h2 <;> simp [h2]
  · erw [hhY]; rcases hb2 with h2 | h2 <;> simp [h2]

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

private theorem scalarMulBitsOddWindowAux_sound {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Sound double' pointDoubleCanonSpec)
    (ha : Sound add' pointAddSpec)
    (hs : Sound selectPt' selectPointSpec)
    (env : Env F) (bits : Vector (Lin F) k)
    (hbits : ∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env))
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hp : onCurve b (evalShape (In := CurvePoint) env tbl.1))
    (hp3 : onCurve b (evalShape (In := CurvePoint) env tbl.2.1))
    (hp5 : onCurve b (evalShape (In := CurvePoint) env tbl.2.2.1))
    (hp7 : onCurve b (evalShape (In := CurvePoint) env tbl.2.2.2))
    (hW3 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.2.1) hp3 =
      (3 : Nat) • toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) hp)
    (hW5 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.2.2.1) hp5 =
      (5 : Nat) • toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) hp)
    (hW7 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.2.2.2) hp7 =
      (7 : Nat) • toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) hp) :
    ∀ (numWins : Nat) (hw : 3 * numWins + 1 ≤ k) (n : Nat) (acc : CurvePoint (Lin F))
      (hacc : onCurve b (evalShape (In := CurvePoint) env acc)) (v : Nat),
      toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env acc) hacc =
        (2 * v + 1 : Nat) • toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) hp →
      ConstraintsHold env ((scalarMulBitsOddWindowAux double' add' selectPt' bits tbl numWins hw acc).ops n) →
      ∃ (hout : onCurve b (evalShape (In := CurvePoint) env
          ((scalarMulBitsOddWindowAux double' add' selectPt' bits tbl numWins hw acc).output n))),
        toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env
            ((scalarMulBitsOddWindowAux double' add' selectPt' bits tbl numWins hw acc).output n)) hout =
          (2 * (v * 8 ^ numWins + hiBitsNat (bits.map (Lin.eval env)) (3 * numWins)) + 1 : Nat) •
            toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) hp
  | 0, _, n, acc, hacc, v, hWacc, _ => by
    refine ⟨by simpa [scalarMulBitsOddWindowAux] using hacc, ?_⟩
    simpa [scalarMulBitsOddWindowAux, hiBitsNat] using hWacc
  | w + 1, hw, n, acc, hacc, v, hWacc, hc => by
    circuit_simp [scalarMulBitsOddWindowAux] at hc ⊢
    obtain ⟨hcD1, hcD2, hcD3, hcTerm, hcAdd, hcRec⟩ := hc
    have hD1 := hd n env acc ⟨hacc.1, fun h => (hacc.2.2 h).2⟩ hcD1
    simp only [pointDoubleCanonSpec] at hD1
    set d1 := (double' acc).output n
    have hd1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
      rw [hD1]; exact onCurve_pointDouble hacc
    have hD2 := hd _ env d1 ⟨hd1C.1, fun h => (hd1C.2.2 h).2⟩ hcD2
    simp only [pointDoubleCanonSpec] at hD2
    set d2 := (double' d1).output _
    have hd2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
      rw [hD2]; exact onCurve_pointDouble hd1C
    have hD3 := hd _ env d2 ⟨hd2C.1, fun h => (hd2C.2.2 h).2⟩ hcD3
    simp only [pointDoubleCanonSpec] at hD3
    set d3 := (double' d2).output _
    have hd3C : onCurve b (evalShape (In := CurvePoint) env d3) := by
      rw [hD3]; exact onCurve_pointDouble hd2C
    have hb0 := hbits (3 * w + 1) (by omega)
    have hb1 := hbits (3 * w + 2) (by omega)
    have hb2 := hbits (3 * w + 3) (by omega)
    have hTerm := selectSignedOdd3_sound hs _ env
      (bits[3 * w + 1]'(by omega)) (bits[3 * w + 2]'(by omega)) (bits[3 * w + 3]'(by omega))
      tbl hb0 hb1 hb2 hcTerm
    set term := (selectSignedOdd3 selectPt'
      (bits[3 * w + 1]'(by omega)) (bits[3 * w + 2]'(by omega)) (bits[3 * w + 3]'(by omega)) tbl).output _
    have htermC : onCurve b (evalShape (In := CurvePoint) env term) := by
      rw [hTerm]; exact onCurve_selectSignedOdd3Native hp hp3 hp5 hp7
    have hAdd := ha _ env (d3, term) ⟨hd3C.1, htermC.1⟩ hcAdd
    simp only [pointAddSpec, evalShape_both] at hAdd
    set next := (add' (d3, term)).output _
    have hnextC : onCurve b (evalShape (In := CurvePoint) env next) := by
      rw [hAdd]; exact onCurve_pointAdd hd3C htermC
    set W := toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env tbl.1) hp
    have hWd3 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env d3) hd3C =
        (8 * (2 * v + 1) : Nat) • W := by
      have h1 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env d1) hd1C =
          2 • toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env acc) hacc := by
        rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hacc) hD1,
          toWeierstrassPoint_double h3 hb _ hacc, two_nsmul]
      have h2 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env d2) hd2C =
          2 • toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env d1) hd1C := by
        rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hd1C) hD2,
          toWeierstrassPoint_double h3 hb _ hd1C, two_nsmul]
      have h3' : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env d3) hd3C =
          2 • toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env d2) hd2C := by
        rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hd2C) hD3,
          toWeierstrassPoint_double h3 hb _ hd2C, two_nsmul]
      rw [h3', h2, h1, hWacc, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
    have hWterm : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env term) htermC =
        ((2 * (bitVal (bits.map (Lin.eval env)) (3 * w + 1) +
               2 * bitVal (bits.map (Lin.eval env)) (3 * w + 2) +
               4 * bitVal (bits.map (Lin.eval env)) (3 * w + 3)) : Int) - 7) • W := by
      have hraw := toWeierstrassPoint_selectSignedOdd3Native h3 hb _ hp _ _ _ hp3 hp5 hp7
        hW3 hW5 hW7 hb0 hb1 hb2
      have hg0 : bitVal (bits.map (Lin.eval env)) (3 * w + 1) =
          if (bits[3 * w + 1]'(by omega)).eval env = 1 then 1 else 0 := by
        simp [bitVal, Vector.getD, show 3 * w + 1 < k by omega]
      have hg1 : bitVal (bits.map (Lin.eval env)) (3 * w + 2) =
          if (bits[3 * w + 2]'(by omega)).eval env = 1 then 1 else 0 := by
        simp [bitVal, Vector.getD, show 3 * w + 2 < k by omega]
      have hg2 : bitVal (bits.map (Lin.eval env)) (3 * w + 3) =
          if (bits[3 * w + 3]'(by omega)).eval env = 1 then 1 else 0 := by
        simp [bitVal, Vector.getD, show 3 * w + 3 < k by omega]
      rw [hg0, hg1, hg2,
        toWeierstrassPoint_congr h3 hb _ (onCurve_selectSignedOdd3Native hp hp3 hp5 hp7) hTerm,
        hraw]
      congr 1
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
        simp [h0, h1, h2]
    set dNat := bitVal (bits.map (Lin.eval env)) (3 * w + 1) +
      2 * bitVal (bits.map (Lin.eval env)) (3 * w + 2) +
      4 * bitVal (bits.map (Lin.eval env)) (3 * w + 3)
    have hWnext : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env next) hnextC =
        (2 * (8 * v + dNat) + 1 : Nat) • W := by
      have haddW : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env next) hnextC =
          toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env d3) hd3C +
          toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env term) htermC := by
        rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hd3C htermC) hAdd,
          toWeierstrassPoint_add h3 hb hd3C htermC]
      rw [haddW, hWd3, hWterm]
      rw [show (8 * (2 * v + 1) : Nat) • W = ((8 * (2 * v + 1) : Nat) : Int) • W from (natCast_zsmul W _).symm]
      rw [show (2 * (8 * v + dNat) + 1 : Nat) • W = ((2 * (8 * v + dNat) + 1 : Nat) : Int) • W from (natCast_zsmul W _).symm]
      rw [← add_zsmul]
      congr 1; dsimp only [dNat]; push_cast; ring
    have ih := scalarMulBitsOddWindowAux_sound h3 hb hd ha hs env bits hbits tbl
      hp hp3 hp5 hp7 hW3 hW5 hW7 w (by omega) _ next hnextC (8 * v + dNat) hWnext hcRec
    obtain ⟨hout, hWout⟩ := ih
    refine ⟨hout, ?_⟩
    rw [hWout, hiBitsNat_add_three]
    congr 1
    have hp8 : 8 ^ (w + 1) = 8 * 8 ^ w := by rw [Nat.pow_succ]; ring
    rw [hp8]; dsimp only [dNat]; ring

private theorem scalarMulBitsOddWindowAux_complete {b : F} {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Implements double' pointDoubleCanonSpec)
    (ha : Implements add' pointAddSpec)
    (hs : Implements selectPt' selectPointSpec)
    (h : H) (env : Env F) (bits : Vector (Lin F) k)
    (hbits : ∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env))
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hp : onCurve b (evalShape (In := CurvePoint) env tbl.1))
    (hp3 : onCurve b (evalShape (In := CurvePoint) env tbl.2.1))
    (hp5 : onCurve b (evalShape (In := CurvePoint) env tbl.2.2.1))
    (hp7 : onCurve b (evalShape (In := CurvePoint) env tbl.2.2.2)) :
    ∀ (numWins : Nat) (hw : 3 * numWins + 1 ≤ k) (n : Nat) (acc : CurvePoint (Lin F)),
      onCurve b (evalShape (In := CurvePoint) env acc) →
      Honest h env n ((scalarMulBitsOddWindowAux double' add' selectPt' bits tbl numWins hw acc).ops n) →
      ConstraintsHold env ((scalarMulBitsOddWindowAux double' add' selectPt' bits tbl numWins hw acc).ops n)
  | 0, _, _, _, _, _ => by simp [scalarMulBitsOddWindowAux]
  | w + 1, hw, n, acc, hacc, hh => by
    circuit_simp [scalarMulBitsOddWindowAux] at hh ⊢
    obtain ⟨hhD1, hhD2, hhD3, hhTerm, hhAdd, hhRec⟩ := hh
    have hcD1 := hd.complete n h env acc ⟨hacc.1, fun h' => (hacc.2.2 h').2⟩ trivial hhD1
    have hD1 := hd.sound n env acc ⟨hacc.1, fun h' => (hacc.2.2 h').2⟩ hcD1
    simp only [pointDoubleCanonSpec] at hD1
    set d1 := (double' acc).output n
    have hd1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
      rw [hD1]; exact onCurve_pointDouble hacc
    have hcD2 := hd.complete _ h env d1 ⟨hd1C.1, fun h' => (hd1C.2.2 h').2⟩ trivial hhD2
    have hD2 := hd.sound _ env d1 ⟨hd1C.1, fun h' => (hd1C.2.2 h').2⟩ hcD2
    simp only [pointDoubleCanonSpec] at hD2
    set d2 := (double' d1).output _
    have hd2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
      erw [hD2]; exact onCurve_pointDouble hd1C
    have hcD3 := hd.complete _ h env d2 ⟨hd2C.1, fun h' => (hd2C.2.2 h').2⟩ trivial hhD3
    have hD3 := hd.sound _ env d2 ⟨hd2C.1, fun h' => (hd2C.2.2 h').2⟩ hcD3
    simp only [pointDoubleCanonSpec] at hD3
    set d3 := (double' d2).output _
    have hd3C : onCurve b (evalShape (In := CurvePoint) env d3) := by
      erw [hD3]; exact onCurve_pointDouble hd2C
    have hb0 := hbits (3 * w + 1) (by omega)
    have hb1 := hbits (3 * w + 2) (by omega)
    have hb2 := hbits (3 * w + 3) (by omega)
    have hcTerm := selectSignedOdd3_complete hs _ h env
      (bits[3 * w + 1]'(by omega)) (bits[3 * w + 2]'(by omega)) (bits[3 * w + 3]'(by omega))
      tbl hb0 hb1 hb2 hhTerm
    have hTerm := selectSignedOdd3_sound hs.sound _ env
      (bits[3 * w + 1]'(by omega)) (bits[3 * w + 2]'(by omega)) (bits[3 * w + 3]'(by omega))
      tbl hb0 hb1 hb2 hcTerm
    set term := (selectSignedOdd3 selectPt'
      (bits[3 * w + 1]'(by omega)) (bits[3 * w + 2]'(by omega)) (bits[3 * w + 3]'(by omega)) tbl).output _
    have htermC : onCurve b (evalShape (In := CurvePoint) env term) := by
      erw [hTerm]; exact onCurve_selectSignedOdd3Native hp hp3 hp5 hp7
    have hcAdd := ha.complete _ h env (d3, term) ⟨hd3C.1, htermC.1⟩ trivial hhAdd
    have hAdd := ha.sound _ env (d3, term) ⟨hd3C.1, htermC.1⟩ hcAdd
    simp only [pointAddSpec, evalShape_both] at hAdd
    set next := (add' (d3, term)).output _
    have hnextC : onCurve b (evalShape (In := CurvePoint) env next) := by
      erw [hAdd]; exact onCurve_pointAdd hd3C htermC
    exact ⟨hcD1, hcD2, hcD3, hcTerm, hcAdd,
      scalarMulBitsOddWindowAux_complete hd ha hs h env bits hbits tbl hp hp3 hp5 hp7
        w (by omega) _ next hnextC hhRec⟩

private theorem scalarMulBitsAuxWith_canon_sound {b : F} {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Sound double' pointDoubleCanonSpec)
    (ha : Sound add' pointAddSpec)
    (hs : Sound selectPt' selectPointSpec)
    (env : Env F) (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k)
    (hp : onCurve b (evalShape (In := CurvePoint) env p))
    (hbits : ∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat) (acc : CurvePoint (Lin F)),
      onCurve b (evalShape (In := CurvePoint) env acc) →
      ConstraintsHold env ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).ops n) →
      evalShape (In := CurvePoint) env
          ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).output n) =
        scalarMulBitsAux (evalShape (In := CurvePoint) env p) (bits.map (Lin.eval env)) m hm
          (evalShape (In := CurvePoint) env acc)
  | 0, _, _, _, _, _ => by simp [scalarMulBitsAuxWith, scalarMulBitsAux]
  | m + 1, hm, n, acc, hacc, hc => by
    circuit_simp [scalarMulBitsAuxWith] at hc ⊢
    obtain ⟨hcD, hcA, hcS, hcRec⟩ := hc
    have hD := hd n env acc ⟨hacc.1, fun h' => (hacc.2.2 h').2⟩ hcD
    simp only [pointDoubleCanonSpec] at hD
    set dbl := (double' acc).output n
    have hdblC : onCurve b (evalShape (In := CurvePoint) env dbl) := by
      rw [hD]; exact onCurve_pointDouble hacc
    have hA := ha _ env (dbl, p) ⟨hdblC.1, hp.1⟩ hcA
    simp only [pointAddSpec, evalShape_both] at hA
    set added := (add' (dbl, p)).output _
    have haddC : onCurve b (evalShape (In := CurvePoint) env added) := by
      rw [hA]; exact onCurve_pointAdd hdblC hp
    have hbm := hbits m hm
    have hS := hs _ env (bits[m], (added, dbl)) hbm hcS
    simp only [selectPointSpec, evalShape_both, evalShape_single] at hS
    set next := (selectPt' (bits[m], (added, dbl))).output _
    have hnextEq : evalShape (In := CurvePoint) env next =
        if (bits[m]).eval env = 0 then pointDouble (evalShape (In := CurvePoint) env acc)
        else pointAdd (pointDouble (evalShape (In := CurvePoint) env acc))
          (evalShape (In := CurvePoint) env p) := by
      rw [hS, hA, hD]
      rcases hbm with h0 | h1
      · simp [h0]
      · simp [h1]
    have hnextC : onCurve b (evalShape (In := CurvePoint) env next) := by
      rw [hnextEq]; split_ifs
      · exact onCurve_pointDouble hacc
      · exact onCurve_pointAdd (onCurve_pointDouble hacc) hp
    have hRec := scalarMulBitsAuxWith_canon_sound hd ha hs env p bits hp hbits m
      (Nat.le_of_succ_le hm) _ next hnextC hcRec
    rw [hRec, hnextEq]
    simp [scalarMulBitsAux]

private theorem scalarMulBitsAuxWith_canon_complete {b : F} {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Implements double' pointDoubleCanonSpec)
    (ha : Implements add' pointAddSpec)
    (hs : Implements selectPt' selectPointSpec)
    (h : H) (env : Env F) (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k)
    (hp : onCurve b (evalShape (In := CurvePoint) env p))
    (hbits : ∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat) (acc : CurvePoint (Lin F)),
      onCurve b (evalShape (In := CurvePoint) env acc) →
      Honest h env n ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).ops n) →
      ConstraintsHold env ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).ops n)
  | 0, _, _, _, _, _ => by simp [scalarMulBitsAuxWith]
  | m + 1, hm, n, acc, hacc, hh => by
    circuit_simp [scalarMulBitsAuxWith] at hh ⊢
    obtain ⟨hhD, hhA, hhS, hhRec⟩ := hh
    have hcD := hd.complete n h env acc ⟨hacc.1, fun h' => (hacc.2.2 h').2⟩ trivial hhD
    have hD := hd.sound n env acc ⟨hacc.1, fun h' => (hacc.2.2 h').2⟩ hcD
    simp only [pointDoubleCanonSpec] at hD
    set dbl := (double' acc).output n
    have hdblC : onCurve b (evalShape (In := CurvePoint) env dbl) := by
      rw [hD]; exact onCurve_pointDouble hacc
    have hcA := ha.complete _ h env (dbl, p) ⟨hdblC.1, hp.1⟩ trivial hhA
    have hA := ha.sound _ env (dbl, p) ⟨hdblC.1, hp.1⟩ hcA
    simp only [pointAddSpec, evalShape_both] at hA
    set added := (add' (dbl, p)).output _
    have haddC : onCurve b (evalShape (In := CurvePoint) env added) := by
      erw [hA]; exact onCurve_pointAdd hdblC hp
    have hbm := hbits m hm
    have hcS := hs.complete _ h env (bits[m], (added, dbl)) hbm trivial hhS
    have hS := hs.sound _ env (bits[m], (added, dbl)) hbm hcS
    simp only [selectPointSpec, evalShape_both, evalShape_single] at hS
    set next := (selectPt' (bits[m], (added, dbl))).output _
    have hnextC : onCurve b (evalShape (In := CurvePoint) env next) := by
      erw [hS]; split_ifs
      · exact haddC
      · exact hdblC
    exact ⟨hcD, hcA, hcS,
      scalarMulBitsAuxWith_canon_complete hd ha hs h env p bits hp hbits m
        (Nat.le_of_succ_le hm) _ next hnextC hhRec⟩

theorem scalarMulBitsFastWith_sound {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Sound double' pointDoubleCanonSpec)
    (ha : Sound add' pointAddSpec)
    (hs : Sound selectPt' selectPointSpec) :
    Sound (scalarMulBitsFastWith (k := k) double' add' selectPt') (scalarMulBitsOnCurveSpec b) := by
  intro n env inp hpre hc
  simp only [scalarMulBitsOnCurveSpec, evalShape_scalarMulInput] at hpre ⊢
  obtain ⟨hp, hbits0⟩ := hpre
  have hbits : ∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env) := fun i hi => by
    simpa [Vector.getElem_map] using hbits0 ⟨i, hi⟩
  by_cases hk : 4 ≤ k
  · circuit_simp [scalarMulBitsFastWith, hk] at hc ⊢
    obtain ⟨hcP2, hcP3, hcP5, hcP7, hcRest⟩ := hc
    have hP2 := hd n env inp.point ⟨hp.1, fun h' => (hp.2.2 h').2⟩ hcP2
    simp only [pointDoubleCanonSpec] at hP2
    set p2 := (double' inp.point).output n
    have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
      rw [hP2]; exact onCurve_pointDouble hp
    have hP3 := ha _ env (p2, inp.point) ⟨hp2C.1, hp.1⟩ hcP3
    simp only [pointAddSpec, evalShape_both] at hP3
    set p3 := (add' (p2, inp.point)).output _
    have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
      rw [hP3]; exact onCurve_pointAdd hp2C hp
    have hP5 := ha _ env (p3, p2) ⟨hp3C.1, hp2C.1⟩ hcP5
    simp only [pointAddSpec, evalShape_both] at hP5
    set p5 := (add' (p3, p2)).output _
    have hp5C : onCurve b (evalShape (In := CurvePoint) env p5) := by
      rw [hP5]; exact onCurve_pointAdd hp3C hp2C
    have hP7 := ha _ env (p5, p2) ⟨hp5C.1, hp2C.1⟩ hcP7
    simp only [pointAddSpec, evalShape_both] at hP7
    set p7 := (add' (p5, p2)).output _
    have hp7C : onCurve b (evalShape (In := CurvePoint) env p7) := by
      rw [hP7]; exact onCurve_pointAdd hp5C hp2C
    set W := toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env inp.point) hp
    have hW2 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env p2) hp2C = (2 : Nat) • W := by
      rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointDouble hp) hP2,
        toWeierstrassPoint_double h3 hb _ hp, two_nsmul]
    have hW3 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env p3) hp3C = (3 : Nat) • W := by
      rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hp2C hp) hP3,
        toWeierstrassPoint_add h3 hb hp2C hp, hW2, ← succ_nsmul]
    have hW5 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env p5) hp5C = (5 : Nat) • W := by
      rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hp3C hp2C) hP5,
        toWeierstrassPoint_add h3 hb hp3C hp2C, hW3, hW2, ← add_nsmul]
    have hW7 : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env p7) hp7C = (7 : Nat) • W := by
      rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hp5C hp2C) hP7,
        toWeierstrassPoint_add h3 hb hp5C hp2C, hW5, hW2, ← add_nsmul]
    set tbl := (inp.point, p3, p5, p7)
    set numWins := (k - 1) / 3
    have hTail : ∀ (m : Nat) (acc0 : CurvePoint (Lin F))
        (hacc0C : onCurve b (evalShape (In := CurvePoint) env acc0)) (v0 : Nat),
        toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env acc0) hacc0C = (2 * v0 + 1 : Nat) • W →
        v0 * 8 ^ numWins + hiBitsNat (inp.bits.map (Lin.eval env)) (3 * numWins) =
          hiBitsNat (inp.bits.map (Lin.eval env)) (k - 1) →
        ConstraintsHold env ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).ops m) →
        ConstraintsHold env ((add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).ops
          (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)) →
        ConstraintsHold env ((selectPt' (inp.bits[0]'(by omega),
          ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m,
           (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).output
             (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)))).ops
          (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m +
            (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).size
              (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m))) →
        evalShape (In := CurvePoint) env ((selectPt' (inp.bits[0]'(by omega),
          ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m,
           (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).output
             (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)))).output
          (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m +
            (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).size
              (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m))) =
        scalarMulBits (evalShape (In := CurvePoint) env inp.point) (inp.bits.map (Lin.eval env)) := by
      intro m acc0 hacc0C v0 hWacc0 hv0 hcOdd hcSub hcFinal
      have hOdd := scalarMulBitsOddWindowAux_sound h3 hb hd ha hs env inp.bits hbits tbl
        hp hp3C hp5C hp7C hW3 hW5 hW7 numWins (by omega) m acc0 hacc0C v0 hWacc0 hcOdd
      obtain ⟨hOddC, hWOdd⟩ := hOdd
      rw [hv0] at hWOdd
      set accOdd := (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m
      have hNegC : onCurve b (evalShape (In := CurvePoint) env (pointNegGadget inp.point)) := by
        simpa [pointNegGadget, pointNeg] using onCurve_pointNeg hp
      have hSub := ha _ env (accOdd, pointNegGadget inp.point) ⟨hOddC.1, hNegC.1⟩ hcSub
      simp only [pointAddSpec, evalShape_both] at hSub
      set accSub := (add' (accOdd, pointNegGadget inp.point)).output _
      have hSubC : onCurve b (evalShape (In := CurvePoint) env accSub) := by
        rw [hSub]; exact onCurve_pointAdd hOddC hNegC
      have hb0 := hbits 0 (by omega)
      have hFinal := hs _ env (inp.bits[0]'(by omega), (accOdd, accSub)) hb0 hcFinal
      simp only [selectPointSpec, evalShape_both, evalShape_single] at hFinal
      set out := (selectPt' (inp.bits[0]'(by omega), (accOdd, accSub))).output _
      have hOutC : onCurve b (evalShape (In := CurvePoint) env out) := by
        rw [hFinal]; split_ifs
        · exact hOddC
        · exact hSubC
      have hWOut : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env out) hOutC =
          bitsToNat (inp.bits.map (Lin.eval env)) • W := by
        have hbitsEq : bitsToNat (inp.bits.map (Lin.eval env)) =
            bitVal (inp.bits.map (Lin.eval env)) 0 + 2 * hiBitsNat (inp.bits.map (Lin.eval env)) (k - 1) := by
          unfold bitsToNat
          have hpreEq : bitsPrefixNat (inp.bits.map (Lin.eval env)) k =
              bitsPrefixNat (inp.bits.map (Lin.eval env)) ((k - 1) + 1) := by congr 1; omega
          rw [hpreEq, bitsPrefixNat_succ_eq_hiBitsNat]
        have hg0 : bitVal (inp.bits.map (Lin.eval env)) 0 =
            if (inp.bits[0]'(by omega)).eval env = 1 then 1 else 0 := by
          simp [bitVal, Vector.getD, show 0 < k by omega]
        rw [hbitsEq, hg0]
        rcases hb0 with h0 | h1
        · have hEq : evalShape (In := CurvePoint) env out = evalShape (In := CurvePoint) env accSub := by
            rw [hFinal, h0]; simp
          have hWsub : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env accSub) hSubC =
              toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env accOdd) hOddC + (-W) := by
            rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointAdd hOddC hNegC) hSub,
              toWeierstrassPoint_add h3 hb hOddC hNegC]
            have h2' : toWeierstrassPoint h3 hb (evalShape (In := CurvePoint) env (pointNegGadget inp.point)) hNegC = -W := by
              rw [toWeierstrassPoint_congr h3 hb _ (onCurve_pointNeg hp) (by rfl),
                toWeierstrassPoint_neg h3 hb _ hp]
            rw [h2']
          rw [toWeierstrassPoint_congr h3 hb _ hSubC hEq, hWsub, hWOdd, h0]
          simp only [zero_ne_one, ↓reduceIte, zero_add]
          rw [add_nsmul, one_nsmul, add_neg_cancel_right]
        · have hEq : evalShape (In := CurvePoint) env out = evalShape (In := CurvePoint) env accOdd := by
            rw [hFinal, h1]; simp
          rw [toWeierstrassPoint_congr h3 hb _ hOddC hEq, hWOdd, h1]
          simp only [↓reduceIte, Nat.add_comm]; rfl
      apply toWeierstrassPoint_injective h3 hb hOutC (onCurve_scalarMulBits hp)
      rw [hWOut, toWeierstrassPoint_scalarMulBits h3 hb _ hp (inp.bits.map (Lin.eval env))
        (fun i hi => by simpa using hbits i hi)]
    have hdiv : 3 * numWins + (k - 1) % 3 = k - 1 := Nat.div_add_mod (k - 1) 3
    have hrem_lt : (k - 1) % 3 < 3 := Nat.mod_lt (k - 1) (by omega)
    have hpow8 : 2 ^ (3 * numWins) = 8 ^ numWins := by rw [Nat.pow_mul]
    by_cases hr0 : (k - 1) % 3 = 0
    · simp only [hr0, ↓reduceIte] at hcRest ⊢
      circuit_simp at hcRest ⊢
      obtain ⟨hcOdd, hcSub, hcFinal⟩ := hcRest
      have hk1 : 3 * numWins = k - 1 := by omega
      exact hTail _ inp.point hp 0 (by simp [W]) (by simp [hk1]) hcOdd hcSub hcFinal
    · by_cases hr1 : (k - 1) % 3 = 1
      · simp only [hr1, Nat.one_ne_zero, ↓reduceIte] at hcRest ⊢
        circuit_simp at hcRest ⊢
        obtain ⟨hcSel, hcOdd, hcSub, hcFinal⟩ := hcRest
        have hbm := hbits (k - 1) (by omega)
        have hSel := hs _ env (inp.bits[k - 1]'(by omega), (p3, inp.point)) hbm hcSel
        simp only [selectPointSpec, evalShape_both, evalShape_single] at hSel
        set acc0 := (selectPt' (inp.bits[k - 1]'(by omega), (p3, inp.point))).output _
        have hk1 : k - 1 = 3 * numWins + 1 := by omega
        have hg : bitVal (inp.bits.map (Lin.eval env)) (k - 1) =
            if (inp.bits[k - 1]'(by omega)).eval env = 1 then 1 else 0 := by
          simp [bitVal, Vector.getD, show k - 1 < k by omega]
        rcases hbm with h0 | h1
        · have hEq : evalShape (In := CurvePoint) env acc0 = evalShape (In := CurvePoint) env inp.point := by
            rw [hSel, h0]; simp
          exact hTail _ acc0 (by rw [hEq]; exact hp) 0
            (by rw [toWeierstrassPoint_congr h3 hb _ hp hEq]; simp [W])
            (by rw [hk1, hiBitsNat, ← hk1, hg, h0]; simp) hcOdd hcSub hcFinal
        · have hEq : evalShape (In := CurvePoint) env acc0 = evalShape (In := CurvePoint) env p3 := by
            rw [hSel, h1]; simp
          exact hTail _ acc0 (by rw [hEq]; exact hp3C) 1
            (by rw [toWeierstrassPoint_congr h3 hb _ hp3C hEq, hW3])
            (by rw [hk1, hiBitsNat, ← hk1, hg, h1]; simp [hpow8, Nat.add_comm]) hcOdd hcSub hcFinal
      · simp only [hr0, hr1, ↓reduceIte] at hcRest ⊢
        circuit_simp at hcRest ⊢
        obtain ⟨hcSel4, hcOdd, hcSub, hcFinal⟩ := hcRest
        have hbm2 := hbits (k - 2) (by omega)
        have hbm1 := hbits (k - 1) (by omega)
        have hSel4 := selectPoint4_sound hs _ env
          (inp.bits[k - 2]'(by omega)) (inp.bits[k - 1]'(by omega)) tbl hbm2 hbm1 hcSel4
        set acc0 := (selectPoint4 selectPt' (inp.bits[k - 2]'(by omega)) (inp.bits[k - 1]'(by omega)) tbl).output _
        have hk1 : k - 1 = 3 * numWins + 2 := by omega
        have hg2 : bitVal (inp.bits.map (Lin.eval env)) (3 * numWins + 1) =
            if (inp.bits[k - 2]'(by omega)).eval env = 1 then 1 else 0 := by
          have heq : 3 * numWins + 1 = k - 2 := by omega
          simp [bitVal, Vector.getD, heq, show k - 2 < k by omega]
        have hg1 : bitVal (inp.bits.map (Lin.eval env)) (3 * numWins + 2) =
            if (inp.bits[k - 1]'(by omega)).eval env = 1 then 1 else 0 := by
          have heq : 3 * numWins + 2 = k - 1 := by omega
          simp [bitVal, Vector.getD, heq, show k - 1 < k by omega]
        have hp2 : 2 ^ (3 * numWins + 1) = 2 * 8 ^ numWins := by
          rw [Nat.pow_succ, hpow8]; ring
        rcases hbm2 with h0 | h0 <;> rcases hbm1 with h1 | h1
        · have hEq : evalShape (In := CurvePoint) env acc0 = evalShape (In := CurvePoint) env inp.point := by
            rw [hSel4]; simp [selectPoint4Native, h0, h1, tbl]
          exact hTail _ acc0 (by rw [hEq]; exact hp) 0
            (by rw [toWeierstrassPoint_congr h3 hb _ hp hEq]; simp [W])
            (by rw [hk1, hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]; simp) hcOdd hcSub hcFinal
        · have hEq : evalShape (In := CurvePoint) env acc0 = evalShape (In := CurvePoint) env p5 := by
            rw [hSel4]; simp [selectPoint4Native, h0, h1, tbl]
          exact hTail _ acc0 (by rw [hEq]; exact hp5C) 2
            (by rw [toWeierstrassPoint_congr h3 hb _ hp5C hEq, hW5])
            (by rw [hk1, hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]; simp [hpow8, Nat.pow_succ]; ring) hcOdd hcSub hcFinal
        · have hEq : evalShape (In := CurvePoint) env acc0 = evalShape (In := CurvePoint) env p3 := by
            rw [hSel4]; simp [selectPoint4Native, h0, h1, tbl]
          exact hTail _ acc0 (by rw [hEq]; exact hp3C) 1
            (by rw [toWeierstrassPoint_congr h3 hb _ hp3C hEq, hW3])
            (by rw [hk1, hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]; simp [hpow8, Nat.add_comm]) hcOdd hcSub hcFinal
        · have hEq : evalShape (In := CurvePoint) env acc0 = evalShape (In := CurvePoint) env p7 := by
            rw [hSel4]; simp [selectPoint4Native, h0, h1, tbl]
          exact hTail _ acc0 (by rw [hEq]; exact hp7C) 3
            (by rw [toWeierstrassPoint_congr h3 hb _ hp7C hEq, hW7])
            (by rw [hk1, hiBitsNat, hiBitsNat, hg1, hg2, h0, h1]; simp [hpow8, Nat.pow_succ]; ring) hcOdd hcSub hcFinal
  · circuit_simp [scalarMulBitsFastWith, hk, scalarMulBitsWith] at hc ⊢
    exact scalarMulBitsAuxWith_canon_sound hd ha hs env inp.point inp.bits hp hbits k
      (Nat.le_refl k) n CurvePoint.infLin (onCurve_inf b) hc

theorem scalarMulBitsFastWith_complete {b : F} {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Implements double' pointDoubleCanonSpec)
    (ha : Implements add' pointAddSpec)
    (hs : Implements selectPt' selectPointSpec) :
    Complete (scalarMulBitsFastWith (k := k) double' add' selectPt') (scalarMulBitsOnCurveSpec b) := by
  intro n h env inp hpre _ hh
  simp only [scalarMulBitsOnCurveSpec, evalShape_scalarMulInput] at hpre
  obtain ⟨hp, hbits0⟩ := hpre
  have hbits : ∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env) := fun i hi => by
    simpa [Vector.getElem_map] using hbits0 ⟨i, hi⟩
  by_cases hk : 4 ≤ k
  · circuit_simp [scalarMulBitsFastWith, hk] at hh ⊢
    obtain ⟨hhP2, hhP3, hhP5, hhP7, hhRest⟩ := hh
    have hcP2 := hd.complete n h env inp.point ⟨hp.1, fun h' => (hp.2.2 h').2⟩ trivial hhP2
    have hP2 := hd.sound n env inp.point ⟨hp.1, fun h' => (hp.2.2 h').2⟩ hcP2
    simp only [pointDoubleCanonSpec] at hP2
    set p2 := (double' inp.point).output n
    have hp2C : onCurve b (evalShape (In := CurvePoint) env p2) := by
      rw [hP2]; exact onCurve_pointDouble hp
    have hcP3 := ha.complete _ h env (p2, inp.point) ⟨hp2C.1, hp.1⟩ trivial hhP3
    have hP3 := ha.sound _ env (p2, inp.point) ⟨hp2C.1, hp.1⟩ hcP3
    simp only [pointAddSpec, evalShape_both] at hP3
    set p3 := (add' (p2, inp.point)).output _
    have hp3C : onCurve b (evalShape (In := CurvePoint) env p3) := by
      erw [hP3]; exact onCurve_pointAdd hp2C hp
    have hcP5 := ha.complete _ h env (p3, p2) ⟨hp3C.1, hp2C.1⟩ trivial hhP5
    have hP5 := ha.sound _ env (p3, p2) ⟨hp3C.1, hp2C.1⟩ hcP5
    simp only [pointAddSpec, evalShape_both] at hP5
    set p5 := (add' (p3, p2)).output _
    have hp5C : onCurve b (evalShape (In := CurvePoint) env p5) := by
      erw [hP5]; exact onCurve_pointAdd hp3C hp2C
    have hcP7 := ha.complete _ h env (p5, p2) ⟨hp5C.1, hp2C.1⟩ trivial hhP7
    have hP7 := ha.sound _ env (p5, p2) ⟨hp5C.1, hp2C.1⟩ hcP7
    simp only [pointAddSpec, evalShape_both] at hP7
    set p7 := (add' (p5, p2)).output _
    have hp7C : onCurve b (evalShape (In := CurvePoint) env p7) := by
      erw [hP7]; exact onCurve_pointAdd hp5C hp2C
    set tbl := (inp.point, p3, p5, p7)
    set numWins := (k - 1) / 3
    have hTail : ∀ (m : Nat) (acc0 : CurvePoint (Lin F)),
        onCurve b (evalShape (In := CurvePoint) env acc0) →
        Honest h env m ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).ops m) →
        Honest h env (m + allocCount ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).ops m))
          ((add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).ops
            (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)) →
        Honest h env (m + allocCount ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).ops m) +
            allocCount ((add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).ops
              (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)))
          ((selectPt' (inp.bits[0]'(by omega),
            ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m,
             (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).output
               (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)))).ops
            (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m +
              (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).size
                (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m))) →
        ConstraintsHold env ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).ops m) ∧
        ConstraintsHold env ((add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).ops
          (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)) ∧
        ConstraintsHold env ((selectPt' (inp.bits[0]'(by omega),
          ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m,
           (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).output
             (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m)))).ops
          (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m +
            (add' ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m, pointNegGadget inp.point)).size
              (m + (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).size m))) := by
      intro m acc0 hacc0C hhOdd hhSub hhFinal
      have hcOdd := scalarMulBitsOddWindowAux_complete hd ha hs h env inp.bits hbits tbl
        hp hp3C hp5C hp7C numWins (by omega) m acc0 hacc0C hhOdd
      set accOdd := (scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins (by omega) acc0).output m
      have hOddC : onCurve b (evalShape (In := CurvePoint) env accOdd) := by
        have aux : ∀ (nw : Nat) (hw : 3 * nw + 1 ≤ k) (m' : Nat) (acc : CurvePoint (Lin F)),
            onCurve b (evalShape (In := CurvePoint) env acc) →
            ConstraintsHold env ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl nw hw acc).ops m') →
            onCurve b (evalShape (In := CurvePoint) env
              ((scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl nw hw acc).output m')) := by
          intro nw
          induction nw with
          | zero => intro _ _ _ hacc _; simpa [scalarMulBitsOddWindowAux] using hacc
          | succ w ih =>
            intro hw m' acc hacc hc'
            circuit_simp [scalarMulBitsOddWindowAux] at hc' ⊢
            obtain ⟨c1, c2, c3, cT, cA, cR⟩ := hc'
            have h1 := hd.sound m' env acc ⟨hacc.1, fun h' => (hacc.2.2 h').2⟩ c1
            simp only [pointDoubleCanonSpec] at h1
            set d1 := (double' acc).output m'
            have h1C : onCurve b (evalShape (In := CurvePoint) env d1) := by
              rw [h1]; exact onCurve_pointDouble hacc
            have h2 := hd.sound _ env d1 ⟨h1C.1, fun h' => (h1C.2.2 h').2⟩ c2
            simp only [pointDoubleCanonSpec] at h2
            set d2 := (double' d1).output _
            have h2C : onCurve b (evalShape (In := CurvePoint) env d2) := by
              rw [h2]; exact onCurve_pointDouble h1C
            have h3' := hd.sound _ env d2 ⟨h2C.1, fun h' => (h2C.2.2 h').2⟩ c3
            simp only [pointDoubleCanonSpec] at h3'
            set d3 := (double' d2).output _
            have h3C : onCurve b (evalShape (In := CurvePoint) env d3) := by
              rw [h3']; exact onCurve_pointDouble h2C
            have hT := selectSignedOdd3_sound hs.sound _ env _ _ _ tbl
              (hbits (3 * w + 1) (by omega)) (hbits (3 * w + 2) (by omega)) (hbits (3 * w + 3) (by omega)) cT
            set term := (selectSignedOdd3 selectPt'
              (inp.bits[3 * w + 1]'(by omega)) (inp.bits[3 * w + 2]'(by omega)) (inp.bits[3 * w + 3]'(by omega)) tbl).output _
            have hTC : onCurve b (evalShape (In := CurvePoint) env term) := by
              rw [hT]; exact onCurve_selectSignedOdd3Native hp hp3C hp5C hp7C
            have hA := ha.sound _ env (d3, term) ⟨h3C.1, hTC.1⟩ cA
            simp only [pointAddSpec, evalShape_both] at hA
            set next := (add' (d3, term)).output _
            have hAC : onCurve b (evalShape (In := CurvePoint) env next) := by
              rw [hA]; exact onCurve_pointAdd h3C hTC
            exact ih (by omega) _ next hAC cR
        exact aux numWins (by omega) m acc0 hacc0C hcOdd
      have hNegC : onCurve b (evalShape (In := CurvePoint) env (pointNegGadget inp.point)) := by
        simpa [pointNegGadget, pointNeg] using onCurve_pointNeg hp
      have hcSub := ha.complete _ h env (accOdd, pointNegGadget inp.point) ⟨hOddC.1, hNegC.1⟩ trivial hhSub
      set accSub := (add' (accOdd, pointNegGadget inp.point)).output _
      have hcFinal := hs.complete _ h env (inp.bits[0]'(by omega), (accOdd, accSub)) (hbits 0 (by omega)) trivial hhFinal
      exact ⟨hcOdd, hcSub, hcFinal⟩
    refine ⟨hcP2, hcP3, hcP5, hcP7, ?_⟩
    by_cases hr0 : (k - 1) % 3 = 0
    · simp only [hr0, ↓reduceIte] at hhRest ⊢
      circuit_simp at hhRest ⊢
      obtain ⟨hhOdd, hhSub, hhFinal⟩ := hhRest
      exact hTail _ inp.point hp hhOdd hhSub hhFinal
    · by_cases hr1 : (k - 1) % 3 = 1
      · simp only [hr1, Nat.one_ne_zero, ↓reduceIte] at hhRest ⊢
        circuit_simp at hhRest ⊢
        obtain ⟨hhSel, hhOdd, hhSub, hhFinal⟩ := hhRest
        have hbm := hbits (k - 1) (by omega)
        have hcSel := hs.complete _ h env (inp.bits[k - 1]'(by omega), (p3, inp.point)) hbm trivial hhSel
        have hSel := hs.sound _ env (inp.bits[k - 1]'(by omega), (p3, inp.point)) hbm hcSel
        simp only [selectPointSpec, evalShape_both, evalShape_single] at hSel
        refine ⟨hcSel, hTail _ _ ?_ hhOdd hhSub hhFinal⟩
        erw [hSel]; split_ifs <;> assumption
      · simp only [hr0, hr1, ↓reduceIte] at hhRest ⊢
        circuit_simp at hhRest ⊢
        obtain ⟨hhSel4, hhOdd, hhSub, hhFinal⟩ := hhRest
        have hbm2 := hbits (k - 2) (by omega)
        have hbm1 := hbits (k - 1) (by omega)
        have hcSel4 := selectPoint4_complete hs _ h env _ _ tbl hbm2 hbm1 hhSel4
        have hSel4 := selectPoint4_sound hs.sound _ env _ _ tbl hbm2 hbm1 hcSel4
        refine ⟨hcSel4, hTail _ _ ?_ hhOdd hhSub hhFinal⟩
        erw [hSel4]; exact onCurve_selectPoint4Native hp hp3C hp5C hp7C
  · circuit_simp [scalarMulBitsFastWith, hk, scalarMulBitsWith] at hh ⊢
    exact scalarMulBitsAuxWith_canon_complete hd ha hs h env inp.point inp.bits hp hbits k
      (Nat.le_refl k) n CurvePoint.infLin (onCurve_inf b) hh

theorem scalarMulBitsFastWith_implements {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Implements double' pointDoubleCanonSpec)
    (ha : Implements add' pointAddSpec)
    (hs : Implements selectPt' selectPointSpec) :
    Implements (scalarMulBitsFastWith (k := k) double' add' selectPt')
      (scalarMulBitsOnCurveSpec b) :=
  ⟨scalarMulBitsFastWith_sound h3 hb hd.sound ha.sound hs.sound,
   scalarMulBitsFastWith_complete hd ha hs⟩

theorem scalarMulBitsFast_implements {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} :
    Implements (scalarMulBitsFast (F := F) (H := H) (k := k)) (scalarMulBitsOnCurveSpec b) :=
  scalarMulBitsFastWith_implements h3 hb pointDoubleCanonGadget_implements pointAddGadget_implements
    selectPointIn_implements

end ScalarMulFast

end Lurk
