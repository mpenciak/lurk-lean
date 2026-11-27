module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.Bits

/-!
# Homomorphism from `CurvePoint` to Mathlib's `WeierstrassCurve.Affine.Point`

Implements D20 / AUD-7: ties Lurk's native elliptic curve operations (`pointNeg`, `pointDouble`,
`pointAdd`, `scalarMulBits`) on short Weierstrass curves `Y² = X³ + b` (`3 < modulus F`,
`b ≠ 0`) to Mathlib's abelian group `WeierstrassCurve.Affine.Point`, proving `pointAdd ↦ +`,
`pointAdd_assoc`, `scalarMulBits p bits ↦ bitsToNat bits • toWeierstrassPoint p`, and
single-pass 4-mode `RelocVerified` for `scalarMulBitsFast`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

/-- The short Weierstrass curve `Y² = X³ + b` (`a₁ = a₂ = a₃ = a₄ = 0, a₆ = b`). -/
def shortWeierstrass {F : Type} [Zero F] (b : F) : WeierstrassCurve F := ⟨0, 0, 0, 0, b⟩

section WeierstrassEqs

variable {F : Type} [FieldModel F] (b : F)

@[simp] theorem shortWeierstrass_negY (x y : F) : (shortWeierstrass b).toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, shortWeierstrass]

theorem shortWeierstrass_equation_iff (x y : F) :
    (shortWeierstrass b).toAffine.Equation x y ↔ y * y = x * x * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]; simp only [shortWeierstrass, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- Every affine point `(x, y)` on `Y² = X³ + b` is nonsingular when `char F > 3` and `b ≠ 0`. -/
theorem shortWeierstrass_nonsingular {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {x y : F} (hxy : y * y = x * x * x + b) : (shortWeierstrass b).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨(shortWeierstrass_equation_iff b x y).mpr hxy, ?_⟩
  simp only [shortWeierstrass, zero_mul, add_zero, zero_sub]
  by_cases hy : 2 * y = 0
  · left; have h2 : (2 : F) ≠ 0 := FieldModel.two_ne_zero (by omega)
    have h3' : (3 : F) ≠ 0 := FieldModel.three_ne_zero h3
    intro h3x; simp only [mul_zero, zero_mul, add_zero, neg_eq_zero, sq] at h3x; grind
  · exact Or.inr hy

end WeierstrassEqs

section Homomorphism

variable {F : Type} [FieldModel F] {b : F}

/-- Map a valid canonical `CurvePoint F` (`onCurve b p`) to Mathlib's `(shortWeierstrass b).toAffine.Point`. -/
def toWeierstrassPoint (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) : (shortWeierstrass b).toAffine.Point :=
  if h : p.isInf = 0 then .some p.x p.y (shortWeierstrass_nonsingular h3 hb (hp.2.1 h)) else 0

/-- Map a Mathlib `(shortWeierstrass b).toAffine.Point` back to a canonical `CurvePoint F`. -/
def ofWeierstrassPoint : (shortWeierstrass b).toAffine.Point → CurvePoint F
  | .zero => CurvePoint.inf
  | .some x y _ => ⟨x, y, 0⟩

theorem toWeierstrassPoint_of_isInf_eq_zero (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p : CurvePoint F} (hp : onCurve b p) (h : p.isInf = 0) :
    toWeierstrassPoint h3 hb p hp = .some p.x p.y (shortWeierstrass_nonsingular h3 hb (hp.2.1 h)) := by simp [toWeierstrassPoint, h]

theorem toWeierstrassPoint_of_isInf_ne_zero (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p : CurvePoint F} (hp : onCurve b p) (h : p.isInf ≠ 0) :
    toWeierstrassPoint h3 hb p hp = 0 := by simp [toWeierstrassPoint, h]

@[simp, grind =] theorem toWeierstrassPoint_inf (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) :
    toWeierstrassPoint h3 hb (CurvePoint.inf (F := F)) (onCurve_inf b) = 0 := by simp [toWeierstrassPoint, CurvePoint.inf]

theorem onCurve_ofWeierstrassPoint : ∀ P : (shortWeierstrass b).toAffine.Point, onCurve b (ofWeierstrassPoint P)
  | .zero => onCurve_inf b
  | .some x y h => ⟨Or.inl rfl, fun _ => (shortWeierstrass_equation_iff b x y).mp h.1, fun h1 => absurd h1 zero_ne_one⟩

@[simp] theorem ofWeierstrassPoint_toWeierstrassPoint (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) : ofWeierstrassPoint (toWeierstrassPoint h3 hb p hp) = p := by
  by_cases h : p.isInf = 0
  · simp [toWeierstrassPoint, h, ofWeierstrassPoint]; exact CurvePoint.ext rfl rfl h.symm
  · simp [toWeierstrassPoint, h, ofWeierstrassPoint]; exact (hp.eq_inf_of_isInf_ne_zero h).symm

@[simp] theorem toWeierstrassPoint_ofWeierstrassPoint (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) :
    ∀ P : (shortWeierstrass b).toAffine.Point, toWeierstrassPoint h3 hb (ofWeierstrassPoint P) (onCurve_ofWeierstrassPoint P) = P
  | .zero => by simp [ofWeierstrassPoint, toWeierstrassPoint_inf]; rfl
  | .some x y h => by simp [ofWeierstrassPoint, toWeierstrassPoint]

@[grind →] theorem toWeierstrassPoint_injective (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2)
    (h : toWeierstrassPoint h3 hb p1 hp1 = toWeierstrassPoint h3 hb p2 hp2) : p1 = p2 := by
  simpa [ofWeierstrassPoint_toWeierstrassPoint] using congrArg ofWeierstrassPoint h

/-- Subtype-bundled version of `toWeierstrassPoint` for `@[grind inj]` registration. -/
def toWeierstrassPointSub (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : { p : CurvePoint F // onCurve b p }) : (shortWeierstrass b).toAffine.Point := toWeierstrassPoint h3 hb p.1 p.2

@[grind inj] theorem toWeierstrassPointSub_injective (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) :
    Function.Injective (toWeierstrassPointSub h3 hb) := fun _ _ h => Subtype.ext (toWeierstrassPoint_injective h3 hb _ _ h)

@[simp, grind =] theorem toWeierstrassPoint_neg (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) :
    toWeierstrassPoint h3 hb (pointNeg p) (onCurve_pointNeg hp) = -(toWeierstrassPoint h3 hb p hp) := by
  by_cases h : p.isInf = 0
  · simp only [toWeierstrassPoint, pointNeg, h, ↓reduceDIte, WeierstrassCurve.Affine.Point.neg_some, shortWeierstrass_negY]
  · simp [toWeierstrassPoint, pointNeg, h]

private theorem shortWeierstrass_add_coords {F : Type} [FieldModel F] (b : F) {x1 y1 x2 lam : F} :
    lam * lam - x1 - x2 = (shortWeierstrass b).toAffine.addX x1 x2 lam ∧
    lam * (x1 - (lam * lam - x1 - x2)) - y1 = (shortWeierstrass b).toAffine.addY x1 x2 y1 lam := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, shortWeierstrass, zero_mul, add_zero, sub_zero]
  constructor <;> ring

/-- Homomorphism property: `toWeierstrassPoint` sends `pointAdd` to `+` in Mathlib's
`WeierstrassCurve.Affine.Point` group. -/
@[grind =] theorem toWeierstrassPoint_add (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2) :
    toWeierstrassPoint h3 hb (pointAdd p1 p2) (onCurve_pointAdd hp1 hp2) =
      toWeierstrassPoint h3 hb p1 hp1 + toWeierstrassPoint h3 hb p2 hp2 := by
  by_cases h1 : p1.isInf ≠ 0
  · rw [toWeierstrassPoint_of_isInf_ne_zero h3 hb hp1 h1, zero_add]; simp [pointAdd, h1]
  · have h1_0 : p1.isInf = 0 := Classical.not_not.mp h1
    by_cases h2 : p2.isInf ≠ 0
    · rw [toWeierstrassPoint_of_isInf_ne_zero h3 hb hp2 h2, add_zero]; simp [pointAdd, h1, h2]
    · have h2_0 : p2.isInf = 0 := Classical.not_not.mp h2
      rw [toWeierstrassPoint_of_isInf_eq_zero h3 hb hp1 h1_0, toWeierstrassPoint_of_isInf_eq_zero h3 hb hp2 h2_0]
      by_cases hx : p1.x = p2.x
      · by_cases hy : p1.y + p2.y = 0
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx (by rw [shortWeierstrass_negY]; grind)]
          simp [pointAdd, h1, h2, hx, hy]
        · have hyNe : p1.y ≠ (shortWeierstrass b).toAffine.negY p2.x p2.y := by rw [shortWeierstrass_negY]; grind
          have hc1 := hp1.2.1 h1_0; have hc2 := hp2.2.1 h2_0; have hy_eq : p1.y = p2.y := by grind
          have hSlope : (shortWeierstrass b).toAffine.slope p1.x p2.x p1.y p2.y =
              ((3 : Nat) : F) * p1.x * p1.x * (p1.y + p2.y)⁻¹ := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hyNe]
            simp only [shortWeierstrass, WeierstrassCurve.Affine.negY, zero_mul, add_zero, sub_zero, mul_zero, Nat.cast_ofNat]
            rw [hy_eq, sub_neg_eq_add, div_eq_mul_inv]; ring
          rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hyNe]
          simp only [pointAdd, h1, h2, hx, hy, ↓reduceIte]
          rw [toWeierstrassPoint_of_isInf_eq_zero h3 hb _ rfl, WeierstrassCurve.Affine.Point.some.injEq, ← hx]
          rw [← hx] at hSlope; rw [hSlope]; exact shortWeierstrass_add_coords b
      · have hSlope : (shortWeierstrass b).toAffine.slope p1.x p2.x p1.y p2.y = (p2.y - p1.y) * (p2.x - p1.x)⁻¹ := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, div_eq_mul_inv,
            show p1.x - p2.x = -(p2.x - p1.x) by ring, show p1.y - p2.y = -(p2.y - p1.y) by ring,
            inv_neg, neg_mul, mul_neg, neg_neg]
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        simp only [pointAdd, h1, h2, hx, ↓reduceIte]
        rw [toWeierstrassPoint_of_isInf_eq_zero h3 hb _ rfl, WeierstrassCurve.Affine.Point.some.injEq, hSlope]
        exact shortWeierstrass_add_coords b

@[grind =] theorem toWeierstrassPoint_double (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (hp : onCurve b p) :
    toWeierstrassPoint h3 hb (pointDouble p) (onCurve_pointDouble hp) =
      toWeierstrassPoint h3 hb p hp + toWeierstrassPoint h3 hb p hp := by
  by_cases h0 : p.isInf = 0
  · simpa [pointAdd_self h0] using toWeierstrassPoint_add h3 hb hp hp
  · rw [toWeierstrassPoint_of_isInf_ne_zero h3 hb hp h0, add_zero]; simp [pointDouble, h0]

/-- Associativity of `pointAdd` on canonical `onCurve` points (`3 < modulus F`, `b ≠ 0`). -/
theorem pointAdd_assoc (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p1 p2 p3 : CurvePoint F} (hp1 : onCurve b p1) (hp2 : onCurve b p2) (hp3 : onCurve b p3) :
    pointAdd (pointAdd p1 p2) p3 = pointAdd p1 (pointAdd p2 p3) := by
  apply toWeierstrassPoint_injective h3 hb
    (onCurve_pointAdd (onCurve_pointAdd hp1 hp2) hp3) (onCurve_pointAdd hp1 (onCurve_pointAdd hp2 hp3))
  rw [toWeierstrassPoint_add h3 hb (onCurve_pointAdd hp1 hp2) hp3, toWeierstrassPoint_add h3 hb hp1 hp2,
    toWeierstrassPoint_add h3 hb hp1 (onCurve_pointAdd hp2 hp3), toWeierstrassPoint_add h3 hb hp2 hp3, add_assoc]

theorem toWeierstrassPoint_scalarMulBitsAux (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} (p : CurvePoint F) (hp : onCurve b p) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), IsBool bits[i]) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint F) (hacc : onCurve b acc),
      toWeierstrassPoint h3 hb (scalarMulBitsAux p bits m hm acc)
          (onCurve_scalarMulBitsAux p bits hp m hm acc hacc) =
        (2 ^ m) • toWeierstrassPoint h3 hb acc hacc + (bitsPrefixNat bits m) • toWeierstrassPoint h3 hb p hp
  | 0, _, acc, hacc => by simp [scalarMulBitsAux, bitsPrefixNat]
  | m + 1, hm, acc, hacc => by
    have hdbl := onCurve_pointDouble hacc; have hadd := onCurve_pointAdd hdbl hp
    set next := if bits[m] = 0 then pointDouble acc else pointAdd (pointDouble acc) p
    have hnext : onCurve b next := by dsimp only [next]; split_ifs <;> assumption
    have ih := toWeierstrassPoint_scalarMulBitsAux h3 hb p hp bits hbits m (Nat.le_of_succ_le hm) next hnext
    have hget : bits.getD m 0 = bits[m] := by simp [Vector.getD, show m < k by omega]
    have hEq : scalarMulBitsAux p bits (m + 1) hm acc = scalarMulBitsAux p bits m (Nat.le_of_succ_le hm) next := rfl
    simp only [hEq, ih]
    rcases hbits m hm with h0 | h1
    · have hne1 : bits[m] ≠ 1 := by rw [h0]; exact zero_ne_one
      generalize hnext = hnext'; simp only [next, h0, ↓reduceIte] at hnext' ⊢
      rw [toWeierstrassPoint_double h3 hb acc hacc, ← two_nsmul, ← mul_nsmul', ← Nat.pow_succ]
      simp [bitsPrefixNat, hget, hne1]
    · have hne0 : bits[m] ≠ 0 := by rw [h1]; exact one_ne_zero
      generalize hnext = hnext'; simp only [next, hne0, ↓reduceIte] at hnext' ⊢
      rw [toWeierstrassPoint_add h3 hb hdbl hp, toWeierstrassPoint_double h3 hb acc hacc,
        ← two_nsmul, nsmul_add, ← mul_nsmul', ← Nat.pow_succ]
      simp only [bitsPrefixNat, hget, h1, ↓reduceIte, one_mul]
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

private abbrev OddTbl (α : Type) := CurvePoint α × CurvePoint α × CurvePoint α × CurvePoint α
private abbrev evalPt (env : Env F) (p : CurvePoint (Lin F)) : CurvePoint F := evalShape (In := CurvePoint) env p
private abbrev tblWf (noPub : Bool) (n : Nat) (tbl : OddTbl (Lin F)) : Prop :=
  AllWires.all (Lin.wfBelow noPub n) tbl.1 ∧ AllWires.all (Lin.wfBelow noPub n) tbl.2.1 ∧
  AllWires.all (Lin.wfBelow noPub n) tbl.2.2.1 ∧ AllWires.all (Lin.wfBelow noPub n) tbl.2.2.2
private abbrev evalTbl (env : Env F) (tbl : OddTbl (Lin F)) : OddTbl F :=
  (evalPt env tbl.1, evalPt env tbl.2.1, evalPt env tbl.2.2.1, evalPt env tbl.2.2.2)

private theorem onCurve.canon {b : F} {p : CurvePoint F} (hp : onCurve b p) :
    IsBool p.isInf ∧ (p.isInf = 1 → p.y = 0) := ⟨hp.1, fun h => (hp.2.2 h).2⟩
private theorem onCurve.isBool {b : F} {p : CurvePoint F} (hp : onCurve b p) : IsBool p.isInf := hp.1
private def bitVal {k : Nat} (bits : Vector F k) (i : Nat) : Nat := if bits.getD i 0 = 1 then 1 else 0
private theorem bitVal_eq {k : Nat} (bits : Vector F k) {i : Nat} (hi : i < k) :
    bitVal bits i = if bits[i] = 1 then 1 else 0 := by simp [bitVal, Vector.getD, hi]

private def hiBitsNat {k : Nat} (bits : Vector F k) : Nat → Nat
  | 0 => 0
  | m + 1 => hiBitsNat bits m + bitVal bits (m + 1) * 2 ^ m

private theorem bitsPrefixNat_succ_eq_hiBitsNat {k : Nat} (bits : Vector F k) :
    ∀ m, bitsPrefixNat bits (m + 1) = bitVal bits 0 + 2 * hiBitsNat bits m
  | 0 => by simp [bitsPrefixNat, hiBitsNat, bitVal]
  | m + 1 => by rw [bitsPrefixNat, bitsPrefixNat_succ_eq_hiBitsNat bits m, hiBitsNat]; simp only [bitVal, Nat.pow_succ]; ring

private theorem hiBitsNat_add_three {k : Nat} (bits : Vector F k) (w : Nat) :
    hiBitsNat bits (3 * (w + 1)) = hiBitsNat bits (3 * w) +
      (bitVal bits (3 * w + 1) + 2 * bitVal bits (3 * w + 2) + 4 * bitVal bits (3 * w + 3)) * 8 ^ w := by
  rw [show 3 * (w + 1) = 3 * w + 3 by omega]; simp only [hiBitsNat, Nat.pow_succ, Nat.pow_mul]; ring

private def selectPoint4Native (b0 b1 : F) (tbl : OddTbl F) : CurvePoint F :=
  if b1 = 1 then (if b0 = 1 then tbl.2.2.2 else tbl.2.2.1) else (if b0 = 1 then tbl.2.1 else tbl.1)

private def selectSignedOdd3Native (b0 b1 b2 : F) (tbl : OddTbl F) : CurvePoint F :=
  let q := selectPoint4Native (if b2 = 1 then b0 else 1 - b0) (if b2 = 1 then b1 else 1 - b1) tbl
  if b2 = 1 then q else pointNeg q

private theorem selectPoint4_triple
    {selectPt'} (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (b0 b1 : Lin F) (tbl : OddTbl (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectPoint4 selectPt' b0 b1 tbl)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (b0.eval env) ∧ IsBool (b1.eval env)
          | .causal noPub => b0.wfBelow noPub n ∧ b1.wfBelow noPub n ∧ tblWf noPub n tbl) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => evalPt env r = selectPoint4Native (b0.eval env) (b1.eval env) (evalTbl env tbl)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) → post r mode m)
      post eposts := by
  have hsS := hs.spec; unfold selectPoint4
  sym => vcgen [hsS]; all_goals tactic =>
    clear hsS; split_cmode
    all_goals (simp only [selectPointSpec] at *; first | solve_wfBelow | (rename_i hpre _ _ hlast; exact hpre.2 _ _ (by omega) (by grind [selectPoint4Native])) | grind)

private theorem selectSignedOdd3_triple
    {selectPt'} (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (b0 b1 b2 : Lin F) (tbl : OddTbl (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectSignedOdd3 selectPt' b0 b1 b2 tbl)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (b0.eval env) ∧ IsBool (b1.eval env) ∧ IsBool (b2.eval env)
          | .causal noPub => b0.wfBelow noPub n ∧ b1.wfBelow noPub n ∧ b2.wfBelow noPub n ∧ tblWf noPub n tbl) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => evalPt env r = selectSignedOdd3Native (b0.eval env) (b1.eval env) (b2.eval env) (evalTbl env tbl)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) → post r mode m)
      post eposts := by
  have h4S := selectPoint4_triple hs; unfold selectSignedOdd3
  sym => vcgen [h4S]; all_goals tactic =>
    clear h4S; split_cmode
    all_goals first | solve_wfBelow | grind | (rename_i env hpre hs0 hs1 hq hy; exact hpre.2 _ _ (by omega) (by grind [selectSignedOdd3Native, pointNeg]))

private theorem onCurve_selectSignedOdd3Native {b : F} {b0 b1 b2 : F} {tbl : OddTbl F}
    (h1 : onCurve b tbl.1) (h3 : onCurve b tbl.2.1) (h5 : onCurve b tbl.2.2.1) (h7 : onCurve b tbl.2.2.2) :
    onCurve b (selectSignedOdd3Native b0 b1 b2 tbl) := by
  unfold selectSignedOdd3Native selectPoint4Native; split_ifs <;> first | assumption | exact onCurve_pointNeg ‹_›

private structure OddTableValid {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) (tbl : OddTbl F) : Prop where
  hp : onCurve b tbl.1
  hp3 : onCurve b tbl.2.1
  hp5 : onCurve b tbl.2.2.1
  hp7 : onCurve b tbl.2.2.2
  hW3 : toWeierstrassPoint h3 hb tbl.2.1 hp3 = (3 : Nat) • toWeierstrassPoint h3 hb tbl.1 hp
  hW5 : toWeierstrassPoint h3 hb tbl.2.2.1 hp5 = (5 : Nat) • toWeierstrassPoint h3 hb tbl.1 hp
  hW7 : toWeierstrassPoint h3 hb tbl.2.2.2 hp7 = (7 : Nat) • toWeierstrassPoint h3 hb tbl.1 hp

private theorem onCurve_selectSignedOdd3_of_valid {b : F} {h3 : 3 < FieldModel.modulus F} {hb : b ≠ 0}
    {b0 b1 b2 : F} {tbl : OddTbl F} (htbl : OddTableValid h3 hb tbl) :
    onCurve b (selectSignedOdd3Native b0 b1 b2 tbl) :=
  onCurve_selectSignedOdd3Native htbl.hp htbl.hp3 htbl.hp5 htbl.hp7

local grind_pattern onCurve_pointDouble => onCurve b p, pointDouble p
local grind_pattern onCurve_pointAdd => onCurve b p1, onCurve b p2, pointAdd p1 p2
local grind_pattern onCurve_selectSignedOdd3_of_valid => OddTableValid h3 hb tbl, selectSignedOdd3Native b0 b1 b2 tbl
local grind_pattern onCurve.canon => onCurve b p
local grind_pattern onCurve.isBool => onCurve b p

private theorem toW_neg {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {p : CurvePoint F}
    (hp : onCurve b p) (hn : onCurve b (pointNeg p)) :
    toWeierstrassPoint h3 hb (pointNeg p) hn = -(toWeierstrassPoint h3 hb p hp) := toWeierstrassPoint_neg h3 hb p hp

private theorem toWeierstrassPoint_selectSignedOdd3Native {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {tbl : OddTbl F} (htbl : OddTableValid h3 hb tbl)
    {b0 b1 b2 : F} (hb0 : IsBool b0) (hb1 : IsBool b1) (hb2 : IsBool b2) :
    toWeierstrassPoint h3 hb (selectSignedOdd3Native b0 b1 b2 tbl)
        (onCurve_selectSignedOdd3Native htbl.hp htbl.hp3 htbl.hp5 htbl.hp7) =
      (((2 * ((if b0 = 1 then 1 else 0) + 2 * (if b1 = 1 then 1 else 0) +
          4 * (if b2 = 1 then 1 else 0)) : Int) - 7)) • toWeierstrassPoint h3 hb tbl.1 htbl.hp := by
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> (
    generalize onCurve_selectSignedOdd3Native htbl.hp htbl.hp3 htbl.hp5 htbl.hp7 = hq
    simp only [selectSignedOdd3Native, selectPoint4Native, zero_ne_one, ↓reduceIte, sub_zero, sub_self] at hq ⊢
    try first
      | rw [toW_neg h3 hb htbl.hp7, htbl.hW7] | rw [toW_neg h3 hb htbl.hp5, htbl.hW5]
      | rw [toW_neg h3 hb htbl.hp3, htbl.hW3] | rw [toW_neg h3 hb htbl.hp]
      | rw [htbl.hW7] | rw [htbl.hW5] | rw [htbl.hW3]
    try simp only [← natCast_zsmul, ← neg_zsmul]
    norm_num)

private theorem oddWindow_step_weierstrass {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k w : Nat} (hw : 3 * (w + 1) + 1 ≤ k)
    {bits : Vector F k} (hbits : ∀ (i : Nat) (hi : i < k), IsBool bits[i])
    {tbl : OddTbl F} (htbl : OddTableValid h3 hb tbl)
    {acc d1 d2 d3 term next : CurvePoint F} {v : Nat} (hacc : onCurve b acc)
    (hWacc : toWeierstrassPoint h3 hb acc hacc = (2 * v + 1 : Nat) • toWeierstrassPoint h3 hb tbl.1 htbl.hp)
    (hd1 : d1 = pointDouble acc) (hd2 : d2 = pointDouble d1) (hd3 : d3 = pointDouble d2)
    (hterm : term = selectSignedOdd3Native bits[3 * w + 1] bits[3 * w + 2] bits[3 * w + 3] tbl)
    (hnext : next = pointAdd d3 term) :
    ∃ hnextC : onCurve b next,
      toWeierstrassPoint h3 hb next hnextC =
        (2 * (8 * v + (bitVal bits (3 * w + 1) + 2 * bitVal bits (3 * w + 2) +
          4 * bitVal bits (3 * w + 3))) + 1 : Nat) • toWeierstrassPoint h3 hb tbl.1 htbl.hp := by
  subst hd1 hd2 hd3 hterm hnext
  have hd1C := onCurve_pointDouble hacc; have hd2C := onCurve_pointDouble hd1C; have hd3C := onCurve_pointDouble hd2C
  have htermC := onCurve_selectSignedOdd3Native (b0 := bits[3 * w + 1]) (b1 := bits[3 * w + 2])
    (b2 := bits[3 * w + 3]) htbl.hp htbl.hp3 htbl.hp5 htbl.hp7
  refine ⟨onCurve_pointAdd hd3C htermC, ?_⟩
  set W := toWeierstrassPoint h3 hb tbl.1 htbl.hp
  rw [toWeierstrassPoint_add h3 hb hd3C htermC, toWeierstrassPoint_double h3 hb _ hd2C,
    toWeierstrassPoint_double h3 hb _ hd1C, toWeierstrassPoint_double h3 hb _ hacc, hWacc,
    toWeierstrassPoint_selectSignedOdd3Native h3 hb htbl (hbits _ (by omega)) (hbits _ (by omega)) (hbits _ (by omega)),
    ← two_nsmul, ← two_nsmul, ← two_nsmul, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul',
    ← natCast_zsmul W (2 * 2 * 2 * _), ← natCast_zsmul W (2 * (8 * v + _) + 1), ← add_zsmul]
  congr 1
  simp only [bitVal_eq bits (show 3 * w + 1 < k by omega), bitVal_eq bits (show 3 * w + 2 < k by omega),
    bitVal_eq bits (show 3 * w + 3 < k by omega)]
  rcases hbits (3 * w + 1) (by omega) with h0 | h0 <;> rcases hbits (3 * w + 2) (by omega) with h1 | h1 <;>
  rcases hbits (3 * w + 3) (by omega) with h2 | h2 <;> simp [h0, h1, h2] <;> ring

private theorem scalarMulBitsOddWindowAux_triple {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat} {double' add' selectPt'}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (bits : Vector (Lin F) k) (tbl : OddTbl (Lin F)) :
    ∀ (numWins : Nat) (hw : 3 * numWins + 1 ≤ k) (acc : CurvePoint (Lin F))
      (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (scalarMulBitsOddWindowAux double' add' selectPt' bits tbl numWins hw acc)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env => (∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env)) ∧
                OddTableValid h3 hb (evalTbl env tbl) ∧ onCurve b (evalPt env acc)
            | .causal noPub => (∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
                tblWf noPub n tbl ∧ AllWires.all (Lin.wfBelow noPub n) acc) ∧
          ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  ∀ (htbl : OddTableValid h3 hb (evalTbl env tbl)) (hacc : onCurve b (evalPt env acc)) (v : Nat),
                    toWeierstrassPoint h3 hb (evalPt env acc) hacc =
                      (2 * v + 1 : Nat) • toWeierstrassPoint h3 hb (evalPt env tbl.1) htbl.hp →
                    ∃ hout : onCurve b (evalPt env r),
                      toWeierstrassPoint h3 hb (evalPt env r) hout =
                        (2 * (v * 8 ^ numWins + hiBitsNat (bits.map (Lin.eval env)) (3 * numWins)) + 1 : Nat) •
                          toWeierstrassPoint h3 hb (evalPt env tbl.1) htbl.hp
              | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) → post r mode m)
        post eposts
  | 0, _, acc, post, eposts => by
      unfold scalarMulBitsOddWindowAux
      sym => vcgen; all_goals tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hpre
          exact hpre.2 acc _ (Nat.le_refl _) (fun _ hacc _ hWacc => ⟨hacc, by simpa [hiBitsNat] using hWacc⟩)
        case causal.false | causal.true => rename_i hpre; exact hpre.2 acc _ (Nat.le_refl _) hpre.1.2.2
  | w + 1, hw, acc, post, eposts => by
      have hdS := hd.spec; have haS := ha.spec; have hsTerm := selectSignedOdd3_triple hs
      have hih := scalarMulBitsOddWindowAux_triple h3 hb hd ha hs bits tbl w (by omega)
      unfold scalarMulBitsOddWindowAux
      sym =>
        vcgen [hdS, haS, hsTerm, hih]
        all_goals tactic =>
          clear hdS haS hsTerm hih; split_cmode
          case causal.false | causal.true =>
            first
            | solve_wfBelow
            | (rename_i hpre _ _ _ _ _ hrec; exact hpre.2 _ _ (by omega) hrec)
            | (rename_i hpre _ _ _
               refine ⟨(hpre.1.1 _ (by omega)).mono (by omega), (hpre.1.1 _ (by omega)).mono (by omega),
                 (hpre.1.1 _ (by omega)).mono (by omega), ?_⟩; solve_wfBelow)
            | (rename_i hpre _ _ _ _ _; refine ⟨fun i hi => (hpre.1.1 i hi).mono (by omega), ?_⟩; solve_wfBelow)
          all_goals (
            simp only [pointDoubleCanonSpec, pointAddSpec] at *
            first
            | (rename_i env hpre _ _ _; exact ⟨hpre.1.1 _ (by omega), hpre.1.1 _ (by omega), hpre.1.1 _ (by omega)⟩)
            | (rename_i env hpre hD1 hD2 hD3 hT hA hrec
               refine hpre.2 _ _ (by omega) (fun htbl hacc v hWacc => ?_)
               obtain ⟨hnextC, hWnext⟩ := oddWindow_step_weierstrass h3 hb hw
                 (bits := bits.map (Lin.eval env)) (fun i hi => by simpa using hpre.1.1 i hi)
                 htbl hacc hWacc hD1 hD2 hD3 (by simpa [evalTbl] using hT) hA
               obtain ⟨hout, hWout⟩ := hrec htbl hnextC _ hWnext
               exact ⟨hout, by rw [hWout, hiBitsNat_add_three]; congr 1; rw [Nat.pow_succ]; ring⟩)
            | (split_and_hyps; grind))

private theorem scalarMulBitsAuxWith_canon_triple {b : F} {k : Nat} {double' add' selectPt'}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint (Lin F))
      (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env => onCurve b (evalPt env p) ∧
                (∀ (i : Nat) (hi : i < k), IsBool (bits[i].eval env)) ∧ onCurve b (evalPt env acc)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub n) p ∧
                (∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧ AllWires.all (Lin.wfBelow noPub n) acc) ∧
          ∀ (r : CurvePoint (Lin F)) (s : Nat), n ≤ s →
            (match mode with
              | .sound env | .complete _ env =>
                  evalPt env r = scalarMulBitsAux (evalPt env p) (bits.map (Lin.eval env)) m hm (evalPt env acc)
              | .causal noPub => AllWires.all (Lin.wfBelow noPub s) r) → post r mode s)
        post eposts
  | 0, _, acc, post, eposts => by
      unfold scalarMulBitsAuxWith
      sym => vcgen; all_goals tactic =>
        split_cmode; all_goals (rename_i hpre; exact hpre.2 acc _ (Nat.le_refl _) (by grind [scalarMulBitsAux]))
  | m + 1, hm, acc, post, eposts => by
      have hdS := hd.spec; have haS := ha.spec; have hsS := hs.spec
      have hih := scalarMulBitsAuxWith_canon_triple (b := b) hd ha hs p bits m (Nat.le_of_succ_le hm)
      unfold scalarMulBitsAuxWith
      sym =>
        vcgen [hdS, haS, hsS, hih]
        all_goals tactic =>
          clear hdS haS hsS hih; split_cmode
          case causal.false | causal.true =>
            first
            | solve_wfBelow
            | (rename_i hpre _ _ _ hrec; exact hpre.2 _ _ (by omega) hrec)
            | (rename_i hpre _ _; refine ⟨(hpre.1.2.1 m hm).mono (by omega), ?_⟩; solve_wfBelow)
            | (rename_i hpre _ _ _; refine ⟨?_, fun i hi => (hpre.1.2.1 i hi).mono (by omega), ?_⟩ <;> solve_wfBelow)
          all_goals (
            simp only [pointDoubleCanonSpec, pointAddSpec, selectPointSpec] at *
            first
            | (rename_i env hpre _ _ _ hrec; exact hpre.2 _ _ (by omega) (by grind [scalarMulBitsAux]))
            | (split_and_hyps; grind))

private theorem fastScalarMul_tail_weierstrass {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat} (hk : 4 ≤ k)
    {p accOdd accSub out : CurvePoint F} {bits : Vector F k}
    (hp : onCurve b p) (hbits : ∀ (i : Nat) (hi : i < k), IsBool bits[i]) (hOddC : onCurve b accOdd)
    (hWOdd : toWeierstrassPoint h3 hb accOdd hOddC = (2 * hiBitsNat bits (k - 1) + 1 : Nat) • toWeierstrassPoint h3 hb p hp)
    (hSub : accSub = pointAdd accOdd (pointNeg p))
    (hFinal : out = if bits[0]'(by omega) = 1 then accOdd else accSub) :
    out = scalarMulBits p bits := by
  subst hSub hFinal
  have hNegC := onCurve_pointNeg hp; have hSubC := onCurve_pointAdd hOddC hNegC
  have hOutC : onCurve b (if bits[0]'(by omega) = 1 then accOdd else pointAdd accOdd (pointNeg p)) := by split_ifs <;> assumption
  apply toWeierstrassPoint_injective h3 hb hOutC (onCurve_scalarMulBits hp)
  rw [toWeierstrassPoint_scalarMulBits h3 hb p hp bits hbits]
  have hbitsEq : bitsToNat bits = bitVal bits 0 + 2 * hiBitsNat bits (k - 1) := by
    unfold bitsToNat
    rw [show bitsPrefixNat bits k = bitsPrefixNat bits ((k - 1) + 1) by congr 1; omega, bitsPrefixNat_succ_eq_hiBitsNat]
  rw [hbitsEq, bitVal_eq bits (by omega)]
  rcases hbits 0 (by omega) with h0 | h1
  · generalize hOutC = hC; simp only [h0, zero_ne_one, ↓reduceIte, zero_add] at hC ⊢
    rw [toWeierstrassPoint_add h3 hb hOddC hNegC, toWeierstrassPoint_neg h3 hb p hp, hWOdd, add_nsmul, one_nsmul, add_neg_cancel_right]
  · generalize hOutC = hC; simp only [h1, ↓reduceIte] at hC ⊢; rw [hWOdd, Nat.add_comm]

private theorem oddTableValid_of_precomp {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p p2 p3 p5 p7 : CurvePoint F} (hp : onCurve b p)
    (hp2 : p2 = pointDouble p) (hp3 : p3 = pointAdd p2 p)
    (hp5 : p5 = pointAdd p3 p2) (hp7 : p7 = pointAdd p5 p2) :
    OddTableValid h3 hb (p, p3, p5, p7) := by
  subst hp2 hp3 hp5 hp7
  have hp2C := onCurve_pointDouble hp; have hp3C := onCurve_pointAdd hp2C hp
  have hp5C := onCurve_pointAdd hp3C hp2C; have hp7C := onCurve_pointAdd hp5C hp2C
  have h2 : toWeierstrassPoint h3 hb _ hp2C = 2 • toWeierstrassPoint h3 hb p hp := by rw [toWeierstrassPoint_double h3 hb p hp, two_nsmul]
  have h3' : toWeierstrassPoint h3 hb _ hp3C = 3 • toWeierstrassPoint h3 hb p hp := by rw [toWeierstrassPoint_add h3 hb hp2C hp, h2, ← succ_nsmul]
  have h5 : toWeierstrassPoint h3 hb _ hp5C = 5 • toWeierstrassPoint h3 hb p hp := by rw [toWeierstrassPoint_add h3 hb hp3C hp2C, h3', h2, ← add_nsmul]
  have h7 : toWeierstrassPoint h3 hb _ hp7C = 7 • toWeierstrassPoint h3 hb p hp := by rw [toWeierstrassPoint_add h3 hb hp5C hp2C, h5, h2, ← add_nsmul]
  exact ⟨hp, hp3C, hp5C, hp7C, h3', h5, h7⟩

private abbrev FastInitOk {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat}
    (bits : Vector F k) (tbl : OddTbl F) (htbl : OddTableValid h3 hb tbl) (acc0 : CurvePoint F) : Prop :=
  ∃ (hacc0 : onCurve b acc0) (v0 : Nat),
    toWeierstrassPoint h3 hb acc0 hacc0 = (2 * v0 + 1 : Nat) • toWeierstrassPoint h3 hb tbl.1 htbl.hp ∧
    v0 * 8 ^ ((k - 1) / 3) + hiBitsNat bits (3 * ((k - 1) / 3)) = hiBitsNat bits (k - 1)

private theorem fastInit_rem1 {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} (hk : 4 ≤ k) (hr1 : (k - 1) % 3 = 1) {bits : Vector F k}
    (hbits : ∀ (i : Nat) (hi : i < k), IsBool bits[i]) {tbl : OddTbl F} (htbl : OddTableValid h3 hb tbl)
    {acc0 : CurvePoint F} (hSel : acc0 = if bits[k - 1]'(by omega) = 1 then tbl.2.1 else tbl.1) :
    FastInitOk h3 hb bits tbl htbl acc0 := by
  have hk1 : k - 1 = 3 * ((k - 1) / 3) + 1 := by omega
  have hpow8 : 2 ^ (3 * ((k - 1) / 3)) = 8 ^ ((k - 1) / 3) := by rw [Nat.pow_mul]
  subst hSel; rcases hbits (k - 1) (by omega) with h0 | h0 <;> (
    simp only [h0, zero_ne_one, ↓reduceIte]
    first | refine ⟨htbl.hp, 0, by simp, ?_⟩ | refine ⟨htbl.hp3, 1, by simpa using htbl.hW3, ?_⟩
    conv_rhs => rw [hk1]
    rw [hiBitsNat, bitVal_eq bits (by omega)]; simp only [← hk1, h0, zero_ne_one, ↓reduceIte, hpow8]; ring)

private theorem fastInit_rem2 {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} (hk : 4 ≤ k) (hr0 : (k - 1) % 3 ≠ 0) (hr1 : (k - 1) % 3 ≠ 1) {bits : Vector F k}
    (hbits : ∀ (i : Nat) (hi : i < k), IsBool bits[i]) {tbl : OddTbl F} (htbl : OddTableValid h3 hb tbl)
    {acc0 : CurvePoint F} (hSel : acc0 = selectPoint4Native (bits[k - 2]'(by omega)) (bits[k - 1]'(by omega)) tbl) :
    FastInitOk h3 hb bits tbl htbl acc0 := by
  have hk1 : k - 1 = 3 * ((k - 1) / 3) + 2 := by omega
  have hpow8 : 2 ^ (3 * ((k - 1) / 3)) = 8 ^ ((k - 1) / 3) := by rw [Nat.pow_mul]
  have hb2 : bitVal bits (3 * ((k - 1) / 3) + 1) = if bits[k - 2]'(by omega) = 1 then 1 else 0 := by
    simp [bitVal, Vector.getD, show 3 * ((k - 1) / 3) + 1 = k - 2 by omega, show k - 2 < k by omega]
  have hb1 : bitVal bits (3 * ((k - 1) / 3) + 1 + 1) = if bits[k - 1]'(by omega) = 1 then 1 else 0 := by
    simp [bitVal, Vector.getD, show 3 * ((k - 1) / 3) + 1 + 1 = k - 1 by omega, show k - 1 < k by omega]
  subst hSel
  rcases hbits (k - 2) (by omega) with h0 | h0 <;> rcases hbits (k - 1) (by omega) with h1 | h1 <;> (
    simp only [selectPoint4Native, h0, h1, zero_ne_one, ↓reduceIte]
    first
    | refine ⟨htbl.hp, 0, by simp, ?_⟩ | refine ⟨htbl.hp3, 1, by simpa using htbl.hW3, ?_⟩
    | refine ⟨htbl.hp5, 2, by simpa using htbl.hW5, ?_⟩ | refine ⟨htbl.hp7, 3, by simpa using htbl.hW7, ?_⟩
    conv_rhs => rw [hk1]
    rw [hiBitsNat, hiBitsNat, hb1, hb2]; simp only [h0, h1, zero_ne_one, ↓reduceIte, Nat.pow_succ, hpow8]; ring)

private theorem scalarMulBitsFastTail_triple {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat} (hk : 4 ≤ k) {double' add' selectPt'}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (inp : ScalarMulInput k (Lin F)) (p3 p5 p7 acc0 : CurvePoint (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple
      (do
        let accOdd ← scalarMulBitsOddWindowAux double' add' selectPt' inp.bits
          (inp.point, p3, p5, p7) ((k - 1) / 3) (by omega) acc0
        let accSub ← add' (accOdd, pointNegGadget inp.point)
        selectPt' (inp.bits[0]'(by omega), (accOdd, accSub)))
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => (∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env)) ∧
              ∃ htbl : OddTableValid h3 hb (evalTbl env (inp.point, p3, p5, p7)),
                FastInitOk h3 hb (inp.bits.map (Lin.eval env)) (evalTbl env (inp.point, p3, p5, p7)) htbl (evalPt env acc0)
          | .causal noPub => (∀ (i : Nat) (hi : i < k), inp.bits[i].wfBelow noPub n) ∧
              tblWf noPub n (inp.point, p3, p5, p7) ∧ AllWires.all (Lin.wfBelow noPub n) acc0) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => evalPt env r = scalarMulBits (evalPt env inp.point) (inp.bits.map (Lin.eval env))
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) → post r mode m)
      post eposts := by
  have haS := ha.spec; have hsS := hs.spec
  have hOdd := scalarMulBitsOddWindowAux_triple h3 hb hd ha hs inp.bits (inp.point, p3, p5, p7) ((k - 1) / 3) (by omega)
  sym =>
    vcgen [haS, hsS, hOdd]
    all_goals tactic =>
      clear haS hsS hOdd; split_cmode
      case causal.false | causal.true =>
        try simp only [pointNegGadget, Lin.wfBelow_neg] at *
        first
        | solve_wfBelow
        | (rename_i hpre; exact hpre.1)
        | (rename_i hpre _ _; refine ⟨(hpre.1.1 0 (by omega)).mono (by omega), ?_⟩; solve_wfBelow)
        | (rename_i hpre _ _ hFinal; exact hpre.2 _ _ (by omega) hFinal)
      all_goals (
        simp only [pointAddSpec, selectPointSpec] at *
        first
        | (rename_i env hpre; obtain ⟨hbits, htbl, hacc0, _, _, _⟩ := hpre.1; exact ⟨hbits, htbl, hacc0⟩)
        | (rename_i env hpre hOddRes
           obtain ⟨_, htbl, hacc0, v0, hW0, _⟩ := hpre.1; obtain ⟨hOddC, _⟩ := hOddRes htbl hacc0 v0 hW0
           have hNegC : onCurve b (evalPt env (pointNegGadget inp.point)) := by simpa [pointNegGadget, pointNeg] using onCurve_pointNeg htbl.hp
           first | exact ⟨hOddC.1, hNegC.1⟩ | exact ⟨⟨hOddC.1, hNegC.1⟩, trivial⟩)
        | (rename_i env hpre _ _; first | exact hpre.1.1 0 (by omega) | exact ⟨hpre.1.1 0 (by omega), trivial⟩)
        | (rename_i env hpre hOddRes hSub hFinal
           obtain ⟨hbits, htbl, hacc0, v0, hW0, hv0⟩ := hpre.1
           obtain ⟨hOddC, hWOdd⟩ := hOddRes htbl hacc0 v0 hW0; rw [hv0] at hWOdd
           exact hpre.2 _ _ (by omega) (fastScalarMul_tail_weierstrass h3 hb hk htbl.hp
             (fun i hi => by simpa using hbits i hi) hOddC hWOdd
             (by simpa [pointNegGadget, pointNeg] using hSub) (by simpa using hFinal))))

theorem scalarMulBitsFastWith_relocVerified {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {k : Nat} {double' add' selectPt'}
    (hd : (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt') :
    (scalarMulBitsOnCurveSpec (F := F) (H := H) b (k := k)).RelocVerified
      (scalarMulBitsFastWith (k := k) double' add' selectPt') := by
  apply cwp_to_relocVerified; intro inp
  unfold scalarMulBitsFastWith scalarMulBitsOnCurveSpec
  by_cases hk : 4 ≤ k
  · simp only [dite_eq_left hk]
    have hdS := hd.spec; have haS := ha.spec; have hsS := hs.spec; have h4S := selectPoint4_triple hs
    have hTailS := scalarMulBitsFastTail_triple h3 hb hk hd ha hs inp
    sym =>
      vcgen [hdS, haS, hsS, h4S, hTailS]
      all_goals tactic =>
        clear hdS haS hsS h4S hTailS; split_cmode
        case causal.false | causal.true =>
          first
          | solve_wfBelow
          | (rename_i hpre _ _ _ _; refine ⟨(hpre.2 (k - 1) (by omega)).mono (by omega), ?_⟩; solve_wfBelow)
          | (rename_i hpre _ _ _ _; refine ⟨(hpre.2 (k - 2) (by omega)).mono (by omega), (hpre.2 (k - 1) (by omega)).mono (by omega), ?_⟩; solve_wfBelow)
          | (rename_i hpre _ _ _ _; refine ⟨fun i hi => (hpre.2 i hi).mono (by omega), ?_⟩; solve_wfBelow)
          | (rename_i hpre _ _ _ _ _; refine ⟨fun i hi => (hpre.2 i hi).mono (by omega), ?_⟩; solve_wfBelow)
        all_goals (
          simp only [pointDoubleCanonSpec, pointAddSpec, selectPointSpec] at *
          first
          | assumption
          | (split_and_hyps; grind)
          | (rename_i env hpre hP2 hP3 hP5 hP7
             have hp : onCurve b (evalPt env inp.point) := by first | exact hpre.1 | exact hpre.1.1
             have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by first | exact hpre.2 | exact hpre.1.2
             have htbl := oddTableValid_of_precomp h3 hb hp hP2 hP3 hP5 hP7
             exact ⟨fun i hi => by simpa using hbits0 ⟨i, hi⟩, htbl, hp, 0, by simp,
               by simp [show 3 * ((k - 1) / 3) = k - 1 by omega]⟩)
          | (rename_i env hpre hP2 hP3 hP5 hP7 hSel
             have hp : onCurve b (evalPt env inp.point) := by first | exact hpre.1 | exact hpre.1.1
             have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by first | exact hpre.2 | exact hpre.1.2
             have hbits : ∀ (i : Nat) (hi : i < k), IsBool (inp.bits[i].eval env) := fun i hi => by simpa using hbits0 ⟨i, hi⟩
             have htbl := oddTableValid_of_precomp h3 hb hp hP2 hP3 hP5 hP7
             first
             | exact ⟨hbits, htbl, fastInit_rem1 h3 hb hk ‹_› (bits := inp.bits.map (Lin.eval env)) (fun i hi => by simpa using hbits i hi) htbl (by simpa using hSel)⟩
             | exact ⟨hbits, htbl, fastInit_rem2 h3 hb hk ‹_› ‹_› (bits := inp.bits.map (Lin.eval env)) (fun i hi => by simpa using hbits i hi) htbl (by simpa [evalTbl] using hSel)⟩)
          | (rename_i env hpre _ _ _ _
             have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by first | exact hpre.2 | exact hpre.1.2
             first | exact (by simpa using hbits0 ⟨k - 1, by omega⟩) | exact ⟨by simpa using hbits0 ⟨k - 2, by omega⟩, by simpa using hbits0 ⟨k - 1, by omega⟩⟩))
  · simp only [dite_eq_right hk, scalarMulBitsWith]
    have haux := scalarMulBitsAuxWith_canon_triple (b := b) hd ha hs inp.point inp.bits k (Nat.le_refl k)
    sym =>
      vcgen [haux]
      all_goals tactic =>
        clear haux; split_cmode
        all_goals
          first
          | exact ‹_›
          | (rename_i hpre; exact ⟨hpre.1, hpre.2, by simp [CurvePoint.infLin]⟩)
          | (rename_i hrec; simpa [scalarMulBits, CurvePoint.infLin, CurvePoint.inf, evalShape_scalarMulInput] using hrec)
          | (rename_i env hpre
             have hp : onCurve b (evalPt env inp.point) := by first | exact hpre.1 | exact hpre.1.1
             have hbits0 : ∀ j : Fin k, IsBool (inp.bits.map (Lin.eval env))[j] := by first | exact hpre.2 | exact hpre.1.2
             exact ⟨hp, fun i hi => by simpa using hbits0 ⟨i, hi⟩, onCurve_inf b⟩)

theorem scalarMulBitsFast_relocVerified {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat} :
    (scalarMulBitsOnCurveSpec (F := F) (H := H) b (k := k)).RelocVerified
      (scalarMulBitsFast (F := F) (H := H) (k := k)) :=
  scalarMulBitsFastWith_relocVerified h3 hb pointDoubleCanonGadget_relocVerified
    pointAddGadget_relocVerified selectPointIn_relocVerified

theorem scalarMulBitsFast_causal {b : F} (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := ScalarMulInput k) (Out := CurvePoint)
      (scalarMulBitsFast (F := F) (H := H) (k := k)) :=
  (scalarMulBitsFast_relocVerified h3 hb).causal

end ScalarMulFast

end Lurk
