module

public import Std.WP
public import Lurk.Curve.Pasta
public import LurkProofs.PastaField
public import LurkProofs.Gadgets.CurveGroup
public import LurkProofs.Tactics.Sym

/-!
# Proof-side `FlatCurveModel` & `FlatXYZZModel` (`D87`)

Captures the shared algebraic and flat-limb verification layer for the Pasta curve cycle
(`Pallas` and `Vesta`), without modifying any concrete runtime representation in `Lurk/Curve/*`:

1. Field & `Limbs4` bridge helpers (`FpBridgeModel`, `limbs4IsZero_eq_true_iff`).
2. Generic Jacobian (`dbl-2009-l`, `madd-2007-bl`, `add-2007-bl`) and XYZZ (`dbl-2008-s-1`,
   `madd-2008-s`, `add-2008-s`, `xyzzToJac`) projective algebra over any `[FieldModel F]`.
3. Generic `Std.WP` `vcgen` loop invariants for 64-bit / 4-limb MSB-to-LSB scalar multiplication
   and Montgomery batch inversion (`wordScalarMulLoop_spec`, `limbs4ScalarMulLoop_spec`,
   `batchToAffineLoop_spec`), with zero `Id.run do` body copy-pasting or `__do_jp` references.
4. `FlatCurveModel`: proof-side curve + Affine + 12-`UInt64` Jacobian + `batchToAffine` +
   `scalarMul` model, proving every curve theorem once for both `Pallas` and `Vesta`.
5. `FlatXYZZModel`: extension capturing the 16-`UInt64` `FlatXYZZ` limb projection interface,
   proving all `FlatXYZZ` group-law theorems once for both `Pallas` and `Vesta`.
-/

set_option experimental.vcgen true

@[expose] public section

open scoped Std.WP

namespace Lurk

/-! ## Range & `Limbs4` helpers -/

theorem range_toList_eq_range (n : ℕ) :
    ForIn.toList ([:n] : Std.Legacy.Range) = List.range n := by
  simp [List.range_eq_range']

theorem range_toList_length (n : ℕ) :
    (ForIn.toList ([:n] : Std.Legacy.Range)).length = n := by
  rw [range_toList_eq_range, List.length_range]

theorem range_split_elem {n i : ℕ} {pref suff : List ℕ}
    (h : ForIn.toList ([:n] : Std.Legacy.Range) = pref ++ i :: suff) :
    i = pref.length ∧ pref.length < n := by
  rw [range_toList_eq_range] at h
  have hlen : pref.length < (List.range n).length := by
    rw [h]; simp
  have hlt : pref.length < n := by simpa using hlen
  have hget : (pref ++ i :: suff)[pref.length]'(by simp) = (List.range n)[pref.length]'hlen := by
    simp [← h]
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
    List.getElem_range] at hget
  exact ⟨hget, hlt⟩

theorem uint64_or_eq_zero_iff (x y : UInt64) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hnat : (x ||| y).toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_or] at hnat
    have hboth := Nat.or_eq_zero_iff.mp hnat
    exact ⟨UInt64.toNat_inj.mp hboth.1, UInt64.toNat_inj.mp hboth.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem limbs4IsZero_eq_true_iff (a : Limbs4) : limbs4IsZero a = true ↔ a = Limbs4.zero := by
  cases a with | mk l0 l1 l2 l3 =>
  unfold limbs4IsZero Limbs4.zero
  rw [beq_iff_eq]
  simp only [uint64_or_eq_zero_iff, Limbs4.mk.injEq, and_assoc]

/-! ## Shared `Fp` / `Limbs4` field bridge model (`PallasFp`, `VestaFp`) -/

/-- Proof-side bridge between a 4-limb Montgomery prime field `F` (`PallasFp`, `VestaFp`) and the
reference `Fp (FieldModel.modulus F)` type. -/
structure FpBridgeModel (F : Type) [FieldModel F] where
  val : F → Limbs4
  val_inj : ∀ {a b : F}, val a = val b → a = b
  val_zero : val 0 = Limbs4.zero
  ofNat : ℕ → F
  toNat_ofNat : ∀ n, FieldModel.toNat (ofNat n) = n % FieldModel.modulus F
  ofNat_toNat : ∀ x : F, ofNat (FieldModel.toNat x) = x
  ofFp : Fp (FieldModel.modulus F) → F
  ofFp_eq_ofNat : ∀ x : Fp (FieldModel.modulus F), ofFp x = ofNat x.val
  toFp : F → Fp (FieldModel.modulus F)
  toFp_val : ∀ x : F, (toFp x).val = FieldModel.toNat x
  sqr : F → F
  sqr_eq_mul : ∀ a : F, sqr a = a * a
  double : F → F
  double_eq_add : ∀ a : F, double a = a + a

namespace FpBridgeModel

variable {F : Type} [FieldModel F] (B : FpBridgeModel F)

theorem limbs4IsZero_val_iff (a : F) : limbs4IsZero (B.val a) = true ↔ a = 0 := by
  rw [limbs4IsZero_eq_true_iff]
  exact ⟨fun h => B.val_inj (h.trans B.val_zero.symm), fun h => h ▸ B.val_zero⟩

theorem ofFp_toFp (x : F) : B.ofFp (B.toFp x) = x := by
  rw [B.ofFp_eq_ofNat, B.toFp_val, B.ofNat_toNat]

theorem toFp_ofFp (x : Fp (FieldModel.modulus F)) : B.toFp (B.ofFp x) = x := by
  rw [B.ofFp_eq_ofNat]
  apply Fp.ext
  rw [B.toFp_val, B.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem toFp_zero : B.toFp 0 = (0 : Fp (FieldModel.modulus F)) := by
  apply Fp.ext
  rw [B.toFp_val, FieldModel.toNat_zero]
  rfl

theorem toFp_add (a b : F) : B.toFp (a + b) = B.toFp a + B.toFp b := by
  apply Fp.ext
  rw [B.toFp_val, FieldModel.toNat_add]
  change (FieldModel.toNat a + FieldModel.toNat b) % FieldModel.modulus F =
    ((B.toFp a).val + (B.toFp b).val) % FieldModel.modulus F
  rw [B.toFp_val, B.toFp_val]

theorem toFp_mul (a b : F) : B.toFp (a * b) = B.toFp a * B.toFp b := by
  apply Fp.ext
  rw [B.toFp_val, FieldModel.toNat_mul]
  change (FieldModel.toNat a * FieldModel.toNat b) % FieldModel.modulus F =
    ((B.toFp a).val * (B.toFp b).val) % FieldModel.modulus F
  rw [B.toFp_val, B.toFp_val]

theorem toFp_ofNat (n : ℕ) : B.toFp (B.ofNat n) = (n : Fp (FieldModel.modulus F)) := by
  apply Fp.ext
  rw [B.toFp_val, B.toNat_ofNat]
  rfl

theorem toFp_injective : Function.Injective B.toFp := by
  intro a b h
  have h' : (B.toFp a).val = (B.toFp b).val := congrArg Fp.val h
  rw [B.toFp_val, B.toFp_val] at h'
  exact FieldModel.toNat_injective h'

end FpBridgeModel

/-! ## Generic Jacobian algebra over any `[FieldModel F]` -/

section GenericJacobian

variable {F : Type} [FieldModel F]

/-- Jacobian curve equation `Z ≠ 0 → Y² = X³ + b Z⁶`. -/
def jacOnCurve (b : F) (X Y Z : F) : Prop :=
  Z ≠ 0 → Y * Y = X * X * X + b * ((Z * Z) * (Z * Z) * (Z * Z))

/-- Convert a Jacobian triple `(X, Y, Z)` to an affine `CurvePoint F`. -/
def jacToCurvePoint (X Y Z : F) : CurvePoint F :=
  if Z = 0 then CurvePoint.inf
  else ⟨X * (Z⁻¹ * Z⁻¹), Y * ((Z⁻¹ * Z⁻¹) * Z⁻¹), 0⟩

theorem jacOnCurve_iff_onCurve_toCurvePoint {b X Y Z : F} :
    jacOnCurve b X Y Z ↔ onCurve b (jacToCurvePoint X Y Z) := by
  by_cases hZ : Z = 0
  · simp [jacOnCurve, jacToCurvePoint, hZ, onCurve_inf]
  · simp only [jacOnCurve, jacToCurvePoint, hZ, ↓reduceIte, onCurve, true_or, true_and,
      forall_true_left, zero_ne_one, false_implies, and_true, ne_eq, not_false_eq_true]
    constructor
    · intro h
      have h' := congrArg (fun t => t * (Z⁻¹) ^ 6) h
      have hinv : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hZ
      calc
        Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) * (Y * (Z⁻¹ * Z⁻¹ * Z⁻¹))
            = (Y * Y) * (Z⁻¹) ^ 6 := by ring
        _ = (X * X * X + b * (Z * Z * (Z * Z) * (Z * Z))) * (Z⁻¹) ^ 6 := h'
        _ = X * (Z⁻¹ * Z⁻¹) * (X * (Z⁻¹ * Z⁻¹)) * (X * (Z⁻¹ * Z⁻¹)) +
              b * (Z * Z⁻¹) ^ 6 := by ring
        _ = X * (Z⁻¹ * Z⁻¹) * (X * (Z⁻¹ * Z⁻¹)) * (X * (Z⁻¹ * Z⁻¹)) + b := by
              rw [hinv, one_pow, mul_one]
    · intro h
      have h' := congrArg (fun t => t * Z ^ 6) h
      have hinv : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ
      calc
        Y * Y = (Y * Y) * (Z⁻¹ * Z) ^ 6 := by rw [hinv, one_pow, mul_one]
        _ = (Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) * (Y * (Z⁻¹ * Z⁻¹ * Z⁻¹))) * Z ^ 6 := by ring
        _ = (X * (Z⁻¹ * Z⁻¹) * (X * (Z⁻¹ * Z⁻¹)) * (X * (Z⁻¹ * Z⁻¹)) + b) * Z ^ 6 := h'
        _ = X * X * X * (Z⁻¹ * Z) ^ 6 + b * (Z * Z * (Z * Z) * (Z * Z)) := by ring
        _ = X * X * X + b * (Z * Z * (Z * Z) * (Z * Z)) := by rw [hinv, one_pow, mul_one]

theorem jacToCurvePoint_inf : jacToCurvePoint (1 : F) 1 0 = CurvePoint.inf := by
  simp [jacToCurvePoint]

theorem jacToCurvePoint_ofAffine (x y : F) : jacToCurvePoint x y 1 = ⟨x, y, 0⟩ := by
  simp [jacToCurvePoint]

theorem jacToCurvePoint_neg (X Y Z : F) :
    jacToCurvePoint X (-Y) Z = pointNeg (jacToCurvePoint X Y Z) := by
  by_cases hZ : Z = 0
  · simp [jacToCurvePoint, hZ, pointNeg, CurvePoint.inf]
  · simp [jacToCurvePoint, hZ, pointNeg]

theorem jacEq_iff (X1 Y1 Z1 X2 Y2 Z2 : F) :
    jacToCurvePoint X1 Y1 Z1 = jacToCurvePoint X2 Y2 Z2 ↔
      (if Z1 = 0 then Z2 = 0
       else Z2 ≠ 0 ∧ X1 * (Z2 * Z2) = X2 * (Z1 * Z1) ∧
            Y1 * ((Z2 * Z2) * Z2) = Y2 * ((Z1 * Z1) * Z1)) := by
  by_cases h1 : Z1 = 0 <;> by_cases h2 : Z2 = 0
  · simp [jacToCurvePoint, h1, h2]
  · simp [jacToCurvePoint, h1, h2, CurvePoint.inf]
  · simp [jacToCurvePoint, h1, h2, CurvePoint.inf]
  · simp only [jacToCurvePoint, h1, h2, ↓reduceIte, CurvePoint.mk.injEq, and_true, ne_eq,
      not_false_eq_true, true_and]
    have hZ1 : Z1 ≠ 0 := h1
    have hZ2 : Z2 ≠ 0 := h2
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · calc
          X1 * (Z2 * Z2)
              = (X1 * (Z1⁻¹ * Z1⁻¹)) * (Z1 * Z1) * (Z2 * Z2) := by field_simp [hZ1]
          _ = (X2 * (Z2⁻¹ * Z2⁻¹)) * (Z1 * Z1) * (Z2 * Z2) := by rw [hx]
          _ = X2 * (Z1 * Z1) := by field_simp [hZ2]
      · calc
          Y1 * (Z2 * Z2 * Z2)
              = (Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹)) * (Z1 * Z1 * Z1) * (Z2 * Z2 * Z2) := by
                  field_simp [hZ1]
          _ = (Y2 * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹)) * (Z1 * Z1 * Z1) * (Z2 * Z2 * Z2) := by rw [hy]
          _ = Y2 * (Z1 * Z1 * Z1) := by field_simp [hZ2]
    · rintro ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · calc
          X1 * (Z1⁻¹ * Z1⁻¹)
              = (X1 * (Z2 * Z2)) * (Z1⁻¹ * Z1⁻¹) * (Z2⁻¹ * Z2⁻¹) := by field_simp [hZ2]
          _ = (X2 * (Z1 * Z1)) * (Z1⁻¹ * Z1⁻¹) * (Z2⁻¹ * Z2⁻¹) := by rw [hx]
          _ = X2 * (Z2⁻¹ * Z2⁻¹) := by field_simp [hZ1]
      · calc
          Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹)
              = (Y1 * (Z2 * Z2 * Z2)) * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹) := by
                  field_simp [hZ2]
          _ = (Y2 * (Z1 * Z1 * Z1)) * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹) := by rw [hy]
          _ = Y2 * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹) := by field_simp [hZ1]

/-- Pure algebraic `dbl-2009-l` formula over any `[FieldModel F]`. -/
def jacDouble (X Y Z : F) : F × F × F :=
  if Z = 0 ∨ Y = 0 then (1, 1, 0)
  else
    let a := X * X
    let bVal := Y * Y
    let c := bVal * bVal
    let xPlusB := X + bVal
    let d := (xPlusB * xPlusB - a - c) + (xPlusB * xPlusB - a - c)
    let e := (a + a) + a
    let f := e * e
    let x3 := f - (d + d)
    let c8 := ((c + c) + (c + c)) + ((c + c) + (c + c))
    let y3 := e * (d - x3) - c8
    let z3 := (Y + Y) * Z
    (x3, y3, z3)

/-- `dbl-2009-l` agrees with `pointDouble` under `jacToCurvePoint`. -/
theorem jacToCurvePoint_double (h3 : 3 < FieldModel.modulus F) (X Y Z : F) :
    let r := jacDouble X Y Z
    jacToCurvePoint r.1 r.2.1 r.2.2 = pointDouble (jacToCurvePoint X Y Z) := by
  have h2ne : (2 : F) ≠ 0 := FieldModel.two_ne_zero (by omega)
  by_cases hZ : Z = 0
  · simp [jacDouble, jacToCurvePoint, hZ, pointDouble, CurvePoint.inf]
  · by_cases hY : Y = 0
    · simp [jacDouble, jacToCurvePoint, hZ, hY, pointDouble, CurvePoint.inf]
    · have h2Y : Y + Y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2ne hY
      have hz3 : (Y + Y) * Z ≠ 0 := mul_ne_zero h2Y hZ
      have hySum : Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) + Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) ≠ 0 := by
        have h : Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) + Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) =
            (Y + Y) * (Z⁻¹ * Z⁻¹ * Z⁻¹) := by ring
        rw [h]
        exact mul_ne_zero h2Y
          (mul_ne_zero (mul_ne_zero (inv_ne_zero hZ) (inv_ne_zero hZ)) (inv_ne_zero hZ))
      simp only [jacDouble, hZ, hY, or_self, ↓reduceIte, jacToCurvePoint, hz3,
        pointDouble, ne_eq, not_true_eq_false, hySum, CurvePoint.mk.injEq, and_true]
      simp only [Nat.cast_ofNat]
      have hY2 : Y + Y = 2 * Y := by ring
      have hys2 : Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) + Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) =
          2 * Y * (Z⁻¹ * Z⁻¹ * Z⁻¹) := by ring
      rw [hY2, hys2]
      constructor
      · field_simp [h2ne, hY, hZ]; ring
      · field_simp [h2ne, hY, hZ]; ring

theorem jacOnCurve_double (h3 : 3 < FieldModel.modulus F) {b X Y Z : F}
    (hp : jacOnCurve b X Y Z) :
    let r := jacDouble X Y Z
    jacOnCurve b r.1 r.2.1 r.2.2 := by
  dsimp only
  rw [jacOnCurve_iff_onCurve_toCurvePoint, jacToCurvePoint_double h3]
  exact onCurve_pointDouble (jacOnCurve_iff_onCurve_toCurvePoint.mp hp)

/-- Pure algebraic `madd-2007-bl` formula over any `[FieldModel F]`. -/
def jacAddMixed (X1 Y1 Z1 x2 y2 : F) (qIsInf : Bool) : F × F × F :=
  if qIsInf then (X1, Y1, Z1)
  else if Z1 = 0 then (x2, y2, 1)
  else
    let z1z1 := Z1 * Z1
    let u2 := x2 * z1z1
    let s2 := y2 * Z1 * z1z1
    let h := u2 - X1
    let r := (s2 - Y1) + (s2 - Y1)
    if h = 0 then
      if r = 0 then jacDouble X1 Y1 Z1
      else (1, 1, 0)
    else
      let hh := h * h
      let i := (hh + hh) + (hh + hh)
      let j := h * i
      let v := X1 * i
      let x3 := r * r - j - (v + v)
      let y3 := r * (v - x3) - (Y1 + Y1) * j
      let z3 := (Z1 + h) * (Z1 + h) - z1z1 - hh
      (x3, y3, z3)

/-- `madd-2007-bl` agrees with `pointAdd` under `jacToCurvePoint`. -/
theorem jacToCurvePoint_addMixed (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 Z1 x2 y2 : F) (qIsInf : Bool)
    (hp : jacOnCurve b X1 Y1 Z1)
    (hq : qIsInf = false → y2 * y2 = x2 * x2 * x2 + b) :
    let r := jacAddMixed X1 Y1 Z1 x2 y2 qIsInf
    jacToCurvePoint r.1 r.2.1 r.2.2 =
      pointAdd (jacToCurvePoint X1 Y1 Z1) (if qIsInf then CurvePoint.inf else ⟨x2, y2, 0⟩) := by
  have h2ne : (2 : F) ≠ 0 := FieldModel.two_ne_zero (by omega)
  cases qIsInf
  · simp only [jacAddMixed, Bool.false_eq_true, ↓reduceIte]
    by_cases hZ1 : Z1 = 0
    · simp [hZ1, jacToCurvePoint, pointAdd, CurvePoint.inf]
    · simp only [hZ1, ↓reduceIte]
      set x1 : F := X1 * (Z1⁻¹ * Z1⁻¹)
      set y1 : F := Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹)
      have hpAff : y1 * y1 = x1 * x1 * x1 + b := by
        have hOn := (jacOnCurve_iff_onCurve_toCurvePoint.mp hp).2.1
        simp only [jacToCurvePoint, hZ1, ↓reduceIte] at hOn
        exact hOn trivial
      have hqAff : y2 * y2 = x2 * x2 * x2 + b := hq rfl
      set z1z1 := Z1 * Z1
      set u2 := x2 * z1z1
      set s2 := y2 * Z1 * z1z1
      set h := u2 - X1
      set r := (s2 - Y1) + (s2 - Y1)
      have hh_eq : h = (x2 - x1) * (Z1 * Z1) := by
        simp only [h, u2, z1z1, x1]; field_simp [hZ1]
      have hr_eq : r = 2 * (y2 - y1) * (Z1 * Z1 * Z1) := by
        simp only [r, s2, z1z1, y1]; field_simp [hZ1]; ring
      by_cases hh0 : h = 0
      · simp only [hh0, ↓reduceIte]
        have hxEq : X1 * (Z1⁻¹ * Z1⁻¹) = x2 := by
          have hmul : (x2 - x1) * (Z1 * Z1) = 0 := by rw [← hh_eq]; exact hh0
          have hsub : x2 - x1 = 0 := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hZ1 hZ1)
          exact (sub_eq_zero.mp hsub).symm
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          have hyEq : Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) = y2 := by
            have hmul : 2 * (y2 - y1) * (Z1 * Z1 * Z1) = 0 := by rw [← hr_eq]; exact hr0
            have h2y : 2 * (y2 - y1) = 0 :=
              (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (mul_ne_zero hZ1 hZ1) hZ1)
            have hsub : y2 - y1 = 0 := (mul_eq_zero.mp h2y).resolve_left h2ne
            exact (sub_eq_zero.mp hsub).symm
          rw [jacToCurvePoint_double h3]
          have hqEq : (⟨x2, y2, 0⟩ : CurvePoint F) = jacToCurvePoint X1 Y1 Z1 := by
            simp only [jacToCurvePoint, hZ1, ↓reduceIte]
            exact CurvePoint.ext hxEq.symm hyEq.symm rfl
          rw [hqEq, pointAdd_self (by simp [jacToCurvePoint, hZ1])]
        · simp only [hr0, ↓reduceIte, jacToCurvePoint_inf]
          have hyNe : y2 - y1 ≠ 0 := by
            intro hsub; apply hr0; rw [hr_eq, hsub, mul_zero, zero_mul]
          have hysq : (y2 - y1) * (y1 + y2) = 0 := by
            have hxEq' : x1 = x2 := hxEq
            rw [← hxEq'] at hqAff
            linear_combination hqAff - hpAff
          have hySum : Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) + y2 = 0 :=
            (mul_eq_zero.mp hysq).resolve_left hyNe
          simp only [jacToCurvePoint, hZ1, ↓reduceIte, pointAdd, ne_eq, not_true_eq_false,
            hxEq, hySum]
      · simp only [hh0, ↓reduceIte]
        have hxNe : X1 * (Z1⁻¹ * Z1⁻¹) ≠ x2 := by
          intro hEq; apply hh0
          have hEq' : x1 = x2 := hEq
          rw [hh_eq, hEq', sub_self, zero_mul]
        have hz3_eq : (Z1 + h) * (Z1 + h) - z1z1 - h * h = 2 * Z1 * h := by
          simp only [z1z1]; ring
        have hz3 : (Z1 + h) * (Z1 + h) - z1z1 - h * h ≠ 0 := by
          rw [hz3_eq]; exact mul_ne_zero (mul_ne_zero h2ne hZ1) hh0
        simp only [jacToCurvePoint, hZ1, hz3, ↓reduceIte, pointAdd, ne_eq, not_true_eq_false,
          hxNe, CurvePoint.mk.injEq, and_true]
        have hdx_eq : x2 - X1 * (Z1⁻¹ * Z1⁻¹) = h * (Z1⁻¹ * Z1⁻¹) := by
          simp only [h, u2, z1z1]; field_simp [hZ1]
        have hdy_eq : y2 - Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) = (s2 - Y1) * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) := by
          simp only [s2, z1z1]; field_simp [hZ1]
        rw [hz3_eq, hdx_eq, hdy_eq]
        constructor
        · simp only [r]; field_simp [h2ne, hZ1, hh0]; simp only [h, u2, z1z1]; ring
        · simp only [r]; field_simp [h2ne, hZ1, hh0]; simp only [h, u2, z1z1]; ring
  · simp only [jacAddMixed, ↓reduceIte]
    by_cases hZ1 : Z1 = 0
    · simp [jacToCurvePoint, hZ1, pointAdd, CurvePoint.inf]
    · rw [pointAdd_inf_right (by simp [jacToCurvePoint, hZ1])]

theorem jacOnCurve_addMixed (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 Z1 x2 y2 : F) (qIsInf : Bool)
    (hp : jacOnCurve b X1 Y1 Z1)
    (hq : qIsInf = false → y2 * y2 = x2 * x2 * x2 + b) :
    let r := jacAddMixed X1 Y1 Z1 x2 y2 qIsInf
    jacOnCurve b r.1 r.2.1 r.2.2 := by
  dsimp only
  rw [jacOnCurve_iff_onCurve_toCurvePoint, jacToCurvePoint_addMixed h3 X1 Y1 Z1 x2 y2 qIsInf hp hq]
  apply onCurve_pointAdd (jacOnCurve_iff_onCurve_toCurvePoint.mp hp)
  cases qIsInf
  · refine ⟨Or.inl rfl, fun _ => hq rfl, fun h => absurd h zero_ne_one⟩
  · exact onCurve_inf b

/-- Pure algebraic `add-2007-bl` formula over any `[FieldModel F]`. -/
def jacAdd (X1 Y1 Z1 X2 Y2 Z2 : F) : F × F × F :=
  if Z2 = 0 then (X1, Y1, Z1)
  else if Z1 = 0 then (X2, Y2, Z2)
  else
    let z1z1 := Z1 * Z1
    let z2z2 := Z2 * Z2
    let u1 := X1 * z2z2
    let u2 := X2 * z1z1
    let s1 := Y1 * Z2 * z2z2
    let s2 := Y2 * Z1 * z1z1
    let h := u2 - u1
    let r := (s2 - s1) + (s2 - s1)
    if h = 0 then
      if r = 0 then jacDouble X1 Y1 Z1
      else (1, 1, 0)
    else
      let i := (h + h) * (h + h)
      let j := h * i
      let v := u1 * i
      let x3 := r * r - j - (v + v)
      let y3 := r * (v - x3) - (s1 + s1) * j
      let z3 := ((Z1 + Z2) * (Z1 + Z2) - z1z1 - z2z2) * h
      (x3, y3, z3)

/-- `add-2007-bl` agrees with `pointAdd` under `jacToCurvePoint`. -/
theorem jacToCurvePoint_add (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 Z1 X2 Y2 Z2 : F)
    (hp : jacOnCurve b X1 Y1 Z1) (hq : jacOnCurve b X2 Y2 Z2) :
    let r := jacAdd X1 Y1 Z1 X2 Y2 Z2
    jacToCurvePoint r.1 r.2.1 r.2.2 =
      pointAdd (jacToCurvePoint X1 Y1 Z1) (jacToCurvePoint X2 Y2 Z2) := by
  have h2ne : (2 : F) ≠ 0 := FieldModel.two_ne_zero (by omega)
  by_cases hZ2 : Z2 = 0
  · simp only [jacAdd, hZ2, ↓reduceIte]
    by_cases hZ1 : Z1 = 0
    · simp [jacToCurvePoint, hZ1, pointAdd, CurvePoint.inf]
    · simp only [jacToCurvePoint, ↓reduceIte]
      rw [pointAdd_inf_right (by simp [hZ1])]
  · by_cases hZ1 : Z1 = 0
    · simp [jacAdd, hZ1, hZ2, jacToCurvePoint, pointAdd, CurvePoint.inf]
    · simp only [jacAdd, hZ1, hZ2, ↓reduceIte]
      set x1 : F := X1 * (Z1⁻¹ * Z1⁻¹)
      set y1 : F := Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹)
      set x2 : F := X2 * (Z2⁻¹ * Z2⁻¹)
      set y2 : F := Y2 * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹)
      have hpAff : y1 * y1 = x1 * x1 * x1 + b := by
        have hOn := (jacOnCurve_iff_onCurve_toCurvePoint.mp hp).2.1
        simp only [jacToCurvePoint, hZ1, ↓reduceIte] at hOn
        exact hOn trivial
      have hqAff : y2 * y2 = x2 * x2 * x2 + b := by
        have hOn := (jacOnCurve_iff_onCurve_toCurvePoint.mp hq).2.1
        simp only [jacToCurvePoint, hZ2, ↓reduceIte] at hOn
        exact hOn trivial
      set z1z1 := Z1 * Z1
      set z2z2 := Z2 * Z2
      set u1 := X1 * z2z2
      set u2 := X2 * z1z1
      set s1 := Y1 * Z2 * z2z2
      set s2 := Y2 * Z1 * z1z1
      set h := u2 - u1
      set r := (s2 - s1) + (s2 - s1)
      have hh_eq : h = (x2 - x1) * (Z1 * Z1) * (Z2 * Z2) := by
        simp only [h, u1, u2, z1z1, z2z2, x1, x2]; field_simp [hZ1, hZ2]
      have hr_eq : r = 2 * (y2 - y1) * (Z1 * Z1 * Z1) * (Z2 * Z2 * Z2) := by
        simp only [r, s1, s2, z1z1, z2z2, y1, y2]; field_simp [hZ1, hZ2]; ring
      have hZ12_2 : (Z1 * Z1) * (Z2 * Z2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hZ1 hZ1) (mul_ne_zero hZ2 hZ2)
      have hZ12_3 : (Z1 * Z1 * Z1) * (Z2 * Z2 * Z2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hZ1 hZ1) hZ1) (mul_ne_zero (mul_ne_zero hZ2 hZ2) hZ2)
      by_cases hh0 : h = 0
      · simp only [hh0, ↓reduceIte]
        have hxEq : X1 * (Z1⁻¹ * Z1⁻¹) = X2 * (Z2⁻¹ * Z2⁻¹) := by
          have hmul : (x2 - x1) * ((Z1 * Z1) * (Z2 * Z2)) = 0 := by
            rw [← mul_assoc, ← hh_eq]; exact hh0
          have hsub : x2 - x1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZ12_2
          exact (sub_eq_zero.mp hsub).symm
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          have hyEq : Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) = Y2 * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹) := by
            have hmul : (2 * (y2 - y1)) * ((Z1 * Z1 * Z1) * (Z2 * Z2 * Z2)) = 0 := by
              rw [← mul_assoc, ← hr_eq]; exact hr0
            have h2y : 2 * (y2 - y1) = 0 := (mul_eq_zero.mp hmul).resolve_right hZ12_3
            have hsub : y2 - y1 = 0 := (mul_eq_zero.mp h2y).resolve_left h2ne
            exact (sub_eq_zero.mp hsub).symm
          rw [jacToCurvePoint_double h3]
          have hqEq : jacToCurvePoint X2 Y2 Z2 = jacToCurvePoint X1 Y1 Z1 := by
            simp only [jacToCurvePoint, hZ1, hZ2, ↓reduceIte]
            exact CurvePoint.ext hxEq.symm hyEq.symm rfl
          rw [hqEq, pointAdd_self (by simp [jacToCurvePoint, hZ1])]
        · simp only [hr0, ↓reduceIte, jacToCurvePoint_inf]
          have hyNe : y2 - y1 ≠ 0 := by
            intro hsub; apply hr0; rw [hr_eq, hsub, mul_zero, zero_mul, zero_mul]
          have hysq : (y2 - y1) * (y1 + y2) = 0 := by
            have hxEq' : x1 = x2 := hxEq
            rw [← hxEq'] at hqAff
            linear_combination hqAff - hpAff
          have hySum : Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) + Y2 * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹) = 0 :=
            (mul_eq_zero.mp hysq).resolve_left hyNe
          simp only [jacToCurvePoint, hZ1, hZ2, ↓reduceIte, pointAdd, ne_eq, not_true_eq_false,
            hxEq, hySum]
      · simp only [hh0, ↓reduceIte]
        have hxNe : X1 * (Z1⁻¹ * Z1⁻¹) ≠ X2 * (Z2⁻¹ * Z2⁻¹) := by
          intro hEq; apply hh0
          have hEq' : x1 = x2 := hEq
          rw [hh_eq, hEq', sub_self, zero_mul, zero_mul]
        have hz3_eq : ((Z1 + Z2) * (Z1 + Z2) - z1z1 - z2z2) * h = 2 * Z1 * Z2 * h := by
          simp only [z1z1, z2z2]; ring
        have hz3 : ((Z1 + Z2) * (Z1 + Z2) - z1z1 - z2z2) * h ≠ 0 := by
          rw [hz3_eq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne hZ1) hZ2) hh0
        have hdx_eq : X2 * (Z2⁻¹ * Z2⁻¹) - X1 * (Z1⁻¹ * Z1⁻¹) =
            h * (Z1⁻¹ * Z1⁻¹) * (Z2⁻¹ * Z2⁻¹) := by
          simp only [h, u1, u2, z1z1, z2z2]; field_simp [hZ1, hZ2]
        have hdy_eq : Y2 * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹) - Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) =
            (s2 - s1) * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) * (Z2⁻¹ * Z2⁻¹ * Z2⁻¹) := by
          simp only [s1, s2, z1z1, z2z2]; field_simp [hZ1, hZ2]
        simp only [jacToCurvePoint, hZ1, hZ2, hz3, ↓reduceIte, pointAdd, ne_eq, not_true_eq_false,
          hxNe, CurvePoint.mk.injEq, and_true]
        rw [hz3_eq, hdx_eq, hdy_eq]
        constructor
        · simp only [r]; field_simp [h2ne, hZ1, hZ2, hh0]; simp only [h, u1, u2, z1z1, z2z2]; ring
        · simp only [r]; field_simp [h2ne, hZ1, hZ2, hh0]; simp only [h, u1, u2, z1z1, z2z2]; ring

theorem jacOnCurve_add (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 Z1 X2 Y2 Z2 : F)
    (hp : jacOnCurve b X1 Y1 Z1) (hq : jacOnCurve b X2 Y2 Z2) :
    let r := jacAdd X1 Y1 Z1 X2 Y2 Z2
    jacOnCurve b r.1 r.2.1 r.2.2 := by
  dsimp only
  rw [jacOnCurve_iff_onCurve_toCurvePoint, jacToCurvePoint_add h3 X1 Y1 Z1 X2 Y2 Z2 hp hq]
  exact onCurve_pointAdd (jacOnCurve_iff_onCurve_toCurvePoint.mp hp)
    (jacOnCurve_iff_onCurve_toCurvePoint.mp hq)

end GenericJacobian

/-! ## Generic XYZZ projective algebra over any `[FieldModel F]` -/

section GenericXYZZ

variable {F : Type} [FieldModel F]

/-- Map an XYZZ projective quadruple `(X, Y, ZZ, ZZZ)` (`ZZ = Z²`, `ZZZ = Z³`) to an affine
`CurvePoint F` (`𝒪` when `ZZ = 0`, else `(X / ZZ, Y / ZZZ)`). -/
def xyzzToCurvePoint (X Y ZZ ZZZ : F) : CurvePoint F :=
  if ZZ = 0 then CurvePoint.inf
  else ⟨X * ZZ⁻¹, Y * ZZZ⁻¹, 0⟩

/-- Valid XYZZ projective invariant: `ZZ = Z²`, `ZZZ = Z³` for some `Z : F`, and the represented
affine point lies on `y² = x³ + b`. -/
def xyzzValid (b : F) (X Y ZZ ZZZ : F) : Prop :=
  (∃ Z : F, ZZ = Z * Z ∧ ZZZ = Z * Z * Z) ∧ onCurve b (xyzzToCurvePoint X Y ZZ ZZZ)

theorem xyzzToCurvePoint_inf : xyzzToCurvePoint (0 : F) 0 0 0 = CurvePoint.inf := by
  simp [xyzzToCurvePoint]

theorem xyzzValid_inf (b : F) : xyzzValid b (0 : F) 0 0 0 :=
  ⟨⟨0, by simp, by simp⟩, by rw [xyzzToCurvePoint_inf]; exact onCurve_inf b⟩

/-- Pure algebraic `dbl-2008-s-1` XYZZ doubling over any `[FieldModel F]`. -/
def xyzzDouble (X Y ZZ ZZZ : F) : F × F × F × F :=
  if ZZ = 0 ∨ Y = 0 then (0, 0, 0, 0)
  else
    let u := Y + Y
    let v := u * u
    let w := u * v
    let s := X * v
    let xSq := X * X
    let m := (xSq + xSq) + xSq
    let x3 := m * m - (s + s)
    let y3 := m * (s - x3) - w * Y
    let zz3 := v * ZZ
    let zzz3 := w * ZZZ
    (x3, y3, zz3, zzz3)

/-- `dbl-2008-s-1` preserves the `ZZ = Z²`, `ZZZ = Z³` invariant and agrees with `pointDouble`. -/
theorem xyzzDouble_spec (h3 : 3 < FieldModel.modulus F) {b : F} (X Y ZZ ZZZ : F)
    (hval : xyzzValid b X Y ZZ ZZZ) :
    let r := xyzzDouble X Y ZZ ZZZ
    xyzzValid b r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
    xyzzToCurvePoint r.1 r.2.1 r.2.2.1 r.2.2.2 = pointDouble (xyzzToCurvePoint X Y ZZ ZZZ) := by
  have h2ne : (2 : F) ≠ 0 := FieldModel.two_ne_zero (by omega)
  rcases hval with ⟨⟨Z, hZZ, hZZZ⟩, hon⟩
  by_cases hZZ0 : ZZ = 0
  · dsimp only [xyzzDouble]
    simp only [hZZ0, true_or, ↓reduceIte]
    exact ⟨xyzzValid_inf b, by simp [xyzzToCurvePoint, pointDouble, CurvePoint.inf]⟩
  · have hZ : Z ≠ 0 := by intro hz; apply hZZ0; rw [hZZ, hz, mul_zero]
    have hZZZ_ne : ZZZ ≠ 0 := by rw [hZZZ]; exact mul_ne_zero (mul_ne_zero hZ hZ) hZ
    by_cases hY0 : Y = 0
    · dsimp only [xyzzDouble]
      simp only [hZZ0, hY0, or_true, ↓reduceIte]
      exact ⟨xyzzValid_inf b, by simp [xyzzToCurvePoint, hZZ0, pointDouble, CurvePoint.inf]⟩
    · have h2Y : Y + Y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2ne hY0
      have hv : (Y + Y) * (Y + Y) ≠ 0 := mul_ne_zero h2Y h2Y
      have hzz3_ne : ((Y + Y) * (Y + Y)) * ZZ ≠ 0 := mul_ne_zero hv hZZ0
      have hZ3_rel : ((Y + Y) * (Y + Y)) * ZZ = ((Y + Y) * Z) * ((Y + Y) * Z) ∧
          ((Y + Y) * ((Y + Y) * (Y + Y))) * ZZZ =
            ((Y + Y) * Z) * ((Y + Y) * Z) * ((Y + Y) * Z) := by
        rw [hZZ, hZZZ]; constructor <;> ring
      have hySum : Y * ZZZ⁻¹ + Y * ZZZ⁻¹ ≠ 0 := by
        have h : Y * ZZZ⁻¹ + Y * ZZZ⁻¹ = (Y + Y) * ZZZ⁻¹ := by ring
        rw [h]; exact mul_ne_zero h2Y (inv_ne_zero hZZZ_ne)
      have hpt : xyzzToCurvePoint (xyzzDouble X Y ZZ ZZZ).1 (xyzzDouble X Y ZZ ZZZ).2.1
          (xyzzDouble X Y ZZ ZZZ).2.2.1 (xyzzDouble X Y ZZ ZZZ).2.2.2 =
          pointDouble (xyzzToCurvePoint X Y ZZ ZZZ) := by
        simp only [xyzzDouble, hZZ0, hY0, or_self, ↓reduceIte, xyzzToCurvePoint, hzz3_ne,
          pointDouble, ne_eq, not_true_eq_false, hySum, CurvePoint.mk.injEq, and_true]
        simp only [Nat.cast_ofNat]
        rw [hZZ, hZZZ]
        have h2Y_eq : Y + Y = 2 * Y := by ring
        have hys2 : Y * (Z * Z * Z)⁻¹ + Y * (Z * Z * Z)⁻¹ = 2 * Y * (Z * Z * Z)⁻¹ := by ring
        rw [h2Y_eq, hys2]
        constructor
        · field_simp [h2ne, hY0, hZ]; ring
        · field_simp [h2ne, hY0, hZ]; ring
      refine ⟨⟨⟨(Y + Y) * Z, ?_⟩, ?_⟩, hpt⟩
      · simpa only [xyzzDouble, hZZ0, hY0, or_self, ↓reduceIte] using hZ3_rel
      · rw [hpt]; exact onCurve_pointDouble hon

/-- Pure algebraic `madd-2008-s` mixed XYZZ + finite Affine addition over any `[FieldModel F]`. -/
def xyzzAddMixed (X1 Y1 ZZ1 ZZZ1 qx qy : F) (isNeg : Bool) : F × F × F × F :=
  let qy' := if isNeg then -qy else qy
  if ZZ1 = 0 then (qx, qy', 1, 1)
  else
    let u2 := qx * ZZ1
    let s2 := qy' * ZZZ1
    let pL := u2 - X1
    let rL := s2 - Y1
    if pL = 0 then
      if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1
      else (0, 0, 0, 0)
    else
      let pp := pL * pL
      let ppp := pL * pp
      let qL := X1 * pp
      let x3 := (rL * rL - ppp) - (qL + qL)
      let y3 := rL * (qL - x3) - Y1 * ppp
      let zz3 := ZZ1 * pp
      let zzz3 := ZZZ1 * ppp
      (x3, y3, zz3, zzz3)

/-- `madd-2008-s` preserves `xyzzValid` and agrees with `pointAdd` (with optional negation `isNeg`). -/
theorem xyzzAddMixed_spec (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 ZZ1 ZZZ1 qx qy : F) (isNeg : Bool)
    (hp : xyzzValid b X1 Y1 ZZ1 ZZZ1) (hq : qy * qy = qx * qx * qx + b) :
    let r := xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg
    let qPt : CurvePoint F := if isNeg then pointNeg ⟨qx, qy, 0⟩ else ⟨qx, qy, 0⟩
    xyzzValid b r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
    xyzzToCurvePoint r.1 r.2.1 r.2.2.1 r.2.2.2 =
      pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) qPt := by
  set qy' : F := if isNeg then -qy else qy
  have hqPt_eq : (if isNeg then pointNeg (⟨qx, qy, 0⟩ : CurvePoint F) else ⟨qx, qy, 0⟩) =
      ⟨qx, qy', 0⟩ := by
    cases isNeg <;> simp [qy', pointNeg]
  have hqAff : qy' * qy' = qx * qx * qx + b := by
    cases isNeg
    · simpa [qy'] using hq
    · simp only [qy', ↓reduceIte, neg_mul_neg]; exact hq
  have hqOn : onCurve b (⟨qx, qy', 0⟩ : CurvePoint F) :=
    ⟨Or.inl rfl, fun _ => hqAff, fun h => absurd h zero_ne_one⟩
  rcases hp with ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
  dsimp only
  rw [hqPt_eq]
  by_cases hZZ1_0 : ZZ1 = 0
  · dsimp only [xyzzAddMixed]
    have hpt : xyzzToCurvePoint qx qy' 1 1 =
        pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) ⟨qx, qy', 0⟩ := by
      simp [xyzzToCurvePoint, hZZ1_0, pointAdd, CurvePoint.inf]
    simp only [hZZ1_0, ↓reduceIte]
    refine ⟨⟨⟨1, by simp, by simp⟩, ?_⟩, ?_⟩
    · change onCurve b (xyzzToCurvePoint qx qy' 1 1)
      rw [hpt]; exact onCurve_pointAdd hpOn hqOn
    · simpa [qy', hZZ1_0] using hpt
  · have hZ1 : Z1 ≠ 0 := by intro hz; apply hZZ1_0; rw [hZZ1, hz, mul_zero]
    have hZZZ1_ne : ZZZ1 ≠ 0 := by rw [hZZZ1]; exact mul_ne_zero (mul_ne_zero hZ1 hZ1) hZ1
    set x1 : F := X1 * ZZ1⁻¹
    set y1 : F := Y1 * ZZZ1⁻¹
    have hpAff : y1 * y1 = x1 * x1 * x1 + b := by
      have h := hpOn.2.1
      simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte] at h
      exact h trivial
    set u2 := qx * ZZ1
    set s2 := qy' * ZZZ1
    set pL := u2 - X1
    set rL := s2 - Y1
    have hpL_eq : pL = (qx - x1) * ZZ1 := by
      simp only [pL, u2, x1]; field_simp [hZZ1_0]
    have hrL_eq : rL = (qy' - y1) * ZZZ1 := by
      simp only [rL, s2, y1]; field_simp [hZZZ1_ne]
    by_cases hp0 : pL = 0
    · have hxEq : X1 * ZZ1⁻¹ = qx := by
        have hmul : (qx - x1) * ZZ1 = 0 := by rw [← hpL_eq]; exact hp0
        have hsub : qx - x1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZ1_0
        exact (sub_eq_zero.mp hsub).symm
      by_cases hr0 : rL = 0
      · have hyEq : Y1 * ZZZ1⁻¹ = qy' := by
          have hmul : (qy' - y1) * ZZZ1 = 0 := by rw [← hrL_eq]; exact hr0
          have hsub : qy' - y1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZZ1_ne
          exact (sub_eq_zero.mp hsub).symm
        have hstep : xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg = xyzzDouble X1 Y1 ZZ1 ZZZ1 := by
          unfold xyzzAddMixed; sym_lift_lets
          simp only [hZZ1_0, ↓reduceIte]
          change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
          simp only [hp0, hr0, ↓reduceIte]
        rw [hstep]
        have hdbl := xyzzDouble_spec h3 X1 Y1 ZZ1 ZZZ1 ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
        refine ⟨hdbl.1, ?_⟩
        rw [hdbl.2]
        have hqEq : (⟨qx, qy', 0⟩ : CurvePoint F) = xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1 := by
          simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte]
          exact CurvePoint.ext hxEq.symm hyEq.symm rfl
        rw [hqEq, pointAdd_self (by simp [xyzzToCurvePoint, hZZ1_0])]
      · have hstep : xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg = (0, 0, 0, 0) := by
          unfold xyzzAddMixed; sym_lift_lets
          simp only [hZZ1_0, ↓reduceIte]
          change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
          simp only [hp0, hr0, ↓reduceIte]
        rw [hstep]
        refine ⟨xyzzValid_inf b, ?_⟩
        rw [xyzzToCurvePoint_inf]
        have hyNe : qy' - y1 ≠ 0 := by
          intro hsub; apply hr0; rw [hrL_eq, hsub, zero_mul]
        have hysq : (qy' - y1) * (y1 + qy') = 0 := by
          have hxEq' : x1 = qx := hxEq
          rw [← hxEq'] at hqAff
          linear_combination hqAff - hpAff
        have hySum : Y1 * ZZZ1⁻¹ + qy' = 0 := (mul_eq_zero.mp hysq).resolve_left hyNe
        simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte, pointAdd, ne_eq, not_true_eq_false,
          hxEq, hySum]
    · have hxNe : X1 * ZZ1⁻¹ ≠ qx := by
        intro hEq; apply hp0
        have hEq' : x1 = qx := hEq
        rw [hpL_eq, hEq', sub_self, zero_mul]
      have hpp_ne : pL * pL ≠ 0 := mul_ne_zero hp0 hp0
      have hzz3_ne : ZZ1 * (pL * pL) ≠ 0 := mul_ne_zero hZZ1_0 hpp_ne
      have hZ3_rel : ZZ1 * (pL * pL) = (Z1 * pL) * (Z1 * pL) ∧
          ZZZ1 * (pL * (pL * pL)) = (Z1 * pL) * (Z1 * pL) * (Z1 * pL) := by
        rw [hZZ1, hZZZ1]; constructor <;> ring
      have hdx_eq : qx - X1 * ZZ1⁻¹ = pL * ZZ1⁻¹ := by
        simp only [pL, u2]; field_simp [hZZ1_0]
      have hdy_eq : qy' - Y1 * ZZZ1⁻¹ = rL * ZZZ1⁻¹ := by
        simp only [rL, s2]; field_simp [hZZZ1_ne]
      have hres_eq : xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg =
          ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)),
           rL * (X1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)))) -
             Y1 * (pL * (pL * pL)),
           ZZ1 * (pL * pL),
           ZZZ1 * (pL * (pL * pL))) := by
        unfold xyzzAddMixed; sym_lift_lets
        simp only [hZZ1_0, ↓reduceIte]
        change (if pL = 0 then _ else _) = _
        simp only [hp0, ↓reduceIte]
        rfl
      rw [hres_eq]
      have hpt : xyzzToCurvePoint
          ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)))
          (rL * (X1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)))) -
            Y1 * (pL * (pL * pL)))
          (ZZ1 * (pL * pL))
          (ZZZ1 * (pL * (pL * pL))) =
          pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) ⟨qx, qy', 0⟩ := by
        simp only [xyzzToCurvePoint, hZZ1_0, hzz3_ne, ↓reduceIte, pointAdd, ne_eq,
          not_true_eq_false, hxNe, CurvePoint.mk.injEq, and_true]
        rw [hdx_eq, hdy_eq, hZZ1, hZZZ1]
        have hpL_sub : qx = (pL + X1) * (Z1 * Z1)⁻¹ := by
          simp only [pL, u2, hZZ1]; field_simp [hZ1]; ring
        constructor
        · rw [hpL_sub]; field_simp [hZ1, hp0]; ring
        · rw [hpL_sub]; field_simp [hZ1, hp0]; ring
      refine ⟨⟨⟨Z1 * pL, hZ3_rel⟩, ?_⟩, hpt⟩
      rw [hpt]; exact onCurve_pointAdd hpOn hqOn

/-- Pure algebraic `add-2008-s` XYZZ + XYZZ addition over any `[FieldModel F]`. -/
def xyzzAdd (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : F) : F × F × F × F :=
  if ZZ2 = 0 then (X1, Y1, ZZ1, ZZZ1)
  else if ZZ1 = 0 then (X2, Y2, ZZ2, ZZZ2)
  else
    let u1 := X1 * ZZ2
    let u2 := X2 * ZZ1
    let s1 := Y1 * ZZZ2
    let s2 := Y2 * ZZZ1
    let pL := u2 - u1
    let rL := s2 - s1
    if pL = 0 then
      if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1
      else (0, 0, 0, 0)
    else
      let pp := pL * pL
      let ppp := pL * pp
      let qL := u1 * pp
      let x3 := (rL * rL - ppp) - (qL + qL)
      let y3 := rL * (qL - x3) - s1 * ppp
      let zz3 := (ZZ1 * ZZ2) * pp
      let zzz3 := (ZZZ1 * ZZZ2) * ppp
      (x3, y3, zz3, zzz3)

/-- `add-2008-s` preserves `xyzzValid` and agrees with `pointAdd`. -/
theorem xyzzAdd_spec (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : F)
    (hp : xyzzValid b X1 Y1 ZZ1 ZZZ1) (hq : xyzzValid b X2 Y2 ZZ2 ZZZ2) :
    let r := xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2
    xyzzValid b r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
    xyzzToCurvePoint r.1 r.2.1 r.2.2.1 r.2.2.2 =
      pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2) := by
  rcases hp with ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
  rcases hq with ⟨⟨Z2, hZZ2, hZZZ2⟩, hqOn⟩
  dsimp only
  by_cases hZZ2_0 : ZZ2 = 0
  · simp only [xyzzAdd, hZZ2_0, ↓reduceIte]
    refine ⟨⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩, ?_⟩
    by_cases hZZ1_0 : ZZ1 = 0
    · simp [xyzzToCurvePoint, hZZ1_0, pointAdd, CurvePoint.inf]
    · simp only [xyzzToCurvePoint, ↓reduceIte]
      rw [pointAdd_inf_right (by simp [hZZ1_0])]
  · by_cases hZZ1_0 : ZZ1 = 0
    · simp only [xyzzAdd, hZZ1_0, hZZ2_0, ↓reduceIte]
      refine ⟨⟨⟨Z2, hZZ2, hZZZ2⟩, hqOn⟩, ?_⟩
      simp [xyzzToCurvePoint, hZZ2_0, pointAdd, CurvePoint.inf]
    · have hZ1 : Z1 ≠ 0 := by intro hz; apply hZZ1_0; rw [hZZ1, hz, mul_zero]
      have hZ2 : Z2 ≠ 0 := by intro hz; apply hZZ2_0; rw [hZZ2, hz, mul_zero]
      have hZZZ1_ne : ZZZ1 ≠ 0 := by rw [hZZZ1]; exact mul_ne_zero (mul_ne_zero hZ1 hZ1) hZ1
      have hZZZ2_ne : ZZZ2 ≠ 0 := by rw [hZZZ2]; exact mul_ne_zero (mul_ne_zero hZ2 hZ2) hZ2
      set x1 : F := X1 * ZZ1⁻¹
      set y1 : F := Y1 * ZZZ1⁻¹
      set x2 : F := X2 * ZZ2⁻¹
      set y2 : F := Y2 * ZZZ2⁻¹
      have hpAff : y1 * y1 = x1 * x1 * x1 + b := by
        have h := hpOn.2.1; simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte] at h; exact h trivial
      have hqAff : y2 * y2 = x2 * x2 * x2 + b := by
        have h := hqOn.2.1; simp only [xyzzToCurvePoint, hZZ2_0, ↓reduceIte] at h; exact h trivial
      set u1 := X1 * ZZ2
      set u2 := X2 * ZZ1
      set s1 := Y1 * ZZZ2
      set s2 := Y2 * ZZZ1
      set pL := u2 - u1
      set rL := s2 - s1
      have hpL_eq : pL = (x2 - x1) * (ZZ1 * ZZ2) := by
        simp only [pL, u1, u2, x1, x2]; field_simp [hZZ1_0, hZZ2_0]
      have hrL_eq : rL = (y2 - y1) * (ZZZ1 * ZZZ2) := by
        simp only [rL, s1, s2, y1, y2]; field_simp [hZZZ1_ne, hZZZ2_ne]
      have hZZ12 : ZZ1 * ZZ2 ≠ 0 := mul_ne_zero hZZ1_0 hZZ2_0
      have hZZZ12 : ZZZ1 * ZZZ2 ≠ 0 := mul_ne_zero hZZZ1_ne hZZZ2_ne
      by_cases hp0 : pL = 0
      · have hxEq : X1 * ZZ1⁻¹ = X2 * ZZ2⁻¹ := by
          have hmul : (x2 - x1) * (ZZ1 * ZZ2) = 0 := by rw [← hpL_eq]; exact hp0
          have hsub : x2 - x1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZ12
          exact (sub_eq_zero.mp hsub).symm
        by_cases hr0 : rL = 0
        · have hyEq : Y1 * ZZZ1⁻¹ = Y2 * ZZZ2⁻¹ := by
            have hmul : (y2 - y1) * (ZZZ1 * ZZZ2) = 0 := by rw [← hrL_eq]; exact hr0
            have hsub : y2 - y1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZZ12
            exact (sub_eq_zero.mp hsub).symm
          have hstep : xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 = xyzzDouble X1 Y1 ZZ1 ZZZ1 := by
            unfold xyzzAdd; sym_lift_lets
            simp only [hZZ1_0, hZZ2_0, ↓reduceIte]
            change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
            simp only [hp0, hr0, ↓reduceIte]
          rw [hstep]
          have hdbl := xyzzDouble_spec h3 X1 Y1 ZZ1 ZZZ1 ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
          refine ⟨hdbl.1, ?_⟩
          rw [hdbl.2]
          have hqEq : xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2 = xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1 := by
            simp only [xyzzToCurvePoint, hZZ1_0, hZZ2_0, ↓reduceIte]
            exact CurvePoint.ext hxEq.symm hyEq.symm rfl
          rw [hqEq, pointAdd_self (by simp [xyzzToCurvePoint, hZZ1_0])]
        · have hstep : xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 = (0, 0, 0, 0) := by
            unfold xyzzAdd; sym_lift_lets
            simp only [hZZ1_0, hZZ2_0, ↓reduceIte]
            change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
            simp only [hp0, hr0, ↓reduceIte]
          rw [hstep]
          refine ⟨xyzzValid_inf b, ?_⟩
          rw [xyzzToCurvePoint_inf]
          have hyNe : y2 - y1 ≠ 0 := by
            intro hsub; apply hr0; rw [hrL_eq, hsub, zero_mul]
          have hysq : (y2 - y1) * (y1 + y2) = 0 := by
            have hxEq' : x1 = x2 := hxEq
            rw [← hxEq'] at hqAff
            linear_combination hqAff - hpAff
          have hySum : Y1 * ZZZ1⁻¹ + Y2 * ZZZ2⁻¹ = 0 := (mul_eq_zero.mp hysq).resolve_left hyNe
          simp only [xyzzToCurvePoint, hZZ1_0, hZZ2_0, ↓reduceIte, pointAdd, ne_eq,
            not_true_eq_false, hxEq, hySum]
      · have hxNe : X1 * ZZ1⁻¹ ≠ X2 * ZZ2⁻¹ := by
          intro hEq; apply hp0
          have hEq' : x1 = x2 := hEq
          rw [hpL_eq, hEq', sub_self, zero_mul]
        have hpp_ne : pL * pL ≠ 0 := mul_ne_zero hp0 hp0
        have hzz3_ne : (ZZ1 * ZZ2) * (pL * pL) ≠ 0 := mul_ne_zero hZZ12 hpp_ne
        have hZ3_rel : (ZZ1 * ZZ2) * (pL * pL) = (Z1 * Z2 * pL) * (Z1 * Z2 * pL) ∧
            (ZZZ1 * ZZZ2) * (pL * (pL * pL)) =
              (Z1 * Z2 * pL) * (Z1 * Z2 * pL) * (Z1 * Z2 * pL) := by
          rw [hZZ1, hZZZ1, hZZ2, hZZZ2]; constructor <;> ring
        have hdx_eq : X2 * ZZ2⁻¹ - X1 * ZZ1⁻¹ = pL * (ZZ1⁻¹ * ZZ2⁻¹) := by
          simp only [pL, u1, u2]; field_simp [hZZ1_0, hZZ2_0]
        have hdy_eq : Y2 * ZZZ2⁻¹ - Y1 * ZZZ1⁻¹ = rL * (ZZZ1⁻¹ * ZZZ2⁻¹) := by
          simp only [rL, s1, s2]; field_simp [hZZZ1_ne, hZZZ2_ne]
        have hres_eq : xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 =
            ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)),
             rL * (u1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)))) -
               s1 * (pL * (pL * pL)),
             (ZZ1 * ZZ2) * (pL * pL),
             (ZZZ1 * ZZZ2) * (pL * (pL * pL))) := by
          unfold xyzzAdd; sym_lift_lets
          simp only [hZZ1_0, hZZ2_0, ↓reduceIte]
          change (if pL = 0 then _ else _) = _
          simp only [hp0, ↓reduceIte]
          rfl
        rw [hres_eq]
        have hpt : xyzzToCurvePoint
            ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)))
            (rL * (u1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)))) -
              s1 * (pL * (pL * pL)))
            ((ZZ1 * ZZ2) * (pL * pL))
            ((ZZZ1 * ZZZ2) * (pL * (pL * pL))) =
            pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2) := by
          simp only [xyzzToCurvePoint, hZZ1_0, hZZ2_0, hzz3_ne, ↓reduceIte, pointAdd, ne_eq,
            not_true_eq_false, hxNe, CurvePoint.mk.injEq, and_true]
          rw [hdx_eq, hdy_eq, hZZ1, hZZZ1, hZZ2, hZZZ2]
          have hx2_sub : X2 * (Z2 * Z2)⁻¹ = (pL + u1) * (Z1 * Z1)⁻¹ * (Z2 * Z2)⁻¹ := by
            simp only [pL, u1, u2, hZZ1, hZZ2]; field_simp [hZ1, hZ2]; ring
          constructor
          · rw [hx2_sub]; simp only [u1, hZZ2]; field_simp [hZ1, hZ2, hp0]; ring
          · rw [hx2_sub]; simp only [u1, s1, hZZ2, hZZZ2]; field_simp [hZ1, hZ2, hp0]; ring
        refine ⟨⟨⟨Z1 * Z2 * pL, hZ3_rel⟩, ?_⟩, hpt⟩
        rw [hpt]; exact onCurve_pointAdd hpOn hqOn

/-- Pure algebraic XYZZ → Jacobian conversion `(X·ZZ², Y·ZZZ², ZZZ)` (infinity when `ZZ = 0`). -/
def xyzzToJac (X Y ZZ ZZZ : F) : F × F × F :=
  if ZZ = 0 then (1, 1, 0)
  else (X * (ZZ * ZZ), Y * (ZZZ * ZZZ), ZZZ)

/-- `xyzzToJac` preserves the represented affine point and curve membership under `xyzzValid`. -/
theorem xyzzToJac_spec {b : F} (X Y ZZ ZZZ : F) (hval : xyzzValid b X Y ZZ ZZZ) :
    let r := xyzzToJac X Y ZZ ZZZ
    jacToCurvePoint r.1 r.2.1 r.2.2 = xyzzToCurvePoint X Y ZZ ZZZ ∧
    jacOnCurve b r.1 r.2.1 r.2.2 := by
  rcases hval with ⟨⟨Z, hZZ, hZZZ⟩, hon⟩
  dsimp only [xyzzToJac]
  by_cases hZZ0 : ZZ = 0
  · simp only [hZZ0, ↓reduceIte, jacToCurvePoint_inf, xyzzToCurvePoint]
    exact ⟨trivial, by simp [jacOnCurve]⟩
  · have hZ : Z ≠ 0 := by intro hz; apply hZZ0; rw [hZZ, hz, mul_zero]
    have hZZZ_ne : ZZZ ≠ 0 := by rw [hZZZ]; exact mul_ne_zero (mul_ne_zero hZ hZ) hZ
    have hpt : jacToCurvePoint (X * (ZZ * ZZ)) (Y * (ZZZ * ZZZ)) ZZZ =
        xyzzToCurvePoint X Y ZZ ZZZ := by
      simp only [jacToCurvePoint, xyzzToCurvePoint, hZZ0, hZZZ_ne, ↓reduceIte,
        CurvePoint.mk.injEq, and_true]
      rw [hZZ, hZZZ]
      constructor
      · field_simp [hZ]
      · field_simp [hZ]
    simp only [hZZ0, ↓reduceIte]
    exact ⟨hpt, jacOnCurve_iff_onCurve_toCurvePoint.mpr (by rw [hpt]; exact hon)⟩

end GenericXYZZ

/-! ## Generic `Std.WP` `vcgen` loop theorems for scalar multiplication and batch inversion -/

section GenericLoops

/-- Generic invariant for a 64-bit MSB-to-LSB double-and-add word loop, proved via `Std.WP`
`vcgen` (zero `Id.run do` copy-pasting). -/
theorem wordScalarMulLoop_spec {J G : Type} [AddCommGroup G]
    (inv : J → Prop) (toG : (x : J) → inv x → G)
    (dbl : J → J) (stepAdd : J → J) (P : G)
    (hdbl_inv : ∀ x, inv x → inv (dbl x))
    (hdbl_val : ∀ x (hx : inv x), toG (dbl x) (hdbl_inv x hx) = toG x hx + toG x hx)
    (hadd_inv : ∀ x, inv x → inv (stepAdd x))
    (hadd_val : ∀ x (hx : inv x), toG (stepAdd x) (hadd_inv x hx) = toG x hx + P)
    (limb : UInt64) (acc0 : J) (hacc0 : inv acc0) :
    let res : J := Id.run do
      let mut acc := acc0
      for i in [:64] do
        acc := dbl acc
        if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
          acc := stepAdd acc
      return acc
    ∃ (hres : inv res), toG res hres = (2 ^ 64) • toG acc0 hacc0 + limb.toNat • P := by
  suffices h :
      Std.WP.Triple
        ((do
          let mut acc := acc0
          for i in [:64] do
            acc := dbl acc
            if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
              acc := stepAdd acc
          return acc) : Id J)
        True
        (fun res => ∃ hres : inv res, toG res hres = (2 ^ 64) • toG acc0 hacc0 + limb.toNat • P)
        Std.WP.EStackEnd.mk by
    exact h.le_wp trivial
  vcgen invariants
    · fun pref _suff st =>
        ∃ h : inv st,
          toG st h = (2 ^ pref.length) • toG acc0 hacc0 + (limb.toNat / 2 ^ (64 - pref.length)) • P
  · exact hacc0
  · have hlt : limb.toNat < 2 ^ 64 := limb.toNat_lt_size
    have hdiv : limb.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
    simp only [List.length_nil, pow_zero, one_nsmul, Nat.sub_zero, hdiv, zero_nsmul, add_zero]
  · rename_i st hinv
    exact hinv.1
  · rename_i st hinv _
    simpa [range_toList_length] using hinv.2
  · rename_i pref i suff hsplit st hinv _ hbit
    obtain ⟨hi_eq, hi_lt⟩ := range_split_elem hsplit
    obtain ⟨hacc, hval⟩ := hinv
    have hd_inv : inv (dbl st) := hdbl_inv st hacc
    have hd_val : toG (dbl st) hd_inv =
        (2 ^ (pref.length + 1)) • toG acc0 hacc0 + (2 * (limb.toNat / 2 ^ (64 - pref.length))) • P := by
      rw [hdbl_val st hacc, hval, ← two_nsmul, nsmul_add, ← mul_nsmul', ← mul_nsmul', ← Nat.pow_succ']
    have hshift_mod : (63 - i).toUInt64.toNat % 64 = 63 - i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbit_nat : ((limb >>> (63 - i).toUInt64) &&& 1).toNat = (limb.toNat / 2 ^ (63 - i)) % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hshift_mod,
        show (1 : UInt64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hbit1 : (limb.toNat / 2 ^ (63 - pref.length)) % 2 = 1 := by
      have hne : (limb >>> (63 - i).toUInt64) &&& 1 ≠ 0 := by simpa [bne_iff_ne] using hbit
      have hne' : ((limb >>> (63 - i).toUInt64) &&& 1).toNat ≠ 0 :=
        fun hz => hne (UInt64.toNat_inj.mp hz)
      rw [hbit_nat, hi_eq] at hne'
      omega
    have hdiv_step : limb.toNat / 2 ^ (64 - (pref.length + 1)) =
        2 * (limb.toNat / 2 ^ (64 - pref.length)) + 1 := by
      have h1 : 64 - (pref.length + 1) = 63 - pref.length := by omega
      have h2 : 64 - pref.length = (63 - pref.length) + 1 := by omega
      rw [h1, h2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (limb.toNat / 2 ^ (63 - pref.length)) 2
      omega
    refine ⟨hadd_inv (dbl st) hd_inv, ?_⟩
    simp only [List.length_append, List.length_singleton, acc]
    rw [hadd_val (dbl st) hd_inv, hd_val, hdiv_step, add_nsmul, one_nsmul, add_assoc]
  · rename_i pref i suff hsplit st hinv hbit
    obtain ⟨hi_eq, hi_lt⟩ := range_split_elem hsplit
    obtain ⟨hacc, hval⟩ := hinv
    have hd_inv : inv (dbl st) := hdbl_inv st hacc
    have hd_val : toG (dbl st) hd_inv =
        (2 ^ (pref.length + 1)) • toG acc0 hacc0 + (2 * (limb.toNat / 2 ^ (64 - pref.length))) • P := by
      rw [hdbl_val st hacc, hval, ← two_nsmul, nsmul_add, ← mul_nsmul', ← mul_nsmul', ← Nat.pow_succ']
    have hshift_mod : (63 - i).toUInt64.toNat % 64 = 63 - i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbit_nat : ((limb >>> (63 - i).toUInt64) &&& 1).toNat = (limb.toNat / 2 ^ (63 - i)) % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hshift_mod,
        show (1 : UInt64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hbit0 : (limb.toNat / 2 ^ (63 - pref.length)) % 2 = 0 := by
      have heq : (limb >>> (63 - i).toUInt64) &&& 1 = 0 := by
        by_contra hne
        exact hbit (bne_iff_ne.mpr hne)
      have heq' : ((limb >>> (63 - i).toUInt64) &&& 1).toNat = 0 := by rw [heq]; rfl
      rw [hbit_nat, hi_eq] at heq'
      exact heq'
    have hdiv_step : limb.toNat / 2 ^ (64 - (pref.length + 1)) =
        2 * (limb.toNat / 2 ^ (64 - pref.length)) := by
      have h1 : 64 - (pref.length + 1) = 63 - pref.length := by omega
      have h2 : 64 - pref.length = (63 - pref.length) + 1 := by omega
      rw [h1, h2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (limb.toNat / 2 ^ (63 - pref.length)) 2
      omega
    refine ⟨hd_inv, ?_⟩
    simp only [List.length_append, List.length_singleton, acc]
    rw [hd_val, hdiv_step]

/-- Generic invariant for a 4-limb MSB-to-LSB `Limbs4` double-and-add scalar multiplication,
proved via `Std.WP` `vcgen`. -/
theorem limbs4ScalarMulLoop_spec {J G : Type} [AddCommGroup G]
    (inv : J → Prop) (toG : (x : J) → inv x → G)
    (infJ : J) (hinf_inv : inv infJ) (hinf_val : toG infJ hinf_inv = 0)
    (dbl : J → J) (stepAdd : J → J) (P : G)
    (hdbl_inv : ∀ x, inv x → inv (dbl x))
    (hdbl_val : ∀ x (hx : inv x), toG (dbl x) (hdbl_inv x hx) = toG x hx + toG x hx)
    (hadd_inv : ∀ x, inv x → inv (stepAdd x))
    (hadd_val : ∀ x (hx : inv x), toG (stepAdd x) (hadd_inv x hx) = toG x hx + P)
    (s : Limbs4) :
    let res : J := Id.run do
      let mut acc := infJ
      let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
      for limb in limbs do
        for i in [:64] do
          acc := dbl acc
          if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
            acc := stepAdd acc
      return acc
    ∃ (hres : inv res), toG res hres = s.toNat • P := by
  let limbsVal : List UInt64 → ℕ := fun xs =>
    xs.foldl (fun acc w => acc * 2 ^ 64 + w.toNat) 0
  have hlimbsVal_append : ∀ (xs : List UInt64) (w : UInt64),
      limbsVal (xs ++ [w]) = limbsVal xs * 2 ^ 64 + w.toNat := by
    intro xs w
    simp [limbsVal, List.foldl_append]
  have hword_spec : ∀ (limb : UInt64) (acc0 : J) (hacc0 : inv acc0),
      Std.WP.Triple
        (forIn (m := Id) [:64] acc0 fun i __s =>
          if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
            pure (ForInStep.yield (stepAdd (dbl __s)))
          else
            pure (ForInStep.yield (dbl __s)))
        True
        (fun res => ∃ hres : inv res, toG res hres = (2 ^ 64) • toG acc0 hacc0 + limb.toNat • P)
        Std.WP.EStackEnd.mk := by
    intro limb acc0 hacc0
    exact ⟨fun _ => wordScalarMulLoop_spec inv toG dbl stepAdd P hdbl_inv hdbl_val
      hadd_inv hadd_val limb acc0 hacc0⟩
  suffices h :
      Std.WP.Triple
        ((do
          let mut acc := infJ
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := dbl acc
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := stepAdd acc
          return acc) : Id J)
        True
        (fun res => ∃ hres : inv res, toG res hres = s.toNat • P)
        Std.WP.EStackEnd.mk by
    exact h.le_wp trivial
  dsimp only
  vcgen [hword_spec] invariants
    · fun pref _suff st =>
        ∃ h : inv st, toG st h = (limbsVal pref) • P
  · exact hinf_inv
  · simp [limbsVal, hinf_val]
  · rename_i st hinv
    exact hinv.1
  · rename_i st hinv _
    rw [hinv.2]
    congr 1
    simp [limbsVal, Limbs4.toNat]
    ring
  · rename_i pref limb suff hsplit st hinv res hres
    obtain ⟨hacc, hval⟩ := hinv
    obtain ⟨hres_inv, hres_val⟩ := hres
    refine ⟨hres_inv, ?_⟩
    rw [hres_val, hval, hlimbsVal_append, add_nsmul, mul_comm (limbsVal pref) (2 ^ 64), mul_nsmul']
  · rename_i pref limb suff hsplit st hinv
    exact hinv.1

/-- Generic correctness proof for Montgomery batch inversion (`batchToAffine`), proved via
`Std.WP` `vcgen` (zero `Id.run do` copy-pasting or `__do_jp` references). -/
theorem batchToAffineLoop_spec {F J A : Type} [Field F] [Inhabited F] [Inhabited J] [Inhabited A]
    (isInf : J → Bool) (getZ : J → F) (hz : ∀ p, isInf p = false → getZ p ≠ 0)
    (infA : A) (mkAff : J → F → A)
    (toAff : J → A) (htoAff : ∀ p, toAff p = if isInf p then infA else mkAff p (getZ p)⁻¹)
    (pts : Array J) :
    let res : Array A := Id.run do
      let n := pts.size
      if n == 0 then return #[]
      let mut prods : Array F := Array.mkEmpty n
      let mut acc : F := 1
      for i in [:n] do
        prods := prods.push acc
        let p := pts[i]!
        if !isInf p then
          acc := acc * getZ p
      let mut invAcc := acc⁻¹
      let mut out : Array A := Array.replicate n infA
      for k in [:n] do
        let i := n - 1 - k
        let p := pts[i]!
        if !isInf p then
          let zInv := invAcc * prods[i]!
          invAcc := invAcc * getZ p
          out := out.set! i (mkAff p zInv)
      return out
    ∃ (hsz : res.size = pts.size),
      ∀ (i : Nat) (hi : i < pts.size), res[i]'(hsz ▸ hi) = toAff pts[i] := by
  let zFac : Nat → F := fun i =>
    let p := pts[i]!
    if !isInf p then getZ p else 1
  have hzFac_ne : ∀ i, zFac i ≠ 0 := by
    intro i
    dsimp only [zFac]
    cases hinf : isInf pts[i]!
    · simp only [Bool.not_false, ↓reduceIte]; exact hz _ hinf
    · simp
  let prefProd : Nat → F := Nat.rec 1 (fun i acc => acc * zFac i)
  have hpref_ne : ∀ k, prefProd k ≠ 0 := by
    intro k
    induction k with
    | zero => exact one_ne_zero
    | succ k ih => exact mul_ne_zero ih (hzFac_ne k)
  suffices h :
      Std.WP.Triple
        ((do
          let n := pts.size
          if n == 0 then return #[]
          let mut prods : Array F := Array.mkEmpty n
          let mut acc : F := 1
          for i in [:n] do
            prods := prods.push acc
            let p := pts[i]!
            if !isInf p then
              acc := acc * getZ p
          let mut invAcc := acc⁻¹
          let mut out : Array A := Array.replicate n infA
          for k in [:n] do
            let i := n - 1 - k
            let p := pts[i]!
            if !isInf p then
              let zInv := invAcc * prods[i]!
              invAcc := invAcc * getZ p
              out := out.set! i (mkAff p zInv)
          return out) : Id (Array A))
        True
        (fun res => ∃ hsz : res.size = pts.size,
          ∀ (i : Nat) (hi : i < pts.size), res[i]'(hsz ▸ hi) = toAff pts[i])
        Std.WP.EStackEnd.mk by
    exact h.le_wp trivial
  vcgen invariants
    · fun pref _suff st =>
        ∃ hsz : st.1.size = pref.length,
          (∀ j (hj : j < pref.length), st.1[j]'(hsz ▸ hj) = prefProd j) ∧
          st.2 = prefProd pref.length
    · fun kpref _ksuff st =>
        ∃ hout_sz : st.2.size = pts.size,
          st.1 = (prefProd (pts.size - kpref.length))⁻¹ ∧
          (∀ j (hj : j < pts.size), pts.size - kpref.length ≤ j →
            st.2[j]'(hout_sz ▸ hj) = toAff pts[j]) ∧
          (∀ j (hj : j < pts.size), j < pts.size - kpref.length →
            st.2[j]'(hout_sz ▸ hj) = infA)
  · -- vc1: early return size
    rename_i hn0
    have hn : pts.size = 0 := by simpa [n] using hn0
    simp [hn]
  · -- vc2: early return getElem (vacuous)
    rename_i hn0 _ i hi
    have hn : pts.size = 0 := by simpa [n] using hn0
    omega
  · -- vc3: Loop 1 init size
    simp [prods]
  · -- vc4: Loop 1 init getElem (vacuous)
    rename_i _ j hj
    simp at hj
  · -- vc5: Loop 1 init acc
    rfl
  · -- vc6: Loop 2 init size
    simp [out, n]
  · -- vc7: Loop 2 init invAcc
    rename_i prods1 acc1 hinv1 _
    obtain ⟨_, _, hacc1⟩ := hinv1
    dsimp only at hacc1
    rw [range_toList_length] at hacc1
    simp only [invAcc, hacc1, List.length_nil, Nat.sub_zero, n]
  · -- vc8: Loop 2 init done (vacuous)
    rename_i _ j hj hge
    simp at hge; omega
  · -- vc9: Loop 2 init todo
    simp [out]
  · -- vc10: postcondition size
    rename_i invAcc2 out2 hinv2
    exact hinv2.1
  · -- vc11: postcondition getElem
    rename_i invAcc2 out2 hinv2 _ i hi
    obtain ⟨_, _, hdone, _⟩ := hinv2
    rw [range_toList_length] at hdone
    exact hdone i hi (by omega)
  · -- vc12: Loop 2 body: !isInf p = true
    rename_i hn0 prods1 acc1 hinv1 _ _ kpref k ksuff hksplit invAcc2 out2 hinv2 hnotInf
    obtain ⟨hk_eq, hk_lt⟩ := range_split_elem hksplit
    obtain ⟨hsz1, hget1, _⟩ := hinv1
    simp only [range_toList_length] at hsz1 hget1
    obtain ⟨hout_sz, hinvAcc, hdone, htodo⟩ := hinv2
    dsimp only at hout_sz hinvAcc hdone htodo
    have hi_lt : i < pts.size := by dsimp only [i, n]; omega
    have hnk : pts.size - kpref.length = i + 1 := by dsimp only [i, n]; omega
    have hnk1 : pts.size - (kpref.length + 1) = i := by dsimp only [i, n]; omega
    have hpts_bang : pts[i]! = pts[i] := getElem!_pos pts i hi_lt
    have hprods_bang : prods1[i]! = prefProd i := by
      rw [getElem!_pos prods1 i (by omega)]
      exact hget1 i hi_lt
    have hinf : isInf pts[i]! = false := by
      simpa [p, Bool.not_eq_true'] using hnotInf
    have hz_ne : getZ pts[i]! ≠ 0 := hz _ hinf
    have hzFac_eq : zFac i = getZ pts[i]! := by simp [zFac, hinf]
    have hpref_i_ne : prefProd i ≠ 0 := hpref_ne i
    have hpref_step : prefProd (pts.size - kpref.length) = prefProd i * zFac i := by rw [hnk]
    have hinvAcc_eq : invAcc2 = (prefProd i)⁻¹ * (getZ pts[i]!)⁻¹ := by
      rw [hinvAcc, hpref_step, hzFac_eq, mul_inv_rev, mul_comm]
    have hzInv_eq : invAcc2 * prods1[i]! = (getZ pts[i]!)⁻¹ := by
      rw [hinvAcc_eq, hprods_bang]
      field_simp [hpref_i_ne, hz_ne]
    have hnext_inv : invAcc2 * getZ pts[i]! = (prefProd i)⁻¹ := by
      rw [hinvAcc_eq]
      field_simp [hpref_i_ne, hz_ne]
    have hset_sz : (out2.setIfInBounds i (mkAff pts[i]! (invAcc2 * prods1[i]!))).size = pts.size := by
      simp [Array.size_setIfInBounds, hout_sz]
    refine ⟨by simpa [out, zInv, p] using hset_sz, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, hnk1, invAcc, p]
      exact hnext_inv
    · intro j hj hge
      simp only [List.length_append, List.length_singleton, hnk1] at hge
      show (out2.setIfInBounds i (mkAff pts[i]! (invAcc2 * prods1[i]!)))[j]'(hset_sz ▸ hj) =
        toAff pts[j]
      rw [Array.getElem_setIfInBounds]
      split_ifs with hij
      · subst hij
        rw [hzInv_eq, hpts_bang, htoAff]
        have hinf' : isInf pts[i] = false := by rwa [hpts_bang] at hinf
        simp [hinf']
      · exact hdone j hj (by omega)
    · intro j hj hlt
      simp only [List.length_append, List.length_singleton, hnk1] at hlt
      show (out2.setIfInBounds i (mkAff pts[i]! (invAcc2 * prods1[i]!)))[j]'(hset_sz ▸ hj) = infA
      rw [Array.getElem_setIfInBounds]
      have hne : i ≠ j := by omega
      simp only [hne, ↓reduceIte]
      exact htodo j hj (by omega)
  · -- Loop 2 body: !isInf p = false
    rename_i hn0 prods1 acc1 hinv1 kpref k ksuff hksplit invAcc2 out2 hinv2 hnotInf
    obtain ⟨hk_eq, hk_lt⟩ := range_split_elem hksplit
    obtain ⟨hout_sz, hinvAcc, hdone, htodo⟩ := hinv2
    dsimp only at hout_sz hinvAcc hdone htodo
    have hi_lt : i < pts.size := by dsimp only [i, n]; omega
    have hnk : pts.size - kpref.length = i + 1 := by dsimp only [i, n]; omega
    have hnk1 : pts.size - (kpref.length + 1) = i := by dsimp only [i, n]; omega
    have hpts_bang : pts[i]! = pts[i] := getElem!_pos pts i hi_lt
    have hinfT : isInf pts[i]! = true := by
      cases hc : isInf pts[i]!
      · exfalso; apply hnotInf; simp [p, hc]
      · rfl
    have hzFac_eq : zFac i = 1 := by simp [zFac, hinfT]
    have hpref_step : prefProd (pts.size - kpref.length) = prefProd i * zFac i := by rw [hnk]
    have hnext_inv : invAcc2 = (prefProd i)⁻¹ := by
      rw [hinvAcc, hpref_step, hzFac_eq, mul_one]
    refine ⟨hout_sz, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, hnk1]
      exact hnext_inv
    · intro j hj hge
      simp only [List.length_append, List.length_singleton, hnk1] at hge
      by_cases hji : j = i
      · subst hji
        rw [htodo i hi_lt (by omega), htoAff]
        have hinf' : isInf pts[i] = true := by rwa [hpts_bang] at hinfT
        simp [hinf']
      · exact hdone j hj (by omega)
    · intro j hj hlt
      simp only [List.length_append, List.length_singleton, hnk1] at hlt
      exact htodo j hj (by omega)
  · -- Loop 1 body: !isInf p = true
    rename_i hn0 ipref i isuff hisplit prods1 acc1 hinv1 hnotInf
    obtain ⟨hi_eq, hi_lt⟩ := range_split_elem hisplit
    obtain ⟨hsz1, hget1, hacc1⟩ := hinv1
    dsimp only at hsz1 hget1 hacc1
    have hsz' : (prods1.push acc1).size = ipref.length + 1 := by simp [hsz1]
    refine ⟨by simpa [prods] using hsz', ?_, ?_⟩
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      simp only [prods]
      by_cases hji : j < ipref.length
      · rw [Array.getElem_push_lt (by omega)]
        exact hget1 j hji
      · have hjeq : j = prods1.size := by omega
        have hjeq2 : j = ipref.length := by omega
        have hpush : (prods1.push acc1)[j]'(by simp [hsz1]; omega) = acc1 := by simp [hjeq]
        rw [hpush, hjeq2, hacc1]
    · simp only [List.length_append, List.length_singleton, acc, p]
      rw [hacc1, hi_eq]
      have hnotInf' : isInf pts[ipref.length]! = false := by
        simpa [p, hi_eq, Bool.not_eq_true'] using hnotInf
      show prefProd ipref.length * getZ pts[ipref.length]! = prefProd ipref.length * zFac ipref.length
      simp [zFac, hnotInf']
  · -- Loop 1 body: !isInf p = false
    rename_i hn0 ipref i isuff hisplit prods1 acc1 hinv1 hnotInf
    obtain ⟨hi_eq, hi_lt⟩ := range_split_elem hisplit
    obtain ⟨hsz1, hget1, hacc1⟩ := hinv1
    dsimp only at hsz1 hget1 hacc1
    have hsz' : (prods1.push acc1).size = ipref.length + 1 := by simp [hsz1]
    refine ⟨by simpa [prods] using hsz', ?_, ?_⟩
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      simp only [prods]
      by_cases hji : j < ipref.length
      · rw [Array.getElem_push_lt (by omega)]
        exact hget1 j hji
      · have hjeq : j = prods1.size := by omega
        have hjeq2 : j = ipref.length := by omega
        have hpush : (prods1.push acc1)[j]'(by simp [hsz1]; omega) = acc1 := by simp [hjeq]
        rw [hpush, hjeq2, hacc1]
    · simp only [List.length_append, List.length_singleton]
      rw [hacc1]
      have hinfT : isInf pts[ipref.length]! = true := by
        cases hc : isInf pts[ipref.length]!
        · exfalso; apply hnotInf; simp [p, hi_eq, hc]
        · rfl
      show prefProd ipref.length = prefProd ipref.length * zFac ipref.length
      simp [zFac, hinfT]

end GenericLoops

/-! ## Proof-side `FlatCurveModel` (Affine + 12-`UInt64` Jacobian + `batchToAffine` + `scalarMul`) -/

/-- Proof-side abstraction of a short-Weierstrass `y² = x³ + 5` curve with flat 12-`UInt64`
Jacobian coordinates (`Pallas` and `Vesta`), keeping all runtime code in `Lurk/Curve/Pasta.lean`
concrete and untouched (`D4`, `D40`, `D75`, `D76`, `D87`). -/
structure FlatCurveModel (F S A J : Type)
    [FieldModel F] [BEq F] [LawfulBEq F]
    [FieldModel S] [BEq S] [LawfulBEq S]
    [Inhabited A] [Inhabited J] where
  bridge : FpBridgeModel F
  three_lt : 3 < FieldModel.modulus F
  b : F
  b_eq_five : b = (5 : F)
  b_ne_zero : b ≠ 0
  sToLimbs4 : S → Limbs4
  sToLimbs4_toNat : ∀ s : S, (sToLimbs4 s).toNat = FieldModel.toNat s
  sOfNat : ℕ → S
  sToNat_ofNat : ∀ n : ℕ, FieldModel.toNat (sOfNat n) = n % FieldModel.modulus S
  -- Affine interface
  affMk : F → F → Bool → A
  affX : A → F
  affY : A → F
  affIsInf : A → Bool
  affEta : ∀ p : A, affMk (affX p) (affY p) (affIsInf p) = p
  affX_mk : ∀ x y i, affX (affMk x y i) = x
  affY_mk : ∀ x y i, affY (affMk x y i) = y
  affIsInf_mk : ∀ x y i, affIsInf (affMk x y i) = i
  affInf : A
  affInf_eq : affInf = affMk 0 0 true
  affGen : A
  affGen_eq : affGen = affMk (-1) 2 false
  affIsOnCurve : A → Bool
  affIsOnCurve_iff :
    ∀ p : A, affIsOnCurve p = true ↔
      (affIsInf p = true → affX p = 0 ∧ affY p = 0) ∧
      (affIsInf p = false → affY p * affY p = affX p * affX p * affX p + b)
  affNeg : A → A
  affNeg_eq : ∀ p : A, affNeg p = if affIsInf p then p else affMk (affX p) (-affY p) false
  affToCurvePoint : A → CurvePoint F
  affToCurvePoint_eq :
    ∀ p : A, affToCurvePoint p = if affIsInf p then CurvePoint.inf else ⟨affX p, affY p, 0⟩
  affOfCurvePoint : CurvePoint F → A
  affOfCurvePoint_eq :
    ∀ q : CurvePoint F, affOfCurvePoint q = if q.isInf != 0 then affInf else affMk q.x q.y false
  affToCurvePointFp : A → CurvePoint (Fp (FieldModel.modulus F))
  affToCurvePointFp_eq :
    ∀ p : A, affToCurvePointFp p =
      if affIsInf p then CurvePoint.inf else ⟨bridge.toFp (affX p), bridge.toFp (affY p), 0⟩
  affOfCurvePointFp : CurvePoint (Fp (FieldModel.modulus F)) → A
  affOfCurvePointFp_eq :
    ∀ q : CurvePoint (Fp (FieldModel.modulus F)), affOfCurvePointFp q =
      if q.isInf != 0 then affInf else affMk (bridge.ofFp q.x) (bridge.ofFp q.y) false
  -- Jacobian interface
  jacX : J → F
  jacY : J → F
  jacZ : J → F
  jacMkFp : F → F → F → J
  jacMkFp_x : ∀ x y z, jacX (jacMkFp x y z) = x
  jacMkFp_y : ∀ x y z, jacY (jacMkFp x y z) = y
  jacMkFp_z : ∀ x y z, jacZ (jacMkFp x y z) = z
  jacMkFp_xyz : ∀ p : J, jacMkFp (jacX p) (jacY p) (jacZ p) = p
  jacInf : J
  jacInf_eq : jacInf = jacMkFp 1 1 0
  jacIsInf : J → Bool
  jacIsInf_iff : ∀ p : J, jacIsInf p = true ↔ jacZ p = 0
  jacIsOnCurve : J → Bool
  jacIsOnCurve_eq :
    ∀ p : J, jacIsOnCurve p =
      if jacIsInf p then true
      else
        let zz := jacZ p * jacZ p
        let zzzz := zz * zz
        let z6 := zzzz * zz
        (jacY p * jacY p == jacX p * jacX p * jacX p + b * z6)
  affToJacobian : A → J
  affToJacobian_eq :
    ∀ p : A, affToJacobian p = if affIsInf p then jacInf else jacMkFp (affX p) (affY p) 1
  jacGen : J
  jacGen_eq : jacGen = affToJacobian affGen
  jacToAffine : J → A
  jacToAffine_eq :
    ∀ p : J, jacToAffine p =
      if jacIsInf p then affInf
      else
        let zInv := (jacZ p)⁻¹
        let zInv2 := zInv * zInv
        affMk (jacX p * zInv2) (jacY p * (zInv2 * zInv)) false
  jacEq : J → J → Bool
  jacEq_eq :
    ∀ p q : J, jacEq p q =
      if jacIsInf p then jacIsInf q
      else if jacIsInf q then false
      else
        let z1z1 := jacZ p * jacZ p
        let z2z2 := jacZ q * jacZ q
        if jacX p * z2z2 != jacX q * z1z1 then false
        else jacY p * (z2z2 * jacZ q) == jacY q * (z1z1 * jacZ p)
  jacNeg : J → J
  jacNeg_coords : ∀ p : J, (jacX (jacNeg p), jacY (jacNeg p), jacZ (jacNeg p)) = (jacX p, -jacY p, jacZ p)
  jacDouble : J → J
  jacDouble_eq : ∀ p : J,
    let r := jacDouble p
    let t := Lurk.jacDouble (jacX p) (jacY p) (jacZ p)
    r = jacMkFp t.1 t.2.1 t.2.2
  jacAddMixed : J → A → J
  jacAddMixed_eq : ∀ (p : J) (q : A),
    let t := Lurk.jacAddMixed (jacX p) (jacY p) (jacZ p) (affX q) (affY q) (affIsInf q)
    jacAddMixed p q = jacMkFp t.1 t.2.1 t.2.2
  jacAdd : J → J → J
  jacAdd_eq : ∀ p q : J,
    let t := Lurk.jacAdd (jacX p) (jacY p) (jacZ p) (jacX q) (jacY q) (jacZ q)
    jacAdd p q = jacMkFp t.1 t.2.1 t.2.2
  jacSub : J → J → J
  jacSub_eq : ∀ p q : J, jacSub p q = jacAdd p (jacNeg q)
  jacScalarMulLimbs4 : J → Limbs4 → J
  jacScalarMulLimbs4_eq : ∀ (p : J) (s : Limbs4),
    jacScalarMulLimbs4 p s =
      if jacIsInf p then jacInf
      else Id.run do
        let mut acc := jacInf
        let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
        for limb in limbs do
          for i in [:64] do
            acc := jacDouble acc
            if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
              acc := jacAdd acc p
        return acc
  jacScalarMul : J → S → J
  jacScalarMul_eq : ∀ p s, jacScalarMul p s = jacScalarMulLimbs4 p (sToLimbs4 s)
  jacScalarMulNat : J → ℕ → J
  jacScalarMulNat_eq : ∀ p n, jacScalarMulNat p n = jacScalarMul p (sOfNat n)
  affScalarMulLimbs4 : A → Limbs4 → J
  affScalarMulLimbs4_eq : ∀ (p : A) (s : Limbs4),
    affScalarMulLimbs4 p s =
      if affIsInf p then jacInf
      else Id.run do
        let mut acc := jacInf
        let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
        for limb in limbs do
          for i in [:64] do
            acc := jacDouble acc
            if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
              acc := jacAddMixed acc p
        return acc
  affScalarMul : A → S → J
  affScalarMul_eq : ∀ p s, affScalarMul p s = affScalarMulLimbs4 p (sToLimbs4 s)
  affScalarMulNat : A → ℕ → J
  affScalarMulNat_eq : ∀ p n, affScalarMulNat p n = affScalarMul p (sOfNat n)
  batchToAffine : Array J → Array A
  batchToAffine_eq : ∀ pts : Array J,
    let _ : Inhabited F := ⟨0⟩
    batchToAffine pts = Id.run do
      let n := pts.size
      if n == 0 then return #[]
      let mut prods : Array F := Array.mkEmpty n
      let mut acc : F := 1
      for i in [:n] do
        prods := prods.push acc
        let p := pts[i]!
        if !jacIsInf p then
          acc := acc * jacZ p
      let mut invAcc := acc⁻¹
      let mut out : Array A := Array.replicate n affInf
      for k in [:n] do
        let i := n - 1 - k
        let p := pts[i]!
        if !jacIsInf p then
          let zInv := invAcc * prods[i]!
          invAcc := invAcc * jacZ p
          out := out.set! i
            (affMk (jacX p * bridge.sqr zInv) (jacY p * (bridge.sqr zInv * zInv)) false)
      return out

namespace FlatCurveModel

variable {F S A J : Type}
  [FieldModel F] [BEq F] [LawfulBEq F]
  [FieldModel S] [BEq S] [LawfulBEq S]
  [Inhabited A] [Inhabited J]
  (M : FlatCurveModel F S A J)

/-! ### Affine theorems -/

theorem affExt {p q : A} (hx : M.affX p = M.affX q) (hy : M.affY p = M.affY q)
    (hinf : M.affIsInf p = M.affIsInf q) : p = q := by
  rw [← M.affEta p, ← M.affEta q, hx, hy, hinf]

theorem onCurve_toCurvePoint {p : A} (hp : M.affIsOnCurve p = true) :
    onCurve M.b (M.affToCurvePoint p) := by
  rw [M.affIsOnCurve_iff] at hp
  rw [M.affToCurvePoint_eq]
  cases hinf : M.affIsInf p
  · simp only [Bool.false_eq_true, ↓reduceIte, onCurve, true_or, true_and, forall_true_left,
      zero_ne_one, false_implies, and_true]
    exact hp.2 hinf
  · simp [onCurve_inf]

theorem affIsOnCurve_iff_onCurve (p : A) :
    M.affIsOnCurve p = true ↔
      (M.affIsInf p = true → p = M.affInf) ∧ onCurve M.b (M.affToCurvePoint p) := by
  constructor
  · intro hp
    refine ⟨fun hinf => ?_, M.onCurve_toCurvePoint hp⟩
    have ⟨hx, hy⟩ := (M.affIsOnCurve_iff p).mp hp |>.1 hinf
    rw [M.affInf_eq]
    exact M.affExt (by rw [M.affX_mk]; exact hx) (by rw [M.affY_mk]; exact hy)
      (by rw [M.affIsInf_mk]; exact hinf)
  · rintro ⟨hinf, hon⟩
    rw [M.affIsOnCurve_iff]
    refine ⟨fun hi => ?_, fun hf => ?_⟩
    · have h := hinf hi
      rw [h, M.affInf_eq, M.affX_mk, M.affY_mk]
      exact ⟨rfl, rfl⟩
    · have h := hon.2.1
      rw [M.affToCurvePoint_eq, hf] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h trivial

theorem affIsOnCurve_iff_isOnCurve_toCurvePoint (p : A) :
    M.affIsOnCurve p = true ↔
      (M.affIsInf p = true → p = M.affInf) ∧ Lurk.isOnCurve M.b (M.affToCurvePoint p) = true := by
  rw [M.affIsOnCurve_iff_onCurve, isOnCurve_eq_true_iff]

theorem affIsOnCurve_inf : M.affIsOnCurve M.affInf = true := by
  rw [M.affIsOnCurve_iff, M.affInf_eq, M.affX_mk, M.affY_mk, M.affIsInf_mk]
  simp

theorem affIsOnCurve_generator : M.affIsOnCurve M.affGen = true := by
  rw [M.affIsOnCurve_iff, M.affGen_eq, M.affX_mk, M.affY_mk, M.affIsInf_mk, M.b_eq_five]
  refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => by ring⟩

theorem affIsOnCurve_ofCurvePoint {q : CurvePoint F} (hq : onCurve M.b q) :
    M.affIsOnCurve (M.affOfCurvePoint q) = true := by
  rw [M.affOfCurvePoint_eq]
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, M.affIsOnCurve_iff, M.affX_mk, M.affY_mk,
      M.affIsInf_mk, false_implies, true_and, forall_true_left]
    exact hq.2.1 h0
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte]
    exact M.affIsOnCurve_inf

theorem affOfCurvePoint_toCurvePoint {p : A} (hp : M.affIsOnCurve p = true) :
    M.affOfCurvePoint (M.affToCurvePoint p) = p := by
  have ⟨hinf, _⟩ := (M.affIsOnCurve_iff_onCurve p).mp hp
  rw [M.affOfCurvePoint_eq, M.affToCurvePoint_eq]
  cases hi : M.affIsInf p
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    exact M.affExt (by rw [M.affX_mk]) (by rw [M.affY_mk]) (by rw [M.affIsInf_mk, hi])
  · have h1 : ((1 : F) != 0) = true := bne_iff_ne.mpr one_ne_zero
    simp only [↓reduceIte, CurvePoint.inf, h1]
    exact (hinf hi).symm

theorem affToCurvePoint_ofCurvePoint {q : CurvePoint F} (hq : onCurve M.b q) :
    M.affToCurvePoint (M.affOfCurvePoint q) = q := by
  rw [M.affOfCurvePoint_eq, M.affToCurvePoint_eq]
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, M.affX_mk, M.affY_mk, M.affIsInf_mk]
    exact CurvePoint.ext rfl rfl h0.symm
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte, M.affInf_eq, M.affIsInf_mk]
    exact (hq.eq_inf_of_isInf_ne_zero h0).symm

theorem onCurve_toCurvePointFp {p : A} (hp : M.affIsOnCurve p = true) :
    onCurve (5 : Fp (FieldModel.modulus F)) (M.affToCurvePointFp p) := by
  have hprime : Fact (Nat.Prime (FieldModel.modulus F)) := ⟨FieldModel.modulus_prime⟩
  have h2lt : Fact (2 < FieldModel.modulus F) := ⟨by have := M.three_lt; omega⟩
  rw [M.affIsOnCurve_iff] at hp
  rw [M.affToCurvePointFp_eq]
  cases hinf : M.affIsInf p
  · simp only [Bool.false_eq_true, ↓reduceIte, onCurve, true_or, true_and, forall_true_left,
      zero_ne_one, false_implies, and_true]
    have h := congrArg M.bridge.toFp (hp.2 hinf)
    rw [M.bridge.toFp_mul, M.bridge.toFp_add, M.bridge.toFp_mul, M.bridge.toFp_mul] at h
    have hb5 : M.bridge.toFp M.b = (5 : Fp (FieldModel.modulus F)) := by
      have h5 : M.b = M.bridge.ofNat 5 := by
        rw [M.b_eq_five]
        apply FieldModel.toNat_injective
        rw [M.bridge.toNat_ofNat, show (5 : F) = ((5 : ℕ) : F) from by norm_num,
          FieldModel.toNat_natCast]
      rw [h5, M.bridge.toFp_ofNat]
      rfl
    rwa [hb5] at h
  · simp [onCurve_inf]

theorem affIsOnCurve_ofCurvePointFp {q : CurvePoint (Fp (FieldModel.modulus F))}
    (hq : onCurve (5 : Fp (FieldModel.modulus F)) q) :
    M.affIsOnCurve (M.affOfCurvePointFp q) = true := by
  have hprime : Fact (Nat.Prime (FieldModel.modulus F)) := ⟨FieldModel.modulus_prime⟩
  have h2lt : Fact (2 < FieldModel.modulus F) := ⟨by have := M.three_lt; omega⟩
  rw [M.affOfCurvePointFp_eq]
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, M.affIsOnCurve_iff, M.affX_mk, M.affY_mk,
      M.affIsInf_mk, false_implies, true_and, forall_true_left]
    apply M.bridge.toFp_injective
    have hb5 : M.bridge.toFp M.b = (5 : Fp (FieldModel.modulus F)) := by
      have h5 : M.b = M.bridge.ofNat 5 := by
        rw [M.b_eq_five]
        apply FieldModel.toNat_injective
        rw [M.bridge.toNat_ofNat, show (5 : F) = ((5 : ℕ) : F) from by norm_num,
          FieldModel.toNat_natCast]
      rw [h5, M.bridge.toFp_ofNat]
      rfl
    rw [M.bridge.toFp_mul, M.bridge.toFp_add, M.bridge.toFp_mul, M.bridge.toFp_mul,
      M.bridge.toFp_ofFp, M.bridge.toFp_ofFp, hb5]
    exact hq.2.1 h0
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte]
    exact M.affIsOnCurve_inf

theorem affOfCurvePointFp_toCurvePointFp {p : A} (hp : M.affIsOnCurve p = true) :
    M.affOfCurvePointFp (M.affToCurvePointFp p) = p := by
  have hprime : Fact (Nat.Prime (FieldModel.modulus F)) := ⟨FieldModel.modulus_prime⟩
  have h2lt : Fact (2 < FieldModel.modulus F) := ⟨by have := M.three_lt; omega⟩
  have ⟨hinf, _⟩ := (M.affIsOnCurve_iff_onCurve p).mp hp
  rw [M.affOfCurvePointFp_eq, M.affToCurvePointFp_eq]
  cases hi : M.affIsInf p
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    exact M.affExt (by rw [M.affX_mk, M.bridge.ofFp_toFp])
      (by rw [M.affY_mk, M.bridge.ofFp_toFp]) (by rw [M.affIsInf_mk, hi])
  · have h1 : ((1 : Fp (FieldModel.modulus F)) != 0) = true := bne_iff_ne.mpr one_ne_zero
    simp only [↓reduceIte, CurvePoint.inf, h1]
    exact (hinf hi).symm

theorem affToCurvePointFp_ofCurvePointFp {q : CurvePoint (Fp (FieldModel.modulus F))}
    (hq : onCurve (5 : Fp (FieldModel.modulus F)) q) :
    M.affToCurvePointFp (M.affOfCurvePointFp q) = q := by
  have hprime : Fact (Nat.Prime (FieldModel.modulus F)) := ⟨FieldModel.modulus_prime⟩
  have h2lt : Fact (2 < FieldModel.modulus F) := ⟨by have := M.three_lt; omega⟩
  rw [M.affOfCurvePointFp_eq, M.affToCurvePointFp_eq]
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, M.affX_mk, M.affY_mk, M.affIsInf_mk]
    exact CurvePoint.ext (M.bridge.toFp_ofFp q.x) (M.bridge.toFp_ofFp q.y) h0.symm
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte, M.affInf_eq, M.affIsInf_mk]
    exact (hq.eq_inf_of_isInf_ne_zero h0).symm

def affToWeierstrass (p : A) (hp : M.affIsOnCurve p = true) :
    (shortWeierstrass M.b).toAffine.Point :=
  toWeierstrassPoint M.three_lt M.b_ne_zero (M.affToCurvePoint p) (M.onCurve_toCurvePoint hp)

def affOfWeierstrass (P : (shortWeierstrass M.b).toAffine.Point) : A :=
  M.affOfCurvePoint (ofWeierstrassPoint P)

theorem affIsOnCurve_ofWeierstrass (P : (shortWeierstrass M.b).toAffine.Point) :
    M.affIsOnCurve (M.affOfWeierstrass P) = true :=
  M.affIsOnCurve_ofCurvePoint (onCurve_ofWeierstrassPoint P)

theorem affOfWeierstrass_toWeierstrass (p : A) (hp : M.affIsOnCurve p = true) :
    M.affOfWeierstrass (M.affToWeierstrass p hp) = p := by
  unfold affOfWeierstrass affToWeierstrass
  rw [ofWeierstrassPoint_toWeierstrassPoint, M.affOfCurvePoint_toCurvePoint hp]

theorem affToWeierstrass_ofWeierstrass (P : (shortWeierstrass M.b).toAffine.Point) :
    M.affToWeierstrass (M.affOfWeierstrass P) (M.affIsOnCurve_ofWeierstrass P) = P := by
  unfold affToWeierstrass affOfWeierstrass
  have hEq : M.affToCurvePoint (M.affOfCurvePoint (ofWeierstrassPoint P)) = ofWeierstrassPoint P :=
    M.affToCurvePoint_ofCurvePoint (onCurve_ofWeierstrassPoint P)
  have hcongr :
      toWeierstrassPoint M.three_lt M.b_ne_zero
          (M.affToCurvePoint (M.affOfCurvePoint (ofWeierstrassPoint P)))
          (M.onCurve_toCurvePoint (M.affIsOnCurve_ofWeierstrass P)) =
        toWeierstrassPoint M.three_lt M.b_ne_zero
          (ofWeierstrassPoint P) (onCurve_ofWeierstrassPoint P) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_ofWeierstrassPoint]

theorem affToWeierstrass_injective {p q : A} (hp : M.affIsOnCurve p = true)
    (hq : M.affIsOnCurve q = true) (h : M.affToWeierstrass p hp = M.affToWeierstrass q hq) :
    p = q := by
  have h' := congrArg M.affOfWeierstrass h
  simpa [M.affOfWeierstrass_toWeierstrass] using h'

theorem affToWeierstrass_inf : M.affToWeierstrass M.affInf M.affIsOnCurve_inf = 0 := by
  simp [affToWeierstrass, M.affToCurvePoint_eq, M.affInf_eq, M.affIsInf_mk]

theorem affToCurvePoint_neg (p : A) :
    M.affToCurvePoint (M.affNeg p) = pointNeg (M.affToCurvePoint p) := by
  rw [M.affNeg_eq, M.affToCurvePoint_eq, M.affToCurvePoint_eq]
  cases hi : M.affIsInf p
  · simp [M.affX_mk, M.affY_mk, M.affIsInf_mk, pointNeg]
  · simp [hi, pointNeg, CurvePoint.inf]

theorem affIsOnCurve_neg {p : A} (hp : M.affIsOnCurve p = true) :
    M.affIsOnCurve (M.affNeg p) = true := by
  rw [M.affIsOnCurve_iff_onCurve] at hp ⊢
  refine ⟨fun h => ?_, ?_⟩
  · have hi : M.affIsInf p = true := by
      rw [M.affNeg_eq] at h
      cases hpInf : M.affIsInf p
      · simp [hpInf, M.affIsInf_mk] at h
      · rfl
    have heq : M.affNeg p = p := by rw [M.affNeg_eq, hi]; simp
    rw [heq]; exact hp.1 hi
  · rw [M.affToCurvePoint_neg]
    exact onCurve_pointNeg hp.2

theorem affToWeierstrass_neg (p : A) (hp : M.affIsOnCurve p = true) :
    M.affToWeierstrass (M.affNeg p) (M.affIsOnCurve_neg hp) = -(M.affToWeierstrass p hp) := by
  unfold affToWeierstrass
  have hEq := M.affToCurvePoint_neg p
  have hcongr :
      toWeierstrassPoint M.three_lt M.b_ne_zero (M.affToCurvePoint (M.affNeg p))
          (M.onCurve_toCurvePoint (M.affIsOnCurve_neg hp)) =
        toWeierstrassPoint M.three_lt M.b_ne_zero (pointNeg (M.affToCurvePoint p))
          (onCurve_pointNeg (M.onCurve_toCurvePoint hp)) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_neg]

/-! ### Jacobian theorems -/

theorem jacExt {p q : J} (hx : M.jacX p = M.jacX q) (hy : M.jacY p = M.jacY q)
    (hz : M.jacZ p = M.jacZ q) : p = q := by
  rw [← M.jacMkFp_xyz p, ← M.jacMkFp_xyz q, hx, hy, hz]

theorem jacIsOnCurve_iff (p : J) :
    M.jacIsOnCurve p = true ↔ jacOnCurve M.b (M.jacX p) (M.jacY p) (M.jacZ p) := by
  rw [M.jacIsOnCurve_eq]
  unfold jacOnCurve
  by_cases hinf : M.jacIsInf p = true
  · have hz : M.jacZ p = 0 := (M.jacIsInf_iff p).mp hinf
    simp [hinf, hz]
  · have hinfF : M.jacIsInf p = false := Bool.eq_false_iff.mpr hinf
    have hz : M.jacZ p ≠ 0 := fun h => hinf ((M.jacIsInf_iff p).mpr h)
    simp only [hinfF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, ne_eq,
      not_false_eq_true, forall_true_left]

theorem jacToCurvePoint_toAffine (p : J) :
    M.affToCurvePoint (M.jacToAffine p) = jacToCurvePoint (M.jacX p) (M.jacY p) (M.jacZ p) := by
  rw [M.jacToAffine_eq, M.affToCurvePoint_eq]
  unfold jacToCurvePoint
  by_cases hinf : M.jacIsInf p = true
  · have hz : M.jacZ p = 0 := (M.jacIsInf_iff p).mp hinf
    simp [hinf, hz, M.affInf_eq, M.affIsInf_mk]
  · have hinfF : M.jacIsInf p = false := Bool.eq_false_iff.mpr hinf
    have hz : M.jacZ p ≠ 0 := fun h => hinf ((M.jacIsInf_iff p).mpr h)
    simp only [hinfF, Bool.false_eq_true, ↓reduceIte, hz, M.affX_mk, M.affY_mk, M.affIsInf_mk]

theorem jacIsOnCurve_toAffine {p : J} (hp : M.jacIsOnCurve p = true) :
    M.affIsOnCurve (M.jacToAffine p) = true := by
  rw [M.affIsOnCurve_iff_onCurve]
  refine ⟨fun hinf => ?_, ?_⟩
  · rw [M.jacToAffine_eq] at hinf ⊢
    by_cases hi : M.jacIsInf p = true
    · simp [hi]
    · simp [hi, M.affIsInf_mk] at hinf
  · rw [M.jacToCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]
    exact (M.jacIsOnCurve_iff p).mp hp

theorem jacIsOnCurve_inf : M.jacIsOnCurve M.jacInf = true := by
  rw [M.jacIsOnCurve_iff, M.jacInf_eq, M.jacMkFp_z]
  simp [jacOnCurve]

theorem jacIsOnCurve_ofAffine {p : A} (hp : M.affIsOnCurve p = true) :
    M.jacIsOnCurve (M.affToJacobian p) = true := by
  rw [M.affToJacobian_eq]
  cases hinf : M.affIsInf p
  · rw [M.jacIsOnCurve_iff]
    simp only [Bool.false_eq_true, ↓reduceIte, M.jacMkFp_x, M.jacMkFp_y, M.jacMkFp_z, jacOnCurve]
    intro _
    have h := ((M.affIsOnCurve_iff p).mp hp).2 hinf
    calc
      M.affY p * M.affY p = M.affX p * M.affX p * M.affX p + M.b := h
      _ = M.affX p * M.affX p * M.affX p + M.b * ((1 : F) * 1 * (1 * 1) * (1 * 1)) := by ring
  · exact M.jacIsOnCurve_inf

theorem jacIsOnCurve_generator : M.jacIsOnCurve M.jacGen = true := by
  rw [M.jacGen_eq]
  exact M.jacIsOnCurve_ofAffine M.affIsOnCurve_generator

theorem jacToAffine_ofAffine {p : A} (hp : M.affIsOnCurve p = true) :
    M.jacToAffine (M.affToJacobian p) = p := by
  rw [M.affToJacobian_eq, M.jacToAffine_eq]
  cases hinf : M.affIsInf p
  · have h1 : M.jacIsInf (M.jacMkFp (M.affX p) (M.affY p) 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, M.jacIsInf_iff, M.jacMkFp_z]
      exact one_ne_zero
    simp only [Bool.false_eq_true, ↓reduceIte, h1, M.jacMkFp_x, M.jacMkFp_y, M.jacMkFp_z,
      inv_one, mul_one]
    exact M.affExt (by rw [M.affX_mk]) (by rw [M.affY_mk]) (by rw [M.affIsInf_mk, hinf])
  · have hinfJ : M.jacIsInf M.jacInf = true := by
      rw [M.jacIsInf_iff, M.jacInf_eq, M.jacMkFp_z]
    simp only [↓reduceIte, hinfJ]
    exact (((M.affIsOnCurve_iff_onCurve p).mp hp).1 hinf).symm

def jacToWeierstrass (p : J) (hp : M.jacIsOnCurve p = true) :
    (shortWeierstrass M.b).toAffine.Point :=
  M.affToWeierstrass (M.jacToAffine p) (M.jacIsOnCurve_toAffine hp)

theorem jacToWeierstrass_inf : M.jacToWeierstrass M.jacInf M.jacIsOnCurve_inf = 0 := by
  have h : M.jacToAffine M.jacInf = M.affInf := by
    have hi : M.jacIsInf M.jacInf = true := by rw [M.jacIsInf_iff, M.jacInf_eq, M.jacMkFp_z]
    rw [M.jacToAffine_eq]; simp [hi]
  unfold jacToWeierstrass
  simp only [h, M.affToWeierstrass_inf]

theorem jacToWeierstrass_ofAffine (p : A) (hp : M.affIsOnCurve p = true) :
    M.jacToWeierstrass (M.affToJacobian p) (M.jacIsOnCurve_ofAffine hp) =
      M.affToWeierstrass p hp := by
  unfold jacToWeierstrass
  simp only [M.jacToAffine_ofAffine hp]

theorem jacEq_iff_toAffine (p q : J) : M.jacEq p q = true ↔ M.jacToAffine p = M.jacToAffine q := by
  have hinj : M.jacToAffine p = M.jacToAffine q ↔
      M.affToCurvePoint (M.jacToAffine p) = M.affToCurvePoint (M.jacToAffine q) := by
    constructor
    · intro h; rw [h]
    · intro h
      rw [M.jacToAffine_eq, M.jacToAffine_eq] at h ⊢
      rw [M.affToCurvePoint_eq, M.affToCurvePoint_eq] at h
      by_cases hp : M.jacIsInf p = true <;> by_cases hq : M.jacIsInf q = true
      · simp [hp, hq]
      · simp [hp, hq, M.affInf_eq, M.affIsInf_mk, CurvePoint.inf] at h
      · simp [hp, hq, M.affInf_eq, M.affIsInf_mk, CurvePoint.inf] at h
      · simp only [hp, hq, ↓reduceIte, Bool.false_eq_true, M.affX_mk, M.affY_mk, M.affIsInf_mk,
          CurvePoint.mk.injEq] at h ⊢
        exact M.affExt (by rw [M.affX_mk, M.affX_mk]; exact h.1)
          (by rw [M.affY_mk, M.affY_mk]; exact h.2.1) (by rw [M.affIsInf_mk, M.affIsInf_mk])
  rw [hinj, M.jacToCurvePoint_toAffine, M.jacToCurvePoint_toAffine, jacEq_iff, M.jacEq_eq]
  by_cases hp : M.jacIsInf p = true
  · have hpz : M.jacZ p = 0 := (M.jacIsInf_iff p).mp hp
    simp only [hp, ↓reduceIte, hpz, M.jacIsInf_iff]
  · have hpF : M.jacIsInf p = false := Bool.eq_false_iff.mpr hp
    have hpz : M.jacZ p ≠ 0 := fun h => hp ((M.jacIsInf_iff p).mpr h)
    by_cases hq : M.jacIsInf q = true
    · have hqz : M.jacZ q = 0 := (M.jacIsInf_iff q).mp hq
      simp [hpF, hq, hpz, hqz]
    · have hqF : M.jacIsInf q = false := Bool.eq_false_iff.mpr hq
      have hqz : M.jacZ q ≠ 0 := fun h => hq ((M.jacIsInf_iff q).mpr h)
      simp only [hpF, hqF, Bool.false_eq_true, ↓reduceIte, hpz, hqz, ne_eq, not_false_eq_true,
        true_and]
      by_cases hx : M.jacX p * (M.jacZ q * M.jacZ q) = M.jacX q * (M.jacZ p * M.jacZ p)
      · simp [hx]
      · have hxb : (M.jacX p * (M.jacZ q * M.jacZ q) != M.jacX q * (M.jacZ p * M.jacZ p)) = true :=
          bne_iff_ne.mpr hx
        simp [hxb, hx]

theorem jacEq_iff_toWeierstrass {p q : J} (hp : M.jacIsOnCurve p = true)
    (hq : M.jacIsOnCurve q = true) :
    M.jacEq p q = true ↔ M.jacToWeierstrass p hp = M.jacToWeierstrass q hq := by
  rw [M.jacEq_iff_toAffine]
  constructor
  · intro h; unfold jacToWeierstrass; simp only [h]
  · intro h
    exact M.affToWeierstrass_injective (M.jacIsOnCurve_toAffine hp) (M.jacIsOnCurve_toAffine hq) h

theorem jacToCurvePoint_toAffine_neg (p : J) :
    M.affToCurvePoint (M.jacToAffine (M.jacNeg p)) =
      pointNeg (M.affToCurvePoint (M.jacToAffine p)) := by
  rw [M.jacToCurvePoint_toAffine, M.jacToCurvePoint_toAffine]
  have h := M.jacNeg_coords p
  have hx : M.jacX (M.jacNeg p) = M.jacX p := congrArg Prod.fst h
  have hy : M.jacY (M.jacNeg p) = -M.jacY p := congrArg (fun t => t.2.1) h
  have hz : M.jacZ (M.jacNeg p) = M.jacZ p := congrArg (fun t => t.2.2) h
  rw [hx, hy, hz, jacToCurvePoint_neg]

theorem jacIsOnCurve_neg {p : J} (hp : M.jacIsOnCurve p = true) :
    M.jacIsOnCurve (M.jacNeg p) = true := by
  rw [M.jacIsOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← M.jacToCurvePoint_toAffine,
    M.jacToCurvePoint_toAffine_neg]
  exact onCurve_pointNeg (by
    rw [M.jacToCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]
    exact (M.jacIsOnCurve_iff p).mp hp)

theorem jacToAffine_neg {p : J} (hp : M.jacIsOnCurve p = true) :
    M.jacToAffine (M.jacNeg p) = M.affNeg (M.jacToAffine p) := by
  rw [← M.affOfCurvePoint_toCurvePoint (M.jacIsOnCurve_toAffine (M.jacIsOnCurve_neg hp)),
    ← M.affOfCurvePoint_toCurvePoint (M.affIsOnCurve_neg (M.jacIsOnCurve_toAffine hp)),
    M.jacToCurvePoint_toAffine_neg, M.affToCurvePoint_neg]

theorem jacToWeierstrass_neg (p : J) (hp : M.jacIsOnCurve p = true) :
    M.jacToWeierstrass (M.jacNeg p) (M.jacIsOnCurve_neg hp) = -(M.jacToWeierstrass p hp) := by
  unfold jacToWeierstrass
  have hneg := M.jacToAffine_neg hp
  have hcongr :
      M.affToWeierstrass (M.jacToAffine (M.jacNeg p))
          (M.jacIsOnCurve_toAffine (M.jacIsOnCurve_neg hp)) =
        M.affToWeierstrass (M.affNeg (M.jacToAffine p))
          (M.affIsOnCurve_neg (M.jacIsOnCurve_toAffine hp)) := by
    simp only [hneg]
  rw [hcongr, M.affToWeierstrass_neg]

theorem jacToCurvePoint_toAffine_double (p : J) :
    M.affToCurvePoint (M.jacToAffine (M.jacDouble p)) =
      pointDouble (M.affToCurvePoint (M.jacToAffine p)) := by
  rw [M.jacToCurvePoint_toAffine, M.jacToCurvePoint_toAffine, M.jacDouble_eq p,
    M.jacMkFp_x, M.jacMkFp_y, M.jacMkFp_z, jacToCurvePoint_double M.three_lt]

theorem jacIsOnCurve_double {p : J} (hp : M.jacIsOnCurve p = true) :
    M.jacIsOnCurve (M.jacDouble p) = true := by
  rw [M.jacIsOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← M.jacToCurvePoint_toAffine,
    M.jacToCurvePoint_toAffine_double]
  exact onCurve_pointDouble (by
    rw [M.jacToCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]
    exact (M.jacIsOnCurve_iff p).mp hp)

theorem jacToWeierstrass_double (p : J) (hp : M.jacIsOnCurve p = true) :
    M.jacToWeierstrass (M.jacDouble p) (M.jacIsOnCurve_double hp) =
      M.jacToWeierstrass p hp + M.jacToWeierstrass p hp := by
  unfold jacToWeierstrass affToWeierstrass
  have hEq := M.jacToCurvePoint_toAffine_double p
  have hcongr :
      toWeierstrassPoint M.three_lt M.b_ne_zero (M.affToCurvePoint (M.jacToAffine (M.jacDouble p)))
          (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine (M.jacIsOnCurve_double hp))) =
        toWeierstrassPoint M.three_lt M.b_ne_zero
          (pointDouble (M.affToCurvePoint (M.jacToAffine p)))
          (onCurve_pointDouble (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine hp))) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_double]

theorem jacToCurvePoint_toAffine_addMixed {p : J} {q : A}
    (hp : M.jacIsOnCurve p = true) (hq : M.affIsOnCurve q = true) :
    M.affToCurvePoint (M.jacToAffine (M.jacAddMixed p q)) =
      pointAdd (M.affToCurvePoint (M.jacToAffine p)) (M.affToCurvePoint q) := by
  rw [M.jacToCurvePoint_toAffine, M.jacToCurvePoint_toAffine, M.jacAddMixed_eq p q,
    M.jacMkFp_x, M.jacMkFp_y, M.jacMkFp_z]
  have hq' : M.affIsInf q = false → M.affY q * M.affY q = M.affX q * M.affX q * M.affX q + M.b :=
    ((M.affIsOnCurve_iff q).mp hq).2
  have hres := jacToCurvePoint_addMixed M.three_lt (M.jacX p) (M.jacY p) (M.jacZ p)
    (M.affX q) (M.affY q) (M.affIsInf q) ((M.jacIsOnCurve_iff p).mp hp) hq'
  simpa [M.affToCurvePoint_eq] using hres

theorem jacIsOnCurve_addMixed {p : J} {q : A}
    (hp : M.jacIsOnCurve p = true) (hq : M.affIsOnCurve q = true) :
    M.jacIsOnCurve (M.jacAddMixed p q) = true := by
  rw [M.jacIsOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← M.jacToCurvePoint_toAffine,
    M.jacToCurvePoint_toAffine_addMixed hp hq]
  exact onCurve_pointAdd (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine hp))
    (M.onCurve_toCurvePoint hq)

theorem jacToWeierstrass_addMixed {p : J} {q : A}
    (hp : M.jacIsOnCurve p = true) (hq : M.affIsOnCurve q = true) :
    M.jacToWeierstrass (M.jacAddMixed p q) (M.jacIsOnCurve_addMixed hp hq) =
      M.jacToWeierstrass p hp + M.affToWeierstrass q hq := by
  unfold jacToWeierstrass affToWeierstrass
  have hEq := M.jacToCurvePoint_toAffine_addMixed hp hq
  have hcongr :
      toWeierstrassPoint M.three_lt M.b_ne_zero
          (M.affToCurvePoint (M.jacToAffine (M.jacAddMixed p q)))
          (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine (M.jacIsOnCurve_addMixed hp hq))) =
        toWeierstrassPoint M.three_lt M.b_ne_zero
          (pointAdd (M.affToCurvePoint (M.jacToAffine p)) (M.affToCurvePoint q))
          (onCurve_pointAdd (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine hp))
            (M.onCurve_toCurvePoint hq)) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_add]

theorem jacToCurvePoint_toAffine_add {p q : J}
    (hp : M.jacIsOnCurve p = true) (hq : M.jacIsOnCurve q = true) :
    M.affToCurvePoint (M.jacToAffine (M.jacAdd p q)) =
      pointAdd (M.affToCurvePoint (M.jacToAffine p)) (M.affToCurvePoint (M.jacToAffine q)) := by
  rw [M.jacToCurvePoint_toAffine, M.jacToCurvePoint_toAffine, M.jacToCurvePoint_toAffine,
    M.jacAdd_eq p q, M.jacMkFp_x, M.jacMkFp_y, M.jacMkFp_z]
  exact jacToCurvePoint_add M.three_lt (M.jacX p) (M.jacY p) (M.jacZ p)
    (M.jacX q) (M.jacY q) (M.jacZ q) ((M.jacIsOnCurve_iff p).mp hp) ((M.jacIsOnCurve_iff q).mp hq)

theorem jacIsOnCurve_add {p q : J} (hp : M.jacIsOnCurve p = true) (hq : M.jacIsOnCurve q = true) :
    M.jacIsOnCurve (M.jacAdd p q) = true := by
  rw [M.jacIsOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← M.jacToCurvePoint_toAffine,
    M.jacToCurvePoint_toAffine_add hp hq]
  exact onCurve_pointAdd (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine hp))
    (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine hq))

theorem jacToWeierstrass_add {p q : J} (hp : M.jacIsOnCurve p = true) (hq : M.jacIsOnCurve q = true) :
    M.jacToWeierstrass (M.jacAdd p q) (M.jacIsOnCurve_add hp hq) =
      M.jacToWeierstrass p hp + M.jacToWeierstrass q hq := by
  unfold jacToWeierstrass affToWeierstrass
  have hEq := M.jacToCurvePoint_toAffine_add hp hq
  have hcongr :
      toWeierstrassPoint M.three_lt M.b_ne_zero
          (M.affToCurvePoint (M.jacToAffine (M.jacAdd p q)))
          (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine (M.jacIsOnCurve_add hp hq))) =
        toWeierstrassPoint M.three_lt M.b_ne_zero
          (pointAdd (M.affToCurvePoint (M.jacToAffine p)) (M.affToCurvePoint (M.jacToAffine q)))
          (onCurve_pointAdd (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine hp))
            (M.onCurve_toCurvePoint (M.jacIsOnCurve_toAffine hq))) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_add]

theorem jacIsOnCurve_sub {p q : J} (hp : M.jacIsOnCurve p = true) (hq : M.jacIsOnCurve q = true) :
    M.jacIsOnCurve (M.jacSub p q) = true := by
  rw [M.jacSub_eq]
  exact M.jacIsOnCurve_add hp (M.jacIsOnCurve_neg hq)

theorem jacToWeierstrass_sub {p q : J} (hp : M.jacIsOnCurve p = true) (hq : M.jacIsOnCurve q = true) :
    M.jacToWeierstrass (M.jacSub p q) (M.jacIsOnCurve_sub hp hq) =
      M.jacToWeierstrass p hp - M.jacToWeierstrass q hq := by
  have hsub := M.jacSub_eq p q
  have hcongr :
      M.jacToWeierstrass (M.jacSub p q) (M.jacIsOnCurve_sub hp hq) =
        M.jacToWeierstrass (M.jacAdd p (M.jacNeg q)) (M.jacIsOnCurve_add hp (M.jacIsOnCurve_neg hq)) := by
    simp only [hsub]
  rw [hcongr, M.jacToWeierstrass_add hp (M.jacIsOnCurve_neg hq), M.jacToWeierstrass_neg q hq,
    sub_eq_add_neg]

/-! ### Scalar multiplication theorems -/

private theorem jacScalarMulLimbs4_spec {p : J} (hp : M.jacIsOnCurve p = true) (s : Limbs4) :
    ∃ (hres : M.jacIsOnCurve (M.jacScalarMulLimbs4 p s) = true),
      M.jacToWeierstrass (M.jacScalarMulLimbs4 p s) hres = s.toNat • M.jacToWeierstrass p hp := by
  rw [M.jacScalarMulLimbs4_eq]
  by_cases hinf : M.jacIsInf p = true
  · simp only [hinf, ↓reduceIte]
    refine ⟨M.jacIsOnCurve_inf, ?_⟩
    have hp0 : M.jacToWeierstrass p hp = 0 := by
      unfold jacToWeierstrass
      have haff : M.jacToAffine p = M.affInf := by rw [M.jacToAffine_eq]; simp [hinf]
      simp only [haff, M.affToWeierstrass_inf]
    rw [M.jacToWeierstrass_inf, hp0, smul_zero]
  · simp only [hinf]
    exact limbs4ScalarMulLoop_spec
      (fun x => M.jacIsOnCurve x = true) M.jacToWeierstrass
      M.jacInf M.jacIsOnCurve_inf M.jacToWeierstrass_inf
      M.jacDouble (fun x => M.jacAdd x p) (M.jacToWeierstrass p hp)
      (fun _ hx => M.jacIsOnCurve_double hx)
      (fun x hx => M.jacToWeierstrass_double x hx)
      (fun _ hx => M.jacIsOnCurve_add hx hp)
      (fun _ hx => M.jacToWeierstrass_add hx hp)
      s

theorem jacIsOnCurve_scalarMulLimbs4 {p : J} (hp : M.jacIsOnCurve p = true) (s : Limbs4) :
    M.jacIsOnCurve (M.jacScalarMulLimbs4 p s) = true :=
  (M.jacScalarMulLimbs4_spec hp s).1

theorem jacToWeierstrass_scalarMulLimbs4 {p : J} (hp : M.jacIsOnCurve p = true) (s : Limbs4) :
    M.jacToWeierstrass (M.jacScalarMulLimbs4 p s) (M.jacIsOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • M.jacToWeierstrass p hp :=
  (M.jacScalarMulLimbs4_spec hp s).2

theorem jacIsOnCurve_scalarMul {p : J} (hp : M.jacIsOnCurve p = true) (s : S) :
    M.jacIsOnCurve (M.jacScalarMul p s) = true := by
  rw [M.jacScalarMul_eq]; exact M.jacIsOnCurve_scalarMulLimbs4 hp (M.sToLimbs4 s)

theorem jacToWeierstrass_scalarMul {p : J} (hp : M.jacIsOnCurve p = true) (s : S) :
    M.jacToWeierstrass (M.jacScalarMul p s) (M.jacIsOnCurve_scalarMul hp s) =
      FieldModel.toNat s • M.jacToWeierstrass p hp := by
  have heq := M.jacScalarMul_eq p s
  have hcongr :
      M.jacToWeierstrass (M.jacScalarMul p s) (M.jacIsOnCurve_scalarMul hp s) =
        M.jacToWeierstrass (M.jacScalarMulLimbs4 p (M.sToLimbs4 s))
          (M.jacIsOnCurve_scalarMulLimbs4 hp (M.sToLimbs4 s)) := by
    simp only [heq]
  rw [hcongr, M.jacToWeierstrass_scalarMulLimbs4 hp (M.sToLimbs4 s), M.sToLimbs4_toNat]

theorem jacIsOnCurve_scalarMulNat {p : J} (hp : M.jacIsOnCurve p = true) (n : ℕ) :
    M.jacIsOnCurve (M.jacScalarMulNat p n) = true := by
  rw [M.jacScalarMulNat_eq]; exact M.jacIsOnCurve_scalarMul hp (M.sOfNat n)

theorem jacToWeierstrass_scalarMulNat {p : J} (hp : M.jacIsOnCurve p = true) (n : ℕ) :
    M.jacToWeierstrass (M.jacScalarMulNat p n) (M.jacIsOnCurve_scalarMulNat hp n) =
      (n % FieldModel.modulus S) • M.jacToWeierstrass p hp := by
  have heq := M.jacScalarMulNat_eq p n
  have hcongr :
      M.jacToWeierstrass (M.jacScalarMulNat p n) (M.jacIsOnCurve_scalarMulNat hp n) =
        M.jacToWeierstrass (M.jacScalarMul p (M.sOfNat n))
          (M.jacIsOnCurve_scalarMul hp (M.sOfNat n)) := by
    simp only [heq]
  rw [hcongr, M.jacToWeierstrass_scalarMul hp (M.sOfNat n), M.sToNat_ofNat]

private theorem affScalarMulLimbs4_spec {p : A} (hp : M.affIsOnCurve p = true) (s : Limbs4) :
    ∃ (hres : M.jacIsOnCurve (M.affScalarMulLimbs4 p s) = true),
      M.jacToWeierstrass (M.affScalarMulLimbs4 p s) hres = s.toNat • M.affToWeierstrass p hp := by
  rw [M.affScalarMulLimbs4_eq]
  by_cases hinf : M.affIsInf p = true
  · simp only [hinf, ↓reduceIte]
    refine ⟨M.jacIsOnCurve_inf, ?_⟩
    have hpInf : p = M.affInf := ((M.affIsOnCurve_iff_onCurve p).mp hp).1 hinf
    have hp0 : M.affToWeierstrass p hp = 0 := by subst hpInf; exact M.affToWeierstrass_inf
    rw [M.jacToWeierstrass_inf, hp0, smul_zero]
  · simp only [hinf]
    exact limbs4ScalarMulLoop_spec
      (fun x => M.jacIsOnCurve x = true) M.jacToWeierstrass
      M.jacInf M.jacIsOnCurve_inf M.jacToWeierstrass_inf
      M.jacDouble (fun x => M.jacAddMixed x p) (M.affToWeierstrass p hp)
      (fun _ hx => M.jacIsOnCurve_double hx)
      (fun x hx => M.jacToWeierstrass_double x hx)
      (fun _ hx => M.jacIsOnCurve_addMixed hx hp)
      (fun _ hx => M.jacToWeierstrass_addMixed hx hp)
      s

theorem affIsOnCurve_scalarMulLimbs4 {p : A} (hp : M.affIsOnCurve p = true) (s : Limbs4) :
    M.jacIsOnCurve (M.affScalarMulLimbs4 p s) = true :=
  (M.affScalarMulLimbs4_spec hp s).1

theorem affToWeierstrass_scalarMulLimbs4 {p : A} (hp : M.affIsOnCurve p = true) (s : Limbs4) :
    M.jacToWeierstrass (M.affScalarMulLimbs4 p s) (M.affIsOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • M.affToWeierstrass p hp :=
  (M.affScalarMulLimbs4_spec hp s).2

theorem affIsOnCurve_scalarMul {p : A} (hp : M.affIsOnCurve p = true) (s : S) :
    M.jacIsOnCurve (M.affScalarMul p s) = true := by
  rw [M.affScalarMul_eq]; exact M.affIsOnCurve_scalarMulLimbs4 hp (M.sToLimbs4 s)

theorem affToWeierstrass_scalarMul {p : A} (hp : M.affIsOnCurve p = true) (s : S) :
    M.jacToWeierstrass (M.affScalarMul p s) (M.affIsOnCurve_scalarMul hp s) =
      FieldModel.toNat s • M.affToWeierstrass p hp := by
  have heq := M.affScalarMul_eq p s
  have hcongr :
      M.jacToWeierstrass (M.affScalarMul p s) (M.affIsOnCurve_scalarMul hp s) =
        M.jacToWeierstrass (M.affScalarMulLimbs4 p (M.sToLimbs4 s))
          (M.affIsOnCurve_scalarMulLimbs4 hp (M.sToLimbs4 s)) := by
    simp only [heq]
  rw [hcongr, M.affToWeierstrass_scalarMulLimbs4 hp (M.sToLimbs4 s), M.sToLimbs4_toNat]

theorem affIsOnCurve_scalarMulNat {p : A} (hp : M.affIsOnCurve p = true) (n : ℕ) :
    M.jacIsOnCurve (M.affScalarMulNat p n) = true := by
  rw [M.affScalarMulNat_eq]; exact M.affIsOnCurve_scalarMul hp (M.sOfNat n)

theorem affToWeierstrass_scalarMulNat {p : A} (hp : M.affIsOnCurve p = true) (n : ℕ) :
    M.jacToWeierstrass (M.affScalarMulNat p n) (M.affIsOnCurve_scalarMulNat hp n) =
      (n % FieldModel.modulus S) • M.affToWeierstrass p hp := by
  have heq := M.affScalarMulNat_eq p n
  have hcongr :
      M.jacToWeierstrass (M.affScalarMulNat p n) (M.affIsOnCurve_scalarMulNat hp n) =
        M.jacToWeierstrass (M.affScalarMul p (M.sOfNat n))
          (M.affIsOnCurve_scalarMul hp (M.sOfNat n)) := by
    simp only [heq]
  rw [hcongr, M.affToWeierstrass_scalarMul hp (M.sOfNat n), M.sToNat_ofNat]

/-! ### Montgomery batch inversion theorems -/

private theorem batchToAffine_spec (pts : Array J) :
    ∃ (hsz : (M.batchToAffine pts).size = pts.size),
      ∀ (i : Nat) (hi : i < pts.size),
        (M.batchToAffine pts)[i]'(hsz ▸ hi) = M.jacToAffine pts[i] := by
  let _ : Inhabited F := ⟨0⟩
  rw [M.batchToAffine_eq]
  exact batchToAffineLoop_spec (F := F) (J := J) (A := A)
    M.jacIsInf M.jacZ
    (fun p h => by rw [Bool.eq_false_iff, ne_eq, M.jacIsInf_iff] at h; exact h)
    M.affInf (fun p zInv => M.affMk (M.jacX p * M.bridge.sqr zInv)
      (M.jacY p * (M.bridge.sqr zInv * zInv)) false)
    M.jacToAffine (fun p => by rw [M.jacToAffine_eq]; simp only [M.bridge.sqr_eq_mul]) pts

theorem batchToAffine_size (pts : Array J) : (M.batchToAffine pts).size = pts.size :=
  (M.batchToAffine_spec pts).1

theorem batchToAffine_getElem (pts : Array J) (i : Nat) (hi : i < pts.size) :
    (M.batchToAffine pts)[i]'(M.batchToAffine_size pts ▸ hi) = M.jacToAffine pts[i] :=
  (M.batchToAffine_spec pts).2 i hi

theorem batchToAffine_eq_map (pts : Array J) :
    M.batchToAffine pts = pts.map M.jacToAffine := by
  apply Array.ext
  · simp [M.batchToAffine_size]
  · intro i hi1 hi2
    rw [Array.getElem_map]
    exact M.batchToAffine_getElem pts i (by simpa [M.batchToAffine_size] using hi1)

theorem batchToAffine_isOnCurve (pts : Array J) (i : Nat) (hi : i < pts.size)
    (hp : M.jacIsOnCurve pts[i] = true) :
    M.affIsOnCurve ((M.batchToAffine pts)[i]'(M.batchToAffine_size pts ▸ hi)) = true := by
  rw [M.batchToAffine_getElem pts i hi]
  exact M.jacIsOnCurve_toAffine hp

theorem batchToAffine_toWeierstrass (pts : Array J) (i : Nat) (hi : i < pts.size)
    (hp : M.jacIsOnCurve pts[i] = true) :
    M.affToWeierstrass ((M.batchToAffine pts)[i]'(M.batchToAffine_size pts ▸ hi))
      (M.batchToAffine_isOnCurve pts i hi hp) = M.jacToWeierstrass pts[i] hp := by
  have heq := M.batchToAffine_getElem pts i hi
  simp only [heq]
  rfl

end FlatCurveModel

/-! ## Proof-side `FlatXYZZModel` (16-`UInt64` `FlatXYZZ` extension of `FlatCurveModel`) -/

/-- Proof-side abstraction of flat 16-`UInt64` `FlatXYZZ` bucket coordinates extending
`FlatCurveModel`, proving all `FlatXYZZ` group-law theorems once for both `Pallas` and `Vesta`. -/
structure FlatXYZZModel (F S A J X : Type)
    [FieldModel F] [BEq F] [LawfulBEq F]
    [FieldModel S] [BEq S] [LawfulBEq S]
    [Inhabited A] [Inhabited J]
    extends FlatCurveModel F S A J where
  xyzzOfFp : F → F → F → F → X
  xyzzInf : X
  xyzzInf_eq : xyzzInf = xyzzOfFp 0 0 0 0
  xyzzIsInf : X → Bool
  xyzzIsInf_ofFp_iff : ∀ X1 Y1 ZZ1 ZZZ1, xyzzIsInf (xyzzOfFp X1 Y1 ZZ1 ZZZ1) = true ↔ ZZ1 = 0
  xyzzDouble : X → X
  xyzzDouble_ofFp : ∀ X1 Y1 ZZ1 ZZZ1,
    let r := Lurk.xyzzDouble X1 Y1 ZZ1 ZZZ1
    xyzzDouble (xyzzOfFp X1 Y1 ZZ1 ZZZ1) = xyzzOfFp r.1 r.2.1 r.2.2.1 r.2.2.2
  xyzzAddMixedRaw : X → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → UInt64 → UInt64 → UInt64 → Bool → X
  xyzzAddMixed_ofFp : ∀ (X1 Y1 ZZ1 ZZZ1 qx qy : F) (isNeg : Bool),
    let r := Lurk.xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg
    xyzzAddMixedRaw (xyzzOfFp X1 Y1 ZZ1 ZZZ1)
      (bridge.val qx).l0 (bridge.val qx).l1 (bridge.val qx).l2 (bridge.val qx).l3
      (bridge.val qy).l0 (bridge.val qy).l1 (bridge.val qy).l2 (bridge.val qy).l3 isNeg =
    xyzzOfFp r.1 r.2.1 r.2.2.1 r.2.2.2
  xyzzAdd : X → X → X
  xyzzAdd_ofFp : ∀ X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2,
    let r := Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2
    xyzzAdd (xyzzOfFp X1 Y1 ZZ1 ZZZ1) (xyzzOfFp X2 Y2 ZZ2 ZZZ2) =
      xyzzOfFp r.1 r.2.1 r.2.2.1 r.2.2.2
  xyzzToJacobian : X → J
  xyzzToJacobian_ofFp : ∀ X1 Y1 ZZ1 ZZZ1,
    let r := xyzzToJac X1 Y1 ZZ1 ZZZ1
    xyzzToJacobian (xyzzOfFp X1 Y1 ZZ1 ZZZ1) = jacMkFp r.1 r.2.1 r.2.2
  xyzzToJacobian_of_isInf : ∀ p : X, xyzzIsInf p = true → xyzzToJacobian p = jacInf

namespace FlatXYZZModel

variable {F S A J X : Type}
  [FieldModel F] [BEq F] [LawfulBEq F]
  [FieldModel S] [BEq S] [LawfulBEq S]
  [Inhabited A] [Inhabited J]
  (M : FlatXYZZModel F S A J X)

def xyzzValidP (p : X) : Prop :=
  ∃ X1 Y1 ZZ1 ZZZ1 : F, p = M.xyzzOfFp X1 Y1 ZZ1 ZZZ1 ∧ xyzzValid M.b X1 Y1 ZZ1 ZZZ1

theorem valid_inf : M.xyzzValidP M.xyzzInf :=
  ⟨0, 0, 0, 0, M.xyzzInf_eq, xyzzValid_inf M.b⟩

theorem isOnCurve_toJacobian {p : X} (hp : M.xyzzValidP p) :
    M.jacIsOnCurve (M.xyzzToJacobian p) = true := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval⟩
  rw [M.xyzzToJacobian_ofFp, M.jacIsOnCurve_iff, M.jacMkFp_x, M.jacMkFp_y, M.jacMkFp_z]
  exact (xyzzToJac_spec X1 Y1 ZZ1 ZZZ1 hval).2

def xyzzToWeierstrass (p : X) (hp : M.xyzzValidP p) :
    (shortWeierstrass M.b).toAffine.Point :=
  M.jacToWeierstrass (M.xyzzToJacobian p) (M.isOnCurve_toJacobian hp)

private theorem toWeierstrass_ofFp_eq (X1 Y1 ZZ1 ZZZ1 : F) (hval : xyzzValid M.b X1 Y1 ZZ1 ZZZ1) :
    M.xyzzToWeierstrass (M.xyzzOfFp X1 Y1 ZZ1 ZZZ1) ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval⟩ =
      toWeierstrassPoint M.three_lt M.b_ne_zero (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) hval.2 := by
  unfold xyzzToWeierstrass FlatCurveModel.jacToWeierstrass FlatCurveModel.affToWeierstrass
  have hcp : M.affToCurvePoint (M.jacToAffine (M.xyzzToJacobian (M.xyzzOfFp X1 Y1 ZZ1 ZZZ1))) =
      xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1 := by
    rw [M.jacToCurvePoint_toAffine, M.xyzzToJacobian_ofFp, M.jacMkFp_x, M.jacMkFp_y, M.jacMkFp_z]
    exact (xyzzToJac_spec X1 Y1 ZZ1 ZZZ1 hval).1
  simp only [hcp]

theorem toWeierstrass_inf : M.xyzzToWeierstrass M.xyzzInf M.valid_inf = 0 := by
  unfold xyzzToWeierstrass
  have hinf : M.xyzzIsInf M.xyzzInf = true := by
    rw [M.xyzzInf_eq, M.xyzzIsInf_ofFp_iff]
  have h : M.xyzzToJacobian M.xyzzInf = M.jacInf := M.xyzzToJacobian_of_isInf _ hinf
  simp only [h, M.jacToWeierstrass_inf]

theorem toWeierstrass_eq_zero_of_isInf {p : X} (hp : M.xyzzValidP p) (hinf : M.xyzzIsInf p = true) :
    M.xyzzToWeierstrass p hp = 0 := by
  unfold xyzzToWeierstrass
  have h : M.xyzzToJacobian p = M.jacInf := M.xyzzToJacobian_of_isInf p hinf
  simp only [h, M.jacToWeierstrass_inf]

theorem valid_double {p : X} (hp : M.xyzzValidP p) : M.xyzzValidP (M.xyzzDouble p) := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval⟩
  rw [M.xyzzDouble_ofFp]
  exact ⟨_, _, _, _, rfl, (xyzzDouble_spec M.three_lt X1 Y1 ZZ1 ZZZ1 hval).1⟩

theorem toWeierstrass_double {p : X} (hp : M.xyzzValidP p) :
    M.xyzzToWeierstrass (M.xyzzDouble p) (M.valid_double hp) =
      M.xyzzToWeierstrass p hp + M.xyzzToWeierstrass p hp := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval⟩
  have hspec := xyzzDouble_spec M.three_lt X1 Y1 ZZ1 ZZZ1 hval
  have h1 := M.xyzzDouble_ofFp X1 Y1 ZZ1 ZZZ1
  have h2 : M.xyzzToWeierstrass
      (M.xyzzOfFp (Lurk.xyzzDouble X1 Y1 ZZ1 ZZZ1).1 (Lurk.xyzzDouble X1 Y1 ZZ1 ZZZ1).2.1
        (Lurk.xyzzDouble X1 Y1 ZZ1 ZZZ1).2.2.1 (Lurk.xyzzDouble X1 Y1 ZZ1 ZZZ1).2.2.2)
      ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint M.three_lt M.b_ne_zero (pointDouble (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1))
        (onCurve_pointDouble hval.2) := by
    rw [M.toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    simp only [hspec.2]
  simp only [h1, h2, M.toWeierstrass_ofFp_eq X1 Y1 ZZ1 ZZZ1 hval]
  exact toWeierstrassPoint_double M.three_lt M.b_ne_zero _ hval.2

theorem valid_addMixed {p : X} (hp : M.xyzzValidP p) {q : A}
    (hq : M.affIsOnCurve q = true) (hqf : M.affIsInf q = false) (isNeg : Bool) :
    M.xyzzValidP (M.xyzzAddMixedRaw p
      (M.bridge.val (M.affX q)).l0 (M.bridge.val (M.affX q)).l1
      (M.bridge.val (M.affX q)).l2 (M.bridge.val (M.affX q)).l3
      (M.bridge.val (M.affY q)).l0 (M.bridge.val (M.affY q)).l1
      (M.bridge.val (M.affY q)).l2 (M.bridge.val (M.affY q)).l3 isNeg) := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval⟩
  rw [M.xyzzAddMixed_ofFp]
  have hqEq : M.affY q * M.affY q = M.affX q * M.affX q * M.affX q + M.b :=
    ((M.affIsOnCurve_iff q).mp hq).2 hqf
  exact ⟨_, _, _, _, rfl,
    (xyzzAddMixed_spec M.three_lt X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) isNeg hval hqEq).1⟩

theorem toWeierstrass_addMixed {p : X} (hp : M.xyzzValidP p) {q : A}
    (hq : M.affIsOnCurve q = true) (hqf : M.affIsInf q = false) (isNeg : Bool) :
    M.xyzzToWeierstrass (M.xyzzAddMixedRaw p
      (M.bridge.val (M.affX q)).l0 (M.bridge.val (M.affX q)).l1
      (M.bridge.val (M.affX q)).l2 (M.bridge.val (M.affX q)).l3
      (M.bridge.val (M.affY q)).l0 (M.bridge.val (M.affY q)).l1
      (M.bridge.val (M.affY q)).l2 (M.bridge.val (M.affY q)).l3 isNeg)
      (M.valid_addMixed hp hq hqf isNeg) =
    M.xyzzToWeierstrass p hp + (if isNeg then -(M.affToWeierstrass q hq) else M.affToWeierstrass q hq) := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval⟩
  have hqEq : M.affY q * M.affY q = M.affX q * M.affX q * M.affX q + M.b :=
    ((M.affIsOnCurve_iff q).mp hq).2 hqf
  have hspec := xyzzAddMixed_spec M.three_lt X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) isNeg hval hqEq
  have h1 := M.xyzzAddMixed_ofFp X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) isNeg
  have hqcp : M.affToCurvePoint q = ⟨M.affX q, M.affY q, 0⟩ := by
    rw [M.affToCurvePoint_eq]; simp [hqf]
  have hqOn : onCurve M.b (⟨M.affX q, M.affY q, 0⟩ : CurvePoint F) := by
    rw [← hqcp]; exact M.onCurve_toCurvePoint hq
  have h2 : M.xyzzToWeierstrass
      (M.xyzzOfFp (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) isNeg).1
        (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) isNeg).2.1
        (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) isNeg).2.2.1
        (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) isNeg).2.2.2)
      ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint M.three_lt M.b_ne_zero (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) hval.2 +
        (if isNeg then -(toWeierstrassPoint M.three_lt M.b_ne_zero ⟨M.affX q, M.affY q, 0⟩ hqOn)
         else toWeierstrassPoint M.three_lt M.b_ne_zero ⟨M.affX q, M.affY q, 0⟩ hqOn) := by
    rw [M.toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    cases isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hspec ⊢
      have hcongr :
          toWeierstrassPoint M.three_lt M.b_ne_zero
            (xyzzToCurvePoint
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) false).1
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) false).2.1
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) false).2.2.1
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) false).2.2.2) hspec.1.2 =
          toWeierstrassPoint M.three_lt M.b_ne_zero
            (pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) ⟨M.affX q, M.affY q, 0⟩)
            (onCurve_pointAdd hval.2 hqOn) := by
        simp only [hspec.2]
      rw [hcongr, toWeierstrassPoint_add]
    · simp only [↓reduceIte] at hspec ⊢
      have hqNegOn : onCurve M.b (pointNeg (⟨M.affX q, M.affY q, 0⟩ : CurvePoint F)) :=
        onCurve_pointNeg hqOn
      have hcongr :
          toWeierstrassPoint M.three_lt M.b_ne_zero
            (xyzzToCurvePoint
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) true).1
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) true).2.1
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) true).2.2.1
              (xyzzAddMixed X1 Y1 ZZ1 ZZZ1 (M.affX q) (M.affY q) true).2.2.2) hspec.1.2 =
          toWeierstrassPoint M.three_lt M.b_ne_zero
            (pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (pointNeg ⟨M.affX q, M.affY q, 0⟩))
            (onCurve_pointAdd hval.2 hqNegOn) := by
        simp only [hspec.2]
      rw [hcongr, toWeierstrassPoint_add M.three_lt M.b_ne_zero hval.2 hqNegOn,
        toWeierstrassPoint_neg]
  have hqw : M.affToWeierstrass q hq =
      toWeierstrassPoint M.three_lt M.b_ne_zero ⟨M.affX q, M.affY q, 0⟩ hqOn := by
    unfold FlatCurveModel.affToWeierstrass; simp only [hqcp]
  simp only [h1, h2, M.toWeierstrass_ofFp_eq X1 Y1 ZZ1 ZZZ1 hval, hqw]

theorem valid_add {p q : X} (hp : M.xyzzValidP p) (hq : M.xyzzValidP q) :
    M.xyzzValidP (M.xyzzAdd p q) := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval1⟩
  rcases hq with ⟨X2, Y2, ZZ2, ZZZ2, rfl, hval2⟩
  rw [M.xyzzAdd_ofFp]
  exact ⟨_, _, _, _, rfl,
    (xyzzAdd_spec M.three_lt X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 hval1 hval2).1⟩

theorem toWeierstrass_add {p q : X} (hp : M.xyzzValidP p) (hq : M.xyzzValidP q) :
    M.xyzzToWeierstrass (M.xyzzAdd p q) (M.valid_add hp hq) =
      M.xyzzToWeierstrass p hp + M.xyzzToWeierstrass q hq := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval1⟩
  rcases hq with ⟨X2, Y2, ZZ2, ZZZ2, rfl, hval2⟩
  have hspec := xyzzAdd_spec M.three_lt X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 hval1 hval2
  have h1 := M.xyzzAdd_ofFp X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2
  have h2 : M.xyzzToWeierstrass
      (M.xyzzOfFp (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).1
        (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.1
        (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.1
        (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.2)
      ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint M.three_lt M.b_ne_zero (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) hval1.2 +
      toWeierstrassPoint M.three_lt M.b_ne_zero (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2) hval2.2 := by
    rw [M.toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    have hcongr :
        toWeierstrassPoint M.three_lt M.b_ne_zero
          (xyzzToCurvePoint
            (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).1
            (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.1
            (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.1
            (Lurk.xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.2) hspec.1.2 =
        toWeierstrassPoint M.three_lt M.b_ne_zero
          (pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2))
          (onCurve_pointAdd hval1.2 hval2.2) := by
      simp only [hspec.2]
    rw [hcongr, toWeierstrassPoint_add]
  simp only [h1, h2, M.toWeierstrass_ofFp_eq X1 Y1 ZZ1 ZZZ1 hval1,
    M.toWeierstrass_ofFp_eq X2 Y2 ZZ2 ZZZ2 hval2]

end FlatXYZZModel

end Lurk
