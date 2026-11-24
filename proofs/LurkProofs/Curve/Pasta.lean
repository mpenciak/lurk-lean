module

public import Lurk.Curve.Pasta
public import LurkProofs.PastaField
public import LurkProofs.Gadgets.CurveGroup

/-!
# Formal equivalence of native Pasta elliptic curve operations (`Pallas` and `Vesta`)

Proves that every native curve operation in `Lurk/Curve/Pasta.lean` — affine representation,
`CurvePoint` / `CurvePoint (Fp _)` conversions, Jacobian `a = 0` doubling (`dbl-2009-l`),
mixed Jacobian + Affine addition (`madd-2007-bl`), Jacobian + Jacobian addition (`add-2007-bl`),
negation, subtraction, projective equality, Montgomery `batchToAffine`, and MSB-to-LSB scalar
multiplication (`scalarMulLimbs4`, `scalarMul`, `scalarMulNat` on both `Jacobian` and `Affine`) —
preserves curve membership and agrees with our verified `CurvePoint` operations and Mathlib's
`WeierstrassCurve.Affine.Point` abelian group law (`proofs/LurkProofs/Gadgets/CurveGroup.lean`).

All algebraic identities are proved once polymorphically over any `[FieldModel F]` with
`3 < FieldModel.modulus F` and `b ≠ 0`, then instantiated cleanly for both `Pallas`
(`F = PallasFp`, `b = 5`) and `Vesta` (`F = VestaFp`, `b = 5`).
-/

@[expose] public section

namespace Lurk

/-! ## Field & limb bridge helpers -/

private theorem uint64_or_eq_zero_iff (x y : UInt64) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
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

@[simp] theorem PallasFp.zero_eq : PallasFp.zero = 0 := rfl
@[simp] theorem PallasFp.one_eq : PallasFp.one = 1 := rfl
@[simp] theorem PallasFp.neg_eq (a : PallasFp) : PallasFp.neg a = -a := rfl

theorem PallasFp.sqr_eq_mul (a : PallasFp) : a.sqr = a * a :=
  PallasFp.toZMod_injective (by rw [PallasFp.toZMod_sqr, PallasFp.toZMod_mul, sq])

theorem PallasFp.double_eq_add (a : PallasFp) : a.double = a + a := rfl

theorem PallasFp.limbs4IsZero_val_iff (a : PallasFp) : limbs4IsZero a.val = true ↔ a = 0 := by
  rw [limbs4IsZero_eq_true_iff]
  constructor
  · intro h; exact PallasFp.ext h
  · intro h; rw [h]; rfl

theorem PallasFp.ofFp_eq_ofNat (x : Fp Pasta.p) : PallasFp.ofFp x = PallasFp.ofNat x.val := by
  apply PallasFp.ext
  unfold PallasFp.ofFp PallasFp.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt x.isLt]

theorem PallasFp.ofFp_toFp (x : PallasFp) : PallasFp.ofFp x.toFp = x := by
  rw [PallasFp.ofFp_eq_ofNat]
  exact PallasFp.cast_toNat x

theorem PallasFp.toFp_ofFp (x : Fp Pasta.p) : (PallasFp.ofFp x).toFp = x := by
  rw [PallasFp.ofFp_eq_ofNat]
  apply Fp.ext
  unfold PallasFp.toFp
  dsimp only
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt x.isLt]

theorem PallasFp.toFp_zero : (0 : PallasFp).toFp = (0 : Fp Pasta.p) := by
  apply Fp.ext
  exact FieldModel.toNat_zero (F := PallasFp)

theorem PallasFp.toFp_add (a b : PallasFp) : (a + b).toFp = a.toFp + b.toFp := by
  apply Fp.ext
  exact FieldModel.toNat_add a b

theorem PallasFp.toFp_mul (a b : PallasFp) : (a * b).toFp = a.toFp * b.toFp := by
  apply Fp.ext
  exact FieldModel.toNat_mul a b

theorem PallasFp.toFp_ofNat (n : ℕ) : (PallasFp.ofNat n).toFp = (n : Fp Pasta.p) := by
  apply Fp.ext
  exact PallasFp.toNat_natCast n

theorem PallasFp.toFp_injective : Function.Injective PallasFp.toFp := by
  intro a b h
  have h' : a.toNat = b.toNat := congrArg Fp.val h
  exact FieldModel.toNat_injective h'

@[simp] theorem VestaFp.zero_eq : VestaFp.zero = 0 := rfl
@[simp] theorem VestaFp.one_eq : VestaFp.one = 1 := rfl
@[simp] theorem VestaFp.neg_eq (a : VestaFp) : VestaFp.neg a = -a := rfl

theorem VestaFp.sqr_eq_mul (a : VestaFp) : a.sqr = a * a :=
  VestaFp.toZMod_injective (by rw [VestaFp.toZMod_sqr, VestaFp.toZMod_mul, sq])

theorem VestaFp.double_eq_add (a : VestaFp) : a.double = a + a := rfl

theorem VestaFp.limbs4IsZero_val_iff (a : VestaFp) : limbs4IsZero a.val = true ↔ a = 0 := by
  rw [limbs4IsZero_eq_true_iff]
  constructor
  · intro h; exact VestaFp.ext h
  · intro h; rw [h]; rfl

theorem VestaFp.ofFp_eq_ofNat (x : Fp Pasta.q) : VestaFp.ofFp x = VestaFp.ofNat x.val := by
  apply VestaFp.ext
  unfold VestaFp.ofFp VestaFp.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt x.isLt]

theorem VestaFp.ofFp_toFp (x : VestaFp) : VestaFp.ofFp x.toFp = x := by
  rw [VestaFp.ofFp_eq_ofNat]
  exact VestaFp.cast_toNat x

theorem VestaFp.toFp_ofFp (x : Fp Pasta.q) : (VestaFp.ofFp x).toFp = x := by
  rw [VestaFp.ofFp_eq_ofNat]
  apply Fp.ext
  unfold VestaFp.toFp
  dsimp only
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt x.isLt]

theorem VestaFp.toFp_zero : (0 : VestaFp).toFp = (0 : Fp Pasta.q) := by
  apply Fp.ext
  exact FieldModel.toNat_zero (F := VestaFp)

theorem VestaFp.toFp_add (a b : VestaFp) : (a + b).toFp = a.toFp + b.toFp := by
  apply Fp.ext
  exact FieldModel.toNat_add a b

theorem VestaFp.toFp_mul (a b : VestaFp) : (a * b).toFp = a.toFp * b.toFp := by
  apply Fp.ext
  exact FieldModel.toNat_mul a b

theorem VestaFp.toFp_ofNat (n : ℕ) : (VestaFp.ofNat n).toFp = (n : Fp Pasta.q) := by
  apply Fp.ext
  exact VestaFp.toNat_natCast n

theorem VestaFp.toFp_injective : Function.Injective VestaFp.toFp := by
  intro a b h
  have h' : a.toNat = b.toNat := congrArg Fp.val h
  exact FieldModel.toNat_injective h'

theorem Pasta.three_lt_p : 3 < FieldModel.modulus PallasFp := by decide
theorem Pasta.three_lt_q : 3 < FieldModel.modulus VestaFp := by decide

theorem Pallas.b_eq_five : Pallas.b = (5 : PallasFp) := rfl
theorem Pallas.b_ne_zero : Pallas.b ≠ 0 := by
  rw [Pallas.b_eq_five]
  simpa using FieldModel.natCast_ne_zero_of_lt (F := PallasFp) (n := 5) (by decide) (by decide)

theorem Vesta.b_eq_five : Vesta.b = (5 : VestaFp) := rfl
theorem Vesta.b_ne_zero : Vesta.b ≠ 0 := by
  rw [Vesta.b_eq_five]
  simpa using FieldModel.natCast_ne_zero_of_lt (F := VestaFp) (n := 5) (by decide) (by decide)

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
              = (X1 * (Z1⁻¹ * Z1⁻¹)) * (Z1 * Z1) * (Z2 * Z2) := by
                  field_simp [hZ1]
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
    · have h2Y : Y + Y ≠ 0 := by
        rw [← two_mul]
        exact mul_ne_zero h2ne hY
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
      · field_simp [h2ne, hY, hZ]
        ring
      · field_simp [h2ne, hY, hZ]
        ring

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
  · -- qIsInf = false
    simp only [jacAddMixed, Bool.false_eq_true, ↓reduceIte]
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
            intro hsub
            apply hr0
            rw [hr_eq, hsub, mul_zero, zero_mul]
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
          intro hEq
          apply hh0
          have hEq' : x1 = x2 := hEq
          rw [hh_eq, hEq', sub_self, zero_mul]
        have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxNe)
        have hz3_eq : (Z1 + h) * (Z1 + h) - z1z1 - h * h = 2 * Z1 * h := by
          simp only [z1z1]; ring
        have hz3 : (Z1 + h) * (Z1 + h) - z1z1 - h * h ≠ 0 := by
          rw [hz3_eq]
          exact mul_ne_zero (mul_ne_zero h2ne hZ1) hh0
        simp only [jacToCurvePoint, hZ1, hz3, ↓reduceIte, pointAdd, ne_eq, not_true_eq_false,
          hxNe, CurvePoint.mk.injEq, and_true]
        have hdx_eq : x2 - X1 * (Z1⁻¹ * Z1⁻¹) = h * (Z1⁻¹ * Z1⁻¹) := by
          simp only [h, u2, z1z1]; field_simp [hZ1]
        have hdy_eq : y2 - Y1 * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) = (s2 - Y1) * (Z1⁻¹ * Z1⁻¹ * Z1⁻¹) := by
          simp only [s2, z1z1]; field_simp [hZ1]
        rw [hz3_eq, hdx_eq, hdy_eq]
        constructor
        · simp only [r]
          field_simp [h2ne, hZ1, hh0]
          simp only [h, u2, z1z1]; ring
        · simp only [r]
          field_simp [h2ne, hZ1, hh0]
          simp only [h, u2, z1z1]; ring
  · -- qIsInf = true
    simp only [jacAddMixed, ↓reduceIte]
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
            intro hsub
            apply hr0
            rw [hr_eq, hsub, mul_zero, zero_mul, zero_mul]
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
          intro hEq
          apply hh0
          have hEq' : x1 = x2 := hEq
          rw [hh_eq, hEq', sub_self, zero_mul, zero_mul]
        have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxNe)
        have hz3_eq : ((Z1 + Z2) * (Z1 + Z2) - z1z1 - z2z2) * h = 2 * Z1 * Z2 * h := by
          simp only [z1z1, z2z2]; ring
        have hz3 : ((Z1 + Z2) * (Z1 + Z2) - z1z1 - z2z2) * h ≠ 0 := by
          rw [hz3_eq]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne hZ1) hZ2) hh0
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
        · simp only [r]
          field_simp [h2ne, hZ1, hZ2, hh0]
          simp only [h, u1, u2, z1z1, z2z2]; ring
        · simp only [r]
          field_simp [h2ne, hZ1, hZ2, hh0]
          simp only [h, u1, u2, z1z1, z2z2]; ring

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

/-! ## Generic `forIn` loop theorems for scalar multiplication and Montgomery batch inversion -/

section GenericLoops

private theorem forIn_list_yield {α β : Type} (xs : List β) (init : α) (f : β → α → α) :
    (forIn (m := Id) xs init fun x acc => pure (ForInStep.yield (f x acc))) =
      xs.foldl (fun acc x => f x acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih (f x init)

private theorem forIn_range_yield {α : Type} (n : Nat) (init : α) (f : Nat → α → α) :
    (forIn (m := Id) [:n] init fun i acc => pure (ForInStep.yield (f i acc))) =
      (List.range n).foldl (fun acc i => f i acc) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_list_yield]
  have hr : List.range' 0 [:n].size = List.range n := by
    simp [Std.Legacy.Range.size, List.range_eq_range']
  rw [hr]

private theorem foldl_range_inv {α : Type} (n : Nat) (init : α) (f : Nat → α → α)
    (P : Nat → α → Prop) (h0 : P 0 init)
    (hstep : ∀ i acc, i < n → P i acc → P (i + 1) (f i acc)) :
    P n ((List.range n).foldl (fun acc i => f i acc) init) := by
  have hgen : ∀ k (hk : k ≤ n), P k ((List.range k).foldl (fun acc i => f i acc) init) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep k _ hk (ih (Nat.le_of_succ_le hk))
  exact hgen n (Nat.le_refl n)

/-- Generic invariant for a 64-bit MSB-to-LSB double-and-add word loop. -/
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
  let step : Nat → J → J := fun i acc =>
    let acc' := dbl acc
    if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then stepAdd acc' else acc'
  have hloop :
      (Id.run do
        let mut acc := acc0
        for i in [:64] do
          acc := dbl acc
          if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
            acc := stepAdd acc
        return acc) = (List.range 64).foldl (fun acc i => step i acc) acc0 := by
    have hfun :
        (fun (i : Nat) (acc : J) =>
          let acc := dbl acc
          if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
            let acc := stepAdd acc
            (pure (ForInStep.yield acc) : Id (ForInStep J))
          else
            pure (ForInStep.yield acc)) =
        (fun i acc => (pure (ForInStep.yield (step i acc)) : Id (ForInStep J))) := by
      funext i acc
      dsimp only [step]
      split_ifs <;> rfl
    have heq :
        (Id.run do
          let mut acc := acc0
          for i in [:64] do
            acc := dbl acc
            if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
              acc := stepAdd acc
          return acc) =
        (forIn (m := Id) [:64] acc0 fun i acc => pure (ForInStep.yield (step i acc))) := by
      change (forIn (m := Id) [:64] acc0 fun i acc =>
        let acc := dbl acc
        if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
          let acc := stepAdd acc
          pure (ForInStep.yield acc)
        else
          pure (ForInStep.yield acc)) = _
      rw [hfun]
    rw [heq]
    exact forIn_range_yield 64 acc0 step
  dsimp only
  rw [hloop]
  have hinv := foldl_range_inv 64 acc0 step
    (fun k acc => ∃ h : inv acc,
      toG acc h = (2 ^ k) • toG acc0 hacc0 + (limb.toNat / 2 ^ (64 - k)) • P)
    (by
      refine ⟨hacc0, ?_⟩
      have hlt : limb.toNat < 2 ^ 64 := limb.toNat_lt_size
      rw [pow_zero, one_nsmul, Nat.sub_zero, Nat.div_eq_of_lt hlt, zero_nsmul, add_zero])
    (by
      intro i acc hi ⟨hacc, hval⟩
      have hd_inv : inv (dbl acc) := hdbl_inv acc hacc
      have hd_val : toG (dbl acc) hd_inv =
          (2 ^ (i + 1)) • toG acc0 hacc0 + (2 * (limb.toNat / 2 ^ (64 - i))) • P := by
        rw [hdbl_val acc hacc, hval]
        rw [← two_nsmul, nsmul_add, ← mul_nsmul', ← mul_nsmul', ← Nat.pow_succ']
      have hshift_mod : (63 - i).toUInt64.toNat % 64 = 63 - i := by
        have h1 : (63 - i).toUInt64.toNat = (63 - i) % 2 ^ 64 := UInt64.toNat_ofNat' (n := 63 - i)
        rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hbit_nat : ((limb >>> (63 - i).toUInt64) &&& 1).toNat =
          (limb.toNat / 2 ^ (63 - i)) % 2 := by
        rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hshift_mod,
          show (1 : UInt64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have hdiv_step : limb.toNat / 2 ^ (64 - (i + 1)) =
          2 * (limb.toNat / 2 ^ (64 - i)) + (limb.toNat / 2 ^ (63 - i)) % 2 := by
        have h1 : 64 - (i + 1) = 63 - i := by omega
        have h2 : 64 - i = (63 - i) + 1 := by omega
        rw [h1, h2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have hdm := Nat.div_add_mod (limb.toNat / 2 ^ (63 - i)) 2
        omega
      dsimp only [step]
      by_cases hbit : (((limb >>> (63 - i).toUInt64) &&& 1) != 0) = true
      · simp only [hbit, ↓reduceIte]
        have hbit1 : (limb.toNat / 2 ^ (63 - i)) % 2 = 1 := by
          have hne : (limb >>> (63 - i).toUInt64) &&& 1 ≠ 0 := by
            simpa [bne_iff_ne] using hbit
          have hne' : ((limb >>> (63 - i).toUInt64) &&& 1).toNat ≠ 0 :=
            fun hz => hne (UInt64.toNat_inj.mp hz)
          rw [hbit_nat] at hne'
          omega
        refine ⟨hadd_inv (dbl acc) hd_inv, ?_⟩
        rw [hadd_val (dbl acc) hd_inv, hd_val, hdiv_step, hbit1, add_nsmul, one_nsmul, add_assoc]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        have hbit0 : (limb.toNat / 2 ^ (63 - i)) % 2 = 0 := by
          have heq : (limb >>> (63 - i).toUInt64) &&& 1 = 0 := by
            by_contra hne
            exact hbit (bne_iff_ne.mpr hne)
          have heq' : ((limb >>> (63 - i).toUInt64) &&& 1).toNat = 0 := by rw [heq]; rfl
          rwa [hbit_nat] at heq'
        refine ⟨hd_inv, ?_⟩
        rw [hd_val, hdiv_step, hbit0]
        simp only [Nat.add_zero])
  simpa using hinv

/-- Generic invariant for a 4-limb MSB-to-LSB `Limbs4` double-and-add scalar multiplication. -/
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
  let wordStep : J → UInt64 → J := fun acc0 limb =>
    Id.run do
      let mut acc := acc0
      for i in [:64] do
        acc := dbl acc
        if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
          acc := stepAdd acc
      return acc
  have houter :
      (Id.run do
        let mut acc := infJ
        let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
        for limb in limbs do
          for i in [:64] do
            acc := dbl acc
            if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
              acc := stepAdd acc
        return acc) =
      wordStep (wordStep (wordStep (wordStep infJ s.l3) s.l2) s.l1) s.l0 := by
    change (forIn (m := Id) (#[s.l3, s.l2, s.l1, s.l0] : Array UInt64) infJ
      fun limb acc => pure (ForInStep.yield (wordStep acc limb))) = _
    rw [← Array.forIn_toList, forIn_list_yield]
    rfl
  dsimp only
  rw [houter]
  obtain ⟨h3, hv3⟩ := wordScalarMulLoop_spec inv toG dbl stepAdd P hdbl_inv hdbl_val
    hadd_inv hadd_val s.l3 infJ hinf_inv
  obtain ⟨h2, hv2⟩ := wordScalarMulLoop_spec inv toG dbl stepAdd P hdbl_inv hdbl_val
    hadd_inv hadd_val s.l2 _ h3
  obtain ⟨h1, hv1⟩ := wordScalarMulLoop_spec inv toG dbl stepAdd P hdbl_inv hdbl_val
    hadd_inv hadd_val s.l1 _ h2
  obtain ⟨h0, hv0⟩ := wordScalarMulLoop_spec inv toG dbl stepAdd P hdbl_inv hdbl_val
    hadd_inv hadd_val s.l0 _ h1
  refine ⟨h0, ?_⟩
  rw [hv0, hv1, hv2, hv3, hinf_val, smul_zero, zero_add]
  simp only [← mul_nsmul', ← add_nsmul]
  congr 1
  unfold Limbs4.toNat
  ring

/-- Generic correctness proof for Montgomery batch inversion (`batchToAffine`). -/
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
  set res : Array A := Id.run do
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
  set n := pts.size
  by_cases hn : n = 0
  · have hzero : res = #[] := by
      have hn' : pts.size = 0 := hn
      simp [res, hn']
    rw [hzero]
    exact ⟨hn.symm, fun i hi => by omega⟩
  · have hnb : (pts.size == 0) = false := beq_false_of_ne hn
    let zFac : Nat → F := fun i =>
      let p := pts[i]!
      if !isInf p then getZ p else 1
    have hzFac_ne : ∀ i, zFac i ≠ 0 := by
      intro i
      dsimp only [zFac]
      cases hinf : isInf pts[i]!
      · simp only [Bool.not_false, ↓reduceIte]
        exact hz _ hinf
      · simp
    let pref : Nat → F := Nat.rec 1 (fun i acc => acc * zFac i)
    have hpref_ne : ∀ k, pref k ≠ 0 := by
      intro k
      induction k with
      | zero => exact one_ne_zero
      | succ k ih => exact mul_ne_zero ih (hzFac_ne k)
    let step1 : Nat → Array F × F → Array F × F := fun i st =>
      let prods := st.1.push st.2
      let p := pts[i]!
      let acc := if !isInf p then st.2 * getZ p else st.2
      (prods, acc)
    have hloop1_eq :
        (forIn (m := Id) [:n] (Array.mkEmpty n, (1 : F)) fun i st =>
          let prods := st.1.push st.2
          let p := pts[i]!
          if !isInf p then
            let acc := st.2 * getZ p
            pure (ForInStep.yield (prods, acc))
          else
            pure (ForInStep.yield (prods, st.2))) =
        (List.range n).foldl (fun st i => step1 i st) (Array.mkEmpty n, 1) := by
      have hfun :
          (fun i (st : Array F × F) =>
            let prods := st.1.push st.2
            let p := pts[i]!
            if !isInf p then
              let acc := st.2 * getZ p
              (pure (ForInStep.yield (prods, acc)) : Id (ForInStep (Array F × F)))
            else
              pure (ForInStep.yield (prods, st.2))) =
          (fun i st => (pure (ForInStep.yield (step1 i st)) : Id (ForInStep (Array F × F)))) := by
        funext i st
        dsimp only [step1]
        split_ifs <;> rfl
      rw [hfun]
      exact forIn_range_yield n (Array.mkEmpty n, 1) step1
    have hinv1 := foldl_range_inv n (Array.mkEmpty n, (1 : F)) step1
      (fun k st => ∃ hsz : st.1.size = k,
        (∀ j (hj : j < k), st.1[j]'(hsz ▸ hj) = pref j) ∧
        st.2 = pref k)
      ⟨by simp, fun j hj => by omega, rfl⟩
      (by
        intro i st hi ⟨hsz, hget, hacc⟩
        have hsz' : (step1 i st).1.size = i + 1 := by simp [step1, hsz]
        refine ⟨hsz', ?_, ?_⟩
        · intro j hj
          dsimp only [step1]
          by_cases hji : j < i
          · rw [Array.getElem_push_lt (by omega)]
            exact hget j hji
          · have hjeq : j = st.1.size := by omega
            have hjeq2 : j = i := by omega
            have hpush : (st.1.push st.2)[j]'(by simp [hsz]; omega) = st.2 := by
              simp [hjeq]
            rw [hpush, hjeq2, hacc]
        · show (if !isInf pts[i]! then st.2 * getZ pts[i]! else st.2) = pref i * zFac i
          rw [hacc]
          dsimp only [zFac]
          cases isInf pts[i]! <;> simp)
    set st1 := (List.range n).foldl (fun st i => step1 i st) (Array.mkEmpty n, 1)
    obtain ⟨hprods_sz, hprods_get, hacc_eq⟩ := hinv1
    let step2 : Nat → F × Array A → F × Array A := fun k st =>
      let i := n - 1 - k
      let p := pts[i]!
      if !isInf p then
        let zInv := st.1 * st1.1[i]!
        let invAcc := st.1 * getZ p
        let out := st.2.set! i (mkAff p zInv)
        (invAcc, out)
      else st
    have hloop2_eq :
        (forIn (m := Id) [:n] (st1.2⁻¹, Array.replicate n infA) fun k st =>
          let i := n - 1 - k
          let p := pts[i]!
          if !isInf p then
            let zInv := st.1 * st1.1[i]!
            let invAcc := st.1 * getZ p
            let out := st.2.set! i (mkAff p zInv)
            pure (ForInStep.yield (invAcc, out))
          else
            pure (ForInStep.yield st)) =
        (List.range n).foldl (fun st k => step2 k st) (st1.2⁻¹, Array.replicate n infA) := by
      have hfun :
          (fun k (st : F × Array A) =>
            let i := n - 1 - k
            let p := pts[i]!
            if !isInf p then
              let zInv := st.1 * st1.1[i]!
              let invAcc := st.1 * getZ p
              let out := st.2.set! i (mkAff p zInv)
              (pure (ForInStep.yield (invAcc, out)) : Id (ForInStep (F × Array A)))
            else
              pure (ForInStep.yield st)) =
          (fun k st => (pure (ForInStep.yield (step2 k st)) : Id (ForInStep (F × Array A)))) := by
        funext k st
        dsimp only [step2]
        split_ifs <;> rfl
      rw [hfun]
      exact forIn_range_yield n (st1.2⁻¹, Array.replicate n infA) step2
    have hinv2 := foldl_range_inv n (st1.2⁻¹, Array.replicate n infA) step2
      (fun k st =>
        ∃ hout_sz : st.2.size = n,
          st.1 = (pref (n - k))⁻¹ ∧
          (∀ j (hj : j < n), n - k ≤ j → st.2[j]'(hout_sz ▸ hj) = toAff pts[j]) ∧
          (∀ j (hj : j < n), j < n - k → st.2[j]'(hout_sz ▸ hj) = infA))
      (by
        refine ⟨by simp, by rw [Nat.sub_zero, hacc_eq], fun j hj hge => by omega, ?_⟩
        intro j hj _
        simp)
      (by
        intro k st hk ⟨hout_sz, hinvAcc, hdone, htodo⟩
        set i := n - 1 - k
        have hi_lt : i < n := by omega
        have hnk : n - k = i + 1 := by omega
        have hnk1 : n - (k + 1) = i := by omega
        have hpts_bang : pts[i]! = pts[i] := getElem!_pos pts i hi_lt
        have hprods_bang : st1.1[i]! = pref i := by
          rw [getElem!_pos st1.1 i (by omega)]
          exact hprods_get i hi_lt
        have hpref_step : pref (n - k) = pref i * zFac i := by rw [hnk]
        have hpref_i_ne : pref i ≠ 0 := hpref_ne i
        by_cases hinfT : isInf pts[i]! = true
        · -- !isInf pts[i]! = false
          have hstep2_eq : step2 k st = st := by
            simp only [step2, show n - 1 - k = i from rfl, hinfT, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
          rw [hstep2_eq]
          have hzFac_eq : zFac i = 1 := by simp [zFac, hinfT]
          have hnext_inv : st.1 = (pref i)⁻¹ := by
            rw [hinvAcc, hpref_step, hzFac_eq, mul_one]
          refine ⟨hout_sz, by rw [hnk1]; exact hnext_inv, ?_, ?_⟩
          · intro j hj hge
            by_cases hji : j = i
            · subst hji
              rw [htodo i hi_lt (by omega), htoAff]
              have hinf' : isInf pts[i] = true := by rwa [hpts_bang] at hinfT
              simp [hinf']
            · exact hdone j hj (by omega)
          · intro j hj hlt
            exact htodo j hj (by omega)
        · -- !isInf pts[i]! = true
          have hinf : isInf pts[i]! = false := Bool.eq_false_iff.mpr hinfT
          have hstep2_eq : step2 k st =
              (st.1 * getZ pts[i]!, st.2.set! i (mkAff pts[i]! (st.1 * st1.1[i]!))) := by
            simp only [step2, show n - 1 - k = i from rfl, hinf, Bool.not_false, ↓reduceIte]
          rw [hstep2_eq]
          have hz_ne : getZ pts[i]! ≠ 0 := hz _ hinf
          have hzFac_eq : zFac i = getZ pts[i]! := by simp [zFac, hinf]
          have hinvAcc_eq : st.1 = (pref i)⁻¹ * (getZ pts[i]!)⁻¹ := by
            rw [hinvAcc, hpref_step, hzFac_eq, mul_inv_rev, mul_comm]
          have hzInv_eq : st.1 * st1.1[i]! = (getZ pts[i]!)⁻¹ := by
            rw [hinvAcc_eq, hprods_bang]
            field_simp [hpref_i_ne, hz_ne]
          have hnext_inv : st.1 * getZ pts[i]! = (pref i)⁻¹ := by
            rw [hinvAcc_eq]
            field_simp [hpref_i_ne, hz_ne]
          have hset_sz : (st.2.setIfInBounds i (mkAff pts[i]! (st.1 * st1.1[i]!))).size = n := by
            simp [Array.size_setIfInBounds, hout_sz]
          refine ⟨hset_sz, by rw [hnk1]; exact hnext_inv, ?_, ?_⟩
          · intro j hj hge
            show (st.2.setIfInBounds i (mkAff pts[i]! (st.1 * st1.1[i]!)))[j]'(hset_sz ▸ hj) =
              toAff pts[j]
            rw [Array.getElem_setIfInBounds]
            split_ifs with hij
            · subst hij
              rw [hzInv_eq, hpts_bang, htoAff]
              have hinf' : isInf pts[i] = false := by rwa [hpts_bang] at hinf
              simp [hinf']
            · exact hdone j hj (by omega)
          · intro j hj hlt
            show (st.2.setIfInBounds i (mkAff pts[i]! (st.1 * st1.1[i]!)))[j]'(hset_sz ▸ hj) = infA
            rw [Array.getElem_setIfInBounds]
            have hne : i ≠ j := by omega
            simp only [hne]
            exact htodo j hj (by omega))
    have hbody :
        res =
        ((List.range n).foldl (fun st k => step2 k st) (st1.2⁻¹, Array.replicate n infA)).2 := by
      have hite :
          res =
          (let st := forIn (m := Id) [:n] (Array.mkEmpty n, (1 : F)) fun i st =>
              let prods := st.1.push st.2
              let p := pts[i]!
              if !isInf p then
                let acc := st.2 * getZ p
                pure (ForInStep.yield (prods, acc))
              else
                pure (ForInStep.yield (prods, st.2));
            (forIn (m := Id) [:n] (st.2⁻¹, Array.replicate n infA) fun k st' =>
              let i := n - 1 - k
              let p := pts[i]!
              if !isInf p then
                let zInv := st'.1 * st.1[i]!
                let invAcc := st'.1 * getZ p
                let out := st'.2.set! i (mkAff p zInv)
                pure (ForInStep.yield (invAcc, out))
              else
                pure (ForInStep.yield st')).2) := by
        dsimp only [res]
        simp only [Id.run, hnb, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hite, hloop1_eq]
      exact congrArg Prod.snd hloop2_eq
    rw [hbody]
    obtain ⟨hout_sz, _, hdone, _⟩ := hinv2
    exact ⟨hout_sz, fun i hi => hdone i hi (by omega)⟩

end GenericLoops

/-! ## Pallas curve (`y² = x³ + 5` over `PallasFp`, scalar field `VestaFp`) -/

namespace Pallas

namespace Affine

@[ext] theorem ext {p q : Affine} (hx : p.x = q.x) (hy : p.y = q.y) (hinf : p.isInf = q.isInf) :
    p = q := by
  cases p; cases q; cases hx; cases hy; cases hinf; rfl

theorem isOnCurve_iff (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p.x = 0 ∧ p.y = 0) ∧
      (p.isInf = false → p.y * p.y = p.x * p.x * p.x + Pallas.b) := by
  cases p with | mk x y isInf =>
  cases isInf <;> simp [Affine.isOnCurve, PallasFp.sqr_eq_mul]

theorem onCurve_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    onCurve Pallas.b p.toCurvePoint := by
  rw [isOnCurve_iff] at hp
  cases hinf : p.isInf
  · simp only [toCurvePoint, hinf, Bool.false_eq_true, ↓reduceIte, PallasFp.zero_eq, onCurve,
      true_or, true_and, forall_true_left, zero_ne_one, false_implies, and_true]
    exact hp.2 hinf
  · simp [toCurvePoint, hinf, onCurve_inf]

theorem isOnCurve_iff_onCurve (p : Affine) :
    p.isOnCurve = true ↔ (p.isInf = true → p = Affine.inf) ∧ onCurve Pallas.b p.toCurvePoint := by
  constructor
  · intro hp
    refine ⟨fun hinf => ?_, onCurve_toCurvePoint hp⟩
    have ⟨hx, hy⟩ := (isOnCurve_iff p).mp hp |>.1 hinf
    exact Affine.ext hx hy hinf
  · rintro ⟨hinf, hon⟩
    rw [isOnCurve_iff]
    refine ⟨fun hi => ?_, fun hf => ?_⟩
    · have h := hinf hi
      rw [h]; exact ⟨rfl, rfl⟩
    · have h := hon.2.1
      simp only [toCurvePoint, hf, Bool.false_eq_true, ↓reduceIte, PallasFp.zero_eq] at h
      exact h trivial

theorem isOnCurve_iff_isOnCurve_toCurvePoint (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p = Affine.inf) ∧ Lurk.isOnCurve Pallas.b p.toCurvePoint = true := by
  rw [isOnCurve_iff_onCurve, isOnCurve_eq_true_iff]

theorem isOnCurve_inf : Affine.inf.isOnCurve = true := by
  rw [isOnCurve_iff]
  simp [Affine.inf]

theorem isOnCurve_generator : Affine.generator.isOnCurve = true := by
  rw [isOnCurve_iff]
  refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_⟩
  change (2 : PallasFp) * 2 = (-1 : PallasFp) * (-1) * (-1) + 5
  ring

theorem isOnCurve_ofCurvePoint {q : CurvePoint PallasFp} (hq : onCurve Pallas.b q) :
    (Affine.ofCurvePoint q).isOnCurve = true := by
  unfold Affine.ofCurvePoint
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != PallasFp.zero) = false := by
      change (q.isInf != 0) = false
      simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, isOnCurve_iff, Bool.false_eq_true, false_implies,
      true_and, forall_true_left]
    exact hq.2.1 h0
  · have hb : (q.isInf != PallasFp.zero) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte]
    exact isOnCurve_inf

theorem ofCurvePoint_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePoint p.toCurvePoint = p := by
  have ⟨hinf, _⟩ := (isOnCurve_iff_onCurve p).mp hp
  cases hi : p.isInf
  · simp [Affine.toCurvePoint, Affine.ofCurvePoint, hi]
    exact Affine.ext rfl rfl hi.symm
  · have h1 : ((1 : PallasFp) != PallasFp.zero) = true := bne_iff_ne.mpr one_ne_zero
    simp only [Affine.toCurvePoint, Affine.ofCurvePoint, hi, ↓reduceIte, CurvePoint.inf, h1]
    exact (hinf hi).symm

theorem toCurvePoint_ofCurvePoint {q : CurvePoint PallasFp} (hq : onCurve Pallas.b q) :
    (Affine.ofCurvePoint q).toCurvePoint = q := by
  unfold Affine.ofCurvePoint
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != PallasFp.zero) = false := by
      change (q.isInf != 0) = false; simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Affine.toCurvePoint]
    exact CurvePoint.ext rfl rfl h0.symm
  · have hb : (q.isInf != PallasFp.zero) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte, Affine.toCurvePoint, Affine.inf]
    exact (hq.eq_inf_of_isInf_ne_zero h0).symm

theorem onCurve_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    onCurve (5 : Fp Pasta.p) p.toCurvePointFp := by
  rw [isOnCurve_iff] at hp
  cases hinf : p.isInf
  · simp only [toCurvePointFp, hinf, Bool.false_eq_true, ↓reduceIte, onCurve, true_or,
      true_and, forall_true_left, zero_ne_one, false_implies, and_true]
    have h := congrArg PallasFp.toFp (hp.2 hinf)
    rw [PallasFp.toFp_mul, PallasFp.toFp_add, PallasFp.toFp_mul, PallasFp.toFp_mul] at h
    have hb5 : Pallas.b.toFp = (5 : Fp Pasta.p) := PallasFp.toFp_ofNat 5
    rwa [hb5] at h
  · simp [toCurvePointFp, hinf, onCurve_inf]

theorem isOnCurve_ofCurvePointFp {q : CurvePoint (Fp Pasta.p)} (hq : onCurve (5 : Fp Pasta.p) q) :
    (Affine.ofCurvePointFp q).isOnCurve = true := by
  unfold Affine.ofCurvePointFp
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, isOnCurve_iff, Bool.false_eq_true, false_implies,
      true_and, forall_true_left]
    apply PallasFp.toFp_injective
    rw [PallasFp.toFp_mul, PallasFp.toFp_add, PallasFp.toFp_mul, PallasFp.toFp_mul,
      PallasFp.toFp_ofFp, PallasFp.toFp_ofFp, show Pallas.b.toFp = (5 : Fp Pasta.p) from PallasFp.toFp_ofNat 5]
    exact hq.2.1 h0
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte]
    exact isOnCurve_inf

theorem ofCurvePointFp_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePointFp p.toCurvePointFp = p := by
  have ⟨hinf, _⟩ := (isOnCurve_iff_onCurve p).mp hp
  cases hi : p.isInf
  · simp only [toCurvePointFp, ofCurvePointFp, hi, Bool.false_eq_true, ↓reduceIte,
      bne_self_eq_false]
    exact Affine.ext (PallasFp.ofFp_toFp p.x) (PallasFp.ofFp_toFp p.y) hi.symm
  · have h1 : ((1 : Fp Pasta.p) != 0) = true := bne_iff_ne.mpr one_ne_zero
    simp only [toCurvePointFp, ofCurvePointFp, hi, ↓reduceIte, CurvePoint.inf, h1]
    exact (hinf hi).symm

theorem toCurvePointFp_ofCurvePointFp {q : CurvePoint (Fp Pasta.p)} (hq : onCurve (5 : Fp Pasta.p) q) :
    (Affine.ofCurvePointFp q).toCurvePointFp = q := by
  unfold Affine.ofCurvePointFp
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, toCurvePointFp]
    exact CurvePoint.ext (PallasFp.toFp_ofFp q.x) (PallasFp.toFp_ofFp q.y) h0.symm
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte, toCurvePointFp, Affine.inf]
    exact (hq.eq_inf_of_isInf_ne_zero h0).symm

/-- Map a valid `Pallas.Affine` point to Mathlib's `(shortWeierstrass Pallas.b).toAffine.Point`. -/
def toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    (shortWeierstrass Pallas.b).toAffine.Point :=
  toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero p.toCurvePoint (onCurve_toCurvePoint hp)

/-- Map a Mathlib `(shortWeierstrass Pallas.b).toAffine.Point` back to `Pallas.Affine`. -/
def ofWeierstrass (P : (shortWeierstrass Pallas.b).toAffine.Point) : Affine :=
  Affine.ofCurvePoint (ofWeierstrassPoint P)

theorem isOnCurve_ofWeierstrass (P : (shortWeierstrass Pallas.b).toAffine.Point) :
    (ofWeierstrass P).isOnCurve = true :=
  isOnCurve_ofCurvePoint (onCurve_ofWeierstrassPoint P)

@[simp] theorem ofWeierstrass_toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    ofWeierstrass (p.toWeierstrass hp) = p := by
  unfold ofWeierstrass toWeierstrass
  rw [ofWeierstrassPoint_toWeierstrassPoint, ofCurvePoint_toCurvePoint hp]

@[simp] theorem toWeierstrass_ofWeierstrass (P : (shortWeierstrass Pallas.b).toAffine.Point) :
    (ofWeierstrass P).toWeierstrass (isOnCurve_ofWeierstrass P) = P := by
  unfold toWeierstrass ofWeierstrass
  have hEq : (ofCurvePoint (ofWeierstrassPoint P)).toCurvePoint = ofWeierstrassPoint P :=
    toCurvePoint_ofCurvePoint (onCurve_ofWeierstrassPoint P)
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
          (ofCurvePoint (ofWeierstrassPoint P)).toCurvePoint
          (onCurve_toCurvePoint (isOnCurve_ofWeierstrass P)) =
        toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
          (ofWeierstrassPoint P) (onCurve_ofWeierstrassPoint P) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_ofWeierstrassPoint]

theorem toWeierstrass_injective {p q : Affine} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true)
    (h : p.toWeierstrass hp = q.toWeierstrass hq) : p = q := by
  have h' := congrArg ofWeierstrass h
  simpa [ofWeierstrass_toWeierstrass] using h'

@[simp] theorem toWeierstrass_inf : Affine.inf.toWeierstrass isOnCurve_inf = 0 := by
  simp [toWeierstrass, toCurvePoint, Affine.inf]

theorem toCurvePoint_neg (p : Affine) : p.neg.toCurvePoint = pointNeg p.toCurvePoint := by
  cases hi : p.isInf
  · simp [Affine.neg, Affine.toCurvePoint, hi, pointNeg]
  · simp [Affine.neg, Affine.toCurvePoint, hi, pointNeg, CurvePoint.inf]

theorem isOnCurve_neg {p : Affine} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true := by
  rw [isOnCurve_iff_onCurve] at hp ⊢
  refine ⟨fun h => ?_, ?_⟩
  · have hi : p.isInf = true := by
      cases hpInf : p.isInf <;> simp [Affine.neg, hpInf] at h
      rfl
    have heq : p.neg = p := by simp [Affine.neg, hi]
    rw [heq]; exact hp.1 hi
  · rw [toCurvePoint_neg]
    exact onCurve_pointNeg hp.2

@[simp] theorem toWeierstrass_neg (p : Affine) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) := by
  unfold toWeierstrass
  have hEq : p.neg.toCurvePoint = pointNeg p.toCurvePoint := toCurvePoint_neg p
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero p.neg.toCurvePoint
          (onCurve_toCurvePoint (isOnCurve_neg hp)) =
        toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (pointNeg p.toCurvePoint)
          (onCurve_pointNeg (onCurve_toCurvePoint hp)) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_neg]

end Affine

namespace Jacobian

@[simp] theorem mkFp_x (x y z : PallasFp) : (mkFp x y z).x = x := by
  cases x with | mk v hx => cases v; rfl

@[simp] theorem mkFp_y (x y z : PallasFp) : (mkFp x y z).y = y := by
  cases y with | mk v hy => cases v; rfl

@[simp] theorem mkFp_z (x y z : PallasFp) : (mkFp x y z).z = z := by
  cases z with | mk v hz => cases v; rfl

theorem mkFp_xyz (p : Jacobian) : mkFp p.x p.y p.z = p := by
  cases p; rfl

@[ext] theorem ext {p q : Jacobian} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p = q := by
  rw [← mkFp_xyz p, ← mkFp_xyz q, hx, hy, hz]

theorem isInf_iff (p : Jacobian) : p.isInf = true ↔ p.z = 0 := by
  have h : p.isInf = limbs4IsZero p.z.val := rfl
  rw [h, PallasFp.limbs4IsZero_val_iff]

theorem isOnCurve_iff (p : Jacobian) : p.isOnCurve = true ↔ jacOnCurve Pallas.b p.x p.y p.z := by
  unfold Jacobian.isOnCurve jacOnCurve
  by_cases hinf : p.isInf = true
  · have hz : p.z = 0 := (isInf_iff p).mp hinf
    simp [hinf, hz]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hz : p.z ≠ 0 := fun h => hinf ((isInf_iff p).mpr h)
    simp only [hinfF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, PallasFp.sqr_eq_mul, hz,
      ne_eq, not_false_eq_true, forall_true_left]

theorem toCurvePoint_toAffine (p : Jacobian) :
    p.toAffine.toCurvePoint = jacToCurvePoint p.x p.y p.z := by
  unfold Jacobian.toAffine Affine.toCurvePoint jacToCurvePoint
  by_cases hinf : p.isInf = true
  · have hz : p.z = 0 := (isInf_iff p).mp hinf
    simp [hinf, hz, Affine.inf]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hz : p.z ≠ 0 := fun h => hinf ((isInf_iff p).mpr h)
    simp only [hinfF, Bool.false_eq_true, ↓reduceIte, hz, PallasFp.sqr_eq_mul, PallasFp.zero_eq]

theorem isOnCurve_toAffine {p : Jacobian} (hp : p.isOnCurve = true) :
    p.toAffine.isOnCurve = true := by
  rw [Affine.isOnCurve_iff_onCurve]
  refine ⟨fun hinf => ?_, ?_⟩
  · unfold Jacobian.toAffine at hinf ⊢
    by_cases hi : p.isInf = true
    · simp [hi]
    · simp [hi] at hinf
  · rw [toCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]
    exact (isOnCurve_iff p).mp hp

theorem isOnCurve_inf : Jacobian.inf.isOnCurve = true := by
  rw [isOnCurve_iff]
  simp [Jacobian.inf, jacOnCurve]

theorem isOnCurve_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.isOnCurve = true := by
  unfold Affine.toJacobian
  cases hinf : p.isInf
  · rw [isOnCurve_iff]
    simp only [Bool.false_eq_true, ↓reduceIte, mkFp_x, mkFp_y, mkFp_z, jacOnCurve, PallasFp.one_eq]
    intro _
    have h := ((Affine.isOnCurve_iff p).mp hp).2 hinf
    calc
      p.y * p.y = p.x * p.x * p.x + Pallas.b := h
      _ = p.x * p.x * p.x + Pallas.b * ((1 : PallasFp) * 1 * (1 * 1) * (1 * 1)) := by ring
  · exact isOnCurve_inf

theorem isOnCurve_generator : Jacobian.generator.isOnCurve = true :=
  isOnCurve_ofAffine Affine.isOnCurve_generator

theorem toAffine_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.toAffine = p := by
  unfold Affine.toJacobian Jacobian.toAffine
  cases hinf : p.isInf
  · have h1 : (mkFp p.x p.y 1).isInf = false := by
      rw [Bool.eq_false_iff, ne_eq, isInf_iff, mkFp_z]
      exact one_ne_zero
    simp only [Bool.false_eq_true, ↓reduceIte, PallasFp.one_eq, h1, mkFp_x, mkFp_y, mkFp_z,
      PallasFp.sqr_eq_mul, inv_one, mul_one]
    exact Affine.ext rfl rfl hinf.symm
  · have hinfJ : Jacobian.inf.isInf = true := by
      rw [isInf_iff]; rfl
    simp only [↓reduceIte, hinfJ]
    exact (((Affine.isOnCurve_iff_onCurve p).mp hp).1 hinf).symm

/-- Map a valid `Pallas.Jacobian` point to Mathlib's `(shortWeierstrass Pallas.b).toAffine.Point`. -/
def toWeierstrass (p : Jacobian) (hp : p.isOnCurve = true) :
    (shortWeierstrass Pallas.b).toAffine.Point :=
  p.toAffine.toWeierstrass (isOnCurve_toAffine hp)

@[simp] theorem toWeierstrass_toAffine (p : Jacobian) (hp : p.isOnCurve = true) :
    p.toAffine.toWeierstrass (isOnCurve_toAffine hp) = p.toWeierstrass hp := rfl

@[simp] theorem toWeierstrass_inf : Jacobian.inf.toWeierstrass isOnCurve_inf = 0 := by
  have h : Jacobian.inf.toAffine = Affine.inf := by
    have hi : Jacobian.inf.isInf = true := by rw [isInf_iff]; rfl
    simp [Jacobian.toAffine, hi]
  unfold toWeierstrass
  simp only [h, Affine.toWeierstrass_inf]

@[simp] theorem toWeierstrass_ofAffine (p : Affine) (hp : p.isOnCurve = true) :
    p.toJacobian.toWeierstrass (isOnCurve_ofAffine hp) = p.toWeierstrass hp := by
  unfold toWeierstrass
  simp only [toAffine_ofAffine hp]

theorem eq_iff_toAffine (p q : Jacobian) : p.eq q = true ↔ p.toAffine = q.toAffine := by
  have hinj : p.toAffine = q.toAffine ↔ p.toAffine.toCurvePoint = q.toAffine.toCurvePoint := by
    constructor
    · intro h; rw [h]
    · intro h
      unfold Jacobian.toAffine at h ⊢
      unfold Affine.toCurvePoint at h
      by_cases hp : p.isInf = true <;> by_cases hq : q.isInf = true
      · simp [hp, hq]
      · simp [hp, hq, Affine.inf, CurvePoint.inf] at h
      · simp [hp, hq, Affine.inf, CurvePoint.inf] at h
      · simp only [hp, hq, ↓reduceIte, Bool.false_eq_true, CurvePoint.mk.injEq] at h ⊢
        exact Affine.ext h.1 h.2.1 rfl
  rw [hinj, toCurvePoint_toAffine, toCurvePoint_toAffine, jacEq_iff]
  unfold Jacobian.eq
  by_cases hp : p.isInf = true
  · have hpz : p.z = 0 := (isInf_iff p).mp hp
    simp only [hp, ↓reduceIte, hpz, isInf_iff]
  · have hpF : p.isInf = false := Bool.eq_false_iff.mpr hp
    have hpz : p.z ≠ 0 := fun h => hp ((isInf_iff p).mpr h)
    by_cases hq : q.isInf = true
    · have hqz : q.z = 0 := (isInf_iff q).mp hq
      simp [hpF, hq, hpz, hqz]
    · have hqF : q.isInf = false := Bool.eq_false_iff.mpr hq
      have hqz : q.z ≠ 0 := fun h => hq ((isInf_iff q).mpr h)
      simp only [hpF, hqF, Bool.false_eq_true, ↓reduceIte, hpz, hqz, ne_eq, not_false_eq_true,
        true_and, PallasFp.sqr_eq_mul]
      by_cases hx : p.x * (q.z * q.z) = q.x * (p.z * p.z)
      · simp [hx]
      · have hxb : (p.x * (q.z * q.z) != q.x * (p.z * p.z)) = true := bne_iff_ne.mpr hx
        simp [hxb, hx]

theorem eq_iff_toWeierstrass {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    p.eq q = true ↔ p.toWeierstrass hp = q.toWeierstrass hq := by
  rw [eq_iff_toAffine]
  constructor
  · intro h; unfold toWeierstrass; simp only [h]
  · intro h; exact Affine.toWeierstrass_injective (isOnCurve_toAffine hp) (isOnCurve_toAffine hq) h

private theorem neg_coords (p : Jacobian) :
    (p.neg.x, p.neg.y, p.neg.z) = (p.x, -p.y, p.z) := by
  cases p; rfl

theorem toCurvePoint_toAffine_neg (p : Jacobian) :
    p.neg.toAffine.toCurvePoint = pointNeg p.toAffine.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine]
  have h := neg_coords p
  have hx : p.neg.x = p.x := congrArg Prod.fst h
  have hy : p.neg.y = -p.y := congrArg (fun t => t.2.1) h
  have hz : p.neg.z = p.z := congrArg (fun t => t.2.2) h
  rw [hx, hy, hz, jacToCurvePoint_neg]

theorem isOnCurve_neg {p : Jacobian} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_neg]
  exact onCurve_pointNeg (by rw [toCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]; exact (isOnCurve_iff p).mp hp)

theorem toAffine_neg {p : Jacobian} (hp : p.isOnCurve = true) :
    p.neg.toAffine = p.toAffine.neg := by
  rw [← Affine.ofCurvePoint_toCurvePoint (isOnCurve_toAffine (isOnCurve_neg hp)),
    ← Affine.ofCurvePoint_toCurvePoint (Affine.isOnCurve_neg (isOnCurve_toAffine hp)),
    toCurvePoint_toAffine_neg, Affine.toCurvePoint_neg]

@[simp] theorem toWeierstrass_neg (p : Jacobian) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) := by
  unfold toWeierstrass
  have hneg := toAffine_neg hp
  have hcongr :
      p.neg.toAffine.toWeierstrass (isOnCurve_toAffine (isOnCurve_neg hp)) =
        p.toAffine.neg.toWeierstrass (Affine.isOnCurve_neg (isOnCurve_toAffine hp)) := by
    simp only [hneg]
  rw [hcongr, Affine.toWeierstrass_neg]

private def ofTriple (t : PallasFp × PallasFp × PallasFp) : Jacobian :=
  mkFp t.1 t.2.1 t.2.2

@[simp] private theorem ofTriple_x (t : PallasFp × PallasFp × PallasFp) :
    (ofTriple t).x = t.1 := mkFp_x ..

@[simp] private theorem ofTriple_y (t : PallasFp × PallasFp × PallasFp) :
    (ofTriple t).y = t.2.1 := mkFp_y ..

@[simp] private theorem ofTriple_z (t : PallasFp × PallasFp × PallasFp) :
    (ofTriple t).z = t.2.2 := mkFp_z ..

private theorem double_eq_jacDouble (p : Jacobian) :
    p.double = ofTriple (jacDouble p.x p.y p.z) := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  dsimp (config := { zeta := false }) only [Jacobian.double, jacDouble, Jacobian.x, Jacobian.y,
    Jacobian.z]
  set px : PallasFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
  set py : PallasFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
  set pz : PallasFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
  have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ pz = 0 :=
    PallasFp.limbs4IsZero_val_iff pz
  have hyIff : ((y0 ||| y1 ||| y2 ||| y3) == 0) = true ↔ py = 0 :=
    PallasFp.limbs4IsZero_val_iff py
  by_cases hcond : pz = 0 ∨ py = 0
  · have hb : (((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp only [hb, hcond, ↓reduceIte, Jacobian.inf, ofTriple, PallasFp.one_eq, PallasFp.zero_eq]
  · have hb : ¬(((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp (config := { zeta := false }) only [hb, hcond, ↓reduceIte, PallasFp.sqr_eq_mul,
      PallasFp.double_eq_add]
    rfl

theorem toCurvePoint_toAffine_double (p : Jacobian) :
    p.double.toAffine.toCurvePoint = pointDouble p.toAffine.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine, double_eq_jacDouble p,
    ofTriple_x, ofTriple_y, ofTriple_z, jacToCurvePoint_double Pasta.three_lt_p]

theorem isOnCurve_double {p : Jacobian} (hp : p.isOnCurve = true) : p.double.isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_double]
  exact onCurve_pointDouble (by rw [toCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]; exact (isOnCurve_iff p).mp hp)

theorem toWeierstrass_double (p : Jacobian) (hp : p.isOnCurve = true) :
    p.double.toWeierstrass (isOnCurve_double hp) =
      p.toWeierstrass hp + p.toWeierstrass hp := by
  unfold toWeierstrass Affine.toWeierstrass
  have hEq : p.double.toAffine.toCurvePoint = pointDouble p.toAffine.toCurvePoint :=
    toCurvePoint_toAffine_double p
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero p.double.toAffine.toCurvePoint
          (Affine.onCurve_toCurvePoint (isOnCurve_toAffine (isOnCurve_double hp))) =
        toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (pointDouble p.toAffine.toCurvePoint)
          (onCurve_pointDouble (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_double]

private theorem ite_ofTriple_congr {c : Prop} {d1 d2 : Decidable c}
    {a1 b1 : Jacobian} {a2 b2 : PallasFp × PallasFp × PallasFp}
    (ha : a1 = ofTriple a2) (hb : b1 = ofTriple b2) :
    @ite _ c d1 a1 b1 = ofTriple (@ite _ c d2 a2 b2) := by
  by_cases h : c <;> simp only [h, ↓reduceIte, ha, hb]

private theorem addMixed_eq_jacAddMixed (p : Jacobian) (q : Affine) :
    p.addMixed q = ofTriple (jacAddMixed p.x p.y p.z q.x q.y q.isInf) := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  cases q with | mk qx qy qInf =>
  dsimp (config := { zeta := false }) only [Jacobian.addMixed, jacAddMixed, Jacobian.x, Jacobian.y,
    Jacobian.z]
  cases qInf
  · simp (config := { zeta := false }) only [Bool.false_eq_true, ↓reduceIte]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      PallasFp.limbs4IsZero_val_iff p'.z
    by_cases hZ : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZ
      have hZ' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0 := hZ
      simp (config := { zeta := false }) only [hb, hZ', ↓reduceIte, ofTriple, PallasFp.one_eq]
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZ (hzIff.mp h))
      have hZ' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0) := hZ
      simp (config := { zeta := false }) only [hb, Bool.false_eq_true, hZ', ↓reduceIte,
        PallasFp.sqr_eq_mul, PallasFp.double_eq_add, PallasFp.limbs4IsZero_val_iff]
      apply ite_ofTriple_congr
      · exact ite_ofTriple_congr (double_eq_jacDouble p') rfl
      · rfl
  · simp (config := { zeta := false }) only [↓reduceIte, ofTriple]
    exact (mkFp_xyz _).symm

theorem toCurvePoint_toAffine_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine, addMixed_eq_jacAddMixed p q,
    ofTriple_x, ofTriple_y, ofTriple_z]
  have hq' : q.isInf = false → q.y * q.y = q.x * q.x * q.x + Pallas.b :=
    ((Affine.isOnCurve_iff q).mp hq).2
  have hres := jacToCurvePoint_addMixed Pasta.three_lt_p p.x p.y p.z q.x q.y q.isInf
    ((isOnCurve_iff p).mp hp) hq'
  simpa [Affine.toCurvePoint, PallasFp.zero_eq] using hres

theorem isOnCurve_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_addMixed hp hq]
  exact onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
    (Affine.onCurve_toCurvePoint hq)

theorem toWeierstrass_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toWeierstrass (isOnCurve_addMixed hp hq) =
      p.toWeierstrass hp + q.toWeierstrass hq := by
  unfold toWeierstrass Affine.toWeierstrass
  have hEq : (p.addMixed q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toCurvePoint :=
    toCurvePoint_toAffine_addMixed hp hq
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (p.addMixed q).toAffine.toCurvePoint
          (Affine.onCurve_toCurvePoint (isOnCurve_toAffine (isOnCurve_addMixed hp hq))) =
        toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
          (pointAdd p.toAffine.toCurvePoint q.toCurvePoint)
          (onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
            (Affine.onCurve_toCurvePoint hq)) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_add]

private theorem add_eq_jacAdd (p q : Jacobian) :
    p.add q = ofTriple (jacAdd p.x p.y p.z q.x q.y q.z) := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  dsimp (config := { zeta := false }) only [Jacobian.add, jacAdd]
  by_cases hZq : q.z = 0
  · have hqInf : q.isInf = true := (isInf_iff q).mpr hZq
    simp (config := { zeta := false }) only [hqInf, hZq, ↓reduceIte, ofTriple]
    exact (mkFp_xyz _).symm
  · have hqInf : q.isInf = false := by
      rw [Bool.eq_false_iff, ne_eq, isInf_iff]; exact hZq
    simp (config := { zeta := false }) only [hqInf, Bool.false_eq_true, ↓reduceIte, hZq]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      PallasFp.limbs4IsZero_val_iff p'.z
    by_cases hZp : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZp
      have hZp' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0 := hZp
      simp (config := { zeta := false }) only [hb, Jacobian.z, hZp', ↓reduceIte, ofTriple]
      exact (mkFp_xyz q).symm
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZp (hzIff.mp h))
      have hZp' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0) := hZp
      simp (config := { zeta := false }) only [hb, Bool.false_eq_true, Jacobian.z, hZp', ↓reduceIte,
        PallasFp.sqr_eq_mul, PallasFp.double_eq_add, PallasFp.limbs4IsZero_val_iff]
      apply ite_ofTriple_congr
      · exact ite_ofTriple_congr (double_eq_jacDouble p') rfl
      · rfl

theorem toCurvePoint_toAffine_add {p q : Jacobian}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine, toCurvePoint_toAffine, add_eq_jacAdd p q,
    ofTriple_x, ofTriple_y, ofTriple_z]
  exact jacToCurvePoint_add Pasta.three_lt_p p.x p.y p.z q.x q.y q.z
    ((isOnCurve_iff p).mp hp) ((isOnCurve_iff q).mp hq)

theorem isOnCurve_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_add hp hq]
  exact onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
    (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hq))

theorem toWeierstrass_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toWeierstrass (isOnCurve_add hp hq) =
      p.toWeierstrass hp + q.toWeierstrass hq := by
  unfold toWeierstrass Affine.toWeierstrass
  have hEq : (p.add q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint :=
    toCurvePoint_toAffine_add hp hq
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (p.add q).toAffine.toCurvePoint
          (Affine.onCurve_toCurvePoint (isOnCurve_toAffine (isOnCurve_add hp hq))) =
        toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
          (pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint)
          (onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
            (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hq))) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_add]

theorem isOnCurve_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).isOnCurve = true :=
  isOnCurve_add hp (isOnCurve_neg hq)

theorem toWeierstrass_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).toWeierstrass (isOnCurve_sub hp hq) =
      p.toWeierstrass hp - q.toWeierstrass hq := by
  unfold Jacobian.sub
  rw [toWeierstrass_add hp (isOnCurve_neg hq), toWeierstrass_neg q hq, sub_eq_add_neg]

private theorem scalarMulLimbs4_spec {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    ∃ (hres : (p.scalarMulLimbs4 s).isOnCurve = true),
      (p.scalarMulLimbs4 s).toWeierstrass hres = s.toNat • p.toWeierstrass hp := by
  unfold Jacobian.scalarMulLimbs4
  by_cases hinf : p.isInf = true
  · have hret :
        (Id.run do
          if p.isInf then return inf
          let mut acc := inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.add p
          return acc) = inf := by simp [hinf]
    rw [hret]
    refine ⟨isOnCurve_inf, ?_⟩
    have hp0 : p.toWeierstrass hp = 0 := by
      unfold toWeierstrass
      have haff : p.toAffine = Affine.inf := by simp [Jacobian.toAffine, hinf]
      simp only [haff, Affine.toWeierstrass_inf]
    rw [toWeierstrass_inf, hp0, smul_zero]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hloop :
        (Id.run do
          if p.isInf then return inf
          let mut acc := inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.add p
          return acc) =
        (Id.run do
          let mut acc := inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.add p
          return acc) := by
      simp only [hinfF, Bool.false_eq_true, ↓reduceIte]
    rw [hloop]
    exact limbs4ScalarMulLoop_spec
      (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
      inf isOnCurve_inf toWeierstrass_inf
      Jacobian.double (fun x => x.add p) (p.toWeierstrass hp)
      (fun _ hx => isOnCurve_double hx)
      (fun x hx => toWeierstrass_double x hx)
      (fun _ hx => isOnCurve_add hx hp)
      (fun _ hx => toWeierstrass_add hx hp)
      s

theorem isOnCurve_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  (scalarMulLimbs4_spec hp s).1

theorem toWeierstrass_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  (scalarMulLimbs4_spec hp s).2

theorem isOnCurve_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).isOnCurve = true :=
  isOnCurve_scalarMulLimbs4 hp s.toLimbs4

theorem toWeierstrass_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).toWeierstrass (isOnCurve_scalarMul hp s) =
      s.toNat • p.toWeierstrass hp :=
  toWeierstrass_scalarMulLimbs4 hp s.toLimbs4

theorem isOnCurve_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  isOnCurve_scalarMul hp (VestaFp.ofNat n)

theorem toWeierstrass_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (isOnCurve_scalarMulNat hp n) =
      (n % Pasta.q) • p.toWeierstrass hp := by
  unfold Jacobian.scalarMulNat
  rw [toWeierstrass_scalarMul hp (VestaFp.ofNat n), VestaFp.toNat_natCast]

end Jacobian

private theorem Affine.scalarMulLimbs4_spec {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    ∃ (hres : (p.scalarMulLimbs4 s).isOnCurve = true),
      (p.scalarMulLimbs4 s).toWeierstrass hres = s.toNat • p.toWeierstrass hp := by
  unfold Affine.scalarMulLimbs4
  by_cases hinf : p.isInf = true
  · have hret :
        (Id.run do
          if p.isInf then return Jacobian.inf
          let mut acc := Jacobian.inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.addMixed p
          return acc) = Jacobian.inf := by simp [hinf]
    rw [hret]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    have hpInf : p = Affine.inf := ((Affine.isOnCurve_iff_onCurve p).mp hp).1 hinf
    have hp0 : p.toWeierstrass hp = 0 := by subst hpInf; exact Affine.toWeierstrass_inf
    rw [Jacobian.toWeierstrass_inf, hp0, smul_zero]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hloop :
        (Id.run do
          if p.isInf then return Jacobian.inf
          let mut acc := Jacobian.inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.addMixed p
          return acc) =
        (Id.run do
          let mut acc := Jacobian.inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.addMixed p
          return acc) := by
      simp only [hinfF, Bool.false_eq_true, ↓reduceIte]
    rw [hloop]
    exact limbs4ScalarMulLoop_spec
      (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
      Jacobian.inf Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
      Jacobian.double (fun x => x.addMixed p) (p.toWeierstrass hp)
      (fun _ hx => Jacobian.isOnCurve_double hx)
      (fun x hx => Jacobian.toWeierstrass_double x hx)
      (fun _ hx => Jacobian.isOnCurve_addMixed hx hp)
      (fun _ hx => Jacobian.toWeierstrass_addMixed hx hp)
      s

theorem Affine.isOnCurve_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  (Affine.scalarMulLimbs4_spec hp s).1

theorem Affine.toWeierstrass_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (Affine.isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  (Affine.scalarMulLimbs4_spec hp s).2

theorem Affine.isOnCurve_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).isOnCurve = true :=
  Affine.isOnCurve_scalarMulLimbs4 hp s.toLimbs4

theorem Affine.toWeierstrass_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).toWeierstrass (Affine.isOnCurve_scalarMul hp s) =
      s.toNat • p.toWeierstrass hp :=
  Affine.toWeierstrass_scalarMulLimbs4 hp s.toLimbs4

theorem Affine.isOnCurve_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  Affine.isOnCurve_scalarMul hp (VestaFp.ofNat n)

theorem Affine.toWeierstrass_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (Affine.isOnCurve_scalarMulNat hp n) =
      (n % Pasta.q) • p.toWeierstrass hp := by
  unfold Affine.scalarMulNat
  rw [Affine.toWeierstrass_scalarMul hp (VestaFp.ofNat n), VestaFp.toNat_natCast]

private theorem batchToAffine_spec (pts : Array Jacobian) :
    ∃ (hsz : (batchToAffine pts).size = pts.size),
      ∀ (i : Nat) (hi : i < pts.size),
        (batchToAffine pts)[i]'(hsz ▸ hi) = pts[i].toAffine := by
  let _ : Inhabited PallasFp := ⟨0⟩
  have hspec := batchToAffineLoop_spec (F := PallasFp) (J := Jacobian) (A := Affine)
    Jacobian.isInf Jacobian.z
    (fun p h => by rw [Bool.eq_false_iff, ne_eq, Jacobian.isInf_iff] at h; exact h)
    Affine.inf (fun p zInv => ⟨p.x * zInv.sqr, p.y * (zInv.sqr * zInv), false⟩)
    Jacobian.toAffine
    (fun p => by unfold Jacobian.toAffine; rfl)
    pts
  exact hspec

theorem batchToAffine_size (pts : Array Jacobian) : (batchToAffine pts).size = pts.size :=
  (batchToAffine_spec pts).1

theorem batchToAffine_getElem (pts : Array Jacobian) (i : Nat) (hi : i < pts.size) :
    (batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi) = pts[i].toAffine :=
  (batchToAffine_spec pts).2 i hi

theorem batchToAffine_eq_map (pts : Array Jacobian) :
    batchToAffine pts = pts.map Jacobian.toAffine := by
  apply Array.ext
  · simp [batchToAffine_size]
  · intro i hi1 hi2
    rw [Array.getElem_map]
    exact batchToAffine_getElem pts i (by simpa [batchToAffine_size] using hi1)

theorem batchToAffine_isOnCurve (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).isOnCurve = true := by
  rw [batchToAffine_getElem pts i hi]
  exact Jacobian.isOnCurve_toAffine hp

theorem batchToAffine_toWeierstrass (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).toWeierstrass
      (batchToAffine_isOnCurve pts i hi hp) = pts[i].toWeierstrass hp := by
  have heq := batchToAffine_getElem pts i hi
  simp only [heq]
  rfl

end Pallas


/-! ## Vesta curve (`y² = x³ + 5` over `VestaFp`, scalar field `PallasFp`) -/

namespace Vesta

namespace Affine

@[ext] theorem ext {p q : Affine} (hx : p.x = q.x) (hy : p.y = q.y) (hinf : p.isInf = q.isInf) :
    p = q := by
  cases p; cases q; cases hx; cases hy; cases hinf; rfl

theorem isOnCurve_iff (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p.x = 0 ∧ p.y = 0) ∧
      (p.isInf = false → p.y * p.y = p.x * p.x * p.x + Vesta.b) := by
  cases p with | mk x y isInf =>
  cases isInf <;> simp [Affine.isOnCurve, VestaFp.sqr_eq_mul]

theorem onCurve_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    onCurve Vesta.b p.toCurvePoint := by
  rw [isOnCurve_iff] at hp
  cases hinf : p.isInf
  · simp only [toCurvePoint, hinf, Bool.false_eq_true, ↓reduceIte, VestaFp.zero_eq, onCurve,
      true_or, true_and, forall_true_left, zero_ne_one, false_implies, and_true]
    exact hp.2 hinf
  · simp [toCurvePoint, hinf, onCurve_inf]

theorem isOnCurve_iff_onCurve (p : Affine) :
    p.isOnCurve = true ↔ (p.isInf = true → p = Affine.inf) ∧ onCurve Vesta.b p.toCurvePoint := by
  constructor
  · intro hp
    refine ⟨fun hinf => ?_, onCurve_toCurvePoint hp⟩
    have ⟨hx, hy⟩ := (isOnCurve_iff p).mp hp |>.1 hinf
    exact Affine.ext hx hy hinf
  · rintro ⟨hinf, hon⟩
    rw [isOnCurve_iff]
    refine ⟨fun hi => ?_, fun hf => ?_⟩
    · have h := hinf hi
      rw [h]; exact ⟨rfl, rfl⟩
    · have h := hon.2.1
      simp only [toCurvePoint, hf, Bool.false_eq_true, ↓reduceIte, VestaFp.zero_eq] at h
      exact h trivial

theorem isOnCurve_iff_isOnCurve_toCurvePoint (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p = Affine.inf) ∧ Lurk.isOnCurve Vesta.b p.toCurvePoint = true := by
  rw [isOnCurve_iff_onCurve, isOnCurve_eq_true_iff]

theorem isOnCurve_inf : Affine.inf.isOnCurve = true := by
  rw [isOnCurve_iff]
  simp [Affine.inf]

theorem isOnCurve_generator : Affine.generator.isOnCurve = true := by
  rw [isOnCurve_iff]
  refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_⟩
  change (2 : VestaFp) * 2 = (-1 : VestaFp) * (-1) * (-1) + 5
  ring

theorem isOnCurve_ofCurvePoint {q : CurvePoint VestaFp} (hq : onCurve Vesta.b q) :
    (Affine.ofCurvePoint q).isOnCurve = true := by
  unfold Affine.ofCurvePoint
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != VestaFp.zero) = false := by
      change (q.isInf != 0) = false
      simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, isOnCurve_iff, Bool.false_eq_true, false_implies,
      true_and, forall_true_left]
    exact hq.2.1 h0
  · have hb : (q.isInf != VestaFp.zero) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte]
    exact isOnCurve_inf

theorem ofCurvePoint_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePoint p.toCurvePoint = p := by
  have ⟨hinf, _⟩ := (isOnCurve_iff_onCurve p).mp hp
  cases hi : p.isInf
  · simp [Affine.toCurvePoint, Affine.ofCurvePoint, hi]
    exact Affine.ext rfl rfl hi.symm
  · have h1 : ((1 : VestaFp) != VestaFp.zero) = true := bne_iff_ne.mpr one_ne_zero
    simp only [Affine.toCurvePoint, Affine.ofCurvePoint, hi, ↓reduceIte, CurvePoint.inf, h1]
    exact (hinf hi).symm

theorem toCurvePoint_ofCurvePoint {q : CurvePoint VestaFp} (hq : onCurve Vesta.b q) :
    (Affine.ofCurvePoint q).toCurvePoint = q := by
  unfold Affine.ofCurvePoint
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != VestaFp.zero) = false := by
      change (q.isInf != 0) = false; simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Affine.toCurvePoint]
    exact CurvePoint.ext rfl rfl h0.symm
  · have hb : (q.isInf != VestaFp.zero) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte, Affine.toCurvePoint, Affine.inf]
    exact (hq.eq_inf_of_isInf_ne_zero h0).symm

theorem onCurve_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    onCurve (5 : Fp Pasta.q) p.toCurvePointFp := by
  rw [isOnCurve_iff] at hp
  cases hinf : p.isInf
  · simp only [toCurvePointFp, hinf, Bool.false_eq_true, ↓reduceIte, onCurve, true_or,
      true_and, forall_true_left, zero_ne_one, false_implies, and_true]
    have h := congrArg VestaFp.toFp (hp.2 hinf)
    rw [VestaFp.toFp_mul, VestaFp.toFp_add, VestaFp.toFp_mul, VestaFp.toFp_mul] at h
    have hb5 : Vesta.b.toFp = (5 : Fp Pasta.q) := VestaFp.toFp_ofNat 5
    rwa [hb5] at h
  · simp [toCurvePointFp, hinf, onCurve_inf]

theorem isOnCurve_ofCurvePointFp {q : CurvePoint (Fp Pasta.q)} (hq : onCurve (5 : Fp Pasta.q) q) :
    (Affine.ofCurvePointFp q).isOnCurve = true := by
  unfold Affine.ofCurvePointFp
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, isOnCurve_iff, Bool.false_eq_true, false_implies,
      true_and, forall_true_left]
    apply VestaFp.toFp_injective
    rw [VestaFp.toFp_mul, VestaFp.toFp_add, VestaFp.toFp_mul, VestaFp.toFp_mul,
      VestaFp.toFp_ofFp, VestaFp.toFp_ofFp, show Vesta.b.toFp = (5 : Fp Pasta.q) from VestaFp.toFp_ofNat 5]
    exact hq.2.1 h0
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte]
    exact isOnCurve_inf

theorem ofCurvePointFp_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePointFp p.toCurvePointFp = p := by
  have ⟨hinf, _⟩ := (isOnCurve_iff_onCurve p).mp hp
  cases hi : p.isInf
  · simp only [toCurvePointFp, ofCurvePointFp, hi, Bool.false_eq_true, ↓reduceIte,
      bne_self_eq_false]
    exact Affine.ext (VestaFp.ofFp_toFp p.x) (VestaFp.ofFp_toFp p.y) hi.symm
  · have h1 : ((1 : Fp Pasta.q) != 0) = true := bne_iff_ne.mpr one_ne_zero
    simp only [toCurvePointFp, ofCurvePointFp, hi, ↓reduceIte, CurvePoint.inf, h1]
    exact (hinf hi).symm

theorem toCurvePointFp_ofCurvePointFp {q : CurvePoint (Fp Pasta.q)} (hq : onCurve (5 : Fp Pasta.q) q) :
    (Affine.ofCurvePointFp q).toCurvePointFp = q := by
  unfold Affine.ofCurvePointFp
  by_cases h0 : q.isInf = 0
  · have hb : (q.isInf != 0) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, toCurvePointFp]
    exact CurvePoint.ext (VestaFp.toFp_ofFp q.x) (VestaFp.toFp_ofFp q.y) h0.symm
  · have hb : (q.isInf != 0) = true := bne_iff_ne.mpr h0
    simp only [hb, ↓reduceIte, toCurvePointFp, Affine.inf]
    exact (hq.eq_inf_of_isInf_ne_zero h0).symm

/-- Map a valid `Vesta.Affine` point to Mathlib's `(shortWeierstrass Vesta.b).toAffine.Point`. -/
def toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    (shortWeierstrass Vesta.b).toAffine.Point :=
  toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero p.toCurvePoint (onCurve_toCurvePoint hp)

/-- Map a Mathlib `(shortWeierstrass Vesta.b).toAffine.Point` back to `Vesta.Affine`. -/
def ofWeierstrass (P : (shortWeierstrass Vesta.b).toAffine.Point) : Affine :=
  Affine.ofCurvePoint (ofWeierstrassPoint P)

theorem isOnCurve_ofWeierstrass (P : (shortWeierstrass Vesta.b).toAffine.Point) :
    (ofWeierstrass P).isOnCurve = true :=
  isOnCurve_ofCurvePoint (onCurve_ofWeierstrassPoint P)

@[simp] theorem ofWeierstrass_toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    ofWeierstrass (p.toWeierstrass hp) = p := by
  unfold ofWeierstrass toWeierstrass
  rw [ofWeierstrassPoint_toWeierstrassPoint, ofCurvePoint_toCurvePoint hp]

@[simp] theorem toWeierstrass_ofWeierstrass (P : (shortWeierstrass Vesta.b).toAffine.Point) :
    (ofWeierstrass P).toWeierstrass (isOnCurve_ofWeierstrass P) = P := by
  unfold toWeierstrass ofWeierstrass
  have hEq : (ofCurvePoint (ofWeierstrassPoint P)).toCurvePoint = ofWeierstrassPoint P :=
    toCurvePoint_ofCurvePoint (onCurve_ofWeierstrassPoint P)
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
          (ofCurvePoint (ofWeierstrassPoint P)).toCurvePoint
          (onCurve_toCurvePoint (isOnCurve_ofWeierstrass P)) =
        toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
          (ofWeierstrassPoint P) (onCurve_ofWeierstrassPoint P) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_ofWeierstrassPoint]

theorem toWeierstrass_injective {p q : Affine} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true)
    (h : p.toWeierstrass hp = q.toWeierstrass hq) : p = q := by
  have h' := congrArg ofWeierstrass h
  simpa [ofWeierstrass_toWeierstrass] using h'

@[simp] theorem toWeierstrass_inf : Affine.inf.toWeierstrass isOnCurve_inf = 0 := by
  simp [toWeierstrass, toCurvePoint, Affine.inf]

theorem toCurvePoint_neg (p : Affine) : p.neg.toCurvePoint = pointNeg p.toCurvePoint := by
  cases hi : p.isInf
  · simp [Affine.neg, Affine.toCurvePoint, hi, pointNeg]
  · simp [Affine.neg, Affine.toCurvePoint, hi, pointNeg, CurvePoint.inf]

theorem isOnCurve_neg {p : Affine} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true := by
  rw [isOnCurve_iff_onCurve] at hp ⊢
  refine ⟨fun h => ?_, ?_⟩
  · have hi : p.isInf = true := by
      cases hpInf : p.isInf <;> simp [Affine.neg, hpInf] at h
      rfl
    have heq : p.neg = p := by simp [Affine.neg, hi]
    rw [heq]; exact hp.1 hi
  · rw [toCurvePoint_neg]
    exact onCurve_pointNeg hp.2

@[simp] theorem toWeierstrass_neg (p : Affine) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) := by
  unfold toWeierstrass
  have hEq : p.neg.toCurvePoint = pointNeg p.toCurvePoint := toCurvePoint_neg p
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero p.neg.toCurvePoint
          (onCurve_toCurvePoint (isOnCurve_neg hp)) =
        toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (pointNeg p.toCurvePoint)
          (onCurve_pointNeg (onCurve_toCurvePoint hp)) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_neg]

end Affine

namespace Jacobian

@[simp] theorem mkFp_x (x y z : VestaFp) : (mkFp x y z).x = x := by
  cases x with | mk v hx => cases v; rfl

@[simp] theorem mkFp_y (x y z : VestaFp) : (mkFp x y z).y = y := by
  cases y with | mk v hy => cases v; rfl

@[simp] theorem mkFp_z (x y z : VestaFp) : (mkFp x y z).z = z := by
  cases z with | mk v hz => cases v; rfl

theorem mkFp_xyz (p : Jacobian) : mkFp p.x p.y p.z = p := by
  cases p; rfl

@[ext] theorem ext {p q : Jacobian} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p = q := by
  rw [← mkFp_xyz p, ← mkFp_xyz q, hx, hy, hz]

theorem isInf_iff (p : Jacobian) : p.isInf = true ↔ p.z = 0 := by
  have h : p.isInf = limbs4IsZero p.z.val := rfl
  rw [h, VestaFp.limbs4IsZero_val_iff]

theorem isOnCurve_iff (p : Jacobian) : p.isOnCurve = true ↔ jacOnCurve Vesta.b p.x p.y p.z := by
  unfold Jacobian.isOnCurve jacOnCurve
  by_cases hinf : p.isInf = true
  · have hz : p.z = 0 := (isInf_iff p).mp hinf
    simp [hinf, hz]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hz : p.z ≠ 0 := fun h => hinf ((isInf_iff p).mpr h)
    simp only [hinfF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, VestaFp.sqr_eq_mul, hz,
      ne_eq, not_false_eq_true, forall_true_left]

theorem toCurvePoint_toAffine (p : Jacobian) :
    p.toAffine.toCurvePoint = jacToCurvePoint p.x p.y p.z := by
  unfold Jacobian.toAffine Affine.toCurvePoint jacToCurvePoint
  by_cases hinf : p.isInf = true
  · have hz : p.z = 0 := (isInf_iff p).mp hinf
    simp [hinf, hz, Affine.inf]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hz : p.z ≠ 0 := fun h => hinf ((isInf_iff p).mpr h)
    simp only [hinfF, Bool.false_eq_true, ↓reduceIte, hz, VestaFp.sqr_eq_mul, VestaFp.zero_eq]

theorem isOnCurve_toAffine {p : Jacobian} (hp : p.isOnCurve = true) :
    p.toAffine.isOnCurve = true := by
  rw [Affine.isOnCurve_iff_onCurve]
  refine ⟨fun hinf => ?_, ?_⟩
  · unfold Jacobian.toAffine at hinf ⊢
    by_cases hi : p.isInf = true
    · simp [hi]
    · simp [hi] at hinf
  · rw [toCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]
    exact (isOnCurve_iff p).mp hp

theorem isOnCurve_inf : Jacobian.inf.isOnCurve = true := by
  rw [isOnCurve_iff]
  simp [Jacobian.inf, jacOnCurve]

theorem isOnCurve_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.isOnCurve = true := by
  unfold Affine.toJacobian
  cases hinf : p.isInf
  · rw [isOnCurve_iff]
    simp only [Bool.false_eq_true, ↓reduceIte, mkFp_x, mkFp_y, mkFp_z, jacOnCurve, VestaFp.one_eq]
    intro _
    have h := ((Affine.isOnCurve_iff p).mp hp).2 hinf
    calc
      p.y * p.y = p.x * p.x * p.x + Vesta.b := h
      _ = p.x * p.x * p.x + Vesta.b * ((1 : VestaFp) * 1 * (1 * 1) * (1 * 1)) := by ring
  · exact isOnCurve_inf

theorem isOnCurve_generator : Jacobian.generator.isOnCurve = true :=
  isOnCurve_ofAffine Affine.isOnCurve_generator

theorem toAffine_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.toAffine = p := by
  unfold Affine.toJacobian Jacobian.toAffine
  cases hinf : p.isInf
  · have h1 : (mkFp p.x p.y 1).isInf = false := by
      rw [Bool.eq_false_iff, ne_eq, isInf_iff, mkFp_z]
      exact one_ne_zero
    simp only [Bool.false_eq_true, ↓reduceIte, VestaFp.one_eq, h1, mkFp_x, mkFp_y, mkFp_z,
      VestaFp.sqr_eq_mul, inv_one, mul_one]
    exact Affine.ext rfl rfl hinf.symm
  · have hinfJ : Jacobian.inf.isInf = true := by
      rw [isInf_iff]; rfl
    simp only [↓reduceIte, hinfJ]
    exact (((Affine.isOnCurve_iff_onCurve p).mp hp).1 hinf).symm

/-- Map a valid `Vesta.Jacobian` point to Mathlib's `(shortWeierstrass Vesta.b).toAffine.Point`. -/
def toWeierstrass (p : Jacobian) (hp : p.isOnCurve = true) :
    (shortWeierstrass Vesta.b).toAffine.Point :=
  p.toAffine.toWeierstrass (isOnCurve_toAffine hp)

@[simp] theorem toWeierstrass_toAffine (p : Jacobian) (hp : p.isOnCurve = true) :
    p.toAffine.toWeierstrass (isOnCurve_toAffine hp) = p.toWeierstrass hp := rfl

@[simp] theorem toWeierstrass_inf : Jacobian.inf.toWeierstrass isOnCurve_inf = 0 := by
  have h : Jacobian.inf.toAffine = Affine.inf := by
    have hi : Jacobian.inf.isInf = true := by rw [isInf_iff]; rfl
    simp [Jacobian.toAffine, hi]
  unfold toWeierstrass
  simp only [h, Affine.toWeierstrass_inf]

@[simp] theorem toWeierstrass_ofAffine (p : Affine) (hp : p.isOnCurve = true) :
    p.toJacobian.toWeierstrass (isOnCurve_ofAffine hp) = p.toWeierstrass hp := by
  unfold toWeierstrass
  simp only [toAffine_ofAffine hp]

theorem eq_iff_toAffine (p q : Jacobian) : p.eq q = true ↔ p.toAffine = q.toAffine := by
  have hinj : p.toAffine = q.toAffine ↔ p.toAffine.toCurvePoint = q.toAffine.toCurvePoint := by
    constructor
    · intro h; rw [h]
    · intro h
      unfold Jacobian.toAffine at h ⊢
      unfold Affine.toCurvePoint at h
      by_cases hp : p.isInf = true <;> by_cases hq : q.isInf = true
      · simp [hp, hq]
      · simp [hp, hq, Affine.inf, CurvePoint.inf] at h
      · simp [hp, hq, Affine.inf, CurvePoint.inf] at h
      · simp only [hp, hq, ↓reduceIte, Bool.false_eq_true, CurvePoint.mk.injEq] at h ⊢
        exact Affine.ext h.1 h.2.1 rfl
  rw [hinj, toCurvePoint_toAffine, toCurvePoint_toAffine, jacEq_iff]
  unfold Jacobian.eq
  by_cases hp : p.isInf = true
  · have hpz : p.z = 0 := (isInf_iff p).mp hp
    simp only [hp, ↓reduceIte, hpz, isInf_iff]
  · have hpF : p.isInf = false := Bool.eq_false_iff.mpr hp
    have hpz : p.z ≠ 0 := fun h => hp ((isInf_iff p).mpr h)
    by_cases hq : q.isInf = true
    · have hqz : q.z = 0 := (isInf_iff q).mp hq
      simp [hpF, hq, hpz, hqz]
    · have hqF : q.isInf = false := Bool.eq_false_iff.mpr hq
      have hqz : q.z ≠ 0 := fun h => hq ((isInf_iff q).mpr h)
      simp only [hpF, hqF, Bool.false_eq_true, ↓reduceIte, hpz, hqz, ne_eq, not_false_eq_true,
        true_and, VestaFp.sqr_eq_mul]
      by_cases hx : p.x * (q.z * q.z) = q.x * (p.z * p.z)
      · simp [hx]
      · have hxb : (p.x * (q.z * q.z) != q.x * (p.z * p.z)) = true := bne_iff_ne.mpr hx
        simp [hxb, hx]

theorem eq_iff_toWeierstrass {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    p.eq q = true ↔ p.toWeierstrass hp = q.toWeierstrass hq := by
  rw [eq_iff_toAffine]
  constructor
  · intro h; unfold toWeierstrass; simp only [h]
  · intro h; exact Affine.toWeierstrass_injective (isOnCurve_toAffine hp) (isOnCurve_toAffine hq) h

private theorem neg_coords (p : Jacobian) :
    (p.neg.x, p.neg.y, p.neg.z) = (p.x, -p.y, p.z) := by
  cases p; rfl

theorem toCurvePoint_toAffine_neg (p : Jacobian) :
    p.neg.toAffine.toCurvePoint = pointNeg p.toAffine.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine]
  have h := neg_coords p
  have hx : p.neg.x = p.x := congrArg Prod.fst h
  have hy : p.neg.y = -p.y := congrArg (fun t => t.2.1) h
  have hz : p.neg.z = p.z := congrArg (fun t => t.2.2) h
  rw [hx, hy, hz, jacToCurvePoint_neg]

theorem isOnCurve_neg {p : Jacobian} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_neg]
  exact onCurve_pointNeg (by rw [toCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]; exact (isOnCurve_iff p).mp hp)

theorem toAffine_neg {p : Jacobian} (hp : p.isOnCurve = true) :
    p.neg.toAffine = p.toAffine.neg := by
  rw [← Affine.ofCurvePoint_toCurvePoint (isOnCurve_toAffine (isOnCurve_neg hp)),
    ← Affine.ofCurvePoint_toCurvePoint (Affine.isOnCurve_neg (isOnCurve_toAffine hp)),
    toCurvePoint_toAffine_neg, Affine.toCurvePoint_neg]

@[simp] theorem toWeierstrass_neg (p : Jacobian) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) := by
  unfold toWeierstrass
  have hneg := toAffine_neg hp
  have hcongr :
      p.neg.toAffine.toWeierstrass (isOnCurve_toAffine (isOnCurve_neg hp)) =
        p.toAffine.neg.toWeierstrass (Affine.isOnCurve_neg (isOnCurve_toAffine hp)) := by
    simp only [hneg]
  rw [hcongr, Affine.toWeierstrass_neg]

private def ofTriple (t : VestaFp × VestaFp × VestaFp) : Jacobian :=
  mkFp t.1 t.2.1 t.2.2

@[simp] private theorem ofTriple_x (t : VestaFp × VestaFp × VestaFp) :
    (ofTriple t).x = t.1 := mkFp_x ..

@[simp] private theorem ofTriple_y (t : VestaFp × VestaFp × VestaFp) :
    (ofTriple t).y = t.2.1 := mkFp_y ..

@[simp] private theorem ofTriple_z (t : VestaFp × VestaFp × VestaFp) :
    (ofTriple t).z = t.2.2 := mkFp_z ..

private theorem double_eq_jacDouble (p : Jacobian) :
    p.double = ofTriple (jacDouble p.x p.y p.z) := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  dsimp (config := { zeta := false }) only [Jacobian.double, jacDouble, Jacobian.x, Jacobian.y,
    Jacobian.z]
  set px : VestaFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
  set py : VestaFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
  set pz : VestaFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
  have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ pz = 0 :=
    VestaFp.limbs4IsZero_val_iff pz
  have hyIff : ((y0 ||| y1 ||| y2 ||| y3) == 0) = true ↔ py = 0 :=
    VestaFp.limbs4IsZero_val_iff py
  by_cases hcond : pz = 0 ∨ py = 0
  · have hb : (((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp only [hb, hcond, ↓reduceIte, Jacobian.inf, ofTriple, VestaFp.one_eq, VestaFp.zero_eq]
  · have hb : ¬(((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp (config := { zeta := false }) only [hb, hcond, ↓reduceIte, VestaFp.sqr_eq_mul,
      VestaFp.double_eq_add]
    rfl

theorem toCurvePoint_toAffine_double (p : Jacobian) :
    p.double.toAffine.toCurvePoint = pointDouble p.toAffine.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine, double_eq_jacDouble p,
    ofTriple_x, ofTriple_y, ofTriple_z, jacToCurvePoint_double Pasta.three_lt_q]

theorem isOnCurve_double {p : Jacobian} (hp : p.isOnCurve = true) : p.double.isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_double]
  exact onCurve_pointDouble (by rw [toCurvePoint_toAffine, ← jacOnCurve_iff_onCurve_toCurvePoint]; exact (isOnCurve_iff p).mp hp)

theorem toWeierstrass_double (p : Jacobian) (hp : p.isOnCurve = true) :
    p.double.toWeierstrass (isOnCurve_double hp) =
      p.toWeierstrass hp + p.toWeierstrass hp := by
  unfold toWeierstrass Affine.toWeierstrass
  have hEq : p.double.toAffine.toCurvePoint = pointDouble p.toAffine.toCurvePoint :=
    toCurvePoint_toAffine_double p
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero p.double.toAffine.toCurvePoint
          (Affine.onCurve_toCurvePoint (isOnCurve_toAffine (isOnCurve_double hp))) =
        toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (pointDouble p.toAffine.toCurvePoint)
          (onCurve_pointDouble (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_double]

private theorem ite_ofTriple_congr {c : Prop} {d1 d2 : Decidable c}
    {a1 b1 : Jacobian} {a2 b2 : VestaFp × VestaFp × VestaFp}
    (ha : a1 = ofTriple a2) (hb : b1 = ofTriple b2) :
    @ite _ c d1 a1 b1 = ofTriple (@ite _ c d2 a2 b2) := by
  by_cases h : c <;> simp only [h, ↓reduceIte, ha, hb]

private theorem addMixed_eq_jacAddMixed (p : Jacobian) (q : Affine) :
    p.addMixed q = ofTriple (jacAddMixed p.x p.y p.z q.x q.y q.isInf) := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  cases q with | mk qx qy qInf =>
  dsimp (config := { zeta := false }) only [Jacobian.addMixed, jacAddMixed, Jacobian.x, Jacobian.y,
    Jacobian.z]
  cases qInf
  · simp (config := { zeta := false }) only [Bool.false_eq_true, ↓reduceIte]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      VestaFp.limbs4IsZero_val_iff p'.z
    by_cases hZ : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZ
      have hZ' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0 := hZ
      simp (config := { zeta := false }) only [hb, hZ', ↓reduceIte, ofTriple, VestaFp.one_eq]
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZ (hzIff.mp h))
      have hZ' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0) := hZ
      simp (config := { zeta := false }) only [hb, Bool.false_eq_true, hZ', ↓reduceIte,
        VestaFp.sqr_eq_mul, VestaFp.double_eq_add, VestaFp.limbs4IsZero_val_iff]
      apply ite_ofTriple_congr
      · exact ite_ofTriple_congr (double_eq_jacDouble p') rfl
      · rfl
  · simp (config := { zeta := false }) only [↓reduceIte, ofTriple]
    exact (mkFp_xyz _).symm

theorem toCurvePoint_toAffine_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine, addMixed_eq_jacAddMixed p q,
    ofTriple_x, ofTriple_y, ofTriple_z]
  have hq' : q.isInf = false → q.y * q.y = q.x * q.x * q.x + Vesta.b :=
    ((Affine.isOnCurve_iff q).mp hq).2
  have hres := jacToCurvePoint_addMixed Pasta.three_lt_q p.x p.y p.z q.x q.y q.isInf
    ((isOnCurve_iff p).mp hp) hq'
  simpa [Affine.toCurvePoint, VestaFp.zero_eq] using hres

theorem isOnCurve_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_addMixed hp hq]
  exact onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
    (Affine.onCurve_toCurvePoint hq)

theorem toWeierstrass_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toWeierstrass (isOnCurve_addMixed hp hq) =
      p.toWeierstrass hp + q.toWeierstrass hq := by
  unfold toWeierstrass Affine.toWeierstrass
  have hEq : (p.addMixed q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toCurvePoint :=
    toCurvePoint_toAffine_addMixed hp hq
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (p.addMixed q).toAffine.toCurvePoint
          (Affine.onCurve_toCurvePoint (isOnCurve_toAffine (isOnCurve_addMixed hp hq))) =
        toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
          (pointAdd p.toAffine.toCurvePoint q.toCurvePoint)
          (onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
            (Affine.onCurve_toCurvePoint hq)) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_add]

private theorem add_eq_jacAdd (p q : Jacobian) :
    p.add q = ofTriple (jacAdd p.x p.y p.z q.x q.y q.z) := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  dsimp (config := { zeta := false }) only [Jacobian.add, jacAdd]
  by_cases hZq : q.z = 0
  · have hqInf : q.isInf = true := (isInf_iff q).mpr hZq
    simp (config := { zeta := false }) only [hqInf, hZq, ↓reduceIte, ofTriple]
    exact (mkFp_xyz _).symm
  · have hqInf : q.isInf = false := by
      rw [Bool.eq_false_iff, ne_eq, isInf_iff]; exact hZq
    simp (config := { zeta := false }) only [hqInf, Bool.false_eq_true, ↓reduceIte, hZq]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      VestaFp.limbs4IsZero_val_iff p'.z
    by_cases hZp : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZp
      have hZp' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0 := hZp
      simp (config := { zeta := false }) only [hb, Jacobian.z, hZp', ↓reduceIte, ofTriple]
      exact (mkFp_xyz q).symm
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZp (hzIff.mp h))
      have hZp' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0) := hZp
      simp (config := { zeta := false }) only [hb, Bool.false_eq_true, Jacobian.z, hZp', ↓reduceIte,
        VestaFp.sqr_eq_mul, VestaFp.double_eq_add, VestaFp.limbs4IsZero_val_iff]
      apply ite_ofTriple_congr
      · exact ite_ofTriple_congr (double_eq_jacDouble p') rfl
      · rfl

theorem toCurvePoint_toAffine_add {p q : Jacobian}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint := by
  rw [toCurvePoint_toAffine, toCurvePoint_toAffine, toCurvePoint_toAffine, add_eq_jacAdd p q,
    ofTriple_x, ofTriple_y, ofTriple_z]
  exact jacToCurvePoint_add Pasta.three_lt_q p.x p.y p.z q.x q.y q.z
    ((isOnCurve_iff p).mp hp) ((isOnCurve_iff q).mp hq)

theorem isOnCurve_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).isOnCurve = true := by
  rw [isOnCurve_iff, jacOnCurve_iff_onCurve_toCurvePoint, ← toCurvePoint_toAffine,
    toCurvePoint_toAffine_add hp hq]
  exact onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
    (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hq))

theorem toWeierstrass_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toWeierstrass (isOnCurve_add hp hq) =
      p.toWeierstrass hp + q.toWeierstrass hq := by
  unfold toWeierstrass Affine.toWeierstrass
  have hEq : (p.add q).toAffine.toCurvePoint =
      pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint :=
    toCurvePoint_toAffine_add hp hq
  have hcongr :
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (p.add q).toAffine.toCurvePoint
          (Affine.onCurve_toCurvePoint (isOnCurve_toAffine (isOnCurve_add hp hq))) =
        toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
          (pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint)
          (onCurve_pointAdd (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hp))
            (Affine.onCurve_toCurvePoint (isOnCurve_toAffine hq))) := by
    simp only [hEq]
  rw [hcongr, toWeierstrassPoint_add]

theorem isOnCurve_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).isOnCurve = true :=
  isOnCurve_add hp (isOnCurve_neg hq)

theorem toWeierstrass_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).toWeierstrass (isOnCurve_sub hp hq) =
      p.toWeierstrass hp - q.toWeierstrass hq := by
  unfold Jacobian.sub
  rw [toWeierstrass_add hp (isOnCurve_neg hq), toWeierstrass_neg q hq, sub_eq_add_neg]

private theorem scalarMulLimbs4_spec {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    ∃ (hres : (p.scalarMulLimbs4 s).isOnCurve = true),
      (p.scalarMulLimbs4 s).toWeierstrass hres = s.toNat • p.toWeierstrass hp := by
  unfold Jacobian.scalarMulLimbs4
  by_cases hinf : p.isInf = true
  · have hret :
        (Id.run do
          if p.isInf then return inf
          let mut acc := inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.add p
          return acc) = inf := by simp [hinf]
    rw [hret]
    refine ⟨isOnCurve_inf, ?_⟩
    have hp0 : p.toWeierstrass hp = 0 := by
      unfold toWeierstrass
      have haff : p.toAffine = Affine.inf := by simp [Jacobian.toAffine, hinf]
      simp only [haff, Affine.toWeierstrass_inf]
    rw [toWeierstrass_inf, hp0, smul_zero]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hloop :
        (Id.run do
          if p.isInf then return inf
          let mut acc := inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.add p
          return acc) =
        (Id.run do
          let mut acc := inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.add p
          return acc) := by
      simp only [hinfF, Bool.false_eq_true, ↓reduceIte]
    rw [hloop]
    exact limbs4ScalarMulLoop_spec
      (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
      inf isOnCurve_inf toWeierstrass_inf
      Jacobian.double (fun x => x.add p) (p.toWeierstrass hp)
      (fun _ hx => isOnCurve_double hx)
      (fun x hx => toWeierstrass_double x hx)
      (fun _ hx => isOnCurve_add hx hp)
      (fun _ hx => toWeierstrass_add hx hp)
      s

theorem isOnCurve_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  (scalarMulLimbs4_spec hp s).1

theorem toWeierstrass_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  (scalarMulLimbs4_spec hp s).2

theorem isOnCurve_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).isOnCurve = true :=
  isOnCurve_scalarMulLimbs4 hp s.toLimbs4

theorem toWeierstrass_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).toWeierstrass (isOnCurve_scalarMul hp s) =
      s.toNat • p.toWeierstrass hp :=
  toWeierstrass_scalarMulLimbs4 hp s.toLimbs4

theorem isOnCurve_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  isOnCurve_scalarMul hp (PallasFp.ofNat n)

theorem toWeierstrass_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (isOnCurve_scalarMulNat hp n) =
      (n % Pasta.p) • p.toWeierstrass hp := by
  unfold Jacobian.scalarMulNat
  rw [toWeierstrass_scalarMul hp (PallasFp.ofNat n), PallasFp.toNat_natCast]

end Jacobian

private theorem Affine.scalarMulLimbs4_spec {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    ∃ (hres : (p.scalarMulLimbs4 s).isOnCurve = true),
      (p.scalarMulLimbs4 s).toWeierstrass hres = s.toNat • p.toWeierstrass hp := by
  unfold Affine.scalarMulLimbs4
  by_cases hinf : p.isInf = true
  · have hret :
        (Id.run do
          if p.isInf then return Jacobian.inf
          let mut acc := Jacobian.inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.addMixed p
          return acc) = Jacobian.inf := by simp [hinf]
    rw [hret]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    have hpInf : p = Affine.inf := ((Affine.isOnCurve_iff_onCurve p).mp hp).1 hinf
    have hp0 : p.toWeierstrass hp = 0 := by subst hpInf; exact Affine.toWeierstrass_inf
    rw [Jacobian.toWeierstrass_inf, hp0, smul_zero]
  · have hinfF : p.isInf = false := Bool.eq_false_iff.mpr hinf
    have hloop :
        (Id.run do
          if p.isInf then return Jacobian.inf
          let mut acc := Jacobian.inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.addMixed p
          return acc) =
        (Id.run do
          let mut acc := Jacobian.inf
          let limbs : Array UInt64 := #[s.l3, s.l2, s.l1, s.l0]
          for limb in limbs do
            for i in [:64] do
              acc := acc.double
              if ((limb >>> (63 - i).toUInt64) &&& 1) != 0 then
                acc := acc.addMixed p
          return acc) := by
      simp only [hinfF, Bool.false_eq_true, ↓reduceIte]
    rw [hloop]
    exact limbs4ScalarMulLoop_spec
      (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
      Jacobian.inf Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
      Jacobian.double (fun x => x.addMixed p) (p.toWeierstrass hp)
      (fun _ hx => Jacobian.isOnCurve_double hx)
      (fun x hx => Jacobian.toWeierstrass_double x hx)
      (fun _ hx => Jacobian.isOnCurve_addMixed hx hp)
      (fun _ hx => Jacobian.toWeierstrass_addMixed hx hp)
      s

theorem Affine.isOnCurve_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  (Affine.scalarMulLimbs4_spec hp s).1

theorem Affine.toWeierstrass_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (Affine.isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  (Affine.scalarMulLimbs4_spec hp s).2

theorem Affine.isOnCurve_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).isOnCurve = true :=
  Affine.isOnCurve_scalarMulLimbs4 hp s.toLimbs4

theorem Affine.toWeierstrass_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).toWeierstrass (Affine.isOnCurve_scalarMul hp s) =
      s.toNat • p.toWeierstrass hp :=
  Affine.toWeierstrass_scalarMulLimbs4 hp s.toLimbs4

theorem Affine.isOnCurve_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  Affine.isOnCurve_scalarMul hp (PallasFp.ofNat n)

theorem Affine.toWeierstrass_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (Affine.isOnCurve_scalarMulNat hp n) =
      (n % Pasta.p) • p.toWeierstrass hp := by
  unfold Affine.scalarMulNat
  rw [Affine.toWeierstrass_scalarMul hp (PallasFp.ofNat n), PallasFp.toNat_natCast]

private theorem batchToAffine_spec (pts : Array Jacobian) :
    ∃ (hsz : (batchToAffine pts).size = pts.size),
      ∀ (i : Nat) (hi : i < pts.size),
        (batchToAffine pts)[i]'(hsz ▸ hi) = pts[i].toAffine := by
  let _ : Inhabited VestaFp := ⟨0⟩
  have hspec := batchToAffineLoop_spec (F := VestaFp) (J := Jacobian) (A := Affine)
    Jacobian.isInf Jacobian.z
    (fun p h => by rw [Bool.eq_false_iff, ne_eq, Jacobian.isInf_iff] at h; exact h)
    Affine.inf (fun p zInv => ⟨p.x * zInv.sqr, p.y * (zInv.sqr * zInv), false⟩)
    Jacobian.toAffine
    (fun p => by unfold Jacobian.toAffine; rfl)
    pts
  exact hspec

theorem batchToAffine_size (pts : Array Jacobian) : (batchToAffine pts).size = pts.size :=
  (batchToAffine_spec pts).1

theorem batchToAffine_getElem (pts : Array Jacobian) (i : Nat) (hi : i < pts.size) :
    (batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi) = pts[i].toAffine :=
  (batchToAffine_spec pts).2 i hi

theorem batchToAffine_eq_map (pts : Array Jacobian) :
    batchToAffine pts = pts.map Jacobian.toAffine := by
  apply Array.ext
  · simp [batchToAffine_size]
  · intro i hi1 hi2
    rw [Array.getElem_map]
    exact batchToAffine_getElem pts i (by simpa [batchToAffine_size] using hi1)

theorem batchToAffine_isOnCurve (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).isOnCurve = true := by
  rw [batchToAffine_getElem pts i hi]
  exact Jacobian.isOnCurve_toAffine hp

theorem batchToAffine_toWeierstrass (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).toWeierstrass
      (batchToAffine_isOnCurve pts i hi hp) = pts[i].toWeierstrass hp := by
  have heq := batchToAffine_getElem pts i hi
  simp only [heq]
  rfl

end Vesta

end Lurk
