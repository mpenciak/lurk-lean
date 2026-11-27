module

public import LurkProofs.Curve.Model

/-!
# Formal equivalence of native Pasta elliptic curve operations (`Pallas` and `Vesta`)

Specializes the shared proof-side `FpBridgeModel` and `FlatCurveModel` in `LurkProofs/Curve/Model.lean`
to `Pallas` (`F = PallasFp`, scalar field `VestaFp`, `b = 5`) and `Vesta` (`F = VestaFp`, scalar
field `PallasFp`, `b = 5`), exposing every native curve equivalence theorem as a thin wrapper.
-/

@[expose] public section

namespace Lurk

/-! ## `PallasFp` and `VestaFp` bridge specializations -/

@[simp] theorem PallasFp.zero_eq : PallasFp.zero = 0 := rfl
@[simp] theorem PallasFp.one_eq : PallasFp.one = 1 := rfl
@[simp] theorem PallasFp.neg_eq (a : PallasFp) : PallasFp.neg a = -a := rfl

theorem PallasFp.sqr_eq_mul (a : PallasFp) : a.sqr = a * a :=
  PallasFp.toZMod_injective (by rw [PallasFp.toZMod_sqr, PallasFp.toZMod_mul, sq])

theorem PallasFp.double_eq_add (a : PallasFp) : a.double = a + a := rfl

theorem PallasFp.ofFp_eq_ofNat (x : Fp Pasta.p) : PallasFp.ofFp x = PallasFp.ofNat x.val := by
  apply PallasFp.ext
  unfold PallasFp.ofFp PallasFp.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt x.isLt]

def PallasFp.fpBridge : FpBridgeModel PallasFp where
  val := PallasFp.val
  val_inj := PallasFp.ext
  val_zero := rfl
  ofNat := PallasFp.ofNat
  toNat_ofNat := PallasFp.toNat_natCast
  ofNat_toNat := PallasFp.cast_toNat
  ofFp := PallasFp.ofFp
  ofFp_eq_ofNat := PallasFp.ofFp_eq_ofNat
  toFp := PallasFp.toFp
  toFp_val _ := rfl
  sqr := PallasFp.sqr
  sqr_eq_mul := PallasFp.sqr_eq_mul
  double := PallasFp.double
  double_eq_add := PallasFp.double_eq_add

theorem PallasFp.limbs4IsZero_val_iff (a : PallasFp) : limbs4IsZero a.val = true ↔ a = 0 :=
  PallasFp.fpBridge.limbs4IsZero_val_iff a

theorem PallasFp.ofFp_toFp (x : PallasFp) : PallasFp.ofFp x.toFp = x :=
  PallasFp.fpBridge.ofFp_toFp x

theorem PallasFp.toFp_ofFp (x : Fp Pasta.p) : (PallasFp.ofFp x).toFp = x :=
  PallasFp.fpBridge.toFp_ofFp x

theorem PallasFp.toFp_zero : (0 : PallasFp).toFp = (0 : Fp Pasta.p) :=
  PallasFp.fpBridge.toFp_zero

theorem PallasFp.toFp_add (a b : PallasFp) : (a + b).toFp = a.toFp + b.toFp :=
  PallasFp.fpBridge.toFp_add a b

theorem PallasFp.toFp_mul (a b : PallasFp) : (a * b).toFp = a.toFp * b.toFp :=
  PallasFp.fpBridge.toFp_mul a b

theorem PallasFp.toFp_ofNat (n : ℕ) : (PallasFp.ofNat n).toFp = (n : Fp Pasta.p) :=
  PallasFp.fpBridge.toFp_ofNat n

theorem PallasFp.toFp_injective : Function.Injective PallasFp.toFp :=
  PallasFp.fpBridge.toFp_injective

@[simp] theorem VestaFp.zero_eq : VestaFp.zero = 0 := rfl
@[simp] theorem VestaFp.one_eq : VestaFp.one = 1 := rfl
@[simp] theorem VestaFp.neg_eq (a : VestaFp) : VestaFp.neg a = -a := rfl

theorem VestaFp.sqr_eq_mul (a : VestaFp) : a.sqr = a * a :=
  VestaFp.toZMod_injective (by rw [VestaFp.toZMod_sqr, VestaFp.toZMod_mul, sq])

theorem VestaFp.double_eq_add (a : VestaFp) : a.double = a + a := rfl

theorem VestaFp.ofFp_eq_ofNat (x : Fp Pasta.q) : VestaFp.ofFp x = VestaFp.ofNat x.val := by
  apply VestaFp.ext
  unfold VestaFp.ofFp VestaFp.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt x.isLt]

def VestaFp.fpBridge : FpBridgeModel VestaFp where
  val := VestaFp.val
  val_inj := VestaFp.ext
  val_zero := rfl
  ofNat := VestaFp.ofNat
  toNat_ofNat := VestaFp.toNat_natCast
  ofNat_toNat := VestaFp.cast_toNat
  ofFp := VestaFp.ofFp
  ofFp_eq_ofNat := VestaFp.ofFp_eq_ofNat
  toFp := VestaFp.toFp
  toFp_val _ := rfl
  sqr := VestaFp.sqr
  sqr_eq_mul := VestaFp.sqr_eq_mul
  double := VestaFp.double
  double_eq_add := VestaFp.double_eq_add

theorem VestaFp.limbs4IsZero_val_iff (a : VestaFp) : limbs4IsZero a.val = true ↔ a = 0 :=
  VestaFp.fpBridge.limbs4IsZero_val_iff a

theorem VestaFp.ofFp_toFp (x : VestaFp) : VestaFp.ofFp x.toFp = x :=
  VestaFp.fpBridge.ofFp_toFp x

theorem VestaFp.toFp_ofFp (x : Fp Pasta.q) : (VestaFp.ofFp x).toFp = x :=
  VestaFp.fpBridge.toFp_ofFp x

theorem VestaFp.toFp_zero : (0 : VestaFp).toFp = (0 : Fp Pasta.q) :=
  VestaFp.fpBridge.toFp_zero

theorem VestaFp.toFp_add (a b : VestaFp) : (a + b).toFp = a.toFp + b.toFp :=
  VestaFp.fpBridge.toFp_add a b

theorem VestaFp.toFp_mul (a b : VestaFp) : (a * b).toFp = a.toFp * b.toFp :=
  VestaFp.fpBridge.toFp_mul a b

theorem VestaFp.toFp_ofNat (n : ℕ) : (VestaFp.ofNat n).toFp = (n : Fp Pasta.q) :=
  VestaFp.fpBridge.toFp_ofNat n

theorem VestaFp.toFp_injective : Function.Injective VestaFp.toFp :=
  VestaFp.fpBridge.toFp_injective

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

/-! ## Pallas curve (`y² = x³ + 5` over `PallasFp`, scalar field `VestaFp`) -/

namespace Pallas

namespace Jacobian

@[simp] theorem mkFp_x (x y z : PallasFp) : (mkFp x y z).x = x := by
  cases x with | mk v hx => cases v; rfl

@[simp] theorem mkFp_y (x y z : PallasFp) : (mkFp x y z).y = y := by
  cases y with | mk v hy => cases v; rfl

@[simp] theorem mkFp_z (x y z : PallasFp) : (mkFp x y z).z = z := by
  cases z with | mk v hz => cases v; rfl

theorem mkFp_xyz (p : Jacobian) : mkFp p.x p.y p.z = p := by
  cases p; rfl

theorem isInf_iff (p : Jacobian) : p.isInf = true ↔ p.z = 0 := by
  have h : p.isInf = limbs4IsZero p.z.val := rfl
  rw [h, PallasFp.limbs4IsZero_val_iff]

private theorem ite_mkFp_congr {c : Prop} {d1 d2 : Decidable c}
    {a1 b1 : Jacobian} {a2 b2 : PallasFp × PallasFp × PallasFp}
    (ha : a1 = mkFp a2.1 a2.2.1 a2.2.2) (hb : b1 = mkFp b2.1 b2.2.1 b2.2.2) :
    @ite _ c d1 a1 b1 =
      let t := @ite _ c d2 a2 b2
      mkFp t.1 t.2.1 t.2.2 := by
  by_cases h : c <;> simp only [h, ↓reduceIte, ha, hb]

theorem double_eq_jacDouble (p : Jacobian) :
    let t := jacDouble p.x p.y p.z
    p.double = mkFp t.1 t.2.1 t.2.2 := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  unfold Jacobian.double jacDouble Jacobian.x Jacobian.y Jacobian.z
  sym_lift_lets
  set px : PallasFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
  set py : PallasFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
  set pz : PallasFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
  have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ pz = 0 := PallasFp.limbs4IsZero_val_iff pz
  have hyIff : ((y0 ||| y1 ||| y2 ||| y3) == 0) = true ↔ py = 0 := PallasFp.limbs4IsZero_val_iff py
  by_cases hcond : pz = 0 ∨ py = 0
  · have hb : (((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp only [hb, hcond, ↓reduceIte, Jacobian.inf, PallasFp.one_eq, PallasFp.zero_eq]
  · have hb : ¬(((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp only [hb, hcond, ↓reduceIte, PallasFp.sqr_eq_mul, PallasFp.double_eq_add]
    rfl

theorem addMixed_eq_jacAddMixed (p : Jacobian) (q : Affine) :
    let t := jacAddMixed p.x p.y p.z q.x q.y q.isInf
    p.addMixed q = mkFp t.1 t.2.1 t.2.2 := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  cases q with | mk qx qy qInf =>
  unfold Jacobian.addMixed jacAddMixed Jacobian.x Jacobian.y Jacobian.z
  sym_lift_lets
  cases qInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      PallasFp.limbs4IsZero_val_iff p'.z
    by_cases hZ : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZ
      have hZ' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0 := hZ
      simp only [hb, hZ', ↓reduceIte, PallasFp.one_eq]
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZ (hzIff.mp h))
      have hZ' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0) := hZ
      simp only [hb, Bool.false_eq_true, hZ', ↓reduceIte,
        PallasFp.sqr_eq_mul, PallasFp.double_eq_add, PallasFp.limbs4IsZero_val_iff]
      apply ite_mkFp_congr
      · exact ite_mkFp_congr (double_eq_jacDouble p') rfl
      · rfl
  · simp only [↓reduceIte]
    exact (mkFp_xyz _).symm

theorem add_eq_jacAdd (p q : Jacobian) :
    let t := jacAdd p.x p.y p.z q.x q.y q.z
    p.add q = mkFp t.1 t.2.1 t.2.2 := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  unfold Jacobian.add jacAdd
  sym_lift_lets
  by_cases hZq : q.z = 0
  · have hqInf : q.isInf = true := (isInf_iff q).mpr hZq
    simp only [hqInf, hZq, ↓reduceIte]
    exact (mkFp_xyz _).symm
  · have hqInf : q.isInf = false := by
      rw [Bool.eq_false_iff, ne_eq, isInf_iff]; exact hZq
    simp only [hqInf, Bool.false_eq_true, ↓reduceIte, hZq]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      PallasFp.limbs4IsZero_val_iff p'.z
    by_cases hZp : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZp
      have hZp' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0 := hZp
      simp only [hb, Jacobian.z, hZp', ↓reduceIte]
      exact (mkFp_xyz q).symm
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZp (hzIff.mp h))
      have hZp' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : PallasFp) = 0) := hZp
      simp only [hb, Bool.false_eq_true, Jacobian.z, hZp', ↓reduceIte,
        PallasFp.sqr_eq_mul, PallasFp.double_eq_add, PallasFp.limbs4IsZero_val_iff]
      apply ite_mkFp_congr
      · exact ite_mkFp_congr (double_eq_jacDouble p') rfl
      · rfl

end Jacobian

/-- Proof-side `FlatCurveModel` instance for `Pallas`. -/
def curveModel : FlatCurveModel PallasFp VestaFp Affine Jacobian where
  bridge := PallasFp.fpBridge
  three_lt := Pasta.three_lt_p
  b := Pallas.b
  b_eq_five := Pallas.b_eq_five
  b_ne_zero := Pallas.b_ne_zero
  sToLimbs4 := VestaFp.toLimbs4
  sToLimbs4_toNat _ := rfl
  sOfNat := VestaFp.ofNat
  sToNat_ofNat := VestaFp.toNat_natCast
  affMk := Affine.mk
  affX := Affine.x
  affY := Affine.y
  affIsInf := Affine.isInf
  affEta p := by cases p; rfl
  affX_mk _ _ _ := rfl
  affY_mk _ _ _ := rfl
  affIsInf_mk _ _ _ := rfl
  affInf := Affine.inf
  affInf_eq := rfl
  affGen := Affine.generator
  affGen_eq := rfl
  affIsOnCurve := Affine.isOnCurve
  affIsOnCurve_iff p := by
    cases p with | mk x y isInf =>
    cases isInf <;> simp [Affine.isOnCurve, PallasFp.sqr_eq_mul]
  affNeg := Affine.neg
  affNeg_eq p := by unfold Affine.neg; rfl
  affToCurvePoint := Affine.toCurvePoint
  affToCurvePoint_eq p := by unfold Affine.toCurvePoint; rfl
  affOfCurvePoint := Affine.ofCurvePoint
  affOfCurvePoint_eq q := by unfold Affine.ofCurvePoint; rfl
  affToCurvePointFp := Affine.toCurvePointFp
  affToCurvePointFp_eq p := by unfold Affine.toCurvePointFp; rfl
  affOfCurvePointFp := Affine.ofCurvePointFp
  affOfCurvePointFp_eq q := by unfold Affine.ofCurvePointFp; rfl
  jacX := Jacobian.x
  jacY := Jacobian.y
  jacZ := Jacobian.z
  jacMkFp := Jacobian.mkFp
  jacMkFp_x := Jacobian.mkFp_x
  jacMkFp_y := Jacobian.mkFp_y
  jacMkFp_z := Jacobian.mkFp_z
  jacMkFp_xyz := Jacobian.mkFp_xyz
  jacInf := Jacobian.inf
  jacInf_eq := rfl
  jacIsInf := Jacobian.isInf
  jacIsInf_iff := Jacobian.isInf_iff
  jacIsOnCurve := Jacobian.isOnCurve
  jacIsOnCurve_eq p := by
    unfold Jacobian.isOnCurve
    simp only [PallasFp.sqr_eq_mul]
  affToJacobian := Affine.toJacobian
  affToJacobian_eq p := by unfold Affine.toJacobian; rfl
  jacGen := Jacobian.generator
  jacGen_eq := rfl
  jacToAffine := Jacobian.toAffine
  jacToAffine_eq p := by
    unfold Jacobian.toAffine
    simp only [PallasFp.sqr_eq_mul]
  jacEq := Jacobian.eq
  jacEq_eq p q := by
    unfold Jacobian.eq
    simp only [PallasFp.sqr_eq_mul]
  jacNeg := Jacobian.neg
  jacNeg_coords p := by cases p; rfl
  jacDouble := Jacobian.double
  jacDouble_eq := Jacobian.double_eq_jacDouble
  jacAddMixed := Jacobian.addMixed
  jacAddMixed_eq := Jacobian.addMixed_eq_jacAddMixed
  jacAdd := Jacobian.add
  jacAdd_eq := Jacobian.add_eq_jacAdd
  jacSub := Jacobian.sub
  jacSub_eq _ _ := rfl
  jacScalarMulLimbs4 := Jacobian.scalarMulLimbs4
  jacScalarMulLimbs4_eq p s := by
    unfold Jacobian.scalarMulLimbs4
    by_cases h : p.isInf = true <;> simp [h]
  jacScalarMul := Jacobian.scalarMul
  jacScalarMul_eq _ _ := rfl
  jacScalarMulNat := Jacobian.scalarMulNat
  jacScalarMulNat_eq _ _ := rfl
  affScalarMulLimbs4 := Affine.scalarMulLimbs4
  affScalarMulLimbs4_eq p s := by
    unfold Affine.scalarMulLimbs4
    by_cases h : p.isInf = true <;> simp [h]
  affScalarMul := Affine.scalarMul
  affScalarMul_eq _ _ := rfl
  affScalarMulNat := Affine.scalarMulNat
  affScalarMulNat_eq _ _ := rfl
  batchToAffine := batchToAffine
  batchToAffine_eq pts := by
    unfold batchToAffine
    rfl

namespace Affine

@[ext] theorem ext {p q : Affine} (hx : p.x = q.x) (hy : p.y = q.y) (hinf : p.isInf = q.isInf) :
    p = q := curveModel.affExt hx hy hinf

theorem isOnCurve_iff (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p.x = 0 ∧ p.y = 0) ∧
      (p.isInf = false → p.y * p.y = p.x * p.x * p.x + Pallas.b) :=
  curveModel.affIsOnCurve_iff p

theorem onCurve_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    onCurve Pallas.b p.toCurvePoint :=
  curveModel.onCurve_toCurvePoint hp

theorem isOnCurve_iff_onCurve (p : Affine) :
    p.isOnCurve = true ↔ (p.isInf = true → p = Affine.inf) ∧ onCurve Pallas.b p.toCurvePoint :=
  curveModel.affIsOnCurve_iff_onCurve p

theorem isOnCurve_iff_isOnCurve_toCurvePoint (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p = Affine.inf) ∧ Lurk.isOnCurve Pallas.b p.toCurvePoint = true :=
  curveModel.affIsOnCurve_iff_isOnCurve_toCurvePoint p

theorem isOnCurve_inf : Affine.inf.isOnCurve = true :=
  curveModel.affIsOnCurve_inf

theorem isOnCurve_generator : Affine.generator.isOnCurve = true :=
  curveModel.affIsOnCurve_generator

theorem isOnCurve_ofCurvePoint {q : CurvePoint PallasFp} (hq : onCurve Pallas.b q) :
    (Affine.ofCurvePoint q).isOnCurve = true :=
  curveModel.affIsOnCurve_ofCurvePoint hq

theorem ofCurvePoint_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePoint p.toCurvePoint = p :=
  curveModel.affOfCurvePoint_toCurvePoint hp

theorem toCurvePoint_ofCurvePoint {q : CurvePoint PallasFp} (hq : onCurve Pallas.b q) :
    (Affine.ofCurvePoint q).toCurvePoint = q :=
  curveModel.affToCurvePoint_ofCurvePoint hq

theorem onCurve_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    onCurve (5 : Fp Pasta.p) p.toCurvePointFp :=
  curveModel.onCurve_toCurvePointFp hp

theorem isOnCurve_ofCurvePointFp {q : CurvePoint (Fp Pasta.p)} (hq : onCurve (5 : Fp Pasta.p) q) :
    (Affine.ofCurvePointFp q).isOnCurve = true :=
  curveModel.affIsOnCurve_ofCurvePointFp hq

theorem ofCurvePointFp_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePointFp p.toCurvePointFp = p :=
  curveModel.affOfCurvePointFp_toCurvePointFp hp

theorem toCurvePointFp_ofCurvePointFp {q : CurvePoint (Fp Pasta.p)} (hq : onCurve (5 : Fp Pasta.p) q) :
    (Affine.ofCurvePointFp q).toCurvePointFp = q :=
  curveModel.affToCurvePointFp_ofCurvePointFp hq

/-- Map a valid `Pallas.Affine` point to Mathlib's `(shortWeierstrass Pallas.b).toAffine.Point`. -/
def toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    (shortWeierstrass Pallas.b).toAffine.Point :=
  toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero p.toCurvePoint (onCurve_toCurvePoint hp)

/-- Map a Mathlib `(shortWeierstrass Pallas.b).toAffine.Point` back to `Pallas.Affine`. -/
def ofWeierstrass (P : (shortWeierstrass Pallas.b).toAffine.Point) : Affine :=
  Affine.ofCurvePoint (ofWeierstrassPoint P)

theorem isOnCurve_ofWeierstrass (P : (shortWeierstrass Pallas.b).toAffine.Point) :
    (ofWeierstrass P).isOnCurve = true :=
  curveModel.affIsOnCurve_ofWeierstrass P

@[simp] theorem ofWeierstrass_toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    ofWeierstrass (p.toWeierstrass hp) = p :=
  curveModel.affOfWeierstrass_toWeierstrass p hp

@[simp] theorem toWeierstrass_ofWeierstrass (P : (shortWeierstrass Pallas.b).toAffine.Point) :
    (ofWeierstrass P).toWeierstrass (isOnCurve_ofWeierstrass P) = P :=
  curveModel.affToWeierstrass_ofWeierstrass P

theorem toWeierstrass_injective {p q : Affine} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true)
    (h : p.toWeierstrass hp = q.toWeierstrass hq) : p = q :=
  curveModel.affToWeierstrass_injective hp hq h

@[simp] theorem toWeierstrass_inf : Affine.inf.toWeierstrass isOnCurve_inf = 0 :=
  curveModel.affToWeierstrass_inf

theorem toCurvePoint_neg (p : Affine) : p.neg.toCurvePoint = pointNeg p.toCurvePoint :=
  curveModel.affToCurvePoint_neg p

theorem isOnCurve_neg {p : Affine} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true :=
  curveModel.affIsOnCurve_neg hp

@[simp] theorem toWeierstrass_neg (p : Affine) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) :=
  curveModel.affToWeierstrass_neg p hp

end Affine

namespace Jacobian

@[ext] theorem ext {p q : Jacobian} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p = q := curveModel.jacExt hx hy hz

theorem isOnCurve_iff (p : Jacobian) : p.isOnCurve = true ↔ jacOnCurve Pallas.b p.x p.y p.z :=
  curveModel.jacIsOnCurve_iff p

theorem toCurvePoint_toAffine (p : Jacobian) :
    p.toAffine.toCurvePoint = jacToCurvePoint p.x p.y p.z :=
  curveModel.jacToCurvePoint_toAffine p

theorem isOnCurve_toAffine {p : Jacobian} (hp : p.isOnCurve = true) :
    p.toAffine.isOnCurve = true :=
  curveModel.jacIsOnCurve_toAffine hp

theorem isOnCurve_inf : Jacobian.inf.isOnCurve = true :=
  curveModel.jacIsOnCurve_inf

theorem isOnCurve_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.isOnCurve = true :=
  curveModel.jacIsOnCurve_ofAffine hp

theorem isOnCurve_generator : Jacobian.generator.isOnCurve = true :=
  isOnCurve_ofAffine Affine.isOnCurve_generator

theorem toAffine_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.toAffine = p :=
  curveModel.jacToAffine_ofAffine hp

/-- Map a valid `Pallas.Jacobian` point to Mathlib's `(shortWeierstrass Pallas.b).toAffine.Point`. -/
def toWeierstrass (p : Jacobian) (hp : p.isOnCurve = true) :
    (shortWeierstrass Pallas.b).toAffine.Point :=
  p.toAffine.toWeierstrass (isOnCurve_toAffine hp)

@[simp] theorem toWeierstrass_toAffine (p : Jacobian) (hp : p.isOnCurve = true) :
    p.toAffine.toWeierstrass (isOnCurve_toAffine hp) = p.toWeierstrass hp := rfl

@[simp] theorem toWeierstrass_inf : Jacobian.inf.toWeierstrass isOnCurve_inf = 0 :=
  curveModel.jacToWeierstrass_inf

@[simp] theorem toWeierstrass_ofAffine (p : Affine) (hp : p.isOnCurve = true) :
    p.toJacobian.toWeierstrass (isOnCurve_ofAffine hp) = p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_ofAffine p hp

theorem eq_iff_toAffine (p q : Jacobian) : p.eq q = true ↔ p.toAffine = q.toAffine :=
  curveModel.jacEq_iff_toAffine p q

theorem eq_iff_toWeierstrass {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    p.eq q = true ↔ p.toWeierstrass hp = q.toWeierstrass hq :=
  curveModel.jacEq_iff_toWeierstrass hp hq

theorem toCurvePoint_toAffine_neg (p : Jacobian) :
    p.neg.toAffine.toCurvePoint = pointNeg p.toAffine.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_neg p

theorem isOnCurve_neg {p : Jacobian} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true :=
  curveModel.jacIsOnCurve_neg hp

theorem toAffine_neg {p : Jacobian} (hp : p.isOnCurve = true) :
    p.neg.toAffine = p.toAffine.neg :=
  curveModel.jacToAffine_neg hp

@[simp] theorem toWeierstrass_neg (p : Jacobian) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) :=
  curveModel.jacToWeierstrass_neg p hp

theorem toCurvePoint_toAffine_double (p : Jacobian) :
    p.double.toAffine.toCurvePoint = pointDouble p.toAffine.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_double p

theorem isOnCurve_double {p : Jacobian} (hp : p.isOnCurve = true) : p.double.isOnCurve = true :=
  curveModel.jacIsOnCurve_double hp

theorem toWeierstrass_double (p : Jacobian) (hp : p.isOnCurve = true) :
    p.double.toWeierstrass (isOnCurve_double hp) = p.toWeierstrass hp + p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_double p hp

theorem toCurvePoint_toAffine_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toAffine.toCurvePoint = pointAdd p.toAffine.toCurvePoint q.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_addMixed hp hq

theorem isOnCurve_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).isOnCurve = true :=
  curveModel.jacIsOnCurve_addMixed hp hq

theorem toWeierstrass_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toWeierstrass (isOnCurve_addMixed hp hq) =
      p.toWeierstrass hp + q.toWeierstrass hq :=
  curveModel.jacToWeierstrass_addMixed hp hq

theorem toCurvePoint_toAffine_add {p q : Jacobian}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toAffine.toCurvePoint = pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_add hp hq

theorem isOnCurve_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).isOnCurve = true :=
  curveModel.jacIsOnCurve_add hp hq

theorem toWeierstrass_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toWeierstrass (isOnCurve_add hp hq) = p.toWeierstrass hp + q.toWeierstrass hq :=
  curveModel.jacToWeierstrass_add hp hq

theorem isOnCurve_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).isOnCurve = true :=
  curveModel.jacIsOnCurve_sub hp hq

theorem toWeierstrass_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).toWeierstrass (isOnCurve_sub hp hq) = p.toWeierstrass hp - q.toWeierstrass hq :=
  curveModel.jacToWeierstrass_sub hp hq

theorem isOnCurve_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  curveModel.jacIsOnCurve_scalarMulLimbs4 hp s

theorem toWeierstrass_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_scalarMulLimbs4 hp s

theorem isOnCurve_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).isOnCurve = true :=
  curveModel.jacIsOnCurve_scalarMul hp s

theorem toWeierstrass_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).toWeierstrass (isOnCurve_scalarMul hp s) = s.toNat • p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_scalarMul hp s

theorem isOnCurve_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  curveModel.jacIsOnCurve_scalarMulNat hp n

theorem toWeierstrass_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (isOnCurve_scalarMulNat hp n) =
      (n % Pasta.q) • p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_scalarMulNat hp n

end Jacobian

theorem Affine.isOnCurve_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  curveModel.affIsOnCurve_scalarMulLimbs4 hp s

theorem Affine.toWeierstrass_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (Affine.isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  curveModel.affToWeierstrass_scalarMulLimbs4 hp s

theorem Affine.isOnCurve_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).isOnCurve = true :=
  curveModel.affIsOnCurve_scalarMul hp s

theorem Affine.toWeierstrass_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : VestaFp) :
    (p.scalarMul s).toWeierstrass (Affine.isOnCurve_scalarMul hp s) = s.toNat • p.toWeierstrass hp :=
  curveModel.affToWeierstrass_scalarMul hp s

theorem Affine.isOnCurve_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  curveModel.affIsOnCurve_scalarMulNat hp n

theorem Affine.toWeierstrass_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (Affine.isOnCurve_scalarMulNat hp n) =
      (n % Pasta.q) • p.toWeierstrass hp :=
  curveModel.affToWeierstrass_scalarMulNat hp n

theorem batchToAffine_size (pts : Array Jacobian) : (batchToAffine pts).size = pts.size :=
  curveModel.batchToAffine_size pts

theorem batchToAffine_getElem (pts : Array Jacobian) (i : Nat) (hi : i < pts.size) :
    (batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi) = pts[i].toAffine :=
  curveModel.batchToAffine_getElem pts i hi

theorem batchToAffine_eq_map (pts : Array Jacobian) :
    batchToAffine pts = pts.map Jacobian.toAffine :=
  curveModel.batchToAffine_eq_map pts

theorem batchToAffine_isOnCurve (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).isOnCurve = true :=
  curveModel.batchToAffine_isOnCurve pts i hi hp

theorem batchToAffine_toWeierstrass (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).toWeierstrass
      (batchToAffine_isOnCurve pts i hi hp) = pts[i].toWeierstrass hp :=
  curveModel.batchToAffine_toWeierstrass pts i hi hp

end Pallas

/-! ## Vesta curve (`y² = x³ + 5` over `VestaFp`, scalar field `PallasFp`) -/

namespace Vesta

namespace Jacobian

@[simp] theorem mkFp_x (x y z : VestaFp) : (mkFp x y z).x = x := by
  cases x with | mk v hx => cases v; rfl

@[simp] theorem mkFp_y (x y z : VestaFp) : (mkFp x y z).y = y := by
  cases y with | mk v hy => cases v; rfl

@[simp] theorem mkFp_z (x y z : VestaFp) : (mkFp x y z).z = z := by
  cases z with | mk v hz => cases v; rfl

theorem mkFp_xyz (p : Jacobian) : mkFp p.x p.y p.z = p := by
  cases p; rfl

theorem isInf_iff (p : Jacobian) : p.isInf = true ↔ p.z = 0 := by
  have h : p.isInf = limbs4IsZero p.z.val := rfl
  rw [h, VestaFp.limbs4IsZero_val_iff]

private theorem ite_mkFp_congr {c : Prop} {d1 d2 : Decidable c}
    {a1 b1 : Jacobian} {a2 b2 : VestaFp × VestaFp × VestaFp}
    (ha : a1 = mkFp a2.1 a2.2.1 a2.2.2) (hb : b1 = mkFp b2.1 b2.2.1 b2.2.2) :
    @ite _ c d1 a1 b1 =
      let t := @ite _ c d2 a2 b2
      mkFp t.1 t.2.1 t.2.2 := by
  by_cases h : c <;> simp only [h, ↓reduceIte, ha, hb]

theorem double_eq_jacDouble (p : Jacobian) :
    let t := jacDouble p.x p.y p.z
    p.double = mkFp t.1 t.2.1 t.2.2 := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  unfold Jacobian.double jacDouble Jacobian.x Jacobian.y Jacobian.z
  sym_lift_lets
  set px : VestaFp := ⟨⟨x0, x1, x2, x3⟩, hx⟩
  set py : VestaFp := ⟨⟨y0, y1, y2, y3⟩, hy⟩
  set pz : VestaFp := ⟨⟨z0, z1, z2, z3⟩, hz⟩
  have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ pz = 0 := VestaFp.limbs4IsZero_val_iff pz
  have hyIff : ((y0 ||| y1 ||| y2 ||| y3) == 0) = true ↔ py = 0 := VestaFp.limbs4IsZero_val_iff py
  by_cases hcond : pz = 0 ∨ py = 0
  · have hb : (((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp only [hb, hcond, ↓reduceIte, Jacobian.inf, VestaFp.one_eq, VestaFp.zero_eq]
  · have hb : ¬(((z0 ||| z1 ||| z2 ||| z3) == 0 || (y0 ||| y1 ||| y2 ||| y3) == 0) = true) := by
      rw [Bool.or_eq_true, hzIff, hyIff]; exact hcond
    simp only [hb, hcond, ↓reduceIte, VestaFp.sqr_eq_mul, VestaFp.double_eq_add]
    rfl

theorem addMixed_eq_jacAddMixed (p : Jacobian) (q : Affine) :
    let t := jacAddMixed p.x p.y p.z q.x q.y q.isInf
    p.addMixed q = mkFp t.1 t.2.1 t.2.2 := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  cases q with | mk qx qy qInf =>
  unfold Jacobian.addMixed jacAddMixed Jacobian.x Jacobian.y Jacobian.z
  sym_lift_lets
  cases qInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      VestaFp.limbs4IsZero_val_iff p'.z
    by_cases hZ : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZ
      have hZ' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0 := hZ
      simp only [hb, hZ', ↓reduceIte, VestaFp.one_eq]
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZ (hzIff.mp h))
      have hZ' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0) := hZ
      simp only [hb, Bool.false_eq_true, hZ', ↓reduceIte,
        VestaFp.sqr_eq_mul, VestaFp.double_eq_add, VestaFp.limbs4IsZero_val_iff]
      apply ite_mkFp_congr
      · exact ite_mkFp_congr (double_eq_jacDouble p') rfl
      · rfl
  · simp only [↓reduceIte]
    exact (mkFp_xyz _).symm

theorem add_eq_jacAdd (p q : Jacobian) :
    let t := jacAdd p.x p.y p.z q.x q.y q.z
    p.add q = mkFp t.1 t.2.1 t.2.2 := by
  cases p with | mk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hy hz =>
  unfold Jacobian.add jacAdd
  sym_lift_lets
  by_cases hZq : q.z = 0
  · have hqInf : q.isInf = true := (isInf_iff q).mpr hZq
    simp only [hqInf, hZq, ↓reduceIte]
    exact (mkFp_xyz _).symm
  · have hqInf : q.isInf = false := by
      rw [Bool.eq_false_iff, ne_eq, isInf_iff]; exact hZq
    simp only [hqInf, Bool.false_eq_true, ↓reduceIte, hZq]
    let p' : Jacobian := ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, hx, hy, hz⟩
    have hzIff : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true ↔ p'.z = 0 :=
      VestaFp.limbs4IsZero_val_iff p'.z
    by_cases hZp : p'.z = 0
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = true := hzIff.mpr hZp
      have hZp' : (⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0 := hZp
      simp only [hb, Jacobian.z, hZp', ↓reduceIte]
      exact (mkFp_xyz q).symm
    · have hb : ((z0 ||| z1 ||| z2 ||| z3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZp (hzIff.mp h))
      have hZp' : ¬((⟨⟨z0, z1, z2, z3⟩, hz⟩ : VestaFp) = 0) := hZp
      simp only [hb, Bool.false_eq_true, Jacobian.z, hZp', ↓reduceIte,
        VestaFp.sqr_eq_mul, VestaFp.double_eq_add, VestaFp.limbs4IsZero_val_iff]
      apply ite_mkFp_congr
      · exact ite_mkFp_congr (double_eq_jacDouble p') rfl
      · rfl

end Jacobian

/-- Proof-side `FlatCurveModel` instance for `Vesta`. -/
def curveModel : FlatCurveModel VestaFp PallasFp Affine Jacobian where
  bridge := VestaFp.fpBridge
  three_lt := Pasta.three_lt_q
  b := Vesta.b
  b_eq_five := Vesta.b_eq_five
  b_ne_zero := Vesta.b_ne_zero
  sToLimbs4 := PallasFp.toLimbs4
  sToLimbs4_toNat _ := rfl
  sOfNat := PallasFp.ofNat
  sToNat_ofNat := PallasFp.toNat_natCast
  affMk := Affine.mk
  affX := Affine.x
  affY := Affine.y
  affIsInf := Affine.isInf
  affEta p := by cases p; rfl
  affX_mk _ _ _ := rfl
  affY_mk _ _ _ := rfl
  affIsInf_mk _ _ _ := rfl
  affInf := Affine.inf
  affInf_eq := rfl
  affGen := Affine.generator
  affGen_eq := rfl
  affIsOnCurve := Affine.isOnCurve
  affIsOnCurve_iff p := by
    cases p with | mk x y isInf =>
    cases isInf <;> simp [Affine.isOnCurve, VestaFp.sqr_eq_mul]
  affNeg := Affine.neg
  affNeg_eq p := by unfold Affine.neg; rfl
  affToCurvePoint := Affine.toCurvePoint
  affToCurvePoint_eq p := by unfold Affine.toCurvePoint; rfl
  affOfCurvePoint := Affine.ofCurvePoint
  affOfCurvePoint_eq q := by unfold Affine.ofCurvePoint; rfl
  affToCurvePointFp := Affine.toCurvePointFp
  affToCurvePointFp_eq p := by unfold Affine.toCurvePointFp; rfl
  affOfCurvePointFp := Affine.ofCurvePointFp
  affOfCurvePointFp_eq q := by unfold Affine.ofCurvePointFp; rfl
  jacX := Jacobian.x
  jacY := Jacobian.y
  jacZ := Jacobian.z
  jacMkFp := Jacobian.mkFp
  jacMkFp_x := Jacobian.mkFp_x
  jacMkFp_y := Jacobian.mkFp_y
  jacMkFp_z := Jacobian.mkFp_z
  jacMkFp_xyz := Jacobian.mkFp_xyz
  jacInf := Jacobian.inf
  jacInf_eq := rfl
  jacIsInf := Jacobian.isInf
  jacIsInf_iff := Jacobian.isInf_iff
  jacIsOnCurve := Jacobian.isOnCurve
  jacIsOnCurve_eq p := by
    unfold Jacobian.isOnCurve
    simp only [VestaFp.sqr_eq_mul]
  affToJacobian := Affine.toJacobian
  affToJacobian_eq p := by unfold Affine.toJacobian; rfl
  jacGen := Jacobian.generator
  jacGen_eq := rfl
  jacToAffine := Jacobian.toAffine
  jacToAffine_eq p := by
    unfold Jacobian.toAffine
    simp only [VestaFp.sqr_eq_mul]
  jacEq := Jacobian.eq
  jacEq_eq p q := by
    unfold Jacobian.eq
    simp only [VestaFp.sqr_eq_mul]
  jacNeg := Jacobian.neg
  jacNeg_coords p := by cases p; rfl
  jacDouble := Jacobian.double
  jacDouble_eq := Jacobian.double_eq_jacDouble
  jacAddMixed := Jacobian.addMixed
  jacAddMixed_eq := Jacobian.addMixed_eq_jacAddMixed
  jacAdd := Jacobian.add
  jacAdd_eq := Jacobian.add_eq_jacAdd
  jacSub := Jacobian.sub
  jacSub_eq _ _ := rfl
  jacScalarMulLimbs4 := Jacobian.scalarMulLimbs4
  jacScalarMulLimbs4_eq p s := by
    unfold Jacobian.scalarMulLimbs4
    by_cases h : p.isInf = true <;> simp [h]
  jacScalarMul := Jacobian.scalarMul
  jacScalarMul_eq _ _ := rfl
  jacScalarMulNat := Jacobian.scalarMulNat
  jacScalarMulNat_eq _ _ := rfl
  affScalarMulLimbs4 := Affine.scalarMulLimbs4
  affScalarMulLimbs4_eq p s := by
    unfold Affine.scalarMulLimbs4
    by_cases h : p.isInf = true <;> simp [h]
  affScalarMul := Affine.scalarMul
  affScalarMul_eq _ _ := rfl
  affScalarMulNat := Affine.scalarMulNat
  affScalarMulNat_eq _ _ := rfl
  batchToAffine := batchToAffine
  batchToAffine_eq pts := by
    unfold batchToAffine
    rfl

namespace Affine

@[ext] theorem ext {p q : Affine} (hx : p.x = q.x) (hy : p.y = q.y) (hinf : p.isInf = q.isInf) :
    p = q := curveModel.affExt hx hy hinf

theorem isOnCurve_iff (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p.x = 0 ∧ p.y = 0) ∧
      (p.isInf = false → p.y * p.y = p.x * p.x * p.x + Vesta.b) :=
  curveModel.affIsOnCurve_iff p

theorem onCurve_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    onCurve Vesta.b p.toCurvePoint :=
  curveModel.onCurve_toCurvePoint hp

theorem isOnCurve_iff_onCurve (p : Affine) :
    p.isOnCurve = true ↔ (p.isInf = true → p = Affine.inf) ∧ onCurve Vesta.b p.toCurvePoint :=
  curveModel.affIsOnCurve_iff_onCurve p

theorem isOnCurve_iff_isOnCurve_toCurvePoint (p : Affine) :
    p.isOnCurve = true ↔
      (p.isInf = true → p = Affine.inf) ∧ Lurk.isOnCurve Vesta.b p.toCurvePoint = true :=
  curveModel.affIsOnCurve_iff_isOnCurve_toCurvePoint p

theorem isOnCurve_inf : Affine.inf.isOnCurve = true :=
  curveModel.affIsOnCurve_inf

theorem isOnCurve_generator : Affine.generator.isOnCurve = true :=
  curveModel.affIsOnCurve_generator

theorem isOnCurve_ofCurvePoint {q : CurvePoint VestaFp} (hq : onCurve Vesta.b q) :
    (Affine.ofCurvePoint q).isOnCurve = true :=
  curveModel.affIsOnCurve_ofCurvePoint hq

theorem ofCurvePoint_toCurvePoint {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePoint p.toCurvePoint = p :=
  curveModel.affOfCurvePoint_toCurvePoint hp

theorem toCurvePoint_ofCurvePoint {q : CurvePoint VestaFp} (hq : onCurve Vesta.b q) :
    (Affine.ofCurvePoint q).toCurvePoint = q :=
  curveModel.affToCurvePoint_ofCurvePoint hq

theorem onCurve_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    onCurve (5 : Fp Pasta.q) p.toCurvePointFp :=
  curveModel.onCurve_toCurvePointFp hp

theorem isOnCurve_ofCurvePointFp {q : CurvePoint (Fp Pasta.q)} (hq : onCurve (5 : Fp Pasta.q) q) :
    (Affine.ofCurvePointFp q).isOnCurve = true :=
  curveModel.affIsOnCurve_ofCurvePointFp hq

theorem ofCurvePointFp_toCurvePointFp {p : Affine} (hp : p.isOnCurve = true) :
    Affine.ofCurvePointFp p.toCurvePointFp = p :=
  curveModel.affOfCurvePointFp_toCurvePointFp hp

theorem toCurvePointFp_ofCurvePointFp {q : CurvePoint (Fp Pasta.q)} (hq : onCurve (5 : Fp Pasta.q) q) :
    (Affine.ofCurvePointFp q).toCurvePointFp = q :=
  curveModel.affToCurvePointFp_ofCurvePointFp hq

/-- Map a valid `Vesta.Affine` point to Mathlib's `(shortWeierstrass Vesta.b).toAffine.Point`. -/
def toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    (shortWeierstrass Vesta.b).toAffine.Point :=
  toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero p.toCurvePoint (onCurve_toCurvePoint hp)

/-- Map a Mathlib `(shortWeierstrass Vesta.b).toAffine.Point` back to `Vesta.Affine`. -/
def ofWeierstrass (P : (shortWeierstrass Vesta.b).toAffine.Point) : Affine :=
  Affine.ofCurvePoint (ofWeierstrassPoint P)

theorem isOnCurve_ofWeierstrass (P : (shortWeierstrass Vesta.b).toAffine.Point) :
    (ofWeierstrass P).isOnCurve = true :=
  curveModel.affIsOnCurve_ofWeierstrass P

@[simp] theorem ofWeierstrass_toWeierstrass (p : Affine) (hp : p.isOnCurve = true) :
    ofWeierstrass (p.toWeierstrass hp) = p :=
  curveModel.affOfWeierstrass_toWeierstrass p hp

@[simp] theorem toWeierstrass_ofWeierstrass (P : (shortWeierstrass Vesta.b).toAffine.Point) :
    (ofWeierstrass P).toWeierstrass (isOnCurve_ofWeierstrass P) = P :=
  curveModel.affToWeierstrass_ofWeierstrass P

theorem toWeierstrass_injective {p q : Affine} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true)
    (h : p.toWeierstrass hp = q.toWeierstrass hq) : p = q :=
  curveModel.affToWeierstrass_injective hp hq h

@[simp] theorem toWeierstrass_inf : Affine.inf.toWeierstrass isOnCurve_inf = 0 :=
  curveModel.affToWeierstrass_inf

theorem toCurvePoint_neg (p : Affine) : p.neg.toCurvePoint = pointNeg p.toCurvePoint :=
  curveModel.affToCurvePoint_neg p

theorem isOnCurve_neg {p : Affine} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true :=
  curveModel.affIsOnCurve_neg hp

@[simp] theorem toWeierstrass_neg (p : Affine) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) :=
  curveModel.affToWeierstrass_neg p hp

end Affine

namespace Jacobian

@[ext] theorem ext {p q : Jacobian} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p = q := curveModel.jacExt hx hy hz

theorem isOnCurve_iff (p : Jacobian) : p.isOnCurve = true ↔ jacOnCurve Vesta.b p.x p.y p.z :=
  curveModel.jacIsOnCurve_iff p

theorem toCurvePoint_toAffine (p : Jacobian) :
    p.toAffine.toCurvePoint = jacToCurvePoint p.x p.y p.z :=
  curveModel.jacToCurvePoint_toAffine p

theorem isOnCurve_toAffine {p : Jacobian} (hp : p.isOnCurve = true) :
    p.toAffine.isOnCurve = true :=
  curveModel.jacIsOnCurve_toAffine hp

theorem isOnCurve_inf : Jacobian.inf.isOnCurve = true :=
  curveModel.jacIsOnCurve_inf

theorem isOnCurve_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.isOnCurve = true :=
  curveModel.jacIsOnCurve_ofAffine hp

theorem isOnCurve_generator : Jacobian.generator.isOnCurve = true :=
  isOnCurve_ofAffine Affine.isOnCurve_generator

theorem toAffine_ofAffine {p : Affine} (hp : p.isOnCurve = true) :
    p.toJacobian.toAffine = p :=
  curveModel.jacToAffine_ofAffine hp

/-- Map a valid `Vesta.Jacobian` point to Mathlib's `(shortWeierstrass Vesta.b).toAffine.Point`. -/
def toWeierstrass (p : Jacobian) (hp : p.isOnCurve = true) :
    (shortWeierstrass Vesta.b).toAffine.Point :=
  p.toAffine.toWeierstrass (isOnCurve_toAffine hp)

@[simp] theorem toWeierstrass_toAffine (p : Jacobian) (hp : p.isOnCurve = true) :
    p.toAffine.toWeierstrass (isOnCurve_toAffine hp) = p.toWeierstrass hp := rfl

@[simp] theorem toWeierstrass_inf : Jacobian.inf.toWeierstrass isOnCurve_inf = 0 :=
  curveModel.jacToWeierstrass_inf

@[simp] theorem toWeierstrass_ofAffine (p : Affine) (hp : p.isOnCurve = true) :
    p.toJacobian.toWeierstrass (isOnCurve_ofAffine hp) = p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_ofAffine p hp

theorem eq_iff_toAffine (p q : Jacobian) : p.eq q = true ↔ p.toAffine = q.toAffine :=
  curveModel.jacEq_iff_toAffine p q

theorem eq_iff_toWeierstrass {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    p.eq q = true ↔ p.toWeierstrass hp = q.toWeierstrass hq :=
  curveModel.jacEq_iff_toWeierstrass hp hq

theorem toCurvePoint_toAffine_neg (p : Jacobian) :
    p.neg.toAffine.toCurvePoint = pointNeg p.toAffine.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_neg p

theorem isOnCurve_neg {p : Jacobian} (hp : p.isOnCurve = true) : p.neg.isOnCurve = true :=
  curveModel.jacIsOnCurve_neg hp

theorem toAffine_neg {p : Jacobian} (hp : p.isOnCurve = true) :
    p.neg.toAffine = p.toAffine.neg :=
  curveModel.jacToAffine_neg hp

@[simp] theorem toWeierstrass_neg (p : Jacobian) (hp : p.isOnCurve = true) :
    p.neg.toWeierstrass (isOnCurve_neg hp) = -(p.toWeierstrass hp) :=
  curveModel.jacToWeierstrass_neg p hp

theorem toCurvePoint_toAffine_double (p : Jacobian) :
    p.double.toAffine.toCurvePoint = pointDouble p.toAffine.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_double p

theorem isOnCurve_double {p : Jacobian} (hp : p.isOnCurve = true) : p.double.isOnCurve = true :=
  curveModel.jacIsOnCurve_double hp

theorem toWeierstrass_double (p : Jacobian) (hp : p.isOnCurve = true) :
    p.double.toWeierstrass (isOnCurve_double hp) = p.toWeierstrass hp + p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_double p hp

theorem toCurvePoint_toAffine_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toAffine.toCurvePoint = pointAdd p.toAffine.toCurvePoint q.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_addMixed hp hq

theorem isOnCurve_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).isOnCurve = true :=
  curveModel.jacIsOnCurve_addMixed hp hq

theorem toWeierstrass_addMixed {p : Jacobian} {q : Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.addMixed q).toWeierstrass (isOnCurve_addMixed hp hq) =
      p.toWeierstrass hp + q.toWeierstrass hq :=
  curveModel.jacToWeierstrass_addMixed hp hq

theorem toCurvePoint_toAffine_add {p q : Jacobian}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toAffine.toCurvePoint = pointAdd p.toAffine.toCurvePoint q.toAffine.toCurvePoint :=
  curveModel.jacToCurvePoint_toAffine_add hp hq

theorem isOnCurve_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).isOnCurve = true :=
  curveModel.jacIsOnCurve_add hp hq

theorem toWeierstrass_add {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.add q).toWeierstrass (isOnCurve_add hp hq) = p.toWeierstrass hp + q.toWeierstrass hq :=
  curveModel.jacToWeierstrass_add hp hq

theorem isOnCurve_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).isOnCurve = true :=
  curveModel.jacIsOnCurve_sub hp hq

theorem toWeierstrass_sub {p q : Jacobian} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    (p.sub q).toWeierstrass (isOnCurve_sub hp hq) = p.toWeierstrass hp - q.toWeierstrass hq :=
  curveModel.jacToWeierstrass_sub hp hq

theorem isOnCurve_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  curveModel.jacIsOnCurve_scalarMulLimbs4 hp s

theorem toWeierstrass_scalarMulLimbs4 {p : Jacobian} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_scalarMulLimbs4 hp s

theorem isOnCurve_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).isOnCurve = true :=
  curveModel.jacIsOnCurve_scalarMul hp s

theorem toWeierstrass_scalarMul {p : Jacobian} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).toWeierstrass (isOnCurve_scalarMul hp s) = s.toNat • p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_scalarMul hp s

theorem isOnCurve_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  curveModel.jacIsOnCurve_scalarMulNat hp n

theorem toWeierstrass_scalarMulNat {p : Jacobian} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (isOnCurve_scalarMulNat hp n) =
      (n % Pasta.p) • p.toWeierstrass hp :=
  curveModel.jacToWeierstrass_scalarMulNat hp n

end Jacobian

theorem Affine.isOnCurve_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).isOnCurve = true :=
  curveModel.affIsOnCurve_scalarMulLimbs4 hp s

theorem Affine.toWeierstrass_scalarMulLimbs4 {p : Affine} (hp : p.isOnCurve = true) (s : Limbs4) :
    (p.scalarMulLimbs4 s).toWeierstrass (Affine.isOnCurve_scalarMulLimbs4 hp s) =
      s.toNat • p.toWeierstrass hp :=
  curveModel.affToWeierstrass_scalarMulLimbs4 hp s

theorem Affine.isOnCurve_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).isOnCurve = true :=
  curveModel.affIsOnCurve_scalarMul hp s

theorem Affine.toWeierstrass_scalarMul {p : Affine} (hp : p.isOnCurve = true) (s : PallasFp) :
    (p.scalarMul s).toWeierstrass (Affine.isOnCurve_scalarMul hp s) = s.toNat • p.toWeierstrass hp :=
  curveModel.affToWeierstrass_scalarMul hp s

theorem Affine.isOnCurve_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).isOnCurve = true :=
  curveModel.affIsOnCurve_scalarMulNat hp n

theorem Affine.toWeierstrass_scalarMulNat {p : Affine} (hp : p.isOnCurve = true) (n : Nat) :
    (p.scalarMulNat n).toWeierstrass (Affine.isOnCurve_scalarMulNat hp n) =
      (n % Pasta.p) • p.toWeierstrass hp :=
  curveModel.affToWeierstrass_scalarMulNat hp n

theorem batchToAffine_size (pts : Array Jacobian) : (batchToAffine pts).size = pts.size :=
  curveModel.batchToAffine_size pts

theorem batchToAffine_getElem (pts : Array Jacobian) (i : Nat) (hi : i < pts.size) :
    (batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi) = pts[i].toAffine :=
  curveModel.batchToAffine_getElem pts i hi

theorem batchToAffine_eq_map (pts : Array Jacobian) :
    batchToAffine pts = pts.map Jacobian.toAffine :=
  curveModel.batchToAffine_eq_map pts

theorem batchToAffine_isOnCurve (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).isOnCurve = true :=
  curveModel.batchToAffine_isOnCurve pts i hi hp

theorem batchToAffine_toWeierstrass (pts : Array Jacobian) (i : Nat) (hi : i < pts.size)
    (hp : pts[i].isOnCurve = true) :
    ((batchToAffine pts)[i]'(batchToAffine_size pts ▸ hi)).toWeierstrass
      (batchToAffine_isOnCurve pts i hi hp) = pts[i].toWeierstrass hp :=
  curveModel.batchToAffine_toWeierstrass pts i hi hp

end Vesta

end Lurk
