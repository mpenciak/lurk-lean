module

public import LurkProofs.Field
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.IsZero
public import LurkProofs.Gadgets.IsEqual
public import Lurk.Gadgets.Curve

/-!
# Verification of in-circuit Pasta elliptic curve gadgets

Proves:
1. Algebraic invariants of native curve operations (`onCurve` preservation for `pointNeg`,
   `pointDouble`, `pointAdd`, `scalarMulBits`; identity, negation, doubling, and commutativity).
2. `AssertSpec.Implements` for `assertOnCurve`, and `Sound`, `Complete`, and `Implements` for
   `selectPointIn`, `pointDoubleWith`, `pointAddWith`, and `scalarMulBitsWith` (and their default
   instantiations), compositionally through child specs alone (docs/decisions.md, D12).
-/

@[expose] public section

namespace Lurk

@[ext] theorem CurvePoint.ext {α : Type} {p q : CurvePoint α}
    (hx : p.x = q.x) (hy : p.y = q.y) (hinf : p.isInf = q.isInf) : p = q := by
  cases p; cases q; simp_all

section NativeLaws

variable {F : Type} [FieldModel F]

theorem onCurve_inf (b : F) : onCurve b (CurvePoint.inf (F := F)) := by
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · intro h
    exact absurd h one_ne_zero
  · intro _
    exact ⟨rfl, rfl⟩

theorem onCurve.eq_inf_of_isInf_ne_zero {b : F} {p : CurvePoint F}
    (hp : onCurve b p) (h : p.isInf ≠ 0) : p = CurvePoint.inf := by
  have h1 : p.isInf = 1 := hp.1.resolve_left h
  have ⟨hx, hy⟩ := hp.2.2 h1
  exact CurvePoint.ext hx hy h1

theorem isOnCurve_eq_true_iff {b : F} {p : CurvePoint F} :
    isOnCurve b p = true ↔ onCurve b p := by
  simp only [isOnCurve, onCurve, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hbool, haff⟩, hinf⟩
    refine ⟨hbool, fun h0 => ?_, fun h1 => ?_⟩
    · simpa [h0] using haff
    · simpa [h1] using hinf
  · rintro ⟨hbool, haff, hinf⟩
    refine ⟨⟨hbool, ?_⟩, ?_⟩
    · split_ifs with h0
      · exact beq_iff_eq.mpr (haff h0)
      · rfl
    · split_ifs with h1
      · simp [(hinf h1).1, (hinf h1).2]
      · rfl

theorem onCurve_pointNeg {b : F} {p : CurvePoint F} (hp : onCurve b p) :
    onCurve b (pointNeg p) := by
  refine ⟨hp.1, ?_, ?_⟩
  · intro hinf
    have h := hp.2.1 hinf
    simpa [pointNeg] using h
  · intro hinf
    have ⟨hx, hy⟩ := hp.2.2 hinf
    simp [pointNeg, hx, hy]

theorem isInf_bool_pointDouble (p : CurvePoint F) :
    IsBool (pointDouble p).isInf := by
  unfold pointDouble IsBool
  split_ifs <;> simp [CurvePoint.inf]

theorem isInf_bool_pointAdd {p1 p2 : CurvePoint F}
    (h1 : IsBool p1.isInf) (h2 : IsBool p2.isInf) :
    IsBool (pointAdd p1 p2).isInf := by
  unfold pointAdd IsBool
  split_ifs
  · exact h2
  · exact h1
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem onCurve_pointDouble {b : F} {p : CurvePoint F} (hp : onCurve b p) :
    onCurve b (pointDouble p) := by
  unfold pointDouble
  split_ifs with hinf h2y
  · exact onCurve_inf b
  · exact onCurve_inf b
  · refine ⟨Or.inl rfl, fun _ => ?_, fun h => absurd h zero_ne_one⟩
    have hinf0 : p.isInf = 0 := Classical.not_not.mp hinf
    have hcurve : p.y * p.y = p.x * p.x * p.x + b := hp.2.1 hinf0
    set lam : F := ((3 : Nat) : F) * p.x * p.x * (p.y + p.y)⁻¹
    set x3 : F := lam * lam - p.x - p.x
    set y3 : F := lam * (p.x - x3) - p.y
    have hlam : lam * (p.y + p.y) = 3 * p.x * p.x := by
      simp only [lam, Nat.cast_ofNat]
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ h2y, mul_one]
    have hdiff : y3 * y3 - (x3 * x3 * x3 + b) = 0 := by
      have h1 : (lam * (x3 - p.x) + p.y) ^ 2 - x3 ^ 3 - b =
          -(x3 - p.x) ^ 2 * (x3 + 2 * p.x - lam ^ 2) +
          (x3 - p.x) * (lam * (p.y + p.y) - 3 * p.x * p.x) +
          (p.y * p.y - p.x * p.x * p.x - b) := by ring
      have h2 : y3 * y3 - (x3 * x3 * x3 + b) =
          (lam * (x3 - p.x) + p.y) ^ 2 - x3 ^ 3 - b := by
        simp only [y3]; ring
      rw [h2, h1, hlam]
      have hx3 : x3 + 2 * p.x - lam ^ 2 = 0 := by simp only [x3]; ring
      rw [hx3]
      linear_combination hcurve
    exact sub_eq_zero.mp hdiff

theorem onCurve_pointAdd {b : F} {p1 p2 : CurvePoint F}
    (hp1 : onCurve b p1) (hp2 : onCurve b p2) :
    onCurve b (pointAdd p1 p2) := by
  unfold pointAdd
  split_ifs with hinf1 hinf2 hx hysum
  · exact hp2
  · exact hp1
  · exact onCurve_inf b
  · -- Doubling case: `p1.x = p2.x` and `p1.y + p2.y ≠ 0`, so `p1.y = p2.y` on curve.
    refine ⟨Or.inl rfl, fun _ => ?_, fun h => absurd h zero_ne_one⟩
    have hc1 : p1.y * p1.y = p1.x * p1.x * p1.x + b := hp1.2.1 (Classical.not_not.mp hinf1)
    have hc2 : p2.y * p2.y = p2.x * p2.x * p2.x + b := hp2.2.1 (Classical.not_not.mp hinf2)
    have hy_sq : (p1.y - p2.y) * (p1.y + p2.y) = 0 := by
      rw [← hx] at hc2
      linear_combination hc1 - hc2
    have hy_eq : p1.y = p2.y := sub_eq_zero.mp ((mul_eq_zero.mp hy_sq).resolve_right hysum)
    set lam : F := ((3 : Nat) : F) * p1.x * p1.x * (p1.y + p2.y)⁻¹
    set x3 : F := lam * lam - p1.x - p2.x
    set y3 : F := lam * (p1.x - x3) - p1.y
    have hlam : lam * (p1.y + p1.y) = 3 * p1.x * p1.x := by
      simp only [lam, Nat.cast_ofNat]
      rw [← hy_eq] at hysum ⊢
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hysum, mul_one]
    have hdiff : y3 * y3 - (x3 * x3 * x3 + b) = 0 := by
      have h1 : (lam * (x3 - p1.x) + p1.y) ^ 2 - x3 ^ 3 - b =
          -(x3 - p1.x) ^ 2 * (x3 + 2 * p1.x - lam ^ 2) +
          (x3 - p1.x) * (lam * (p1.y + p1.y) - 3 * p1.x * p1.x) +
          (p1.y * p1.y - p1.x * p1.x * p1.x - b) := by ring
      have h2 : y3 * y3 - (x3 * x3 * x3 + b) =
          (lam * (x3 - p1.x) + p1.y) ^ 2 - x3 ^ 3 - b := by
        simp only [y3]; ring
      rw [h2, h1, hlam]
      have hx3 : x3 + 2 * p1.x - lam ^ 2 = 0 := by simp only [x3, ← hx]; ring
      rw [hx3]
      linear_combination hc1
    exact sub_eq_zero.mp hdiff
  · -- Distinct x-coordinates: `p1.x ≠ p2.x`.
    refine ⟨Or.inl rfl, fun _ => ?_, fun h => absurd h zero_ne_one⟩
    have hc1 : p1.y * p1.y = p1.x * p1.x * p1.x + b := hp1.2.1 (Classical.not_not.mp hinf1)
    have hc2 : p2.y * p2.y = p2.x * p2.x * p2.x + b := hp2.2.1 (Classical.not_not.mp hinf2)
    have hdx : p2.x - p1.x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    set lam : F := (p2.y - p1.y) * (p2.x - p1.x)⁻¹
    set x3 : F := lam * lam - p1.x - p2.x
    set y3 : F := lam * (p1.x - x3) - p1.y
    have hlam : lam * (p2.x - p1.x) = p2.y - p1.y := by
      simp only [lam]
      rw [mul_assoc, inv_mul_cancel₀ hdx, mul_one]
    have hvieta : (p2.x - p1.x) * (y3 * y3 - (x3 * x3 * x3 + b)) =
        (x3 - p1.x) * ((lam * (p2.x - p1.x) + p1.y) ^ 2 - p2.x ^ 3 - b) +
        (p2.x - x3) * (p1.y * p1.y - p1.x ^ 3 - b) := by
      simp only [y3, x3]; ring
    rw [hlam] at hvieta
    have hzero : (p2.x - p1.x) * (y3 * y3 - (x3 * x3 * x3 + b)) = 0 := by
      rw [hvieta]
      linear_combination (x3 - p1.x) * hc2 + (p2.x - x3) * hc1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hdx)

theorem pointAdd_inf_left (p : CurvePoint F) : pointAdd CurvePoint.inf p = p := by
  simp [pointAdd, CurvePoint.inf]

theorem pointAdd_inf_right {p : CurvePoint F} (hp : p.isInf = 0) :
    pointAdd p CurvePoint.inf = p := by
  simp [pointAdd, CurvePoint.inf, hp]

theorem pointAdd_self {p : CurvePoint F} (hp : p.isInf = 0) :
    pointAdd p p = pointDouble p := by
  simp [pointAdd, pointDouble, hp]

theorem pointAdd_neg {p : CurvePoint F} (hp : p.isInf = 0) :
    pointAdd p (pointNeg p) = CurvePoint.inf := by
  simp [pointAdd, pointNeg, hp]

theorem pointAdd_comm {b : F} {p1 p2 : CurvePoint F}
    (hp1 : onCurve b p1) (hp2 : onCurve b p2) :
    pointAdd p1 p2 = pointAdd p2 p1 := by
  unfold pointAdd
  by_cases h1 : p1.isInf ≠ 0 <;> by_cases h2 : p2.isInf ≠ 0
  · simp [hp1.eq_inf_of_isInf_ne_zero h1, hp2.eq_inf_of_isInf_ne_zero h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]
    have hinf1 : p1.isInf = 0 := Classical.not_not.mp h1
    have hinf2 : p2.isInf = 0 := Classical.not_not.mp h2
    by_cases hx : p1.x = p2.x
    · simp only [hx, ↓reduceIte]
      have hysum_comm : p1.y + p2.y = p2.y + p1.y := add_comm p1.y p2.y
      by_cases hy : p1.y + p2.y = 0
      · have hy' : p2.y + p1.y = 0 := by rw [← hysum_comm]; exact hy
        simp only [hy, hy', ↓reduceIte]
      · have hy' : p2.y + p1.y ≠ 0 := by rw [← hysum_comm]; exact hy
        simp only [hy, hy', ↓reduceIte]
        have hcur1 := hp1.2.1 hinf1
        have hcur2 := hp2.2.1 hinf2
        have hysq : (p1.y - p2.y) * (p1.y + p2.y) = 0 := by
          rw [← hx] at hcur2; linear_combination hcur1 - hcur2
        have hy_eq : p1.y = p2.y := sub_eq_zero.mp ((mul_eq_zero.mp hysq).resolve_right hy)
        rw [hy_eq]
    · have hx' : p2.x ≠ p1.x := Ne.symm hx
      simp only [hx, hx', ↓reduceIte]
      have hdx : p2.x - p1.x ≠ 0 := sub_ne_zero.mpr hx'
      have hlam_eq : (p2.y - p1.y) * (p2.x - p1.x)⁻¹ = (p1.y - p2.y) * (p1.x - p2.x)⁻¹ := by
        have hneg_x : p1.x - p2.x = -(p2.x - p1.x) := by ring
        have hneg_y : p1.y - p2.y = -(p2.y - p1.y) := by ring
        rw [hneg_x, hneg_y, inv_neg, mul_neg, neg_mul, neg_neg]
      set lam := (p2.y - p1.y) * (p2.x - p1.x)⁻¹
      have hlam : lam * (p2.x - p1.x) = p2.y - p1.y := by
        simp only [lam]; rw [mul_assoc, inv_mul_cancel₀ hdx, mul_one]
      rw [← hlam_eq]
      ext
      · ring
      · have hx3 : lam * lam - p1.x - p2.x = lam * lam - p2.x - p1.x := by ring
        rw [← hx3]
        linear_combination -hlam
      · rfl

theorem isInf_bool_scalarMulBitsAux {k : Nat} (p : CurvePoint F) (bits : Vector F k)
    (hp : IsBool p.isInf) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint F),
      IsBool acc.isInf →
      IsBool (scalarMulBitsAux p bits m hm acc).isInf
  | 0, _, _, hacc => hacc
  | m + 1, hm, acc, _ => by
    simp only [scalarMulBitsAux]
    apply isInf_bool_scalarMulBitsAux p bits hp m (Nat.le_of_succ_le hm)
    split_ifs
    · exact isInf_bool_pointDouble acc
    · exact isInf_bool_pointAdd (isInf_bool_pointDouble acc) hp

theorem isInf_bool_scalarMulBits {k : Nat} {p : CurvePoint F} {bits : Vector F k}
    (hp : IsBool p.isInf) :
    IsBool (scalarMulBits p bits).isInf :=
  isInf_bool_scalarMulBitsAux p bits hp k (Nat.le_refl k) CurvePoint.inf (Or.inr rfl)

theorem onCurve_scalarMulBitsAux {b : F} {k : Nat} (p : CurvePoint F) (bits : Vector F k)
    (hp : onCurve b p) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint F),
      onCurve b acc →
      onCurve b (scalarMulBitsAux p bits m hm acc)
  | 0, _, _, hacc => hacc
  | m + 1, hm, acc, hacc => by
    simp only [scalarMulBitsAux]
    apply onCurve_scalarMulBitsAux p bits hp m (Nat.le_of_succ_le hm)
    split_ifs
    · exact onCurve_pointDouble hacc
    · exact onCurve_pointAdd (onCurve_pointDouble hacc) hp

theorem onCurve_scalarMulBits {b : F} {k : Nat} {p : CurvePoint F} {bits : Vector F k}
    (hp : onCurve b p) :
    onCurve b (scalarMulBits p bits) :=
  onCurve_scalarMulBitsAux p bits hp k (Nat.le_refl k) CurvePoint.inf (onCurve_inf b)

end NativeLaws

section GadgetProofs

variable {F H : Type} [FieldModel F]

/-! ## `assertOnCurve` -/

/-- Specification of `assertOnCurve b`: enforces `onCurve b p` (boolean `isInf`, curve equation
when `isInf = 0`, and canonical `(0, 0, 1)` when `isInf = 1`). -/
def assertOnCurveSpec (b : F) : AssertSpec F H CurvePoint where
  prop p := onCurve b p

theorem assertOnCurve_sound (b : F) :
    (assertOnCurveSpec (F := F) (H := H) b).Sound (assertOnCurve (H := H) b) := by
  intro n env p _ hc
  simp [assertOnCurve, assertBool, square, mul] at hc
  obtain ⟨hbool, hx2, hx3, hy2, hcurve, hinfX, hinfY⟩ := hc
  have hIsInf : p.isInf.eval env = 0 ∨ p.isInf.eval env = 1 := by
    rcases hbool with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm
  refine ⟨hIsInf, ?_, ?_⟩
  · intro hinf
    simp only [evalShape_curvePoint] at hinf ⊢
    rw [hinf, sub_zero] at hcurve
    have hEq := hcurve.resolve_left one_ne_zero
    linear_combination hEq + hy2 - hx3 - p.x.eval env * hx2
  · intro hinf
    simp only [evalShape_curvePoint] at hinf ⊢
    rw [hinf] at hinfX hinfY
    exact ⟨hinfX.resolve_left one_ne_zero, hinfY.resolve_left one_ne_zero⟩

theorem assertOnCurve_complete (b : F) :
    (assertOnCurveSpec (F := F) (H := H) b).Complete (assertOnCurve (H := H) b) := by
  intro n h env p _ hprop _ hh
  simp only [assertOnCurveSpec, evalShape_curvePoint] at hprop
  simp [assertOnCurve, assertBool, square, mul] at hh ⊢
  obtain ⟨hx2, hx3, hy2⟩ := hh
  refine ⟨?_, hx2.symm, ?_, hy2.symm, ?_, ?_, ?_⟩
  · rcases hprop.1 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mpr h1.symm)
  · rw [hx3, hx2]
  · rw [hy2, hx3, hx2]
    rcases hprop.1 with h0 | h1
    · have hcur := hprop.2.1 h0
      right
      linear_combination hcur
    · left
      exact sub_eq_zero.mpr h1.symm
  · rcases hprop.1 with h0 | h1
    · left; exact h0
    · right; exact (hprop.2.2 h1).1
  · rcases hprop.1 with h0 | h1
    · left; exact h0
    · right; exact (hprop.2.2 h1).2

theorem assertOnCurve_implements (b : F) :
    (assertOnCurveSpec (F := F) (H := H) b).Implements (assertOnCurve (H := H) b) :=
  ⟨assertOnCurve_sound b, assertOnCurve_complete b⟩

/-! ## `selectPoint` -/

/-- Specification of `selectPointIn`: when `IsBool cond`, selects `p1` for `1` and `p2` for `0`. -/
def selectPointSpec :
    Spec F H (Both Single (Both CurvePoint CurvePoint)) CurvePoint where
  pre inp := IsBool inp.1
  post inp out := out = if inp.1 = 1 then inp.2.1 else inp.2.2

theorem selectPointIn_sound :
    Sound (selectPointIn (F := F) (H := H)) selectPointSpec := by
  intro n env inp hpre hc
  simp [selectPointIn, selectPoint, select] at hc
  obtain ⟨hx, hy, hinf⟩ := hc
  simp only [selectPointSpec, evalShape_both, evalShape_single, evalShape_curvePoint] at hpre ⊢
  simp [selectPointIn, selectPoint, select]
  rcases hpre with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte]
    rw [h0, zero_mul] at hx hy hinf
    ext
    · linear_combination -hx
    · linear_combination -hy
    · linear_combination -hinf
  · simp only [h1, ↓reduceIte]
    rw [h1, one_mul] at hx hy hinf
    ext
    · linear_combination -hx
    · linear_combination -hy
    · linear_combination -hinf

theorem selectPointIn_complete :
    Complete (selectPointIn (F := F) (H := H)) selectPointSpec := by
  intro n h env inp hpre _ hh
  simp [selectPointIn, selectPoint, select] at hh ⊢
  obtain ⟨hx, hy, hinf⟩ := hh
  rw [hx, hy, hinf]
  simp only [selectPointSpec, evalShape_both, evalShape_single] at hpre
  rcases hpre with h0 | h1
  · simp [h0]
  · simp [h1]

theorem selectPointIn_implements :
    Implements (selectPointIn (F := F) (H := H)) selectPointSpec :=
  ⟨selectPointIn_sound, selectPointIn_complete⟩

/-! ## `pointDouble` -/

/-- Specification of `pointDoubleWith`: for boolean `isInf`, outputs `pointDouble p`. -/
def pointDoubleSpec : Spec F H CurvePoint CurvePoint where
  pre p := IsBool p.isInf
  post p out := out = pointDouble p

theorem pointDoubleWith_sound {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Sound isZero' isZeroSpec) :
    Sound (pointDoubleWith isZero') pointDoubleSpec := by
  intro n env p hpre hc
  simp [pointDoubleWith, select, square, mul] at hc
  obtain ⟨hcZ, hOutInf, hxSq, hLam, hLamSq, hLamDx, hRx, hRy⟩ := hc
  have hZ := hz n env (p.y + p.y) trivial hcZ
  simp only [isZeroSpec, evalShape_single, Lin.eval_add] at hZ
  set z := (isZero' (p.y + p.y)).output n
  set m := (isZero' (p.y + p.y)).size n
  change z.eval env = if p.y.eval env + p.y.eval env = 0 then 1 else 0 at hZ
  simp only [pointDoubleSpec, evalShape_curvePoint] at hpre ⊢
  simp [pointDoubleWith, select, square, mul]
  have houtInfVal : env.aux (n + m) = if p.isInf.eval env = 0 then z.eval env else 1 := by
    rcases hpre with h0 | h1
    · rw [h0, zero_mul] at hOutInf
      simp only [h0, ↓reduceIte]
      linear_combination -hOutInf
    · rw [h1, one_mul] at hOutInf
      simp only [h1, one_ne_zero, ↓reduceIte]
      linear_combination -hOutInf
  unfold pointDouble
  by_cases hinf : p.isInf.eval env ≠ 0
  · have hinf1 : p.isInf.eval env = 1 := hpre.resolve_left hinf
    rw [ite_eq_left hinf]
    simp only [CurvePoint.inf]
    have hout1 : env.aux (n + m) = 1 := by rw [houtInfVal]; simp [hinf1]
    rw [hout1] at hRx hRy ⊢
    simp only [sub_self, zero_mul] at hRx hRy
    ext
    · exact hRx.symm
    · exact hRy.symm
    · rfl
  · have hinf0 : p.isInf.eval env = 0 := Classical.not_not.mp hinf
    rw [ite_eq_right hinf]
    by_cases h2y : p.y.eval env + p.y.eval env = 0
    · rw [ite_eq_left h2y]
      simp only [CurvePoint.inf]
      have hz1 : z.eval env = 1 := by rw [hZ]; simp [h2y]
      have hout1 : env.aux (n + m) = 1 := by simp [houtInfVal, hinf0, hz1]
      rw [hout1] at hRx hRy ⊢
      simp only [sub_self, zero_mul] at hRx hRy
      ext
      · exact hRx.symm
      · exact hRy.symm
      · rfl
    · rw [ite_eq_right h2y]
      have hz0 : z.eval env = 0 := by rw [hZ]; simp [h2y]
      have hout0 : env.aux (n + m) = 0 := by simp [houtInfVal, hinf0, hz0]
      rw [hz0, add_zero] at hLam
      have hlam_eq : env.aux (n + m + 1 + 1) =
          ((3 : Nat) : F) * p.x.eval env * p.x.eval env * (p.y.eval env + p.y.eval env)⁻¹ := by
        have hmul : (p.y.eval env + p.y.eval env) * env.aux (n + m + 1 + 1) =
            ((3 : Nat) : F) * (p.x.eval env * p.x.eval env) := by
          simp only [Nat.cast_ofNat]
          rw [hLam, ← hxSq]
        calc env.aux (n + m + 1 + 1)
            = (p.y.eval env + p.y.eval env)⁻¹ *
                ((p.y.eval env + p.y.eval env) * env.aux (n + m + 1 + 1)) := by
              rw [inv_mul_cancel_left₀ h2y]
          _ = (p.y.eval env + p.y.eval env)⁻¹ *
                (((3 : Nat) : F) * (p.x.eval env * p.x.eval env)) := by rw [hmul]
          _ = ((3 : Nat) : F) * p.x.eval env * p.x.eval env * (p.y.eval env + p.y.eval env)⁻¹ := by
              ring
      rw [hout0, sub_zero, one_mul] at hRx hRy
      ext
      · rw [← hRx, ← hLamSq, hlam_eq]
      · rw [← hRy, ← hLamDx, ← hLamSq, hlam_eq]
      · exact hout0

theorem pointDoubleWith_complete {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) :
    Complete (pointDoubleWith isZero') pointDoubleSpec := by
  intro n h env p hpre _ hh
  simp [pointDoubleWith, select, square, mul, Circuit.size] at hh ⊢
  obtain ⟨hhZ, hOutInf, hxSq, hLam, hLamSq, hLamDx, hRx, hRy⟩ := hh
  have hcZ : ConstraintsHold env ((isZero' (p.y + p.y)).ops n) :=
    hz.complete n h env (p.y + p.y) trivial trivial hhZ
  have hZ := hz.sound n env (p.y + p.y) trivial hcZ
  simp only [isZeroSpec, evalShape_single, Lin.eval_add] at hZ
  simp only [pointDoubleSpec, evalShape_curvePoint] at hpre
  refine ⟨hcZ, ?_, hxSq.symm, ?_, hLamSq.symm, hLamDx.symm, hRx.symm, hRy.symm⟩
  · rw [hOutInf]
    rcases hpre with h0 | h0 <;> simp [h0]
  · rw [hLam]
    have hden_ne : p.y.eval env + p.y.eval env + ((isZero' (p.y + p.y)).output n).eval env ≠ 0 := by
      rw [hZ]
      by_cases h2y : p.y.eval env + p.y.eval env = 0 <;> simp [h2y]
    rw [mul_left_comm, mul_inv_cancel₀ hden_ne, mul_one]

theorem pointDoubleWith_implements {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) :
    Implements (pointDoubleWith isZero') pointDoubleSpec :=
  ⟨pointDoubleWith_sound hz.sound, pointDoubleWith_complete hz⟩

theorem pointDoubleGadget_implements :
    Implements (pointDoubleGadget (F := F) (H := H)) pointDoubleSpec :=
  pointDoubleWith_implements isZero_implements

/-! ## `pointAdd` -/

/-- Specification of `pointAddWith`: for boolean `isInf` flags, outputs `pointAdd p1 p2`. -/
def pointAddSpec : Spec F H (Both CurvePoint CurvePoint) CurvePoint where
  pre pq := IsBool pq.1.isInf ∧ IsBool pq.2.isInf
  post pq out := out = pointAdd pq.1 pq.2

theorem pointAddWith_sound {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Sound isZero' isZeroSpec) :
    Sound (pointAddWith isZero') pointAddSpec := by
  intro n env pq hpre hc
  simp only [pointAddSpec, evalShape_both, evalShape_curvePoint] at hpre ⊢
  obtain ⟨hp1Inf, hp2Inf⟩ := hpre
  simp [pointAddWith, select, square, mul] at hc
  obtain ⟨hcEq, hcY, hAddInf, hx1Sq, hNum, hDenRaw, hLam, hLamSq, hLamDx, hAx, hAy,
          hcSelT, hcSelR⟩ := hc
  set xEq := (isEqualWith isZero' (pq.1.x, pq.2.x)).output n
  set m1 := (isEqualWith isZero' (pq.1.x, pq.2.x)).size n
  set ySum0 := (isZero' (pq.1.y + pq.2.y)).output (n + m1)
  set m2 := (isZero' (pq.1.y + pq.2.y)).size (n + m1)
  set base := n + m1 + m2
  have hXeq := isEqualWith_sound hz n env (pq.1.x, pq.2.x) trivial hcEq
  simp only [isEqualSpec, evalShape_both, evalShape_single] at hXeq
  have hY0 := hz (n + m1) env (pq.1.y + pq.2.y) trivial hcY
  simp only [isZeroSpec, evalShape_single, Lin.eval_add] at hY0
  -- Compose with `selectPointIn_sound` instead of unfolding `selectPoint`.
  set affPt : CurvePoint (Lin F) :=
    ⟨.var (.aux (base + 1 + 1 + 1 + 1 + 1 + 1 + 1)),
     .var (.aux (base + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)),
     .var (.aux base)⟩
  set nT := base + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  have hSelT := selectPointIn_sound nT env (pq.2.isInf, (pq.1, affPt)) hp2Inf hcSelT
  simp only [selectPointSpec, evalShape_both, evalShape_single, evalShape_curvePoint] at hSelT
  set tPt := (selectPointIn (pq.2.isInf, (pq.1, affPt))).output nT
  set nR := nT + (selectPointIn (pq.2.isInf, (pq.1, affPt))).size nT
  have hSelR := selectPointIn_sound nR env (pq.1.isInf, (pq.2, tPt)) hp1Inf hcSelR
  simp only [selectPointSpec, evalShape_both, evalShape_single, evalShape_curvePoint] at hSelR
  -- Rewrite the goal output to `evalShape env (selectPointIn ...)` and apply `hSelR` and `hSelT`.
  have hOut : evalShape (In := CurvePoint) env ((pointAddWith isZero' pq).output n) =
      evalShape (In := CurvePoint) env
        ((selectPointIn (H := H) (pq.1.isInf, (pq.2, tPt))).output nR) := by
    simp [pointAddWith, select, square, mul, tPt, nR, nT, affPt, base, m1, m2]
  simp only [evalShape_curvePoint] at hOut
  rw [hOut, hSelR]
  unfold pointAdd
  by_cases h1 : pq.1.isInf.eval env ≠ 0
  · have h1_1 : pq.1.isInf.eval env = 1 := hp1Inf.resolve_left h1
    simp [h1_1]
  · have h1_0 : pq.1.isInf.eval env = 0 := Classical.not_not.mp h1
    simp only [h1_0, ne_eq, not_true_eq_false, zero_ne_one, ↓reduceIte]
    rw [hSelT]
    by_cases h2 : pq.2.isInf.eval env ≠ 0
    · have h2_1 : pq.2.isInf.eval env = 1 := hp2Inf.resolve_left h2
      simp [h1_0, h2_1]
    · have h2_0 : pq.2.isInf.eval env = 0 := Classical.not_not.mp h2
      simp only [h2_0, zero_ne_one, not_true_eq_false, ↓reduceIte, affPt, Lin.eval_var, Env.get_aux]
      by_cases hx : pq.1.x.eval env = pq.2.x.eval env
      · have hxEq1 : xEq.eval env = 1 := by rw [hXeq]; simp [hx]
        simp only [hx, ↓reduceIte]
        by_cases hy : pq.1.y.eval env + pq.2.y.eval env = 0
        · have hy0_1 : ySum0.eval env = 1 := by rw [hY0]; simp [hy]
          have hadd1 : env.aux base = 1 := by
            rw [← hAddInf, hxEq1, hy0_1, mul_one]
          simp only [hy, ↓reduceIte, CurvePoint.inf]
          rw [hadd1] at hAx hAy ⊢
          simp only [sub_self, zero_mul] at hAx hAy
          ext
          · exact hAx.symm
          · exact hAy.symm
          · rfl
        · have hy0_0 : ySum0.eval env = 0 := by rw [hY0]; simp [hy]
          have hadd0 : env.aux base = 0 := by
            rw [← hAddInf, hxEq1, hy0_0, mul_zero]
          simp only [hy, ↓reduceIte]
          rw [hxEq1, one_mul] at hNum hDenRaw
          have hNumEq : env.aux (base + 1 + 1) =
              ((3 : Nat) : F) * (pq.1.x.eval env * pq.1.x.eval env) := by
            simp only [Nat.cast_ofNat]
            rw [hx1Sq]; linear_combination -hNum
          have hDenEq : env.aux (base + 1 + 1 + 1) = pq.1.y.eval env + pq.2.y.eval env := by
            linear_combination -hDenRaw
          rw [hDenEq, hadd0, add_zero, hNumEq] at hLam
          have hLamEq : env.aux (base + 1 + 1 + 1 + 1) =
              ((3 : Nat) : F) * pq.1.x.eval env * pq.1.x.eval env *
                (pq.1.y.eval env + pq.2.y.eval env)⁻¹ := by
            calc env.aux (base + 1 + 1 + 1 + 1)
                = (pq.1.y.eval env + pq.2.y.eval env)⁻¹ *
                    ((pq.1.y.eval env + pq.2.y.eval env) * env.aux (base + 1 + 1 + 1 + 1)) := by
                  rw [inv_mul_cancel_left₀ hy]
              _ = (pq.1.y.eval env + pq.2.y.eval env)⁻¹ *
                    (((3 : Nat) : F) * (pq.1.x.eval env * pq.1.x.eval env)) := by rw [hLam]
              _ = _ := by ring
          rw [hadd0, sub_zero, one_mul] at hAx hAy
          ext
          · rw [← hAx, ← hLamSq, hLamEq, hx]
          · rw [← hAy, ← hLamDx, ← hLamSq, hLamEq, hx]
          · exact hadd0
      · have hxEq0 : xEq.eval env = 0 := by rw [hXeq]; simp [hx]
        have hadd0 : env.aux base = 0 := by
          rw [← hAddInf, hxEq0, zero_mul]
        simp only [hx, ↓reduceIte]
        rw [hxEq0, zero_mul] at hNum hDenRaw
        have hNumEq : env.aux (base + 1 + 1) = pq.2.y.eval env - pq.1.y.eval env := by
          linear_combination -hNum
        have hDenEq : env.aux (base + 1 + 1 + 1) = pq.2.x.eval env - pq.1.x.eval env := by
          linear_combination -hDenRaw
        have hdx : pq.2.x.eval env - pq.1.x.eval env ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        rw [hDenEq, hadd0, add_zero, hNumEq] at hLam
        have hLamEq : env.aux (base + 1 + 1 + 1 + 1) =
            (pq.2.y.eval env - pq.1.y.eval env) * (pq.2.x.eval env - pq.1.x.eval env)⁻¹ := by
          calc env.aux (base + 1 + 1 + 1 + 1)
              = (pq.2.x.eval env - pq.1.x.eval env)⁻¹ *
                  ((pq.2.x.eval env - pq.1.x.eval env) * env.aux (base + 1 + 1 + 1 + 1)) := by
                rw [inv_mul_cancel_left₀ hdx]
            _ = (pq.2.x.eval env - pq.1.x.eval env)⁻¹ *
                  (pq.2.y.eval env - pq.1.y.eval env) := by rw [hLam]
            _ = _ := by ring
        rw [hadd0, sub_zero, one_mul] at hAx hAy
        ext
        · rw [← hAx, ← hLamSq, hLamEq]
        · rw [← hAy, ← hLamDx, ← hLamSq, hLamEq]
        · exact hadd0

theorem pointAddWith_complete {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) :
    Complete (pointAddWith isZero') pointAddSpec := by
  intro n h env pq hpre _ hh
  simp only [pointAddSpec, evalShape_both, evalShape_curvePoint] at hpre
  obtain ⟨hp1Inf, hp2Inf⟩ := hpre
  simp [pointAddWith, select, square, mul, Circuit.size] at hh ⊢
  obtain ⟨hhEq, hhY, hAddInf, hx1Sq, hNum, hDenRaw, hLam, hLamSq, hLamDx, hAx, hAy,
          hhSelT, hhSelR⟩ := hh
  have hcEq : ConstraintsHold env ((isEqualWith isZero' (pq.1.x, pq.2.x)).ops n) :=
    isEqualWith_complete hz.complete n h env (pq.1.x, pq.2.x) trivial trivial hhEq
  have hXeq := isEqualWith_sound hz.sound n env (pq.1.x, pq.2.x) trivial hcEq
  simp only [isEqualSpec, evalShape_both, evalShape_single] at hXeq
  set m1 := allocCount ((isEqualWith isZero' (pq.1.x, pq.2.x)).ops n)
  have hcY : ConstraintsHold env ((isZero' (pq.1.y + pq.2.y)).ops (n + m1)) :=
    hz.complete (n + m1) h env (pq.1.y + pq.2.y) trivial trivial hhY
  have hY0 := hz.sound (n + m1) env (pq.1.y + pq.2.y) trivial hcY
  simp only [isZeroSpec, evalShape_single, Lin.eval_add] at hY0
  set m2 := allocCount ((isZero' (pq.1.y + pq.2.y)).ops (n + m1))
  set base := n + m1 + m2
  have hxEqBool : IsBool (((isEqualWith isZero' (pq.1.x, pq.2.x)).output n).eval env) := by
    rw [hXeq]; split_ifs <;> simp [IsBool]
  set affPt : CurvePoint (Lin F) :=
    ⟨.var (.aux (base + 1 + 1 + 1 + 1 + 1 + 1 + 1)),
     .var (.aux (base + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)),
     .var (.aux base)⟩
  set nT := base + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  have hcSelT := selectPointIn_complete nT h env (pq.2.isInf, (pq.1, affPt)) hp2Inf trivial hhSelT
  set tPt := (selectPointIn (pq.2.isInf, (pq.1, affPt))).output nT
  set nR := nT + allocCount ((selectPointIn (pq.2.isInf, (pq.1, affPt))).ops nT)
  have hcSelR := selectPointIn_complete nR h env (pq.1.isInf, (pq.2, tPt)) hp1Inf trivial hhSelR
  refine ⟨hcEq, hcY, hAddInf.symm, hx1Sq.symm, ?_, ?_, ?_,
          hLamSq.symm, hLamDx.symm, hAx.symm, hAy.symm, hcSelT, hcSelR⟩
  · rw [hNum]; rcases hxEqBool with h0 | h0 <;> simp [h0]
  · rw [hDenRaw]; rcases hxEqBool with h0 | h0 <;> simp [h0]
  · rw [hLam]
    have hden_ne : env.aux (base + 1 + 1 + 1) + env.aux base ≠ 0 := by
      rw [hDenRaw, hAddInf, hXeq, hY0]
      by_cases hx : pq.1.x.eval env = pq.2.x.eval env
      · by_cases hy : pq.1.y.eval env + pq.2.y.eval env = 0
        · simp [hx, hy]
        · simp [hx, hy]
      · simp [hx, sub_ne_zero.mpr (Ne.symm hx)]
    rw [mul_left_comm, mul_inv_cancel₀ hden_ne, mul_one]

theorem pointAddWith_implements {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) :
    Implements (pointAddWith isZero') pointAddSpec :=
  ⟨pointAddWith_sound hz.sound, pointAddWith_complete hz⟩

theorem pointAddGadget_implements :
    Implements (pointAddGadget (F := F) (H := H)) pointAddSpec :=
  pointAddWith_implements isZero_implements

/-! ## `scalarMulBits` -/

/-- Specification of `scalarMulBitsWith`: for boolean `isInf` and boolean `bits`, outputs
`scalarMulBits point bits`. -/
def scalarMulBitsSpec {k : Nat} : Spec F H (ScalarMulInput k) CurvePoint where
  pre inp :=
    IsBool inp.point.isInf ∧
    ∀ i (hi : i < k), IsBool inp.bits[i]
  post inp out := out = scalarMulBits inp.point inp.bits

theorem scalarMulBitsAuxWith_sound {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Sound double' pointDoubleSpec)
    (ha : Sound add' pointAddSpec)
    (hs : Sound selectPt' selectPointSpec)
    (env : Env F) (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k)
    (hp : IsBool (p.isInf.eval env))
    (hbits : ∀ i (hi : i < k), IsBool (bits[i].eval env)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat) (acc : CurvePoint (Lin F)),
      IsBool (acc.isInf.eval env) →
      ConstraintsHold env ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).ops n) →
      evalShape (In := CurvePoint) env
          ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).output n) =
        scalarMulBitsAux (evalShape (In := CurvePoint) env p) (bits.map (Lin.eval env)) m hm
          (evalShape (In := CurvePoint) env acc)
  | 0, _, _, _, _, _ => by simp [scalarMulBitsAuxWith, scalarMulBitsAux]
  | m + 1, hm, n, acc, hacc, hc => by
    simp only [scalarMulBitsAuxWith, Circuit.ops_bind, Circuit.output_bind,
      constraintsHold_append] at hc ⊢
    obtain ⟨hcDbl, hcAdd, hcSel, hcRec⟩ := hc
    set dbl := (double' acc).output n
    set n1 := n + (double' acc).size n
    set added := (add' (dbl, p)).output n1
    set n2 := n1 + (add' (dbl, p)).size n1
    set next := (selectPt' (bits[m], (added, dbl))).output n2
    set n3 := n2 + (selectPt' (bits[m], (added, dbl))).size n2
    have hDblEq : evalShape (In := CurvePoint) env dbl =
        pointDouble (evalShape (In := CurvePoint) env acc) :=
      hd n env acc hacc hcDbl
    have hDblInf : IsBool (dbl.isInf.eval env) := by
      have hEq := congrArg CurvePoint.isInf hDblEq
      simp only [evalShape_curvePoint] at hEq
      rw [hEq]
      exact isInf_bool_pointDouble (evalShape (In := CurvePoint) env acc)
    have hAddEq : evalShape (In := CurvePoint) env added =
        pointAdd (evalShape (In := CurvePoint) env dbl) (evalShape (In := CurvePoint) env p) :=
      ha n1 env (dbl, p) ⟨hDblInf, hp⟩ hcAdd
    have hBitM : IsBool (bits[m].eval env) := hbits m hm
    have hSelEq : evalShape (In := CurvePoint) env next =
        if bits[m].eval env = 1 then evalShape (In := CurvePoint) env added
        else evalShape (In := CurvePoint) env dbl :=
      hs n2 env (bits[m], (added, dbl)) hBitM hcSel
    have hNextInf : IsBool (next.isInf.eval env) := by
      have hEq := congrArg CurvePoint.isInf hSelEq
      simp only [evalShape_curvePoint] at hEq
      rw [hEq]
      split_ifs
      · have hAddInf := congrArg CurvePoint.isInf hAddEq
        simp only [evalShape_curvePoint] at hAddInf
        rw [hAddInf]
        exact isInf_bool_pointAdd hDblInf hp
      · exact hDblInf
    have ih := scalarMulBitsAuxWith_sound hd ha hs env p bits hp hbits m
      (Nat.le_of_succ_le hm) n3 next hNextInf hcRec
    rw [ih]
    simp only [scalarMulBitsAux, Vector.getElem_map]
    have hIf :
        (if bits[m].eval env = 1 then evalShape (In := CurvePoint) env added
         else evalShape (In := CurvePoint) env dbl) =
        if bits[m].eval env = 0 then evalShape (In := CurvePoint) env dbl
        else evalShape (In := CurvePoint) env added := by
      rcases hBitM with h0 | h0 <;> simp [h0]
    rw [hSelEq, hIf, hAddEq, hDblEq]

theorem scalarMulBitsAuxWith_complete {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Implements double' pointDoubleSpec)
    (ha : Implements add' pointAddSpec)
    (hs : Implements selectPt' selectPointSpec)
    (h : H) (env : Env F) (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k)
    (hp : IsBool (p.isInf.eval env))
    (hbits : ∀ i (hi : i < k), IsBool (bits[i].eval env)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat) (acc : CurvePoint (Lin F)),
      IsBool (acc.isInf.eval env) →
      Honest h env n ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).ops n) →
      ConstraintsHold env ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).ops n)
  | 0, _, _, _, _, _ => by simp [scalarMulBitsAuxWith]
  | m + 1, hm, n, acc, hacc, hh => by
    simp only [scalarMulBitsAuxWith, Circuit.ops_bind, Circuit.size,
      honest_append, constraintsHold_append] at hh ⊢
    obtain ⟨hhDbl, hhAdd, hhSel, hhRec⟩ := hh
    set dbl := (double' acc).output n
    set n1 := n + (double' acc).size n
    set added := (add' (dbl, p)).output n1
    set n2 := n1 + (add' (dbl, p)).size n1
    set next := (selectPt' (bits[m], (added, dbl))).output n2
    set n3 := n2 + (selectPt' (bits[m], (added, dbl))).size n2
    have hcDbl : ConstraintsHold env ((double' acc).ops n) :=
      hd.complete n h env acc hacc trivial hhDbl
    have hDblEq : evalShape (In := CurvePoint) env dbl =
        pointDouble (evalShape (In := CurvePoint) env acc) :=
      hd.sound n env acc hacc hcDbl
    have hDblInf : IsBool (dbl.isInf.eval env) := by
      have hEq := congrArg CurvePoint.isInf hDblEq
      simp only [evalShape_curvePoint] at hEq
      rw [hEq]
      exact isInf_bool_pointDouble (evalShape (In := CurvePoint) env acc)
    have hcAdd : ConstraintsHold env ((add' (dbl, p)).ops n1) :=
      ha.complete n1 h env (dbl, p) ⟨hDblInf, hp⟩ trivial hhAdd
    have hAddEq : evalShape (In := CurvePoint) env added =
        pointAdd (evalShape (In := CurvePoint) env dbl) (evalShape (In := CurvePoint) env p) :=
      ha.sound n1 env (dbl, p) ⟨hDblInf, hp⟩ hcAdd
    have hBitM : IsBool (bits[m].eval env) := hbits m hm
    have hcSel : ConstraintsHold env ((selectPt' (bits[m], (added, dbl))).ops n2) :=
      hs.complete n2 h env (bits[m], (added, dbl)) hBitM trivial hhSel
    have hSelEq : evalShape (In := CurvePoint) env next =
        if bits[m].eval env = 1 then evalShape (In := CurvePoint) env added
        else evalShape (In := CurvePoint) env dbl :=
      hs.sound n2 env (bits[m], (added, dbl)) hBitM hcSel
    have hNextInf : IsBool (next.isInf.eval env) := by
      have hEq := congrArg CurvePoint.isInf hSelEq
      simp only [evalShape_curvePoint] at hEq
      rw [hEq]
      split_ifs
      · have hAddInf := congrArg CurvePoint.isInf hAddEq
        simp only [evalShape_curvePoint] at hAddInf
        rw [hAddInf]
        exact isInf_bool_pointAdd hDblInf hp
      · exact hDblInf
    have hcRec := scalarMulBitsAuxWith_complete hd ha hs h env p bits hp hbits m
      (Nat.le_of_succ_le hm) n3 next hNextInf hhRec
    exact ⟨hcDbl, hcAdd, hcSel, hcRec⟩

theorem scalarMulBitsWith_sound {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Sound double' pointDoubleSpec)
    (ha : Sound add' pointAddSpec)
    (hs : Sound selectPt' selectPointSpec) :
    Sound (scalarMulBitsWith (k := k) double' add' selectPt') scalarMulBitsSpec := by
  intro n env inp hpre hc
  simp only [scalarMulBitsWith, ops_scope, output_scope, constraintsHold_enter,
    constraintsHold_append, constraintsHold_exit, constraintsHold_nil, and_true] at hc ⊢
  simp only [scalarMulBitsSpec, evalShape_scalarMulInput, evalShape_curvePoint,
    Vector.getElem_map] at hpre ⊢
  exact scalarMulBitsAuxWith_sound hd ha hs env inp.point inp.bits hpre.1 hpre.2 k
    (Nat.le_refl k) n CurvePoint.infLin (Or.inr rfl) hc

theorem scalarMulBitsWith_complete {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Implements double' pointDoubleSpec)
    (ha : Implements add' pointAddSpec)
    (hs : Implements selectPt' selectPointSpec) :
    Complete (scalarMulBitsWith (k := k) double' add' selectPt') scalarMulBitsSpec := by
  intro n h env inp hpre _ hh
  simp only [scalarMulBitsWith, ops_scope, honest_enter, honest_append, honest_exit, honest_nil,
    and_true, constraintsHold_enter, constraintsHold_append, constraintsHold_exit,
    constraintsHold_nil] at hh ⊢
  simp only [scalarMulBitsSpec, evalShape_scalarMulInput, evalShape_curvePoint,
    Vector.getElem_map] at hpre
  exact scalarMulBitsAuxWith_complete hd ha hs h env inp.point inp.bits hpre.1 hpre.2 k
    (Nat.le_refl k) n CurvePoint.infLin (Or.inr rfl) hh

theorem scalarMulBitsWith_implements {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : Implements double' pointDoubleSpec)
    (ha : Implements add' pointAddSpec)
    (hs : Implements selectPt' selectPointSpec) :
    Implements (scalarMulBitsWith (k := k) double' add' selectPt') scalarMulBitsSpec :=
  ⟨scalarMulBitsWith_sound hd.sound ha.sound hs.sound,
   scalarMulBitsWith_complete hd ha hs⟩

theorem scalarMulBitsGadget_implements {k : Nat} :
    Implements (scalarMulBitsGadget (F := F) (H := H) (k := k)) scalarMulBitsSpec :=
  scalarMulBitsWith_implements pointDoubleGadget_implements pointAddGadget_implements
    selectPointIn_implements

/-! ## `pointDoubleCanon` and `scalarMulBitsOnCurveSpec` -/

/-- Specification of `pointDoubleCanonWith`: for canonical points (`isInf` boolean and
`isInf = 1 → y = 0`), outputs `pointDouble p`. -/
def pointDoubleCanonSpec : Spec F H CurvePoint CurvePoint where
  pre p := IsBool p.isInf ∧ (p.isInf = 1 → p.y = 0)
  post p out := out = pointDouble p

theorem pointDoubleCanonWith_sound {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Sound isZero' isZeroSpec) :
    Sound (pointDoubleCanonWith isZero') pointDoubleCanonSpec := by
  intro n env p hpre hc
  simp [pointDoubleCanonWith, square, mul] at hc
  obtain ⟨hcZ, hxSq, hLam, hLamSq, hLamDx, hRx, hRy⟩ := hc
  have hZ := hz n env (p.y + p.y) trivial hcZ
  simp only [isZeroSpec, evalShape_single, Lin.eval_add] at hZ
  set z := (isZero' (p.y + p.y)).output n
  change z.eval env = if p.y.eval env + p.y.eval env = 0 then 1 else 0 at hZ
  simp only [pointDoubleCanonSpec, evalShape_curvePoint] at hpre ⊢
  simp [pointDoubleCanonWith, square, mul]
  unfold pointDouble
  by_cases hinf : p.isInf.eval env ≠ 0
  · have hinf1 : p.isInf.eval env = 1 := hpre.1.resolve_left hinf
    have hy0 : p.y.eval env = 0 := hpre.2 hinf1
    have h2y : p.y.eval env + p.y.eval env = 0 := by simp [hy0]
    have hz1 : z.eval env = 1 := by rw [hZ]; simp [h2y]
    rw [ite_eq_left hinf]
    simp only [CurvePoint.inf]
    rw [hz1] at hRx hRy
    simp only [sub_self, zero_mul] at hRx hRy
    ext
    · exact hRx.symm
    · exact hRy.symm
    · exact hz1
  · have hinf0 : p.isInf.eval env = 0 := Classical.not_not.mp hinf
    rw [ite_eq_right hinf]
    by_cases h2y : p.y.eval env + p.y.eval env = 0
    · rw [ite_eq_left h2y]
      simp only [CurvePoint.inf]
      have hz1 : z.eval env = 1 := by rw [hZ]; simp [h2y]
      rw [hz1] at hRx hRy
      simp only [sub_self, zero_mul] at hRx hRy
      ext
      · exact hRx.symm
      · exact hRy.symm
      · exact hz1
    · rw [ite_eq_right h2y]
      have hz0 : z.eval env = 0 := by rw [hZ]; simp [h2y]
      rw [hz0, add_zero] at hLam
      have hlam_eq : env.aux (n + (isZero' (p.y + p.y)).size n + 1) =
          ((3 : Nat) : F) * p.x.eval env * p.x.eval env * (p.y.eval env + p.y.eval env)⁻¹ := by
        have hmul : (p.y.eval env + p.y.eval env) *
              env.aux (n + (isZero' (p.y + p.y)).size n + 1) =
            ((3 : Nat) : F) * (p.x.eval env * p.x.eval env) := by
          simp only [Nat.cast_ofNat]
          rw [hLam, ← hxSq]
        calc env.aux (n + (isZero' (p.y + p.y)).size n + 1)
            = (p.y.eval env + p.y.eval env)⁻¹ *
                ((p.y.eval env + p.y.eval env) *
                  env.aux (n + (isZero' (p.y + p.y)).size n + 1)) := by
              rw [inv_mul_cancel_left₀ h2y]
          _ = (p.y.eval env + p.y.eval env)⁻¹ *
                (((3 : Nat) : F) * (p.x.eval env * p.x.eval env)) := by rw [hmul]
          _ = ((3 : Nat) : F) * p.x.eval env * p.x.eval env * (p.y.eval env + p.y.eval env)⁻¹ := by
              ring
      rw [hz0, sub_zero, one_mul] at hRx hRy
      ext
      · rw [← hRx, ← hLamSq, hlam_eq]
      · rw [← hRy, ← hLamDx, ← hLamSq, hlam_eq]
      · exact hz0

theorem pointDoubleCanonWith_complete {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) :
    Complete (pointDoubleCanonWith isZero') pointDoubleCanonSpec := by
  intro n h env p hpre _ hh
  simp [pointDoubleCanonWith, square, mul] at hh ⊢
  obtain ⟨hhZ, hxSq, hLam, hLamSq, hLamDx, hRx, hRy⟩ := hh
  have hcZ : ConstraintsHold env ((isZero' (p.y + p.y)).ops n) :=
    hz.complete n h env (p.y + p.y) trivial trivial hhZ
  have hZ := hz.sound n env (p.y + p.y) trivial hcZ
  simp only [isZeroSpec, evalShape_single, Lin.eval_add] at hZ
  have hden : p.y.eval env + p.y.eval env + ((isZero' (p.y + p.y)).output n).eval env ≠ 0 := by
    rw [hZ]
    by_cases h2y : p.y.eval env + p.y.eval env = 0
    · simp [h2y]
    · simp [h2y]
  refine ⟨hcZ, hxSq.symm, ?_, hLamSq.symm, hLamDx.symm, hRx.symm, hRy.symm⟩
  erw [hLam]
  calc (p.y.eval env + p.y.eval env + ((isZero' (p.y + p.y)).output n).eval env) *
        (3 * env.aux (n + (isZero' (p.y + p.y)).size n) *
          (p.y.eval env + p.y.eval env + ((isZero' (p.y + p.y)).output n).eval env)⁻¹)
      = (p.y.eval env + p.y.eval env + ((isZero' (p.y + p.y)).output n).eval env) *
          (p.y.eval env + p.y.eval env + ((isZero' (p.y + p.y)).output n).eval env)⁻¹ *
          (3 * env.aux (n + (isZero' (p.y + p.y)).size n)) := by ring
    _ = 3 * env.aux (n + (isZero' (p.y + p.y)).size n) := by
        rw [mul_inv_cancel₀ hden, one_mul]

theorem pointDoubleCanonWith_implements {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) :
    Implements (pointDoubleCanonWith isZero') pointDoubleCanonSpec :=
  ⟨pointDoubleCanonWith_sound hz.sound, pointDoubleCanonWith_complete hz⟩

theorem pointDoubleCanonGadget_implements :
    Implements (pointDoubleCanonGadget (F := F) (H := H)) pointDoubleCanonSpec :=
  pointDoubleCanonWith_implements isZero_implements

/-- Specification of on-curve scalar multiplication: when `inp.point` lies on `y² = x³ + b`
and every bit is boolean, outputs `scalarMulBits inp.point inp.bits`. -/
def scalarMulBitsOnCurveSpec (b : F) {k : Nat} : Spec F H (ScalarMulInput k) CurvePoint where
  pre inp := onCurve b inp.point ∧ ∀ j : Fin k, IsBool inp.bits[j]
  post inp out := out = scalarMulBits inp.point inp.bits

end GadgetProofs

end Lurk
