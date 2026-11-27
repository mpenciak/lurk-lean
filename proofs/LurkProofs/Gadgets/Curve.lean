module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.IsZero
public import LurkProofs.Gadgets.IsEqual
public import LurkProofs.Causality.Helpers
public import Lurk.Gadgets.Curve

/-!
# Single-pass 4-mode verification of in-circuit Pasta elliptic curve gadgets

Proves:
1. Algebraic invariants of native curve operations (`onCurve` preservation for `pointNeg`,
   `pointDouble`, `pointAdd`, `scalarMulBits`; identity, negation, doubling, and commutativity).
2. Single-pass `RelocVerified` (D85) and `@[spec]` rules for `assertOnCurve`, `selectPoint` /
   `selectPointIn`, `pointDoubleWith` / `pointDoubleGadget`, `pointAddWith` / `pointAddGadget`,
   `scalarMulBitsWith` / `scalarMulBitsGadget`, and `pointDoubleCanonWith` /
   `pointDoubleCanonGadget`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

@[ext] theorem CurvePoint.ext {α : Type} {p q : CurvePoint α}
    (hx : p.x = q.x) (hy : p.y = q.y) (hinf : p.isInf = q.isInf) : p = q := by
  cases p; cases q; simp_all

theorem curvePoint_auxBelow_mono {F : Type} {m₁ m₂ : Nat} {p : CurvePoint (Lin F)}
    (hp : AllWires.all (Lin.auxBelow m₁) p) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) p := by
  simp only [allWires_curvePoint] at hp ⊢
  exact ⟨hp.1.mono hle, hp.2.1.mono hle, hp.2.2.mono hle⟩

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
  · refine ⟨Or.inl rfl, fun _ => ?_, fun h => absurd h zero_ne_one⟩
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
  · refine ⟨Or.inl rfl, fun _ => ?_, fun h => absurd h zero_ne_one⟩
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

theorem assertOnCurve_relocVerified (b : F) :
    (assertOnCurveSpec (F := F) (H := H) b).RelocVerified (assertOnCurve (H := H) b) := by
  apply cwp_to_assert_relocVerified
  intro p
  unfold assertOnCurve assertOnCurveSpec
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals (try simp only [onCurve] at *); grind

theorem assertOnCurve_sound (b : F) :
    (assertOnCurveSpec (F := F) (H := H) b).Sound (assertOnCurve (H := H) b) :=
  (assertOnCurve_relocVerified b).sound
theorem assertOnCurve_causal (b : F) :
    GadgetCausal (F := F) (H := H) (In := CurvePoint) (Out := UnitShape)
      (assertOnCurve b) :=
  (assertOnCurve_relocVerified b).causal

/-! ## `selectPoint` -/

/-- Specification of `selectPointIn`: when `IsBool cond`, selects `p1` for `1` and `p2` for `0`. -/
def selectPointSpec :
    Spec F H (Both Single (Both CurvePoint CurvePoint)) CurvePoint where
  pre inp := IsBool inp.1
  post inp out := out = if inp.1 = 1 then inp.2.1 else inp.2.2

theorem selectPointIn_relocVerified :
    (selectPointSpec (F := F) (H := H)).RelocVerified (selectPointIn (F := F) (H := H)) := by
  apply cwp_to_relocVerified
  intro inp
  unfold selectPointIn selectPoint selectPointSpec
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals grind

@[spec] theorem selectPointIn_spec (inp : Both Single (Both CurvePoint CurvePoint) (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectPointIn (H := H) inp)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (inp.1.eval env)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) inp) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := CurvePoint) env r =
                  if inp.1.eval env = 1 then evalShape (In := CurvePoint) env inp.2.1
                  else evalShape (In := CurvePoint) env inp.2.2
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) →
          post r mode m)
      post eposts := by
  have ht := (selectPointIn_relocVerified (F := F) (H := H)).spec inp post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨hpre, hcont⟩
  | complete _ _ => exact ⟨⟨hpre, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## `pointDouble` -/

/-- Specification of `pointDoubleWith`: for boolean `isInf`, outputs `pointDouble p`. -/
def pointDoubleSpec : Spec F H CurvePoint CurvePoint where
  pre p := IsBool p.isInf
  post p out := out = pointDouble p

private theorem pointDouble_algebraic {px py pinf twoYZero outInf xSq lam lamSq lamDx rx ry : F}
    (hpinf : IsBool pinf)
    (htwoY : twoYZero = if py + py = 0 then 1 else 0)
    (houtInf : outInf = if pinf = 1 then 1 else twoYZero)
    (hxSq : xSq = px * px)
    (hlam : (py + py + twoYZero) * lam = ((3 : Nat) : F) * xSq)
    (hlamSq : lamSq = lam * lam)
    (hlamDx : lamDx = lam * (px - (lamSq - px - px)))
    (hrx : rx = (1 - outInf) * (lamSq - px - px))
    (hry : ry = (1 - outInf) * (lamDx - py)) :
    (⟨rx, ry, outInf⟩ : CurvePoint F) = pointDouble ⟨px, py, pinf⟩ := by
  unfold pointDouble
  by_cases hinf : pinf ≠ 0
  · have hinf1 : pinf = 1 := hpinf.resolve_left hinf
    rw [ite_eq_left hinf]
    have ho1 : outInf = 1 := by rw [houtInf, ite_eq_left hinf1]
    ext <;> simp [hrx, hry, ho1, CurvePoint.inf]
  · have hinf0 : pinf = 0 := Classical.not_not.mp hinf
    rw [ite_eq_right hinf]
    by_cases h2y : py + py = 0
    · rw [ite_eq_left h2y]
      have hz1 : twoYZero = 1 := by rw [htwoY, ite_eq_left h2y]
      have ho1 : outInf = 1 := by rw [houtInf, hinf0, ite_eq_right zero_ne_one, hz1]
      ext <;> simp [hrx, hry, ho1, CurvePoint.inf]
    · rw [ite_eq_right h2y]
      have hz0 : twoYZero = 0 := by rw [htwoY, ite_eq_right h2y]
      have ho0 : outInf = 0 := by rw [houtInf, hinf0, ite_eq_right zero_ne_one, hz0]
      rw [hz0, add_zero, hxSq] at hlam
      have hlam_eq : lam = ((3 : Nat) : F) * px * px * (py + py)⁻¹ := by
        calc lam = (py + py)⁻¹ * ((py + py) * lam) := by rw [inv_mul_cancel_left₀ h2y]
          _ = (py + py)⁻¹ * (((3 : Nat) : F) * (px * px)) := by rw [hlam]
          _ = ((3 : Nat) : F) * px * px * (py + py)⁻¹ := by ring
      ext
      · rw [hrx, ho0, sub_zero, one_mul, hlamSq, hlam_eq]
      · rw [hry, ho0, sub_zero, one_mul, hlamDx, hlamSq, hlam_eq]
      · exact ho0

theorem pointDoubleWith_relocVerified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (pointDoubleSpec (F := F) (H := H)).RelocVerified (pointDoubleWith isZero') := by
  apply cwp_to_relocVerified
  intro p
  unfold pointDoubleWith pointDoubleSpec
  have hzS := hz.spec
  sym =>
    vcgen [hzS]
    all_goals tactic =>
      split_cmode
      all_goals (
        simp only [isZeroSpec] at *
        first
        | done
        | grind
        | (apply pointDouble_algebraic; all_goals (first | assumption | grind)))

theorem pointDoubleGadget_relocVerified :
    (pointDoubleSpec (F := F) (H := H)).RelocVerified (pointDoubleGadget (F := F) (H := H)) :=
  pointDoubleWith_relocVerified isZero_relocVerified

@[spec] theorem pointDoubleGadget_spec (p : CurvePoint (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (pointDoubleGadget (H := H) p)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (p.isInf.eval env)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) p) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := CurvePoint) env r = pointDouble (evalShape (In := CurvePoint) env p)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) →
          post r mode m)
      post eposts := by
  have ht := (pointDoubleGadget_relocVerified (F := F) (H := H)).spec p post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨hpre, hcont⟩
  | complete _ _ => exact ⟨⟨hpre, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## `pointAdd` -/

/-- Specification of `pointAddWith`: for boolean `isInf` flags, outputs `pointAdd p1 p2`. -/
def pointAddSpec : Spec F H (Both CurvePoint CurvePoint) CurvePoint where
  pre pq := IsBool pq.1.isInf ∧ IsBool pq.2.isInf
  post pq out := out = pointAdd pq.1 pq.2

private theorem pointAdd_algebraic
    {p1 p2 : CurvePoint F} {xEq ySum0 addIsInf x1Sq num denRaw lam lamSq lamDx ax ay : F}
    {t r : CurvePoint F}
    (hp1 : IsBool p1.isInf) (hp2 : IsBool p2.isInf)
    (hxEq : xEq = if p1.x = p2.x then 1 else 0)
    (hy0 : ySum0 = if p1.y + p2.y = 0 then 1 else 0)
    (haddInf : addIsInf = xEq * ySum0)
    (hx1Sq : x1Sq = p1.x * p1.x)
    (hnum : num = if xEq = 1 then ((3 : Nat) : F) * x1Sq else p2.y - p1.y)
    (hdenRaw : denRaw = if xEq = 1 then p1.y + p2.y else p2.x - p1.x)
    (hlam : (denRaw + addIsInf) * lam = num)
    (hlamSq : lamSq = lam * lam)
    (hlamDx : lamDx = lam * (p1.x - (lamSq - p1.x - p2.x)))
    (hax : ax = (1 - addIsInf) * (lamSq - p1.x - p2.x))
    (hay : ay = (1 - addIsInf) * (lamDx - p1.y))
    (ht : t = if p2.isInf = 1 then p1 else ⟨ax, ay, addIsInf⟩)
    (hr : r = if p1.isInf = 1 then p2 else t) :
    r = pointAdd p1 p2 := by
  rw [hr]
  unfold pointAdd
  by_cases h1 : p1.isInf ≠ 0
  · have h1_1 : p1.isInf = 1 := hp1.resolve_left h1
    simp [h1_1]
  · have h1_0 : p1.isInf = 0 := Classical.not_not.mp h1
    simp only [h1_0, ne_eq, not_true_eq_false, zero_ne_one, ↓reduceIte]
    rw [ht]
    by_cases h2 : p2.isInf ≠ 0
    · have h2_1 : p2.isInf = 1 := hp2.resolve_left h2
      simp [h2_1]
    · have h2_0 : p2.isInf = 0 := Classical.not_not.mp h2
      simp only [h2_0, zero_ne_one, not_true_eq_false, ↓reduceIte]
      by_cases hx : p1.x = p2.x
      · have hx1 : xEq = 1 := by rw [hxEq, ite_eq_left hx]
        simp only [hx, ↓reduceIte]
        by_cases hy : p1.y + p2.y = 0
        · have hy1 : ySum0 = 1 := by rw [hy0, ite_eq_left hy]
          have ha1 : addIsInf = 1 := by rw [haddInf, hx1, hy1, mul_one]
          simp only [hy, ↓reduceIte, CurvePoint.inf]
          ext <;> simp [hax, hay, ha1]
        · have hy0' : ySum0 = 0 := by rw [hy0, ite_eq_right hy]
          have ha0 : addIsInf = 0 := by rw [haddInf, hx1, hy0', mul_zero]
          simp only [hy, ↓reduceIte]
          rw [hx1, ite_eq_left rfl, hx1Sq] at hnum
          rw [hx1, ite_eq_left rfl] at hdenRaw
          rw [hdenRaw, ha0, add_zero, hnum] at hlam
          have hlam_eq : lam = ((3 : Nat) : F) * p1.x * p1.x * (p1.y + p2.y)⁻¹ := by
            calc lam = (p1.y + p2.y)⁻¹ * ((p1.y + p2.y) * lam) := by rw [inv_mul_cancel_left₀ hy]
              _ = (p1.y + p2.y)⁻¹ * (((3 : Nat) : F) * (p1.x * p1.x)) := by rw [hlam]
              _ = ((3 : Nat) : F) * p1.x * p1.x * (p1.y + p2.y)⁻¹ := by ring
          ext
          · rw [hax, ha0, sub_zero, one_mul, hlamSq, hlam_eq, hx]
          · rw [hay, ha0, sub_zero, one_mul, hlamDx, hlamSq, hlam_eq, hx]
          · exact ha0
      · have hx0 : xEq = 0 := by rw [hxEq, ite_eq_right hx]
        have ha0 : addIsInf = 0 := by rw [haddInf, hx0, zero_mul]
        simp only [hx, ↓reduceIte]
        rw [hx0, ite_eq_right zero_ne_one] at hnum hdenRaw
        have hdx : p2.x - p1.x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        rw [hdenRaw, ha0, add_zero, hnum] at hlam
        have hlam_eq : lam = (p2.y - p1.y) * (p2.x - p1.x)⁻¹ := by
          calc lam = (p2.x - p1.x)⁻¹ * ((p2.x - p1.x) * lam) := by rw [inv_mul_cancel_left₀ hdx]
            _ = (p2.x - p1.x)⁻¹ * (p2.y - p1.y) := by rw [hlam]
            _ = (p2.y - p1.y) * (p2.x - p1.x)⁻¹ := by ring
        ext
        · rw [hax, ha0, sub_zero, one_mul, hlamSq, hlam_eq]
        · rw [hay, ha0, sub_zero, one_mul, hlamDx, hlamSq, hlam_eq]
        · exact ha0

theorem pointAddWith_relocVerified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (pointAddSpec (F := F) (H := H)).RelocVerified (pointAddWith isZero') := by
  apply cwp_to_relocVerified
  intro pq
  unfold pointAddWith pointAddSpec
  have heqS := (isEqualWith_relocVerified_core hz).spec
  have hzS := hz.spec
  sym =>
    vcgen [heqS, hzS]
    all_goals tactic =>
      clear heqS hzS
      split_cmode
      all_goals (
        simp only [isEqualSpec, isZeroSpec] at *
        try dsimp only [p1, p2] at *
        try dsimp only [den] at *
        try dsimp only [x3] at *
        try dsimp only [y3] at *
        first
        | done
        | solve_wfBelow
        | ( refine GenWf.of_lin₂_map (fun _ a b => a * b⁻¹) ?_ ?_
            · refine Lin.wfBelow.mono (by assumption) (by omega)
            · simp only [Lin.wfBelow_add]
              exact ⟨Lin.wfBelow.mono (by assumption) (by omega),
                     Lin.wfBelow.mono (by assumption) (by omega)⟩)
        | grind
        | (apply pointAdd_algebraic; all_goals (first | assumption | grind)))

theorem pointAddGadget_relocVerified :
    (pointAddSpec (F := F) (H := H)).RelocVerified (pointAddGadget (F := F) (H := H)) :=
  pointAddWith_relocVerified isZero_relocVerified

@[spec] theorem pointAddGadget_spec (pq : Both CurvePoint CurvePoint (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (pointAddGadget (H := H) pq)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env =>
              IsBool (pq.1.isInf.eval env) ∧ IsBool (pq.2.isInf.eval env)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) pq) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := CurvePoint) env r =
                  pointAdd (evalShape (In := CurvePoint) env pq.1)
                    (evalShape (In := CurvePoint) env pq.2)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) →
          post r mode m)
      post eposts := by
  have ht := (pointAddGadget_relocVerified (F := F) (H := H)).spec pq post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨hpre, hcont⟩
  | complete _ _ => exact ⟨⟨hpre, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem pointAddGadget_causal :
    GadgetCausal (F := F) (H := H) (In := Both CurvePoint CurvePoint) (Out := CurvePoint)
      pointAddGadget :=
  pointAddGadget_relocVerified.causal

/-! ## `scalarMulBits` -/

/-- Specification of `scalarMulBitsWith`: for boolean `isInf` and boolean `bits`, outputs
`scalarMulBits point bits`. -/
def scalarMulBitsSpec {k : Nat} : Spec F H (ScalarMulInput k) CurvePoint where
  pre inp :=
    IsBool inp.point.isInf ∧
    ∀ i (hi : i < k), IsBool inp.bits[i]
  post inp out := out = scalarMulBits inp.point inp.bits

private theorem scalarMulBitsAuxWith_triple {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : (pointDoubleSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint (Lin F))
      (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env =>
                IsBool (p.isInf.eval env) ∧
                (∀ i (hi : i < k), IsBool (bits[i].eval env)) ∧
                IsBool (acc.isInf.eval env)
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
      have hih := scalarMulBitsAuxWith_triple hd ha hs p bits m (Nat.le_of_succ_le hm)
      unfold scalarMulBitsAuxWith
      sym =>
        vcgen [hdS, haS, hsS, hih]
        · tactic =>
            split_cmode
            all_goals (simp only [pointDoubleSpec] at *; grind)
        · tactic =>
            split_cmode
            case sound =>
              rename_i env hpre hdbl
              simp only [pointDoubleSpec, pointAddSpec] at hdbl ⊢
              have hdblInf : IsBool (dbl.isInf.eval env) := by
                have := congrArg CurvePoint.isInf hdbl; dsimp only at this
                rw [this]; exact isInf_bool_pointDouble _
              exact ⟨hdblInf, hpre.1.1⟩
            case complete =>
              rename_i env hpre hdbl
              simp only [pointDoubleSpec, pointAddSpec] at hdbl ⊢
              have hdblInf : IsBool (dbl.isInf.eval env) := by
                have := congrArg CurvePoint.isInf hdbl; dsimp only at this
                rw [this]; exact isInf_bool_pointDouble _
              exact ⟨⟨hdblInf, hpre.1.1⟩, trivial⟩
            case causal.false => grind
            case causal.true => grind
        · tactic =>
            split_cmode
            all_goals (simp only [selectPointSpec] at *; grind)
        · tactic =>
            split_cmode
            case sound =>
              rename_i env hpre hdbl hadd hsel
              simp only [pointDoubleSpec, pointAddSpec, selectPointSpec] at hdbl hadd hsel
              have hdblInf : IsBool (dbl.isInf.eval env) := by
                have := congrArg CurvePoint.isInf hdbl; dsimp only at this
                rw [this]; exact isInf_bool_pointDouble _
              refine ⟨hpre.1.1, hpre.1.2.1, ?_⟩
              have := congrArg CurvePoint.isInf hsel; dsimp only at this
              rw [this]; split_ifs
              · have haddInf := congrArg CurvePoint.isInf hadd; dsimp only at haddInf
                rw [haddInf]; exact isInf_bool_pointAdd hdblInf hpre.1.1
              · exact hdblInf
            case complete =>
              rename_i env hpre hdbl hadd hsel
              simp only [pointDoubleSpec, pointAddSpec, selectPointSpec] at hdbl hadd hsel
              have hdblInf : IsBool (dbl.isInf.eval env) := by
                have := congrArg CurvePoint.isInf hdbl; dsimp only at this
                rw [this]; exact isInf_bool_pointDouble _
              refine ⟨hpre.1.1, hpre.1.2.1, ?_⟩
              have := congrArg CurvePoint.isInf hsel; dsimp only at this
              rw [this]; split_ifs
              · have haddInf := congrArg CurvePoint.isInf hadd; dsimp only at haddInf
                rw [haddInf]; exact isInf_bool_pointAdd hdblInf hpre.1.1
              · exact hdblInf
            case causal.false => grind
            case causal.true => grind
        · tactic =>
            split_cmode
            case sound =>
              rename_i env hpre hdbl hadd hsel hrec
              simp only [pointDoubleSpec, pointAddSpec, selectPointSpec] at hdbl hadd hsel
              refine hpre.2 _ _ (by omega) ?_
              rw [hrec]
              simp only [scalarMulBitsAux, Vector.getElem_map]
              have hbm := hpre.1.2.1 m hm
              rw [hsel, hadd, hdbl]
              rcases hbm with h0 | h0 <;> simp [h0]
            case complete =>
              rename_i env hpre hdbl hadd hsel hrec
              simp only [pointDoubleSpec, pointAddSpec, selectPointSpec] at hdbl hadd hsel
              refine hpre.2 _ _ (by omega) ?_
              rw [hrec]
              simp only [scalarMulBitsAux, Vector.getElem_map]
              have hbm := hpre.1.2.1 m hm
              rw [hsel, hadd, hdbl]
              rcases hbm with h0 | h0 <;> simp [h0]
            case causal.false => rename_i hpre _ _ _ hrec; exact hpre.2 _ _ (by omega) hrec
            case causal.true => rename_i hpre _ _ _ hrec; exact hpre.2 _ _ (by omega) hrec

theorem scalarMulBitsWith_relocVerified {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : (pointDoubleSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt') :
    (scalarMulBitsSpec (F := F) (H := H) (k := k)).RelocVerified
      (scalarMulBitsWith (k := k) double' add' selectPt') := by
  apply cwp_to_relocVerified
  intro inp
  unfold scalarMulBitsWith scalarMulBitsSpec
  have haux := scalarMulBitsAuxWith_triple hd ha hs inp.point inp.bits k (Nat.le_refl k)
  sym =>
    vcgen [haux]
    · tactic =>
        split_cmode
        case sound =>
          rename_i hpre
          refine ⟨hpre.1, fun i hi => by simpa [evalShape_scalarMulInput] using hpre.2 i hi, Or.inr rfl⟩
        case complete =>
          rename_i hpre
          refine ⟨hpre.1.1, fun i hi => by simpa [evalShape_scalarMulInput] using hpre.1.2 i hi, Or.inr rfl⟩
        case causal.false =>
          rename_i hpre
          exact ⟨hpre.1, hpre.2, by simp [CurvePoint.infLin]⟩
        case causal.true =>
          rename_i hpre
          exact ⟨hpre.1, hpre.2, by simp [CurvePoint.infLin]⟩
    · tactic =>
        split_cmode
        case sound => rename_i hrec; simpa [scalarMulBits, CurvePoint.infLin, CurvePoint.inf] using hrec
        case complete => rename_i hrec; simpa [scalarMulBits, CurvePoint.infLin, CurvePoint.inf] using hrec
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›

theorem scalarMulBitsGadget_relocVerified {k : Nat} :
    (scalarMulBitsSpec (F := F) (H := H) (k := k)).RelocVerified
      (scalarMulBitsGadget (F := F) (H := H) (k := k)) :=
  scalarMulBitsWith_relocVerified pointDoubleGadget_relocVerified pointAddGadget_relocVerified
    selectPointIn_relocVerified

theorem scalarMulBitsGadget_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := ScalarMulInput k) (Out := CurvePoint)
      (scalarMulBitsGadget (k := k)) :=
  scalarMulBitsGadget_relocVerified.causal

/-! ## `pointDoubleCanon` and `scalarMulBitsOnCurveSpec` -/

/-- Specification of `pointDoubleCanonWith`: for canonical points (`isInf` boolean and
`isInf = 1 → y = 0`), outputs `pointDouble p`. -/
def pointDoubleCanonSpec : Spec F H CurvePoint CurvePoint where
  pre p := IsBool p.isInf ∧ (p.isInf = 1 → p.y = 0)
  post p out := out = pointDouble p

private theorem pointDoubleCanon_algebraic {px py pinf twoYZero xSq lam lamSq lamDx rx ry : F}
    (hpinf : IsBool pinf) (hcanon : pinf = 1 → py = 0)
    (htwoY : twoYZero = if py + py = 0 then 1 else 0)
    (hxSq : xSq = px * px)
    (hlam : (py + py + twoYZero) * lam = ((3 : Nat) : F) * xSq)
    (hlamSq : lamSq = lam * lam)
    (hlamDx : lamDx = lam * (px - (lamSq - px - px)))
    (hrx : rx = (1 - twoYZero) * (lamSq - px - px))
    (hry : ry = (1 - twoYZero) * (lamDx - py)) :
    (⟨rx, ry, twoYZero⟩ : CurvePoint F) = pointDouble ⟨px, py, pinf⟩ := by
  have houtInf : twoYZero = if pinf = 1 then 1 else twoYZero := by
    by_cases h1 : pinf = 1
    · have hy0 := hcanon h1
      have h2y : py + py = 0 := by simp [hy0]
      simp [h1, htwoY, h2y]
    · simp [h1]
  exact pointDouble_algebraic hpinf htwoY houtInf hxSq hlam hlamSq hlamDx hrx hry

theorem pointDoubleCanonWith_relocVerified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified (pointDoubleCanonWith isZero') := by
  apply cwp_to_relocVerified
  intro p
  unfold pointDoubleCanonWith pointDoubleCanonSpec
  have hzS := hz.spec
  sym =>
    vcgen [hzS]
    all_goals tactic =>
      split_cmode
      all_goals (
        simp only [isZeroSpec] at *
        first
        | done
        | grind
        | (apply pointDoubleCanon_algebraic; all_goals (first | assumption | grind)))

theorem pointDoubleCanonGadget_relocVerified :
    (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified
      (pointDoubleCanonGadget (F := F) (H := H)) :=
  pointDoubleCanonWith_relocVerified isZero_relocVerified

/-- Specification of on-curve scalar multiplication: when `inp.point` lies on `y² = x³ + b`
and every bit is boolean, outputs `scalarMulBits inp.point inp.bits`. -/
def scalarMulBitsOnCurveSpec (b : F) {k : Nat} : Spec F H (ScalarMulInput k) CurvePoint where
  pre inp := onCurve b inp.point ∧ ∀ j : Fin k, IsBool inp.bits[j]
  post inp out := out = scalarMulBits inp.point inp.bits

end GadgetProofs

end Lurk
