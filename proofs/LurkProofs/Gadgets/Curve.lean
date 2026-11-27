module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.IsZero
public import LurkProofs.Gadgets.IsEqual
public import Lurk.Gadgets.Curve

/-!
# Single-pass 4-mode verification of in-circuit Pasta elliptic curve gadgets

Proves algebraic invariants of native curve operations and single-pass `RelocVerified` (D85)
+ `@[spec]` rules for `assertOnCurve`, `selectPoint` / `selectPointIn`, `pointDouble*`,
`pointAdd*`, `scalarMulBits*`, and `pointDoubleCanon*`.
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

theorem onCurve_inf (b : F) : onCurve b (CurvePoint.inf (F := F)) :=
  ⟨Or.inr rfl, fun h => absurd h one_ne_zero, fun _ => ⟨rfl, rfl⟩⟩

theorem onCurve.eq_inf_of_isInf_ne_zero {b : F} {p : CurvePoint F}
    (hp : onCurve b p) (h : p.isInf ≠ 0) : p = CurvePoint.inf := by
  have h1 : p.isInf = 1 := hp.1.resolve_left h
  exact CurvePoint.ext (hp.2.2 h1).1 (hp.2.2 h1).2 h1

theorem isOnCurve_eq_true_iff {b : F} {p : CurvePoint F} :
    isOnCurve b p = true ↔ onCurve b p := by
  simp only [isOnCurve, onCurve, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; grind

theorem onCurve_pointNeg {b : F} {p : CurvePoint F} (hp : onCurve b p) :
    onCurve b (pointNeg p) := by
  grind [onCurve, pointNeg]

theorem isInf_bool_pointDouble (p : CurvePoint F) : IsBool (pointDouble p).isInf := by
  unfold pointDouble IsBool; split_ifs <;> simp [CurvePoint.inf]

theorem isInf_bool_pointAdd {p1 p2 : CurvePoint F}
    (h1 : IsBool p1.isInf) (h2 : IsBool p2.isInf) : IsBool (pointAdd p1 p2).isInf := by
  unfold pointAdd IsBool; split_ifs <;> first | exact h1 | exact h2 | exact Or.inl rfl | exact Or.inr rfl

private theorem onCurve_tangent {b x y lam : F}
    (hc : y * y = x * x * x + b) (hlam : lam * (y + y) = 3 * x * x) :
    let x3 := lam * lam - x - x
    let y3 := lam * (x - x3) - y
    y3 * y3 = x3 * x3 * x3 + b := by
  dsimp only; linear_combination (lam * lam - 3 * x) * hlam + hc

theorem onCurve_pointDouble {b : F} {p : CurvePoint F} (hp : onCurve b p) :
    onCurve b (pointDouble p) := by
  unfold pointDouble; split_ifs with hinf h2y
  · exact onCurve_inf b
  · exact onCurve_inf b
  · refine ⟨Or.inl rfl, fun _ => onCurve_tangent (hp.2.1 (Classical.not_not.mp hinf)) ?_,
      fun h => absurd h zero_ne_one⟩
    simp only [Nat.cast_ofNat, mul_assoc, inv_mul_cancel₀ h2y, mul_one]

theorem onCurve_pointAdd {b : F} {p1 p2 : CurvePoint F}
    (hp1 : onCurve b p1) (hp2 : onCurve b p2) : onCurve b (pointAdd p1 p2) := by
  unfold pointAdd; split_ifs with hinf1 hinf2 hx hysum
  · exact hp2
  · exact hp1
  · exact onCurve_inf b
  · refine ⟨Or.inl rfl, fun _ => ?_, fun h => absurd h zero_ne_one⟩
    have hc1 := hp1.2.1 (Classical.not_not.mp hinf1)
    have hc2 := hp2.2.1 (Classical.not_not.mp hinf2)
    have hy_eq : p1.y = p2.y := by grind
    rw [← hy_eq] at hysum ⊢; rw [← hx]
    exact onCurve_tangent hc1 (by simp only [Nat.cast_ofNat, mul_assoc, inv_mul_cancel₀ hysum, mul_one])
  · refine ⟨Or.inl rfl, fun _ => ?_, fun h => absurd h zero_ne_one⟩
    have hc1 := hp1.2.1 (Classical.not_not.mp hinf1)
    have hc2 := hp2.2.1 (Classical.not_not.mp hinf2)
    have hdx : p2.x - p1.x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    set lam : F := (p2.y - p1.y) * (p2.x - p1.x)⁻¹
    set x3 : F := lam * lam - p1.x - p2.x
    have hlam : lam * (p2.x - p1.x) = p2.y - p1.y := by
      simp only [lam, mul_assoc, inv_mul_cancel₀ hdx, mul_one]
    have hzero : (p2.x - p1.x) * ((lam * (p1.x - x3) - p1.y) * (lam * (p1.x - x3) - p1.y) -
        (x3 * x3 * x3 + b)) = 0 := by
      dsimp only [x3]
      linear_combination (x3 - p1.x) * (lam * (p2.x - p1.x) + p2.y + p1.y) * hlam +
        (x3 - p1.x) * hc2 + (p2.x - x3) * hc1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hdx)

theorem pointAdd_inf_left (p : CurvePoint F) : pointAdd CurvePoint.inf p = p := by simp [pointAdd, CurvePoint.inf]
theorem pointAdd_inf_right {p : CurvePoint F} (hp : p.isInf = 0) : pointAdd p CurvePoint.inf = p := by simp [pointAdd, CurvePoint.inf, hp]
theorem pointAdd_self {p : CurvePoint F} (hp : p.isInf = 0) : pointAdd p p = pointDouble p := by simp [pointAdd, pointDouble, hp]
theorem pointAdd_neg {p : CurvePoint F} (hp : p.isInf = 0) : pointAdd p (pointNeg p) = CurvePoint.inf := by simp [pointAdd, pointNeg, hp]

theorem pointAdd_comm {b : F} {p1 p2 : CurvePoint F}
    (hp1 : onCurve b p1) (hp2 : onCurve b p2) : pointAdd p1 p2 = pointAdd p2 p1 := by
  unfold pointAdd
  by_cases h1 : p1.isInf ≠ 0 <;> by_cases h2 : p2.isInf ≠ 0
  · simp [hp1.eq_inf_of_isInf_ne_zero h1, hp2.eq_inf_of_isInf_ne_zero h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]
    by_cases hx : p1.x = p2.x
    · have hc1 := hp1.2.1 (Classical.not_not.mp h1)
      have hc2 := hp2.2.1 (Classical.not_not.mp h2)
      simp only [hx, add_comm p1.y p2.y, ↓reduceIte]
      split_ifs with hy
      · rfl
      · have hy_eq : p1.y = p2.y := by grind
        rw [hy_eq]
    · simp only [hx, Ne.symm hx, ↓reduceIte]
      have hdx : p2.x - p1.x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      have hlam_eq : (p2.y - p1.y) * (p2.x - p1.x)⁻¹ = (p1.y - p2.y) * (p1.x - p2.x)⁻¹ := by
        rw [show p1.x - p2.x = -(p2.x - p1.x) by ring, show p1.y - p2.y = -(p2.y - p1.y) by ring,
          inv_neg, mul_neg, neg_mul, neg_neg]
      set lam := (p2.y - p1.y) * (p2.x - p1.x)⁻¹
      have hlam : lam * (p2.x - p1.x) = p2.y - p1.y := by
        simp only [lam, mul_assoc, inv_mul_cancel₀ hdx, mul_one]
      rw [← hlam_eq]; ext
      · ring
      · grind
      · rfl

theorem isInf_bool_scalarMulBitsAux {k : Nat} (p : CurvePoint F) (bits : Vector F k)
    (hp : IsBool p.isInf) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint F),
      IsBool acc.isInf → IsBool (scalarMulBitsAux p bits m hm acc).isInf
  | 0, _, _, hacc => hacc
  | m + 1, hm, acc, _ => by
    apply isInf_bool_scalarMulBitsAux p bits hp m (Nat.le_of_succ_le hm)
    split_ifs <;> first | exact isInf_bool_pointDouble acc | exact isInf_bool_pointAdd (isInf_bool_pointDouble acc) hp

theorem isInf_bool_scalarMulBits {k : Nat} {p : CurvePoint F} {bits : Vector F k}
    (hp : IsBool p.isInf) : IsBool (scalarMulBits p bits).isInf :=
  isInf_bool_scalarMulBitsAux p bits hp k (Nat.le_refl k) CurvePoint.inf (Or.inr rfl)

theorem onCurve_scalarMulBitsAux {b : F} {k : Nat} (p : CurvePoint F) (bits : Vector F k)
    (hp : onCurve b p) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : CurvePoint F),
      onCurve b acc → onCurve b (scalarMulBitsAux p bits m hm acc)
  | 0, _, _, hacc => hacc
  | m + 1, hm, acc, hacc => by
    apply onCurve_scalarMulBitsAux p bits hp m (Nat.le_of_succ_le hm)
    split_ifs <;> first | exact onCurve_pointDouble hacc | exact onCurve_pointAdd (onCurve_pointDouble hacc) hp

theorem onCurve_scalarMulBits {b : F} {k : Nat} {p : CurvePoint F} {bits : Vector F k}
    (hp : onCurve b p) : onCurve b (scalarMulBits p bits) :=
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
  apply cwp_to_assert_relocVerified; intro p
  unfold assertOnCurve assertOnCurveSpec
  sym => vcgen; all_goals tactic => split_cmode; all_goals (try simp only [onCurve] at *); grind

theorem assertOnCurve_sound (b : F) :
    (assertOnCurveSpec (F := F) (H := H) b).Sound (assertOnCurve (H := H) b) :=
  (assertOnCurve_relocVerified b).sound

theorem assertOnCurve_causal (b : F) :
    GadgetCausal (F := F) (H := H) (In := CurvePoint) (Out := UnitShape) (assertOnCurve b) :=
  (assertOnCurve_relocVerified b).causal

/-! ## `selectPoint` -/

/-- Specification of `selectPointIn`: when `IsBool cond`, selects `p1` for `1` and `p2` for `0`. -/
def selectPointSpec : Spec F H (Both Single (Both CurvePoint CurvePoint)) CurvePoint where
  pre inp := IsBool inp.1
  post inp out := out = if inp.1 = 1 then inp.2.1 else inp.2.2

theorem selectPointIn_relocVerified :
    (selectPointSpec (F := F) (H := H)).RelocVerified (selectPointIn (F := F) (H := H)) := by
  apply cwp_to_relocVerified; intro inp
  unfold selectPointIn selectPoint selectPointSpec
  sym => vcgen; all_goals tactic => split_cmode; all_goals grind

@[spec] theorem selectPointIn_spec (inp : Both Single (Both CurvePoint CurvePoint) (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectPointIn (H := H) inp)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (inp.1.eval env)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) inp) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => evalShape (In := CurvePoint) env r =
                if inp.1.eval env = 1 then evalShape (In := CurvePoint) env inp.2.1
                else evalShape (In := CurvePoint) env inp.2.2
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) → post r mode m)
      post eposts := by
  refine .intro (Std.WP.Triple.entails_wp_of_pre ((selectPointIn_relocVerified (F := F) (H := H)).spec inp post eposts) ?_)
  rintro (env | ⟨h, env⟩ | noPub) n ⟨hpre, hcont⟩ <;> first | exact ⟨hpre, hcont⟩ | exact ⟨⟨hpre, trivial⟩, hcont⟩

/-! ## `pointDouble` -/

/-- Specification of `pointDoubleWith`: for boolean `isInf`, outputs `pointDouble p`. -/
def pointDoubleSpec : Spec F H CurvePoint CurvePoint where
  pre p := IsBool p.isInf
  post p out := out = pointDouble p

private theorem pointDouble_eq {px py pinf twoYZero outInf xSq lam lamSq lamDx rx ry : F}
    (hpinf : IsBool pinf) (htwoY : twoYZero = if py + py = 0 then 1 else 0)
    (houtInf : outInf = if pinf = 1 then 1 else twoYZero) (hxSq : xSq = px * px)
    (hlam : (py + py + twoYZero) * lam = ((3 : Nat) : F) * xSq) (hlamSq : lamSq = lam * lam)
    (hlamDx : lamDx = lam * (px - (lamSq - px - px)))
    (hrx : rx = (1 - outInf) * (lamSq - px - px)) (hry : ry = (1 - outInf) * (lamDx - py)) :
    (⟨rx, ry, outInf⟩ : CurvePoint F) = pointDouble ⟨px, py, pinf⟩ := by
  unfold pointDouble
  rcases hpinf with rfl | rfl
  · by_cases h2y : py + py = 0
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, h2y, CurvePoint.inf]; ext <;> grind
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, h2y]
      have h : (py + py) * lam = ((3 : Nat) : F) * px * px := by grind
      have hlam_eq : lam = ((3 : Nat) : F) * px * px * (py + py)⁻¹ := by
        rw [← h, mul_comm (py + py) lam, mul_assoc, mul_inv_cancel₀ h2y, mul_one]
      have ho0 : outInf = 0 := by grind
      ext <;> simp [hrx, hry, ho0, hlamDx, hlamSq, hlam_eq]
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, CurvePoint.inf]; ext <;> grind

theorem pointDoubleWith_relocVerified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (pointDoubleSpec (F := F) (H := H)).RelocVerified (pointDoubleWith isZero') := by
  apply cwp_to_relocVerified; intro p
  unfold pointDoubleWith pointDoubleSpec; have hzS := hz.spec
  sym =>
    vcgen [hzS]
    all_goals tactic =>
      split_cmode
      all_goals (simp only [isZeroSpec] at *; first | done | grind | (apply pointDouble_eq; all_goals (first | assumption | grind)))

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
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) → post r mode m)
      post eposts := by
  refine .intro (Std.WP.Triple.entails_wp_of_pre ((pointDoubleGadget_relocVerified (F := F) (H := H)).spec p post eposts) ?_)
  rintro (env | ⟨h, env⟩ | noPub) n ⟨hpre, hcont⟩ <;> first | exact ⟨hpre, hcont⟩ | exact ⟨⟨hpre, trivial⟩, hcont⟩

/-! ## `pointAdd` -/

/-- Specification of `pointAddWith`: for boolean `isInf` flags, outputs `pointAdd p1 p2`. -/
def pointAddSpec : Spec F H (Both CurvePoint CurvePoint) CurvePoint where
  pre pq := IsBool pq.1.isInf ∧ IsBool pq.2.isInf
  post pq out := out = pointAdd pq.1 pq.2

theorem pointAddWith_relocVerified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (pointAddSpec (F := F) (H := H)).RelocVerified (pointAddWith isZero') := by
  apply cwp_to_relocVerified; intro pq
  unfold pointAddWith pointAddSpec
  have heqS := (isEqualWith_relocVerified_core hz).spec; have hzS := hz.spec
  sym =>
    vcgen [heqS, hzS]
    all_goals tactic =>
      clear heqS hzS; split_cmode
      all_goals (
        simp only [isEqualSpec, isZeroSpec] at *
        try dsimp only [p1, p2] at *
        try dsimp only [den] at *
        try dsimp only [x3] at *
        try dsimp only [y3] at *
        first
        | done
        | solve_wfBelow
        | (refine GenWf.of_lin₂_map (fun _ a b => a * b⁻¹) ?_ ?_ <;> solve_wfBelow)
        | grind
        | (unfold pointAdd; split_ifs <;> ext <;> grind [CurvePoint.inf]))

theorem pointAddGadget_relocVerified :
    (pointAddSpec (F := F) (H := H)).RelocVerified (pointAddGadget (F := F) (H := H)) :=
  pointAddWith_relocVerified isZero_relocVerified

@[spec] theorem pointAddGadget_spec (pq : Both CurvePoint CurvePoint (Lin F))
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (pointAddGadget (H := H) pq)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (pq.1.isInf.eval env) ∧ IsBool (pq.2.isInf.eval env)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) pq) ∧
        ∀ (r : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => evalShape (In := CurvePoint) env r =
                pointAdd (evalShape (In := CurvePoint) env pq.1) (evalShape (In := CurvePoint) env pq.2)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) r) → post r mode m)
      post eposts := by
  refine .intro (Std.WP.Triple.entails_wp_of_pre ((pointAddGadget_relocVerified (F := F) (H := H)).spec pq post eposts) ?_)
  rintro (env | ⟨h, env⟩ | noPub) n ⟨hpre, hcont⟩ <;> first | exact ⟨hpre, hcont⟩ | exact ⟨⟨hpre, trivial⟩, hcont⟩

theorem pointAddGadget_causal :
    GadgetCausal (F := F) (H := H) (In := Both CurvePoint CurvePoint) (Out := CurvePoint)
      pointAddGadget :=
  pointAddGadget_relocVerified.causal

/-! ## `scalarMulBits` -/

/-- Specification of `scalarMulBitsWith`: for boolean `isInf` and boolean `bits`, outputs
`scalarMulBits point bits`. -/
def scalarMulBitsSpec {k : Nat} : Spec F H (ScalarMulInput k) CurvePoint where
  pre inp := IsBool inp.point.isInf ∧ ∀ i (hi : i < k), IsBool inp.bits[i]
  post inp out := out = scalarMulBits inp.point inp.bits

private theorem scalarMulBitsAuxWith_triple {k : Nat} {double' add' selectPt'}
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
                IsBool (p.isInf.eval env) ∧ (∀ i (hi : i < k), IsBool (bits[i].eval env)) ∧
                IsBool (acc.isInf.eval env)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub n) p ∧
                (∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
                AllWires.all (Lin.wfBelow noPub n) acc) ∧
          ∀ (r : CurvePoint (Lin F)) (s : Nat), n ≤ s →
            (match mode with
              | .sound env | .complete _ env => evalShape (In := CurvePoint) env r =
                  scalarMulBitsAux (evalShape (In := CurvePoint) env p)
                    (bits.map (Lin.eval env)) m hm (evalShape (In := CurvePoint) env acc)
              | .causal noPub => AllWires.all (Lin.wfBelow noPub s) r) → post r mode s)
        post eposts
  | 0, _, acc, post, eposts => by
      unfold scalarMulBitsAuxWith
      sym => vcgen; all_goals tactic =>
        split_cmode
        all_goals (rename_i hpre; exact hpre.2 acc _ (Nat.le_refl _) (by grind [scalarMulBitsAux]))
  | m + 1, hm, acc, post, eposts => by
      have hdS := hd.spec; have haS := ha.spec; have hsS := hs.spec
      have hih := scalarMulBitsAuxWith_triple hd ha hs p bits m (Nat.le_of_succ_le hm)
      unfold scalarMulBitsAuxWith
      sym =>
        vcgen [hdS, haS, hsS, hih]
        all_goals tactic =>
          clear hdS haS hsS hih; split_cmode
          all_goals (
            simp only [pointDoubleSpec, pointAddSpec, selectPointSpec] at *
            first
            | grind [isInf_bool_pointDouble, isInf_bool_pointAdd]
            | (rename_i hpre _ _ _ hrec; exact hpre.2 _ _ (by omega) (by grind [scalarMulBitsAux])))

theorem scalarMulBitsWith_relocVerified {k : Nat} {double' add' selectPt'}
    (hd : (pointDoubleSpec (F := F) (H := H)).RelocVerified double')
    (ha : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hs : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt') :
    (scalarMulBitsSpec (F := F) (H := H) (k := k)).RelocVerified
      (scalarMulBitsWith (k := k) double' add' selectPt') := by
  apply cwp_to_relocVerified; intro inp
  unfold scalarMulBitsWith scalarMulBitsSpec
  have haux := scalarMulBitsAuxWith_triple hd ha hs inp.point inp.bits k (Nat.le_refl k)
  sym =>
    vcgen [haux]
    all_goals tactic =>
      clear haux; split_cmode
      all_goals grind [scalarMulBits, CurvePoint.infLin, CurvePoint.inf, evalShape_scalarMulInput]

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

theorem pointDoubleCanonWith_relocVerified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (pointDoubleCanonSpec (F := F) (H := H)).RelocVerified (pointDoubleCanonWith isZero') := by
  apply cwp_to_relocVerified; intro p
  unfold pointDoubleCanonWith pointDoubleCanonSpec; have hzS := hz.spec
  sym =>
    vcgen [hzS]
    all_goals tactic =>
      split_cmode
      all_goals (
        simp only [isZeroSpec, Lin.eval_add] at *
        first
        | done
        | grind
        | (split_and_hyps; apply pointDouble_eq (twoYZero := twoYZero.eval _); all_goals (first | assumption | (split_ifs <;> simp_all))))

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
