module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import Lurk.Gadgets.Mux

/-!
# Single-pass 4-mode verification of multi-way multiplexer and one-hot dispatch gadgets

Verifies all gadgets in `Lurk/Gadgets/Mux.lean` via single-pass `RelocVerified` (D85):
`select2`, `mux2`, `mux2Const`, `assertSumOne`, `assertListBool`, `assertOneHotStrict`,
`caseSelect`, `caseSelectVec`, `caseSelectOneHot`, and `caseSelectOneHotVec`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

attribute [lurk_circuit]
  evalShape_vec evalShape_vecOf evalShape_unit evalShape_listOf evalShape_const

variable {F H : Type} [FieldModel F]

@[grind =] private theorem lin_sum_eval (env : Env F) :
    ∀ xs : List (Lin F), (Lin.sum xs).eval env = (xs.map (Lin.eval env)).sum
  | [] => by simp [Lin.sum]
  | x :: xs => by simp [Lin.sum, lin_sum_eval env xs]

@[grind =] private theorem lin_sum_noPub_iff :
    ∀ xs : List (Lin F), (Lin.sum xs).noPub ↔ ∀ x ∈ xs, x.noPub
  | [] => by simp [Lin.sum]
  | x :: xs => by simp [Lin.sum, lin_sum_noPub_iff xs]

/-! ## `select2` and `mux2` -/

/-- Pure 2-bit 4-way selector semantics (`s0` low bit, `s1` high bit). -/
@[grind =] def mux2Val (s0 s1 c0 c1 c2 c3 : F) : F :=
  if s1 = 1 then (if s0 = 1 then c3 else c2) else (if s0 = 1 then c1 else c0)

/-- Spec of `select2`: under boolean `(s0, s1)`, selects from `(c0, c1, c2, c3)`. -/
def select2Spec : Spec F H (Both Pair (Quad Single Single Single Single)) Single where
  pre x := IsBool x.1.1 ∧ IsBool x.1.2
  post x out := out = mux2Val x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem select2_relocVerified :
    (select2Spec (F := F) (H := H)).RelocVerified
      (fun x => select2 (H := H) x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  apply cwp_to_relocVerified
  intro x
  unfold select2 select2Spec
  circuit_verify

/-- Spec of `mux2`: under boolean selector bits `(s0, s1)`, selects `vals[s0 + 2 * s1]`. -/
def mux2Spec : Spec F H (Both Pair (Vec 4)) Single where
  pre input := IsBool input.1.1 ∧ IsBool input.1.2
  post input out :=
    out = mux2Val input.1.1 input.1.2 input.2[0] input.2[1] input.2[2] input.2[3]

theorem mux2_relocVerified :
    (mux2Spec (F := F) (H := H)).RelocVerified
      (fun input => mux2 (H := H) input.1.1 input.1.2 input.2) := by
  apply cwp_to_relocVerified
  intro input
  unfold mux2 select2 mux2Spec
  circuit_verify

/-! ## `mux2Const` -/

/-- Spec of `mux2Const c0 c1 c2 c3`: under boolean selector bits `(s0, s1)`, selects the constant
`c0, c1, c2, c3` at index `s0 + 2 * s1`. -/
def mux2ConstSpec (c0 c1 c2 c3 : F) : Spec F H Pair Single where
  pre s := IsBool s.1 ∧ IsBool s.2
  post s out := out = mux2Val s.1 s.2 c0 c1 c2 c3

theorem mux2Const_relocVerified (c0 c1 c2 c3 : F) :
    (mux2ConstSpec (H := H) c0 c1 c2 c3).RelocVerified
      (fun s => mux2Const (H := H) s.1 s.2 c0 c1 c2 c3) := by
  apply cwp_to_relocVerified
  intro s
  unfold mux2Const mux2ConstSpec
  circuit_verify

/-! ## One-hotness and `assertSumOne` / `assertListBool` / `assertOneHotStrict` -/

/-- A list of field elements is one-hot if there is a unique index `j` with `l[j] = 1` and all
other entries are `0`. -/
def IsOneHot (l : List F) : Prop :=
  ∃ j : Fin l.length, l[j] = 1 ∧ ∀ i : Fin l.length, i ≠ j → l[i] = 0

private def countOnes : List F → Nat
  | [] => 0
  | x :: xs => (if x = 1 then 1 else 0) + countOnes xs

private theorem countOnes_le_length : ∀ l : List F, countOnes l ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: xs => by have ih := countOnes_le_length xs; simp only [countOnes, List.length_cons]; split_ifs <;> omega

private theorem list_sum_eq_countOnes :
    ∀ l : List F, (∀ x ∈ l, IsBool x) → l.sum = ((countOnes l : Nat) : F)
  | [], _ => by simp [countOnes]
  | x :: xs, hbool => by
    have hx := hbool x (List.mem_cons_self ..)
    have hxs := list_sum_eq_countOnes xs (fun y hy => hbool y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, countOnes, Nat.cast_add, hxs]
    rcases hx with rfl | rfl <;> simp

private theorem countOnes_eq_zero_iff :
    ∀ l : List F, (∀ x ∈ l, IsBool x) → (countOnes l = 0 ↔ ∀ x ∈ l, x = 0)
  | [], _ => by simp [countOnes]
  | x :: xs, hbool => by
    have hx := hbool x (List.mem_cons_self ..)
    have ih := countOnes_eq_zero_iff xs (fun y hy => hbool y (List.mem_cons_of_mem _ hy))
    simp only [countOnes, Nat.add_eq_zero_iff, List.mem_cons, forall_eq_or_imp, ih]
    rcases hx with rfl | rfl <;> simp

private theorem isOneHot_iff_countOnes_eq_one :
    ∀ l : List F, (∀ x ∈ l, IsBool x) → (IsOneHot l ↔ countOnes l = 1)
  | [], _ => ⟨fun ⟨j, _⟩ => Fin.elim0 j, by simp [countOnes]⟩
  | x :: xs, hbool => by
    have hx := hbool x (List.mem_cons_self ..)
    have hbool_xs : ∀ y ∈ xs, IsBool y := fun y hy => hbool y (List.mem_cons_of_mem _ hy)
    have ih := isOneHot_iff_countOnes_eq_one xs hbool_xs
    have hzero := countOnes_eq_zero_iff xs hbool_xs
    rcases hx with rfl | rfl
    · simp only [countOnes, zero_ne_one, ↓reduceIte, Nat.zero_add, ← ih]
      refine ⟨fun ⟨j, hj1, hj0⟩ => ?_, fun ⟨k, hk1, hk0⟩ => ⟨k.succ, hk1, fun i hi => ?_⟩⟩
      · cases j using Fin.cases with
        | zero => exact absurd hj1 zero_ne_one
        | succ k => exact ⟨k, hj1, fun i hi => hj0 i.succ (fun h => hi (Fin.succ_inj.mp h))⟩
      · cases i using Fin.cases with
        | zero => rfl
        | succ i' => exact hk0 i' (fun h => hi (congrArg Fin.succ h))
    · simp only [countOnes, ↓reduceIte]
      refine ⟨fun ⟨j, hj1, hj0⟩ => ?_, fun hcnt => ⟨0, rfl, fun i hi => ?_⟩⟩
      · cases j using Fin.cases with
        | zero =>
          have hall0 : ∀ y ∈ xs, y = 0 := fun y hy => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
            exact hj0 ⟨i + 1, Nat.succ_lt_succ hi⟩ (by intro h; cases h)
          rw [hzero.mpr hall0]
        | succ _ => exact absurd (hj0 0 (by intro h; cases h)) one_ne_zero
      · cases i using Fin.cases with
        | zero => exact absurd rfl hi
        | succ i' => exact (hzero.mp (by omega)) xs[i'] (List.getElem_mem _)

/-- Exact characterization of one-hotness over a prime field: when `l.length ≤ FieldModel.modulus F`,
boolean entries summing to `1` are equivalent to `IsOneHot l`. -/
theorem isOneHot_iff_bool_sum_one (l : List F) (hlen : l.length ≤ FieldModel.modulus F) :
    ((∀ x ∈ l, IsBool x) ∧ l.sum = 1) ↔ IsOneHot l := by
  constructor
  · rintro ⟨hbool, hsum⟩
    rw [list_sum_eq_countOnes l hbool] at hsum
    have hcnt_le : countOnes l ≤ FieldModel.modulus F := Nat.le_trans (countOnes_le_length l) hlen
    have hmod : countOnes l % FieldModel.modulus F = 1 % FieldModel.modulus F :=
      (FieldModel.natCast_eq_iff (F := F) (a := countOnes l) (b := 1)).mp (by simpa using hsum)
    have h1lt : 1 < FieldModel.modulus F := FieldModel.one_lt_modulus (F := F)
    rw [Nat.mod_eq_of_lt h1lt] at hmod
    have hcnt_eq : countOnes l = 1 := by
      by_cases hlt : countOnes l < FieldModel.modulus F
      · rwa [Nat.mod_eq_of_lt hlt] at hmod
      · have heq : countOnes l = FieldModel.modulus F := by omega
        rw [heq, Nat.mod_self] at hmod; omega
    exact (isOneHot_iff_countOnes_eq_one l hbool).mpr hcnt_eq
  · intro hoh
    have hbool : ∀ x ∈ l, IsBool x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rcases hoh with ⟨j, hj1, hj0⟩
      by_cases hij : (⟨i, hi⟩ : Fin l.length) = j
      · have heq : i = j.val := congrArg Fin.val hij; subst heq; exact Or.inr hj1
      · exact Or.inl (hj0 ⟨i, hi⟩ hij)
    exact ⟨hbool, by rw [list_sum_eq_countOnes l hbool, (isOneHot_iff_countOnes_eq_one l hbool).mp hoh, Nat.cast_one]⟩

/-- Spec of `assertSumOne`: enforces `conds.sum = 1`. -/
def assertSumOneSpec : AssertSpec F H (ListOf Single) where
  prop conds := conds.sum = 1

theorem assertSumOne_relocVerified :
    (assertSumOneSpec (F := F) (H := H)).RelocVerified (assertSumOne (F := F) (H := H)) := by
  apply cwp_to_assert_relocVerified
  intro conds
  unfold assertSumOne assertSumOneSpec
  circuit_verify

@[simp] theorem size_assertListBool (xs : List (Lin F)) (n : Nat) :
    (assertListBool (H := H) xs).size n = 0 := by
  circuit_simp [assertListBool]
  exact Circuit.size_forList_of_zero fun _ _ _ => by simp [assertBool]

/-- Specification of `assertListBool`: every wire in `xs` is boolean (`0` or `1`). -/
def assertListBoolSpec : AssertSpec F H (ListOf Single) where
  prop xs := ∀ x ∈ xs, IsBool x

theorem assertListBool_relocVerified :
    (assertListBoolSpec (F := F) (H := H)).RelocVerified (assertListBool (H := H)) := by
  apply cwp_to_assert_relocVerified
  intro xs
  unfold assertListBool assertListBoolSpec
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    (scope_spec "assertListBool" _ _ _) ?_)
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode m =>
    match mode with
    | .sound env => ∀ j (hj : j < i) (hjl : j < xs.length), IsBool (xs[j].eval env)
    | .complete _ env => ∀ x ∈ xs, IsBool (x.eval env)
    | .causal b => ∀ x ∈ xs, x.wfBelow b m
  have hloop := forList_spec xs (fun x => assertBool (H := H) x "selector is boolean") Inv
    (fun _ mode _ =>
      match mode with
      | .sound env | .complete _ env => ∀ x ∈ evalShape (In := ListOf Single) env xs, IsBool x
      | .causal _ => True)
    Std.WP.EStackEnd.mk
    (fun i hi => by
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
        (assertBool_spec xs[i] "selector is boolean" _ _) ?_)
      intro mode n hinv
      cases mode with
      | sound env =>
          refine ⟨trivial, fun _ _ hbi j hj hjl => ?_⟩
          by_cases hji : j < i
          · exact hinv j hji hjl
          · have heq : j = i := by omega
            subst heq; exact hbi
      | complete _ env =>
          exact ⟨hinv xs[i] (List.getElem_mem hi), fun _ _ _ => hinv⟩
      | causal b =>
          cases b with
          | false => exact ⟨trivial, fun m hnm _ x hx => (hinv x hx).mono hnm⟩
          | true => exact ⟨(hinv xs[i] (List.getElem_mem hi)).1, fun m hnm _ x hx => (hinv x hx).mono hnm⟩)
    (fun mode _ hinv => by
      cases mode with
      | sound env =>
          intro y hy
          simp only [evalShape_listOf, evalShape_single, List.mem_map] at hy
          obtain ⟨w, hw, rfl⟩ := hy
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact hinv j hj hj
      | complete _ env =>
          intro y hy
          simp only [evalShape_listOf, evalShape_single, List.mem_map] at hy
          obtain ⟨w, hw, rfl⟩ := hy
          exact hinv w hw
      | causal _ => trivial)
  intro mode n hpre
  apply hloop.le_wp mode n
  cases mode with
  | sound env => intro j hj; omega
  | complete _ env =>
      intro x hx
      exact hpre.2.1 (x.eval env) (by simp only [evalShape_listOf, evalShape_single, List.mem_map]; exact ⟨x, hx, rfl⟩)
  | causal _ => exact hpre

@[spec] theorem assertListBool_spec (xs : List (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertListBool (H := H) xs)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => ∀ x ∈ xs, IsBool (x.eval env)
          | .causal noPub => ∀ x ∈ xs, x.wfBelow noPub n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => ∀ x ∈ xs, IsBool (x.eval env)
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertListBool_relocVerified (F := F) (H := H)).spec xs post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound env =>
      refine ⟨trivial, fun m hnm h => hcont m hnm fun x hx =>
        h (x.eval env) (List.mem_map_of_mem hx)⟩
  | complete _ env =>
      refine ⟨⟨trivial, fun y hy => ?_, trivial⟩, fun m hnm _ => hcont m hnm hpre⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hpre x hx
  | causal _ => exact ⟨hpre, hcont⟩

/-- Spec of `assertOneHotStrict`: unconditionally enforces booleanity of every wire,
`conds.sum = 1`, and `conds.length ≤ FieldModel.modulus F`. -/
def assertOneHotStrictSpec : AssertSpec F H (ListOf Single) where
  prop conds := (∀ x ∈ conds, IsBool x) ∧ conds.sum = 1 ∧ conds.length ≤ FieldModel.modulus F

theorem assertOneHotStrict_relocVerified :
    (assertOneHotStrictSpec (F := F) (H := H)).RelocVerified
      (assertOneHotStrict (F := F) (H := H)) := by
  apply cwp_to_assert_relocVerified
  intro conds
  unfold assertOneHotStrict assertOneHotStrictSpec
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals grind [FieldModel.primeField_modulus, List.length_map,
        allWires_listOf, allWires_single]

theorem assertOneHotStrict_implements :
    (assertOneHotStrictSpec (F := F) (H := H)).Implements (assertOneHotStrict (F := F) (H := H)) :=
  assertOneHotStrict_relocVerified.implements
theorem assertOneHotStrict_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Single) (Out := UnitShape) assertOneHotStrict :=
  assertOneHotStrict_relocVerified.causal

/-- Unconditional one-hot soundness corollary for `assertOneHotStrict`. -/
theorem assertOneHotStrict_sound_oneHot (n : Nat) (env : Env F) (conds : List (Lin F))
    (hc : ConstraintsHold env ((assertOneHotStrict (H := H) conds).ops n)) :
    IsOneHot (conds.map (Lin.eval env)) := by
  have hprop := assertOneHotStrict_implements.sound n env conds trivial hc
  simp only [assertOneHotStrictSpec] at hprop
  dsimp only [evalShape, Shape.map] at hprop
  exact (isOneHot_iff_bool_sum_one _ hprop.2.2).mp ⟨hprop.1, hprop.2.1⟩

/-! ## `caseSelect` and `caseSelectOneHot` -/

/-- Pure weighted sum `Σ (c, v) ∈ cases, c * v`. -/
def weightedSum (cases : List (F × F)) : F :=
  (cases.map fun p => p.1 * p.2).sum

@[simp, grind =] theorem weightedSum_nil : weightedSum ([] : List (F × F)) = 0 := rfl

@[simp, grind =] theorem weightedSum_cons (p : F × F) (rest : List (F × F)) :
    weightedSum (p :: rest) = p.1 * p.2 + weightedSum rest := rfl

/-- When all conditions in `cases` are `0`, `weightedSum` equals `0`. -/
theorem weightedSum_of_allZero :
    ∀ cases : List (F × F), (∀ p ∈ cases, p.1 = 0) → weightedSum cases = 0
  | [], _ => rfl
  | p :: rest, hall => by
    simp only [weightedSum_cons, hall p (List.mem_cons_self ..), zero_mul, zero_add]
    exact weightedSum_of_allZero rest (fun q hq => hall q (List.mem_cons_of_mem _ hq))

/-- When the condition column of `cases` is one-hot at index `j`, `weightedSum` equals `cases[j].2`. -/
theorem weightedSum_of_oneHot (cases : List (F × F)) (j : Fin cases.length)
    (hj1 : cases[j].1 = 1) (hj0 : ∀ i : Fin cases.length, i ≠ j → cases[i].1 = 0) :
    weightedSum cases = cases[j].2 := by
  induction cases with
  | nil => exact Fin.elim0 j
  | cons p rest ih =>
    cases j using Fin.cases with
    | zero =>
      have hrest0 : ∀ q ∈ rest, q.1 = 0 := fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        exact hj0 ⟨i + 1, Nat.succ_lt_succ hi⟩ (by intro h; cases h)
      simp only [weightedSum_cons, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at hj1 ⊢
      rw [hj1, one_mul, weightedSum_of_allZero rest hrest0, add_zero]
    | succ k =>
      have hp0 : p.1 = 0 := hj0 0 (by intro h; cases h)
      have hih := ih k hj1 (fun i hi => hj0 i.succ (fun h => hi (Fin.succ_inj.mp h)))
      simp only [weightedSum_cons, hp0, zero_mul, zero_add, hih]; rfl

private theorem caseSelectAux_triple :
    ∀ (cases : List (Lin F × Lin F)) (acc : Lin F)
      (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (caseSelectAux (H := H) acc cases)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub =>
                acc.wfBelow noPub n ∧
                  ∀ p ∈ cases, p.1.wfBelow noPub n ∧ p.2.wfBelow noPub n) ∧
          ∀ (out : Lin F) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  out.eval env = acc.eval env + weightedSum (cases.map fun p => (p.1.eval env, p.2.eval env))
              | .causal noPub => out.wfBelow noPub m) →
            post out mode m)
        post eposts
  | [], acc, post, eposts => by
      unfold caseSelectAux
      circuit_verify
  | [(c, v)], acc, post, eposts => by
      unfold caseSelectAux
      sym =>
        vcgen
        all_goals tactic =>
          split_cmode
          all_goals
            (try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at *)
            grind
  | (c, v) :: p2 :: rest, acc, post, eposts => by
      have ih := fun acc' => caseSelectAux_triple (p2 :: rest) acc'
      unfold caseSelectAux
      sym =>
        vcgen [ih]
        all_goals tactic =>
          split_cmode
          all_goals
            simp only [List.mem_cons, forall_eq_or_imp] at *
            grind

/-- Spec of `caseSelect`: unconditionally computes `weightedSum cases`. -/
def caseSelectSpec : Spec F H (ListOf Pair) Single where
  post cases out := out = weightedSum cases

theorem caseSelect_relocVerified :
    (caseSelectSpec (F := F) (H := H)).RelocVerified (caseSelect (F := F) (H := H)) := by
  apply cwp_to_relocVerified
  intro cases
  unfold caseSelect caseSelectSpec
  circuit_verify [caseSelectAux_triple]

theorem caseSelect_implements :
    (caseSelectSpec (F := F) (H := H)).Implements (caseSelect (F := F) (H := H)) :=
  caseSelect_relocVerified.implements
theorem caseSelect_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Pair) (Out := Single) caseSelect :=
  caseSelect_relocVerified.causal

private theorem weightedSum_sub_shift (v0 : F) :
    ∀ rest : List (F × F),
      weightedSum (rest.map fun p => (p.1, p.2 - v0)) =
        weightedSum rest - (rest.map Prod.fst).sum * v0
  | [] => by simp
  | p :: rest => by
    have ih := weightedSum_sub_shift v0 rest
    simp only [List.map_cons, weightedSum_cons, List.sum_cons, ih]; ring

private theorem weightedSum_sub_shift_eval (env : Env F) (v0 : Lin F)
    (rest : List (Lin F × Lin F)) :
    weightedSum ((rest.map fun p => (p.1, p.2 - v0)).map fun p => (p.1.eval env, p.2.eval env)) =
      weightedSum (rest.map fun p => (p.1.eval env, p.2.eval env)) -
        ((rest.map fun p => (p.1.eval env, p.2.eval env)).map Prod.fst).sum * v0.eval env := by
  have h := weightedSum_sub_shift (v0.eval env) (rest.map fun p => (p.1.eval env, p.2.eval env))
  simpa [List.map_map, Function.comp_def] using h

/-- Spec of `caseSelectOneHot`: when `cases` is empty returns `0`; when non-empty with
selector sum equal to `1`, computes `weightedSum cases` with 1 fewer constraint. -/
def caseSelectOneHotSpec : Spec F H (ListOf Pair) Single where
  pre cases := cases = [] ∨ (cases.map Prod.fst).sum = 1
  post cases out := out = weightedSum cases

theorem caseSelectOneHot_relocVerified :
    (caseSelectOneHotSpec (F := F) (H := H)).RelocVerified
      (caseSelectOneHot (F := F) (H := H)) := by
  apply cwp_to_relocVerified
  intro cases
  cases cases with
  | nil =>
      unfold caseSelectOneHot caseSelectOneHotSpec
      circuit_verify
  | cons p0 rest =>
      unfold caseSelectOneHot caseSelectOneHotSpec
      sym =>
        vcgen [caseSelectAux_triple]
        all_goals tactic =>
          split_cmode
          all_goals
            first
              | (try simp only [List.mem_cons, forall_eq_or_imp, List.mem_map, forall_exists_index,
                   and_imp, forall_apply_eq_imp_iff₂] at *
                 grind)
              | (have hshift : ∀ env : Env F,
                   weightedSum ((rest.map fun p => (p.1, p.2 - p0.2)).map fun p => (p.1.eval env, p.2.eval env)) =
                     weightedSum (rest.map fun p => (p.1.eval env, p.2.eval env)) -
                       ((rest.map fun p => (p.1.eval env, p.2.eval env)).map Prod.fst).sum * p0.2.eval env :=
                   fun env => weightedSum_sub_shift_eval env p0.2 rest
                 simp only [hshift, List.map_cons, List.sum_cons, weightedSum_cons, reduceCtorEq, false_or] at *
                 grind)

theorem caseSelectOneHot_implements :
    (caseSelectOneHotSpec (F := F) (H := H)).Implements (caseSelectOneHot (F := F) (H := H)) :=
  caseSelectOneHot_relocVerified.implements
theorem caseSelectOneHot_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Pair) (Out := Single) caseSelectOneHot :=
  caseSelectOneHot_relocVerified.causal

end Lurk
