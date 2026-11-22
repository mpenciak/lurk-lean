module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import Lurk.Gadgets.Mux

/-!
# Verification of multi-way multiplexer and one-hot dispatch gadgets

Verifies all gadgets in `Lurk/Gadgets/Mux.lean`:
- `select2` / `mux2`: 2-bit 4-way selector (3 constraints, compositional over `select`).
- `mux2Const`: 2-bit 4-way constant table lookup (1 constraint, compositional over `mul`).
- `assertSumOne` & `assertOneHotStrict`: sum-to-one / booleanity assertions, plus the exact
  one-hotness characterization `isOneHot_iff_bool_sum_one` requiring `conds.length ≤ modulus F`
  (preventing `p + 1` ones from wrapping modulo `p`).
- `caseSelect`: general weighted sum `Σ cᵢ · vᵢ` (`k` constraints), with corollaries for one-hot
  selection (`out = vⱼ`) and all-zero default (`out = 0`).
- `caseSelectOneHot`: one-hot refinement saving 1 constraint (`k - 1` constraints for `k ≥ 1`)
  that implements the same weighted-sum / one-hot semantics under `Σ cᵢ = 1` (D12 / R4).
-/

@[expose] public section

namespace Lurk

attribute [lurk_circuit]
  evalShape_vec evalShape_vecOf evalShape_unit evalShape_listOf evalShape_const

variable {F H : Type} [FieldModel F]

private theorem lin_sum_eval (env : Env F) :
    ∀ xs : List (Lin F), (Lin.sum xs).eval env = (xs.map (Lin.eval env)).sum
  | [] => by simp [Lin.sum]
  | x :: xs => by simp [Lin.sum, lin_sum_eval env xs]

private theorem map_evalShape_single (env : Env F) (xs : List (Lin F)) :
    xs.map (evalShape (In := Single) env) = xs.map (Lin.eval env) := rfl

private theorem map_evalShape_pair (env : Env F) (xs : List (Lin F × Lin F)) :
    xs.map (evalShape (In := Pair) env) = xs.map fun p => (p.1.eval env, p.2.eval env) := rfl

/-! ## `select2` and `mux2` -/

/-- Pure 2-bit 4-way selector semantics (`s0` low bit, `s1` high bit). -/
def mux2Val (s0 s1 c0 c1 c2 c3 : F) : F :=
  if s1 = 1 then (if s0 = 1 then c3 else c2) else (if s0 = 1 then c1 else c0)

/-- Spec of `mux2`: under boolean selector bits `(s0, s1)`, selects `vals[s0 + 2 * s1]`. -/
def mux2Spec : Spec F H (Both Pair (Vec 4)) Single where
  pre input := IsBool input.1.1 ∧ IsBool input.1.2
  post input out :=
    out = mux2Val input.1.1 input.1.2 input.2[0] input.2[1] input.2[2] input.2[3]

theorem select2_sound (n : Nat) (env : Env F) (s0 s1 c0 c1 c2 c3 : Lin F)
    (hs0 : IsBool (s0.eval env)) (hs1 : IsBool (s1.eval env))
    (hc : ConstraintsHold env ((select2 (H := H) s0 s1 c0 c1 c2 c3).ops n)) :
    ((select2 (H := H) s0 s1 c0 c1 c2 c3).output n).eval env =
      mux2Val (s0.eval env) (s1.eval env) (c0.eval env) (c1.eval env) (c2.eval env) (c3.eval env) := by
  circuit_simp [select2] at hc ⊢
  rcases hc with ⟨hc_lo, hc_hi, hc_out⟩
  have hlo := select_sound (H := H) n env (s0, c1, c0) hs0 hc_lo
  have hhi := select_sound (H := H) _ env (s0, c3, c2) hs0 hc_hi
  have hout := select_sound (H := H) _ env
    (s1, (select (H := H) s0 c3 c2).output (n + (select (H := H) s0 c1 c0).size n),
      (select (H := H) s0 c1 c0).output n) hs1 hc_out
  simp only [selectSpec, evalShape_both, evalShape_single] at hlo hhi hout
  rw [hout, hhi, hlo, mux2Val]

theorem select2_complete (n : Nat) (h : H) (env : Env F) (s0 s1 c0 c1 c2 c3 : Lin F)
    (hs0 : IsBool (s0.eval env)) (hs1 : IsBool (s1.eval env))
    (hh : Honest h env n ((select2 (H := H) s0 s1 c0 c1 c2 c3).ops n)) :
    ConstraintsHold env ((select2 (H := H) s0 s1 c0 c1 c2 c3).ops n) := by
  circuit_simp [select2] at hh ⊢
  rcases hh with ⟨hh_lo, hh_hi, hh_out⟩
  refine ⟨select_complete (H := H) n h env (s0, c1, c0) hs0 trivial hh_lo,
    select_complete (H := H) _ h env (s0, c3, c2) hs0 trivial hh_hi,
    select_complete (H := H) _ h env
      (s1, (select (H := H) s0 c3 c2).output (n + (select (H := H) s0 c1 c0).size n),
        (select (H := H) s0 c1 c0).output n) hs1 trivial hh_out⟩

theorem mux2_implements :
    (mux2Spec (F := F) (H := H)).Implements
      (fun input => mux2 (H := H) input.1.1 input.1.2 input.2) where
  sound := by
    intro n env input hpre hc
    simp only [mux2Spec, evalShape_both, evalShape_single, evalShape_vec] at hpre ⊢
    simpa [mux2] using select2_sound (H := H) n env input.1.1 input.1.2
      input.2[0] input.2[1] input.2[2] input.2[3] hpre.1 hpre.2 hc
  complete := by
    intro n h env input hpre _ hh
    simp only [mux2Spec, evalShape_both, evalShape_single, evalShape_vec] at hpre
    exact select2_complete (H := H) n h env input.1.1 input.1.2
      input.2[0] input.2[1] input.2[2] input.2[3] hpre.1 hpre.2 hh

/-! ## `mux2Const` -/

/-- Spec of `mux2Const c0 c1 c2 c3`: under boolean selector bits `(s0, s1)`, selects the constant
`c0, c1, c2, c3` at index `s0 + 2 * s1`. -/
def mux2ConstSpec (c0 c1 c2 c3 : F) : Spec F H Pair Single where
  pre s := IsBool s.1 ∧ IsBool s.2
  post s out := out = mux2Val s.1 s.2 c0 c1 c2 c3

theorem mux2Const_implements (c0 c1 c2 c3 : F) :
    (mux2ConstSpec (H := H) c0 c1 c2 c3).Implements
      (fun s => mux2Const (H := H) s.1 s.2 c0 c1 c2 c3) where
  sound := by
    intro n env s hpre hc
    simp only [mux2ConstSpec, evalShape_both, evalShape_single, IsBool] at hpre
    circuit_simp [mux2Const] at hc
    have hmul := mul_sound (H := H) n env s trivial hc
    simp only [mulSpec, evalShape_both, evalShape_single] at hmul
    circuit_simp [mux2ConstSpec, mux2Const, mux2Val]
    rw [hmul]
    rcases hpre with ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1]
    ring
  complete := by
    intro n h env s _ _ hh
    circuit_simp [mux2Const] at hh ⊢
    exact mul_complete (H := H) n h env s trivial trivial hh

/-! ## One-hotness and `assertSumOne` / `assertOneHotStrict` -/

/-- A list of field elements is one-hot if there is a unique index `j` with `l[j] = 1` and all
other entries are `0`. -/
def IsOneHot (l : List F) : Prop :=
  ∃ j : Fin l.length, l[j] = 1 ∧ ∀ i : Fin l.length, i ≠ j → l[i] = 0

private def countOnes : List F → Nat
  | [] => 0
  | x :: xs => (if x = 1 then 1 else 0) + countOnes xs

private theorem countOnes_le_length : ∀ l : List F, countOnes l ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countOnes_le_length xs
    simp only [countOnes, List.length_cons]
    split_ifs <;> omega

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
  | [], _ => by
    constructor
    · rintro ⟨j, _⟩; exact Fin.elim0 j
    · simp [countOnes]
  | x :: xs, hbool => by
    have hx := hbool x (List.mem_cons_self ..)
    have hbool_xs : ∀ y ∈ xs, IsBool y := fun y hy => hbool y (List.mem_cons_of_mem _ hy)
    have ih := isOneHot_iff_countOnes_eq_one xs hbool_xs
    have hzero := countOnes_eq_zero_iff xs hbool_xs
    rcases hx with rfl | rfl
    · simp only [countOnes, zero_ne_one, ↓reduceIte, Nat.zero_add, ← ih]
      constructor
      · rintro ⟨j, hj1, hj0⟩
        cases j using Fin.cases with
        | zero => exact absurd hj1 zero_ne_one
        | succ k =>
          refine ⟨k, hj1, fun i hi => ?_⟩
          exact hj0 i.succ (fun h => hi (Fin.succ_inj.mp h))
      · rintro ⟨k, hk1, hk0⟩
        refine ⟨k.succ, hk1, fun i hi => ?_⟩
        cases i using Fin.cases with
        | zero => rfl
        | succ i' => exact hk0 i' (fun h => hi (congrArg Fin.succ h))
    · simp only [countOnes, ↓reduceIte]
      constructor
      · rintro ⟨j, hj1, hj0⟩
        cases j using Fin.cases with
        | zero =>
          have hall0 : ∀ y ∈ xs, y = 0 := by
            intro y hy
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
            exact hj0 ⟨i + 1, Nat.succ_lt_succ hi⟩ (by intro h; cases h)
          rw [hzero.mpr hall0]
        | succ k =>
          have h0 : (1 : F) = 0 := hj0 0 (by intro h; cases h)
          exact absurd h0 one_ne_zero
      · intro hcnt
        have hcnt0 : countOnes xs = 0 := by omega
        have hall0 := hzero.mp hcnt0
        refine ⟨0, rfl, fun i hi => ?_⟩
        cases i using Fin.cases with
        | zero => exact absurd rfl hi
        | succ i' => exact hall0 xs[i'] (List.getElem_mem _)

/-- Exact characterization of one-hotness over a prime field: when `l.length ≤ FieldModel.modulus F`,
boolean entries summing to `1` are equivalent to `IsOneHot l`.
(Without `l.length ≤ modulus F`, `p + 1` ones would also sum to `1 mod p`.) -/
theorem isOneHot_iff_bool_sum_one (l : List F) (hlen : l.length ≤ FieldModel.modulus F) :
    ((∀ x ∈ l, IsBool x) ∧ l.sum = 1) ↔ IsOneHot l := by
  constructor
  · rintro ⟨hbool, hsum⟩
    rw [list_sum_eq_countOnes l hbool] at hsum
    have hcnt_le : countOnes l ≤ FieldModel.modulus F :=
      Nat.le_trans (countOnes_le_length l) hlen
    have hmod : countOnes l % FieldModel.modulus F = 1 % FieldModel.modulus F :=
      (FieldModel.natCast_eq_iff (F := F) (a := countOnes l) (b := 1)).mp (by simpa using hsum)
    have h1lt : 1 < FieldModel.modulus F := FieldModel.one_lt_modulus (F := F)
    rw [Nat.mod_eq_of_lt h1lt] at hmod
    have hcnt_eq : countOnes l = 1 := by
      by_cases hlt : countOnes l < FieldModel.modulus F
      · rwa [Nat.mod_eq_of_lt hlt] at hmod
      · have heq : countOnes l = FieldModel.modulus F := by omega
        rw [heq, Nat.mod_self] at hmod
        omega
    exact (isOneHot_iff_countOnes_eq_one l hbool).mpr hcnt_eq
  · intro hoh
    have hbool : ∀ x ∈ l, IsBool x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rcases hoh with ⟨j, hj1, hj0⟩
      by_cases hij : (⟨i, hi⟩ : Fin l.length) = j
      · have heq : i = j.val := congrArg Fin.val hij
        subst heq
        exact Or.inr hj1
      · exact Or.inl (hj0 ⟨i, hi⟩ hij)
    have hcnt := (isOneHot_iff_countOnes_eq_one l hbool).mp hoh
    refine ⟨hbool, ?_⟩
    rw [list_sum_eq_countOnes l hbool, hcnt, Nat.cast_one]

/-- Spec of `assertSumOne`: enforces `conds.sum = 1` (without checking booleanity of each condition). -/
def assertSumOneSpec : AssertSpec F H (ListOf Single) where
  prop conds := conds.sum = 1

theorem assertSumOne_implements :
    (assertSumOneSpec (F := F) (H := H)).Implements (assertSumOne (F := F) (H := H)) where
  sound := by
    intro n env conds _ hc
    circuit_simp [assertSumOne, assertEq, eq_constraint_iff] at hc
    rw [lin_sum_eval] at hc
    simpa [assertSumOneSpec, evalShape_listOf, map_evalShape_single] using hc
  complete := by
    intro n h env conds _ hprop _ _
    simp only [assertSumOneSpec, evalShape_listOf, map_evalShape_single] at hprop
    circuit_simp [assertSumOne, assertEq, eq_constraint_iff]
    rw [lin_sum_eval]
    exact hprop

@[simp] theorem size_assertListBool (xs : List (Lin F)) (n : Nat) :
    (assertListBool (H := H) xs).size n = 0 := by
  circuit_simp [assertListBool]
  exact Circuit.size_forList_of_zero fun x _ m => by simp [assertBool]

/-- Specification of `assertListBool`: every wire in `xs` is boolean (`0` or `1`). -/
def assertListBoolSpec : AssertSpec F H (ListOf Single) where
  prop xs := ∀ x ∈ xs, IsBool x

theorem assertListBool_sound :
    (assertListBoolSpec (F := F) (H := H)).Sound (assertListBool (H := H)) := by
  intro n env xs _ hc
  circuit_simp [assertListBool] at hc
  simp only [assertListBoolSpec, evalShape_listOf, map_evalShape_single, List.mem_map]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨m, hm⟩ := Circuit.constraintsHold_forList_mem env n xs _ hc w hw
  exact bool_constraint_iff.mp (by simpa [assertBool] using hm)

theorem assertListBool_complete :
    (assertListBoolSpec (F := F) (H := H)).Complete (assertListBool (H := H)) := by
  intro n h env xs _ hprop _ hh
  simp only [assertListBoolSpec, evalShape_listOf, map_evalShape_single, List.mem_map] at hprop
  circuit_simp [assertListBool] at hh ⊢
  refine Circuit.constraintsHold_forList_of_honest h env n xs _ hh fun w hw m _ => ?_
  simpa [assertBool] using bool_constraint_iff.mpr (hprop (w.eval env) ⟨w, hw, rfl⟩)

theorem assertListBool_implements :
    (assertListBoolSpec (F := F) (H := H)).Implements (assertListBool (H := H)) :=
  ⟨assertListBool_sound, assertListBool_complete⟩

/-- Spec of `assertOneHotStrict`: unconditionally enforces booleanity of every wire,
`conds.sum = 1`, and `conds.length ≤ FieldModel.modulus F` (guarded at compile time so `p + 1`
ones cannot wrap to `1 mod p`). -/
def assertOneHotStrictSpec : AssertSpec F H (ListOf Single) where
  prop conds := (∀ x ∈ conds, IsBool x) ∧ conds.sum = 1 ∧ conds.length ≤ FieldModel.modulus F

theorem assertOneHotStrict_implements :
    (assertOneHotStrictSpec (F := F) (H := H)).Implements
      (assertOneHotStrict (F := F) (H := H)) where
  sound := by
    intro n env conds _ hc
    by_cases hlen : conds.length ≤ FieldModel.modulus F
    · circuit_simp [assertOneHotStrict, decide_eq_true hlen, assertEq, eq_constraint_iff] at hc
      rcases hc with ⟨hc_bool, hsum⟩
      have hbool := assertListBool_sound n env conds trivial hc_bool
      simp only [assertListBoolSpec, evalShape_listOf, map_evalShape_single] at hbool
      rw [lin_sum_eval] at hsum
      simp only [assertOneHotStrictSpec, evalShape_listOf, map_evalShape_single, List.length_map]
      exact ⟨hbool, hsum, hlen⟩
    · circuit_simp [assertOneHotStrict, decide_eq_false hlen] at hc
  complete := by
    intro n h env conds _ hprop _ hh
    simp only [assertOneHotStrictSpec, evalShape_listOf, map_evalShape_single, List.length_map] at hprop
    rcases hprop with ⟨hbool, hsum, hlen⟩
    circuit_simp [assertOneHotStrict, decide_eq_true hlen, assertEq, eq_constraint_iff] at hh ⊢
    rw [lin_sum_eval]
    exact ⟨assertListBool_complete n h env conds trivial
        (by simpa [assertListBoolSpec, evalShape_listOf, map_evalShape_single] using hbool)
        trivial hh, hsum⟩

/-- Unconditional one-hot soundness corollary for `assertOneHotStrict`.
Because `assertOneHotStrict` guards `conds.length ≤ PrimeField.modulus F` at compile time, no
caller length hypothesis is needed. -/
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

@[simp] theorem weightedSum_nil : weightedSum ([] : List (F × F)) = 0 := rfl

@[simp] theorem weightedSum_cons (p : F × F) (rest : List (F × F)) :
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
      have hrest0 : ∀ q ∈ rest, q.1 = 0 := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        exact hj0 ⟨i + 1, Nat.succ_lt_succ hi⟩ (by intro h; cases h)
      have hsum0 : weightedSum rest = 0 := weightedSum_of_allZero rest hrest0
      simp only [weightedSum_cons, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at hj1 ⊢
      rw [hj1, one_mul, hsum0, add_zero]
    | succ k =>
      have hp0 : p.1 = 0 := hj0 0 (by intro h; cases h)
      have hih := ih k hj1 (fun i hi => hj0 i.succ (fun h => hi (Fin.succ_inj.mp h)))
      simp only [weightedSum_cons, hp0, zero_mul, zero_add, hih]
      rfl

private theorem caseSelectAux_sound (env : Env F) :
    ∀ (cases : List (Lin F × Lin F)) (acc : Lin F) (n : Nat),
      ConstraintsHold env ((caseSelectAux (H := H) acc cases).ops n) →
      ((caseSelectAux (H := H) acc cases).output n).eval env =
        acc.eval env + weightedSum (cases.map fun p => (p.1.eval env, p.2.eval env))
  | [], acc, n, _ => by simp [caseSelectAux]
  | [(c, v)], acc, n, hc => by
    circuit_simp [caseSelectAux] at hc ⊢
    simp only [List.map_cons, List.map_nil, weightedSum_cons, weightedSum_nil, add_zero]
    linear_combination -hc
  | (c, v) :: p2 :: rest, acc, n, hc => by
    circuit_simp [caseSelectAux] at hc ⊢
    rcases hc with ⟨hc_mul, hc_rest⟩
    have hmul := mul_sound (H := H) n env (c, v) trivial hc_mul
    simp only [mulSpec, evalShape_both, evalShape_single] at hmul
    have ih := caseSelectAux_sound env (p2 :: rest) (acc + (mul (H := H) c v).output n)
      (n + (mul (H := H) c v).size n) hc_rest
    rw [ih]
    simp only [Lin.eval_add, hmul, List.map_cons, weightedSum_cons]
    ring

private theorem caseSelectAux_complete (h : H) (env : Env F) :
    ∀ (cases : List (Lin F × Lin F)) (acc : Lin F) (n : Nat),
      Honest h env n ((caseSelectAux (H := H) acc cases).ops n) →
      ConstraintsHold env ((caseSelectAux (H := H) acc cases).ops n)
  | [], _, _, _ => by simp [caseSelectAux]
  | [(c, v)], acc, n, hh => by
    circuit_simp [caseSelectAux] at hh ⊢
    rw [hh]
    ring
  | (c, v) :: p2 :: rest, acc, n, hh => by
    circuit_simp [caseSelectAux] at hh ⊢
    rcases hh with ⟨hh_mul, hh_rest⟩
    exact ⟨mul_complete (H := H) n h env (c, v) trivial trivial hh_mul,
      caseSelectAux_complete h env (p2 :: rest) (acc + (mul (H := H) c v).output n)
        (n + (mul (H := H) c v).size n) hh_rest⟩

/-- Spec of `caseSelect`: unconditionally computes `weightedSum cases`. -/
def caseSelectSpec : Spec F H (ListOf Pair) Single where
  post cases out := out = weightedSum cases

theorem caseSelect_implements :
    (caseSelectSpec (F := F) (H := H)).Implements (caseSelect (F := F) (H := H)) where
  sound := by
    intro n env cases _ hc
    circuit_simp [caseSelect] at hc ⊢
    have haux := caseSelectAux_sound (H := H) env cases 0 n hc
    simp only [caseSelectSpec, map_evalShape_pair]
    simpa using haux
  complete := by
    intro n h env cases _ _ hh
    circuit_simp [caseSelect] at hh ⊢
    exact caseSelectAux_complete (H := H) h env cases 0 n hh

private theorem weightedSum_sub_shift (v0 : F) :
    ∀ rest : List (F × F),
      weightedSum (rest.map fun p => (p.1, p.2 - v0)) =
        weightedSum rest - (rest.map Prod.fst).sum * v0
  | [] => by simp
  | p :: rest => by
    have ih := weightedSum_sub_shift v0 rest
    simp only [List.map_cons, weightedSum_cons, List.sum_cons, ih]
    ring

/-- Spec of `caseSelectOneHot`: when `cases` is empty returns `0`; when non-empty with
selector sum equal to `1`, computes the exact same `weightedSum cases` as `caseSelect` (with 1
fewer constraint). -/
def caseSelectOneHotSpec : Spec F H (ListOf Pair) Single where
  pre cases := cases = [] ∨ (cases.map Prod.fst).sum = 1
  post cases out := out = weightedSum cases

theorem caseSelectOneHot_implements :
    (caseSelectOneHotSpec (F := F) (H := H)).Implements
      (caseSelectOneHot (F := F) (H := H)) where
  sound := by
    intro n env cases hpre hc
    cases cases with
    | nil =>
      simp [caseSelectOneHotSpec, caseSelectOneHot]
    | cons p0 rest =>
      simp only [caseSelectOneHotSpec, evalShape_listOf, map_evalShape_pair, List.map_cons,
        reduceCtorEq, false_or, List.sum_cons, evalShape_both, evalShape_single] at hpre
      circuit_simp [caseSelectOneHot] at hc ⊢
      have haux := caseSelectAux_sound (H := H) env
        (rest.map fun p => (p.1, p.2 - p0.2)) p0.2 n hc
      simp only [caseSelectOneHotSpec, map_evalShape_pair, List.map_cons, weightedSum_cons,
        evalShape_both, evalShape_single]
      rw [haux]
      have hmap :
          (rest.map fun p => (p.1, p.2 - p0.2)).map (fun p => (p.1.eval env, p.2.eval env)) =
          (rest.map fun p => (p.1.eval env, p.2.eval env)).map
            (fun p => (p.1, p.2 - p0.2.eval env)) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap, weightedSum_sub_shift (p0.2.eval env)]
      have hsum_eq :
          ((rest.map fun p => (p.1.eval env, p.2.eval env)).map Prod.fst).sum =
            1 - p0.1.eval env := by
        linear_combination hpre
      rw [hsum_eq]
      ring
  complete := by
    intro n h env cases _ _ hh
    cases cases with
    | nil =>
      circuit_simp [caseSelectOneHot]
    | cons p0 rest =>
      circuit_simp [caseSelectOneHot] at hh ⊢
      exact caseSelectAux_complete (H := H) h env
        (rest.map fun p => (p.1, p.2 - p0.2)) p0.2 n hh

end Lurk
