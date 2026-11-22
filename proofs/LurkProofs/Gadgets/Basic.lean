module

public import LurkProofs.Tactics
public import Lurk.Gadgets.Basic

/-!
# Verification of basic gadgets

Specifies and proves soundness and completeness for the foundational gadgets in
`Lurk/Gadgets/Basic.lean`: `assertEq`, `assertBool`, `mul`, `square`, and `select`.

`assertEq` and `assertBool` use core `AssertSpec` (which concludes `prop` under `pre` alone in
`Sound`, and assumes `prop` in `Complete`), keeping soundness strictly non-vacuous against a
malicious prover.
-/

@[expose] public section

namespace Lurk

/-- A field element is boolean when it is `0` or `1`. -/
def IsBool {F : Type} [Zero F] [One F] (x : F) : Prop :=
  x = 0 ∨ x = 1

theorem IsBool.zero {F : Type} [Zero F] [One F] : IsBool (0 : F) := Or.inl rfl
theorem IsBool.one {F : Type} [Zero F] [One F] : IsBool (1 : F) := Or.inr rfl

theorem IsBool.ite {F : Type} [Zero F] [One F] (P : Prop) [Decidable P] :
    IsBool (if P then (1 : F) else 0) := by
  split_ifs <;> simp [IsBool]

variable {F H : Type} [FieldModel F]

/-! ## `assertEq` -/

/-- Enforces equality of two wires. Soundness assumes nothing on the inputs; completeness assumes
the two inputs are equal. -/
def assertEqSpec : AssertSpec F H Pair where
  prop xy := xy.1 = xy.2

theorem assertEq_sound (label : String := "") :
    (assertEqSpec (F := F) (H := H)).Sound (fun xy => assertEq (H := H) xy.1 xy.2 label) := by
  intro n env xy _ hc
  circuit_simp [assertEq, eq_constraint_iff] at hc
  exact hc

theorem assertEq_complete (label : String := "") :
    (assertEqSpec (F := F) (H := H)).Complete (fun xy => assertEq (H := H) xy.1 xy.2 label) := by
  intro n h env xy _ hprop _ _
  simp only [assertEqSpec, evalShape_both, evalShape_single] at hprop
  circuit_simp [assertEq, eq_constraint_iff]
  exact hprop

theorem assertEq_implements (label : String := "") :
    (assertEqSpec (F := F) (H := H)).Implements (fun xy => assertEq (H := H) xy.1 xy.2 label) :=
  ⟨assertEq_sound label, assertEq_complete label⟩

/-! ## `assertBool` -/

/-- Enforces that a wire is `0` or `1`. Soundness assumes nothing on the input; completeness
assumes the input is boolean. -/
def assertBoolSpec : AssertSpec F H Single where
  prop b := IsBool b

theorem assertBool_sound (label : String := "") :
    (assertBoolSpec (F := F) (H := H)).Sound (fun b => assertBool (H := H) b label) := by
  intro n env b _ hc
  circuit_simp [assertBool, bool_constraint_iff] at hc
  exact hc

theorem assertBool_complete (label : String := "") :
    (assertBoolSpec (F := F) (H := H)).Complete (fun b => assertBool (H := H) b label) := by
  intro n h env b _ hprop _ _
  simp only [assertBoolSpec, evalShape_single, IsBool] at hprop
  circuit_simp [assertBool, bool_constraint_iff]
  exact hprop

theorem assertBool_implements (label : String := "") :
    (assertBoolSpec (F := F) (H := H)).Implements (fun b => assertBool (H := H) b label) :=
  ⟨assertBool_sound label, assertBool_complete label⟩

/-! ## `mul` -/

/-- The output is the product of the two inputs. -/
def mulSpec : Spec F H Pair Single where
  post xy z := z = xy.1 * xy.2

theorem mul_sound :
    (mulSpec (F := F) (H := H)).Sound (fun xy => mul (H := H) xy.1 xy.2) := by
  circuit_sound! [mulSpec, mul]

theorem mul_complete :
    (mulSpec (F := F) (H := H)).Complete (fun xy => mul (H := H) xy.1 xy.2) := by
  circuit_complete! [mul]

theorem mul_implements :
    (mulSpec (F := F) (H := H)).Implements (fun xy => mul (H := H) xy.1 xy.2) :=
  ⟨mul_sound, mul_complete⟩

/-! ## `square` -/

/-- The output is the square of the input. -/
def squareSpec : Spec F H Single Single where
  post x z := z = x * x

theorem square_sound : (squareSpec (F := F) (H := H)).Sound (square (F := F) (H := H)) := by
  intro n env x _ hc
  exact mul_sound (H := H) n env (x, x) trivial hc

theorem square_complete : (squareSpec (F := F) (H := H)).Complete (square (F := F) (H := H)) := by
  intro n h env x _ _ hh
  exact mul_complete (H := H) n h env (x, x) trivial trivial hh

theorem square_implements :
    (squareSpec (F := F) (H := H)).Implements (square (F := F) (H := H)) :=
  ⟨square_sound, square_complete⟩

/-! ## `select` -/

/-- Under a boolean selector `cond`, the output is `a` if `cond = 1` and `b` if `cond = 0`. -/
def selectSpec : Spec F H (Triple Single Single Single) Single where
  pre cab := IsBool cab.1
  post cab r := r = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem select_sound :
    (selectSpec (F := F) (H := H)).Sound (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) := by
  circuit_sound! [selectSpec, select, IsBool]

theorem select_complete :
    (selectSpec (F := F) (H := H)).Complete (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) := by
  circuit_complete! [selectSpec, select, IsBool]

theorem select_implements :
    (selectSpec (F := F) (H := H)).Implements
      (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨select_sound, select_complete⟩

/-! ## `materialize` -/

/-- Specification for `materialize`: output wire evaluates to the same field value as `x`. -/
def materializeSpec : Spec F H Single Single where
  post x y := y = x

theorem materialize_sound (label : String := "materialize") :
    Sound (fun x : Lin F => materialize (F := F) (H := H) x label) materializeSpec := by
  circuit_sound! [materializeSpec, materialize]

theorem materialize_complete (label : String := "materialize") :
    Complete (fun x : Lin F => materialize (F := F) (H := H) x label) materializeSpec := by
  circuit_complete! [materializeSpec, materialize]

theorem materialize_implements (label : String := "materialize") :
    Implements (fun x : Lin F => materialize (F := F) (H := H) x label) materializeSpec :=
  ⟨materialize_sound label, materialize_complete label⟩

/-! ## `materializeIfLarge` -/

theorem materializeIfLarge_sound (threshold : Nat) (label : String := "materialize") :
    Sound (fun x : Lin F => materializeIfLarge (F := F) (H := H) threshold x label)
      materializeSpec := by
  intro n env x _ hc
  by_cases h : x.size ≤ threshold
  · simp [materializeIfLarge, h, materializeSpec]
  · simp only [materializeIfLarge, h, ↓reduceIte] at hc ⊢
    exact materialize_sound label n env x trivial hc

theorem materializeIfLarge_complete (threshold : Nat) (label : String := "materialize") :
    Complete (fun x : Lin F => materializeIfLarge (F := F) (H := H) threshold x label)
      materializeSpec := by
  intro n h' env x _ _ hh
  by_cases h : x.size ≤ threshold
  · simp [materializeIfLarge, h]
  · simp only [materializeIfLarge, h, ↓reduceIte] at hh ⊢
    exact materialize_complete label n h' env x trivial trivial hh

theorem materializeIfLarge_implements (threshold : Nat) (label : String := "materialize") :
    Implements (fun x : Lin F => materializeIfLarge (F := F) (H := H) threshold x label)
      materializeSpec :=
  ⟨materializeIfLarge_sound threshold label, materializeIfLarge_complete threshold label⟩

end Lurk
