import LurkProofs.Field
import Lurk.Circuit.Spec
import Lurk.Gadgets.Basic

/-!
# Verification of basic gadgets

Specifies and proves soundness and completeness for the foundational gadgets in
`Lurk/Gadgets/Basic.lean`: `assertEq`, `assertBool`, `mul`, `square`, and `select`.

Note on assertion specs (`assertEqSpec`, `assertBoolSpec`):
The condition being asserted (`x = y`, `IsBool b`) is placed in `Spec.advice` (used only by
`Complete`) and NOT in `Spec.pre` (which is also assumed by `Sound`). Putting the asserted property
in `pre` would make soundness vacuous against a malicious prover.
-/

namespace Lurk

/-- Temporary unit output shape for assertion gadgets (scoped to avoid colliding with DSL core
`UnitOut`/`AssertSpec` once landed). -/
abbrev UnitOut (_ : Type) : Type := Unit

namespace BasicUnit
scoped instance : Shape UnitOut := ⟨fun _ _ => ()⟩
end BasicUnit

open scoped BasicUnit

@[simp] theorem evalShape_unitOut {F : Type} [PrimeField F] (env : Env F) (u : UnitOut (Lin F)) :
    evalShape (In := UnitOut) env u = () := rfl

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

/-- Enforces equality of two wires. Soundness assumes nothing on the inputs; completeness requires
the two inputs to be equal. -/
def assertEqSpec : Spec F H (Both Single Single) UnitOut where
  advice _ xy := xy.1 = xy.2
  post xy _ := xy.1 = xy.2

theorem assertEq_sound (label : String := "") :
    Sound (fun (xy : Both Single Single (Lin F)) => assertEq (H := H) xy.1 xy.2 label)
      assertEqSpec := by
  intro n env xy _ hc
  simp [assertEq] at hc
  simp [assertEqSpec]
  exact sub_eq_zero.mp hc

theorem assertEq_complete (label : String := "") :
    Complete (fun (xy : Both Single Single (Lin F)) => assertEq (H := H) xy.1 xy.2 label)
      assertEqSpec := by
  intro n h env xy _ ha _
  simp [assertEqSpec] at ha
  simp [assertEq, ha]

theorem assertEq_implements (label : String := "") :
    Implements (fun (xy : Both Single Single (Lin F)) => assertEq (H := H) xy.1 xy.2 label)
      assertEqSpec :=
  ⟨assertEq_sound label, assertEq_complete label⟩

/-! ## `assertBool` -/

/-- Enforces that a wire is `0` or `1`. Soundness assumes nothing on the input; completeness
requires the input to be boolean. -/
def assertBoolSpec : Spec F H Single UnitOut where
  advice _ b := IsBool b
  post b _ := IsBool b

theorem assertBool_sound (label : String := "") :
    Sound (fun (b : Single (Lin F)) => assertBool (H := H) b label) assertBoolSpec := by
  intro n env b _ hc
  simp [assertBool] at hc
  simp only [assertBoolSpec, evalShape_single, IsBool]
  rcases hc with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination -h1)

theorem assertBool_complete (label : String := "") :
    Complete (fun (b : Single (Lin F)) => assertBool (H := H) b label) assertBoolSpec := by
  intro n h env b _ ha _
  simp [assertBoolSpec, IsBool] at ha
  simp only [assertBool, ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
    Lin.eval_sub, Lin.eval_one]
  rcases ha with h | h <;> simp [h]

theorem assertBool_implements (label : String := "") :
    Implements (fun (b : Single (Lin F)) => assertBool (H := H) b label) assertBoolSpec :=
  ⟨assertBool_sound label, assertBool_complete label⟩

/-! ## `mul` -/

/-- The output is the product of the two inputs. -/
def mulSpec : Spec F H (Both Single Single) Single where
  post xy z := z = xy.1 * xy.2

theorem mul_sound :
    Sound (fun (xy : Both Single Single (Lin F)) => mul (H := H) xy.1 xy.2) mulSpec := by
  intro n env xy _ hc
  simp [mul] at hc
  simp [mulSpec, mul, hc]

theorem mul_complete :
    Complete (fun (xy : Both Single Single (Lin F)) => mul (H := H) xy.1 xy.2) mulSpec := by
  intro n h env xy _ _ hh
  simp [mul] at hh ⊢
  rw [hh]

theorem mul_implements :
    Implements (fun (xy : Both Single Single (Lin F)) => mul (H := H) xy.1 xy.2) mulSpec :=
  ⟨mul_sound, mul_complete⟩

/-! ## `square` -/

/-- The output is the square of the input. -/
def squareSpec : Spec F H Single Single where
  post x z := z = x * x

theorem square_sound : Sound (square (F := F) (H := H)) squareSpec := by
  intro n env x _ hc
  exact mul_sound n env (x, x) trivial hc

theorem square_complete : Complete (square (F := F) (H := H)) squareSpec := by
  intro n h env x _ _ hh
  exact mul_complete n h env (x, x) trivial trivial hh

theorem square_implements : Implements (square (F := F) (H := H)) squareSpec :=
  ⟨square_sound, square_complete⟩

/-! ## `select` -/

/-- Under a boolean selector `cond`, the output is `a` if `cond = 1` and `b` if `cond = 0`. -/
def selectSpec : Spec F H (Both Single (Both Single Single)) Single where
  pre cab := IsBool cab.1
  post cab r := r = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem select_sound :
    Sound (fun (cab : Both Single (Both Single Single) (Lin F)) =>
      select (H := H) cab.1 cab.2.1 cab.2.2) selectSpec := by
  intro n env cab hpre hc
  simp [selectSpec, IsBool] at hpre
  simp [select] at hc
  simp [selectSpec, select]
  rcases hpre with h0 | h1
  · rw [h0, zero_mul] at hc
    simp only [h0, zero_ne_one, ↓reduceIte]
    linear_combination -hc
  · rw [h1, one_mul] at hc
    simp only [h1, ↓reduceIte]
    linear_combination -hc

theorem select_complete :
    Complete (fun (cab : Both Single (Both Single Single) (Lin F)) =>
      select (H := H) cab.1 cab.2.1 cab.2.2) selectSpec := by
  intro n h env cab hpre _ hh
  simp [selectSpec, IsBool] at hpre
  simp [select] at hh ⊢
  rw [hh]
  rcases hpre with h0 | h1
  · simp [h0]
  · simp [h1]

theorem select_implements :
    Implements (fun (cab : Both Single (Both Single Single) (Lin F)) =>
      select (H := H) cab.1 cab.2.1 cab.2.2) selectSpec :=
  ⟨select_sound, select_complete⟩

end Lurk
