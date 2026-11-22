module

public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.IsZero
public import Lurk.Gadgets.Bool

/-!
# Verification of boolean, comparison, division, and swap gadgets

Specifies and proves soundness and completeness for `boolNot`, `boolAnd`, `boolOr`, `boolXor`,
`assertNotZero`, `assertNotEqual`, `divUnchecked`, `divChecked`, `isNonZeroWith`, `isNonZero`, and
`condSwap` from `Lurk/Gadgets/Bool.lean`.
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [FieldModel F]

/-! ## `boolNot` -/

/-- Logical negation of a boolean wire. -/
def boolNotSpec : Spec F H Single Single where
  pre b := IsBool b
  post b r := r = if b = 1 then 0 else 1

theorem boolNot_sound : (boolNotSpec (F := F) (H := H)).Sound (boolNot (F := F) (H := H)) := by
  circuit_sound! [boolNotSpec, boolNot, IsBool]

theorem boolNot_complete :
    (boolNotSpec (F := F) (H := H)).Complete (boolNot (F := F) (H := H)) := by
  circuit_complete [boolNot]

theorem boolNot_implements :
    (boolNotSpec (F := F) (H := H)).Implements (boolNot (F := F) (H := H)) :=
  ⟨boolNot_sound, boolNot_complete⟩

/-! ## `boolAnd` -/

/-- Logical conjunction of two boolean wires. -/
def boolAndSpec : Spec F H Pair Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 = 1 ∧ ab.2 = 1 then 1 else 0

theorem boolAnd_sound :
    (boolAndSpec (F := F) (H := H)).Sound (fun ab => boolAnd (H := H) ab.1 ab.2) := by
  intro n env ab hpre hc
  simp [boolAndSpec, IsBool] at hpre
  circuit_simp [boolAnd] at hc
  have hmul := mul_sound (H := H) n env ab trivial hc
  simp [mulSpec] at hmul
  circuit_simp [boolAndSpec, boolAnd]
  rw [hmul]
  rcases hpre with ⟨ha | ha, hb | hb⟩ <;> simp [ha, hb]

theorem boolAnd_complete :
    (boolAndSpec (F := F) (H := H)).Complete (fun ab => boolAnd (H := H) ab.1 ab.2) := by
  intro n h env ab _ _ hh
  circuit_simp [boolAnd] at hh ⊢
  exact mul_complete (H := H) n h env ab trivial trivial hh

theorem boolAnd_implements :
    (boolAndSpec (F := F) (H := H)).Implements (fun ab => boolAnd (H := H) ab.1 ab.2) :=
  ⟨boolAnd_sound, boolAnd_complete⟩

/-! ## `boolOr` -/

/-- Logical disjunction of two boolean wires. -/
def boolOrSpec : Spec F H Pair Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 = 1 ∨ ab.2 = 1 then 1 else 0

theorem boolOr_sound :
    (boolOrSpec (F := F) (H := H)).Sound (fun ab => boolOr (H := H) ab.1 ab.2) := by
  circuit_sound! [boolOrSpec, boolOr, IsBool]

theorem boolOr_complete :
    (boolOrSpec (F := F) (H := H)).Complete (fun ab => boolOr (H := H) ab.1 ab.2) := by
  circuit_complete! [boolOr]

theorem boolOr_implements :
    (boolOrSpec (F := F) (H := H)).Implements (fun ab => boolOr (H := H) ab.1 ab.2) :=
  ⟨boolOr_sound, boolOr_complete⟩

/-! ## `boolXor` -/

/-- Logical exclusive-or of two boolean wires. -/
def boolXorSpec : Spec F H Pair Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 ≠ ab.2 then 1 else 0

theorem boolXor_sound :
    (boolXorSpec (F := F) (H := H)).Sound (fun ab => boolXor (H := H) ab.1 ab.2) := by
  circuit_sound! [boolXorSpec, boolXor, IsBool]

theorem boolXor_complete :
    (boolXorSpec (F := F) (H := H)).Complete (fun ab => boolXor (H := H) ab.1 ab.2) := by
  circuit_complete! [boolXor]

theorem boolXor_implements :
    (boolXorSpec (F := F) (H := H)).Implements (fun ab => boolXor (H := H) ab.1 ab.2) :=
  ⟨boolXor_sound, boolXor_complete⟩

/-! ## `assertNotZero` and `assertNotEqual` -/

/-- Enforces that a wire is non-zero. Soundness assumes nothing on the input; completeness
assumes the input is non-zero. -/
def assertNotZeroSpec : AssertSpec F H Single where
  prop x := x ≠ 0

theorem assertNotZero_sound (label : String := "x * inv = 1") :
    (assertNotZeroSpec (F := F) (H := H)).Sound (fun x => assertNotZero (H := H) x label) := by
  intro n env x _ hc
  circuit_simp [assertNotZero] at hc
  simp only [assertNotZeroSpec, evalShape_single]
  intro hx
  rw [hx, zero_mul] at hc
  exact zero_ne_one hc

theorem assertNotZero_complete (label : String := "x * inv = 1") :
    (assertNotZeroSpec (F := F) (H := H)).Complete (fun x => assertNotZero (H := H) x label) := by
  intro n h env x _ hprop _ hh
  simp only [assertNotZeroSpec, evalShape_single] at hprop
  circuit_simp [assertNotZero] at hh ⊢
  rw [hh]
  exact mul_inv_cancel₀ hprop

theorem assertNotZero_implements (label : String := "x * inv = 1") :
    (assertNotZeroSpec (F := F) (H := H)).Implements (fun x => assertNotZero (H := H) x label) :=
  ⟨assertNotZero_sound label, assertNotZero_complete label⟩

/-- Enforces that two wires are unequal (`x ≠ y`). Soundness assumes nothing; completeness assumes
`x ≠ y`. -/
def assertNotEqualSpec : AssertSpec F H Pair where
  prop xy := xy.1 ≠ xy.2

theorem assertNotEqual_sound (label : String := "(x - y) * inv = 1") :
    (assertNotEqualSpec (F := F) (H := H)).Sound
      (fun xy => assertNotEqual (H := H) xy.1 xy.2 label) := by
  intro n env xy _ hc
  circuit_simp [assertNotEqual] at hc
  have hnz := assertNotZero_sound (H := H) label n env (xy.1 - xy.2) trivial hc
  simp only [assertNotZeroSpec, evalShape_single, Lin.eval_sub] at hnz
  simp only [assertNotEqualSpec, evalShape_both, evalShape_single]
  exact sub_ne_zero.mp hnz

theorem assertNotEqual_complete (label : String := "(x - y) * inv = 1") :
    (assertNotEqualSpec (F := F) (H := H)).Complete
      (fun xy => assertNotEqual (H := H) xy.1 xy.2 label) := by
  intro n h env xy _ hprop _ hh
  simp only [assertNotEqualSpec, evalShape_both, evalShape_single] at hprop
  circuit_simp [assertNotEqual] at hh ⊢
  exact assertNotZero_complete (H := H) label n h env (xy.1 - xy.2) trivial
    (by simpa [assertNotZeroSpec] using sub_ne_zero.mpr hprop) trivial hh

theorem assertNotEqual_implements (label : String := "(x - y) * inv = 1") :
    (assertNotEqualSpec (F := F) (H := H)).Implements
      (fun xy => assertNotEqual (H := H) xy.1 xy.2 label) :=
  ⟨assertNotEqual_sound label, assertNotEqual_complete label⟩

/-! ## `divUnchecked` and `divChecked` -/

/-- Field division `x / y` under precondition `y ≠ 0` (no zero-check constraints emitted). -/
def divUncheckedSpec : Spec F H Pair Single where
  pre xy := xy.2 ≠ 0
  post xy q := q = xy.1 / xy.2

theorem divUnchecked_sound :
    (divUncheckedSpec (F := F) (H := H)).Sound (fun xy => divUnchecked (H := H) xy.1 xy.2) := by
  intro n env xy hpre hc
  simp only [divUncheckedSpec, evalShape_both, evalShape_single] at hpre
  circuit_simp [divUncheckedSpec, divUnchecked] at hc ⊢
  exact eq_div_of_mul_eq hpre hc

theorem divUnchecked_complete :
    (divUncheckedSpec (F := F) (H := H)).Complete (fun xy => divUnchecked (H := H) xy.1 xy.2) := by
  intro n h env xy hpre _ hh
  simp only [divUncheckedSpec, evalShape_both, evalShape_single] at hpre
  circuit_simp [divUnchecked] at hh ⊢
  rw [hh, mul_assoc, inv_mul_cancel₀ hpre, mul_one]

theorem divUnchecked_implements :
    (divUncheckedSpec (F := F) (H := H)).Implements (fun xy => divUnchecked (H := H) xy.1 xy.2) :=
  ⟨divUnchecked_sound, divUnchecked_complete⟩

/-- Checked field division: unconditionally enforces `y ≠ 0` and outputs `x / y`.
Completeness assumes `y ≠ 0` in `advice` (excluded from `Sound`). -/
def divCheckedSpec : Spec F H Pair Single where
  advice _ xy := xy.2 ≠ 0
  post xy q := xy.2 ≠ 0 ∧ q = xy.1 / xy.2

theorem divChecked_sound :
    (divCheckedSpec (F := F) (H := H)).Sound (fun xy => divChecked (H := H) xy.1 xy.2) := by
  intro n env xy _ hc
  circuit_simp [divChecked] at hc
  rcases hc with ⟨hc_nz, hc_div⟩
  have hnz := assertNotZero_sound (H := H) "divisor is non-zero" n env xy.2 trivial hc_nz
  simp only [assertNotZeroSpec, evalShape_single] at hnz
  have hq := divUnchecked_sound (H := H) _ env xy hnz hc_div
  simp only [divUncheckedSpec, evalShape_both, evalShape_single] at hq
  circuit_simp [divCheckedSpec, divChecked]
  exact ⟨hnz, hq⟩

theorem divChecked_complete :
    (divCheckedSpec (F := F) (H := H)).Complete (fun xy => divChecked (H := H) xy.1 xy.2) := by
  intro n h env xy _ hadv hh
  simp only [divCheckedSpec, evalShape_both, evalShape_single] at hadv
  circuit_simp [divChecked] at hh ⊢
  rcases hh with ⟨hh_nz, hh_div⟩
  exact ⟨assertNotZero_complete (H := H) "divisor is non-zero" n h env xy.2 trivial hadv trivial hh_nz,
    divUnchecked_complete (H := H) _ h env xy hadv trivial hh_div⟩

theorem divChecked_implements :
    (divCheckedSpec (F := F) (H := H)).Implements (fun xy => divChecked (H := H) xy.1 xy.2) :=
  ⟨divChecked_sound, divChecked_complete⟩

/-! ## `isNonZeroWith` and `isNonZero` -/

/-- The output is `1` if the input is non-zero, and `0` otherwise. -/
def isNonZeroSpec : Spec F H Single Single where
  post x b := b = if x ≠ 0 then 1 else 0

theorem isNonZeroWith_sound {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Sound isZero' isZeroSpec) : Sound (isNonZeroWith isZero') isNonZeroSpec := by
  intro n env x _ hc
  circuit_simp [isNonZeroWith] at hc
  have hspec := hz n env x trivial hc
  simp [isZeroSpec] at hspec
  circuit_simp [isNonZeroSpec, isNonZeroWith]
  rw [hspec]
  by_cases hx : x.eval env = 0 <;> simp [hx]

theorem isNonZeroWith_complete {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Complete isZero' isZeroSpec) : Complete (isNonZeroWith isZero') isNonZeroSpec := by
  intro n h env x _ _ hh
  circuit_simp [isNonZeroWith] at hh ⊢
  exact hz n h env x trivial trivial hh

theorem isNonZeroWith_implements {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) : Implements (isNonZeroWith isZero') isNonZeroSpec :=
  ⟨isNonZeroWith_sound hz.sound, isNonZeroWith_complete hz.complete⟩

theorem isNonZero_implements : Implements (isNonZero (F := F) (H := H)) isNonZeroSpec :=
  isNonZeroWith_implements isZero_implements

/-! ## `condSwap` -/

/-- Under a boolean selector `cond`, swaps `(a, b)` to `(b, a)` when `cond = 1` and keeps `(a, b)`
when `cond = 0`. -/
def condSwapSpec : Spec F H (Triple Single Single Single) Pair where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then (cab.2.2, cab.2.1) else (cab.2.1, cab.2.2)

theorem condSwap_sound :
    (condSwapSpec (F := F) (H := H)).Sound
      (fun cab => condSwap (H := H) cab.1 cab.2.1 cab.2.2) := by
  circuit_sound! [condSwapSpec, condSwap, IsBool, evalShape, Shape.map]

theorem condSwap_complete :
    (condSwapSpec (F := F) (H := H)).Complete
      (fun cab => condSwap (H := H) cab.1 cab.2.1 cab.2.2) := by
  circuit_complete! [condSwap]

theorem condSwap_implements :
    (condSwapSpec (F := F) (H := H)).Implements
      (fun cab => condSwap (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨condSwap_sound, condSwap_complete⟩

end Lurk
