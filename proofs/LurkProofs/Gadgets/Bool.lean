import LurkProofs.Gadgets.Basic
import LurkProofs.Gadgets.IsZero
import Lurk.Gadgets.Bool

/-!
# Verification of boolean and comparison gadgets

Specifies and proves soundness and completeness for `boolNot`, `boolAnd`, `boolOr`, `boolXor`,
`assertNotZero`, `isNonZeroWith`, `isNonZero`, and `condSwap` from `Lurk/Gadgets/Bool.lean`.
-/

namespace Lurk

open scoped BasicUnit

variable {F H : Type} [FieldModel F]

/-! ## `boolNot` -/

/-- Logical negation of a boolean wire. -/
def boolNotSpec : Spec F H Single Single where
  pre b := IsBool b
  post b r := r = if b = 1 then 0 else 1

theorem boolNot_sound : Sound (boolNot (F := F) (H := H)) boolNotSpec := by
  intro n env b hpre _
  simp [boolNotSpec, IsBool] at hpre
  simp [boolNotSpec, boolNot]
  rcases hpre with h | h <;> simp [h]

theorem boolNot_complete : Complete (boolNot (F := F) (H := H)) boolNotSpec := by
  intro n h env b _ _ _
  simp [boolNot]

theorem boolNot_implements : Implements (boolNot (F := F) (H := H)) boolNotSpec :=
  ⟨boolNot_sound, boolNot_complete⟩

/-! ## `boolAnd` -/

/-- Logical conjunction of two boolean wires. -/
def boolAndSpec : Spec F H (Both Single Single) Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 = 1 ∧ ab.2 = 1 then 1 else 0

theorem boolAnd_sound :
    Sound (fun (ab : Both Single Single (Lin F)) => boolAnd (H := H) ab.1 ab.2) boolAndSpec := by
  intro n env ab hpre hc
  simp [boolAndSpec, IsBool] at hpre
  simp [boolAnd] at hc
  have hmul := mul_sound (H := H) n env ab trivial hc
  simp [mulSpec] at hmul
  simp [boolAndSpec, boolAnd]
  rw [hmul]
  rcases hpre with ⟨ha | ha, hb | hb⟩ <;> simp [ha, hb]

theorem boolAnd_complete :
    Complete (fun (ab : Both Single Single (Lin F)) => boolAnd (H := H) ab.1 ab.2) boolAndSpec := by
  intro n h env ab _ _ hh
  simp [boolAnd] at hh ⊢
  exact mul_complete (H := H) n h env ab trivial trivial hh

theorem boolAnd_implements :
    Implements (fun (ab : Both Single Single (Lin F)) => boolAnd (H := H) ab.1 ab.2) boolAndSpec :=
  ⟨boolAnd_sound, boolAnd_complete⟩

/-! ## `boolOr` -/

/-- Logical disjunction of two boolean wires. -/
def boolOrSpec : Spec F H (Both Single Single) Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 = 1 ∨ ab.2 = 1 then 1 else 0

theorem boolOr_sound :
    Sound (fun (ab : Both Single Single (Lin F)) => boolOr (H := H) ab.1 ab.2) boolOrSpec := by
  intro n env ab hpre hc
  simp [boolOrSpec, IsBool] at hpre
  simp [boolOr] at hc
  simp [boolOrSpec, boolOr]
  rcases hpre with ⟨ha0 | ha1, hb0 | hb1⟩
  · rw [ha0, hb0] at hc
    simp only [ha0, hb0, zero_ne_one, or_self, ↓reduceIte]
    linear_combination hc
  · rw [ha0, hb1] at hc
    simp only [ha0, hb1, or_true, ↓reduceIte]
    linear_combination hc
  · rw [ha1, hb0] at hc
    simp only [ha1, hb0, true_or, ↓reduceIte]
    linear_combination hc
  · rw [ha1, hb1] at hc
    simp only [ha1, hb1, or_self, ↓reduceIte]
    linear_combination hc

theorem boolOr_complete :
    Complete (fun (ab : Both Single Single (Lin F)) => boolOr (H := H) ab.1 ab.2) boolOrSpec := by
  intro n h env ab _ _ hh
  simp [boolOr] at hh ⊢
  rw [hh]
  ring

theorem boolOr_implements :
    Implements (fun (ab : Both Single Single (Lin F)) => boolOr (H := H) ab.1 ab.2) boolOrSpec :=
  ⟨boolOr_sound, boolOr_complete⟩

/-! ## `boolXor` -/

/-- Logical exclusive-or of two boolean wires. -/
def boolXorSpec : Spec F H (Both Single Single) Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 ≠ ab.2 then 1 else 0

theorem boolXor_sound :
    Sound (fun (ab : Both Single Single (Lin F)) => boolXor (H := H) ab.1 ab.2) boolXorSpec := by
  intro n env ab hpre hc
  simp [boolXorSpec, IsBool] at hpre
  simp [boolXor] at hc
  simp [boolXorSpec, boolXor]
  rcases hpre with ⟨ha0 | ha1, hb0 | hb1⟩
  · rw [ha0, hb0] at hc
    simp only [ha0, hb0, ↓reduceIte]
    linear_combination hc
  · rw [ha0, hb1] at hc
    simp only [ha0, hb1, zero_ne_one, ↓reduceIte]
    linear_combination hc
  · rw [ha1, hb0] at hc
    simp only [ha1, hb0, one_ne_zero, ↓reduceIte]
    linear_combination hc
  · rw [ha1, hb1] at hc
    simp only [ha1, hb1, ↓reduceIte]
    linear_combination hc

theorem boolXor_complete :
    Complete (fun (ab : Both Single Single (Lin F)) => boolXor (H := H) ab.1 ab.2) boolXorSpec := by
  intro n h env ab _ _ hh
  simp [boolXor] at hh ⊢
  rw [hh]
  ring

theorem boolXor_implements :
    Implements (fun (ab : Both Single Single (Lin F)) => boolXor (H := H) ab.1 ab.2) boolXorSpec :=
  ⟨boolXor_sound, boolXor_complete⟩

/-! ## `assertNotZero` -/

/-- Enforces that a wire is non-zero. Soundness assumes nothing on the input; completeness
requires the input to be non-zero. -/
def assertNotZeroSpec : Spec F H Single UnitOut where
  advice _ x := x ≠ 0
  post x _ := x ≠ 0

theorem assertNotZero_sound (label : String := "x * inv = 1") :
    Sound (fun (x : Single (Lin F)) => assertNotZero (H := H) x label) assertNotZeroSpec := by
  intro n env x _ hc
  simp [assertNotZero] at hc
  simp only [assertNotZeroSpec, evalShape_single]
  intro hx
  rw [hx, zero_mul] at hc
  exact zero_ne_one hc

theorem assertNotZero_complete (label : String := "x * inv = 1") :
    Complete (fun (x : Single (Lin F)) => assertNotZero (H := H) x label) assertNotZeroSpec := by
  intro n h env x _ ha hh
  simp [assertNotZeroSpec] at ha
  simp [assertNotZero] at hh ⊢
  rw [hh]
  exact mul_inv_cancel₀ ha

theorem assertNotZero_implements (label : String := "x * inv = 1") :
    Implements (fun (x : Single (Lin F)) => assertNotZero (H := H) x label) assertNotZeroSpec :=
  ⟨assertNotZero_sound label, assertNotZero_complete label⟩

/-! ## `isNonZeroWith` and `isNonZero` -/

/-- The output is `1` if the input is non-zero, and `0` otherwise. -/
def isNonZeroSpec : Spec F H Single Single where
  post x b := b = if x ≠ 0 then 1 else 0

theorem isNonZeroWith_sound {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Sound isZero' isZeroSpec) : Sound (isNonZeroWith isZero') isNonZeroSpec := by
  intro n env x _ hc
  simp [isNonZeroWith] at hc
  have hspec := hz n env x trivial hc
  simp [isZeroSpec] at hspec
  simp [isNonZeroSpec, isNonZeroWith]
  rw [hspec]
  by_cases hx : x.eval env = 0 <;> simp [hx]

theorem isNonZeroWith_complete {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Complete isZero' isZeroSpec) : Complete (isNonZeroWith isZero') isNonZeroSpec := by
  intro n h env x _ _ hh
  simp [isNonZeroWith] at hh ⊢
  exact hz n h env x trivial trivial hh

theorem isNonZeroWith_implements {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) : Implements (isNonZeroWith isZero') isNonZeroSpec :=
  ⟨isNonZeroWith_sound hz.sound, isNonZeroWith_complete hz.complete⟩

theorem isNonZero_implements : Implements (isNonZero (F := F) (H := H)) isNonZeroSpec :=
  isNonZeroWith_implements isZero_implements

/-! ## `condSwap` -/

/-- Under a boolean selector `cond`, swaps `(a, b)` to `(b, a)` when `cond = 1` and keeps `(a, b)`
when `cond = 0`. -/
def condSwapSpec : Spec F H (Both Single (Both Single Single)) (Both Single Single) where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then (cab.2.2, cab.2.1) else (cab.2.1, cab.2.2)

theorem condSwap_sound :
    Sound (Out := Both Single Single)
      (fun (cab : Both Single (Both Single Single) (Lin F)) =>
        condSwap (H := H) cab.1 cab.2.1 cab.2.2) condSwapSpec := by
  intro n env cab hpre hc
  simp [condSwapSpec, IsBool] at hpre
  simp [condSwap] at hc
  simp [condSwapSpec, condSwap, evalShape, Shape.map]
  rcases hpre with h0 | h1
  · rw [h0, zero_mul] at hc
    simp only [h0, zero_ne_one, ↓reduceIte, Prod.mk.injEq]
    constructor <;> (rw [← hc]; ring)
  · rw [h1, one_mul] at hc
    simp only [h1, ↓reduceIte, Prod.mk.injEq]
    constructor <;> (rw [← hc]; ring)

theorem condSwap_complete :
    Complete (Out := Both Single Single)
      (fun (cab : Both Single (Both Single Single) (Lin F)) =>
        condSwap (H := H) cab.1 cab.2.1 cab.2.2) condSwapSpec := by
  intro n h env cab _ _ hh
  simp [condSwap] at hh ⊢
  rw [hh]

theorem condSwap_implements :
    Implements (Out := Both Single Single)
      (fun (cab : Both Single (Both Single Single) (Lin F)) =>
        condSwap (H := H) cab.1 cab.2.1 cab.2.2) condSwapSpec :=
  ⟨condSwap_sound, condSwap_complete⟩

end Lurk
