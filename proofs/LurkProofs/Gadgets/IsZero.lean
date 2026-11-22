module

public import LurkProofs.Field
public import Lurk.Circuit.Spec
public import Lurk.Gadgets.Basic

/-!
# `isZero` implements its spec
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [FieldModel F]

/-- The output is one if the input is zero, and zero otherwise. -/
def isZeroSpec : Spec F H Single Single where
  post x b := b = if x = 0 then 1 else 0

theorem isZero_sound : Sound (isZero (F := F) (H := H)) isZeroSpec := by
  intro n env x _ hc
  simp [isZero] at hc
  simp [isZeroSpec, isZero]
  obtain ⟨h1, h2⟩ := hc
  by_cases hx : x.eval env = 0
  · rw [hx, zero_mul] at h1
    simp only [hx, ↓reduceIte]
    linear_combination h1
  · simp only [hx, ↓reduceIte]
    exact h2.resolve_left hx

theorem isZero_complete : Complete (isZero (F := F) (H := H)) isZeroSpec := by
  intro n h env x _ _ hh
  simp [isZero] at hh ⊢
  obtain ⟨hinv, hb⟩ := hh
  rw [hinv, hb]
  by_cases hx : x.eval env = 0 <;> simp [hx]

theorem isZero_implements : Implements (isZero (F := F) (H := H)) isZeroSpec :=
  ⟨isZero_sound, isZero_complete⟩

end Lurk
