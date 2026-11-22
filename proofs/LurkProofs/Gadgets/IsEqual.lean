module

public import LurkProofs.Gadgets.IsZero

/-!
# `isEqualWith` implements its spec, for any implementation of `isZeroSpec`

This is the composition test of the verification interface (docs/decisions.md, D12). The proofs below never
unfold the zero test they are given. They use its spec only. Any gadget that implements `isZeroSpec`
can therefore be plugged in, and the result implements `isEqualSpec`.
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [FieldModel F]

/-- The output is one if the two inputs are equal, and zero otherwise. -/
def isEqualSpec : Spec F H (Both Single Single) Single where
  post xy b := b = if xy.1 = xy.2 then 1 else 0

theorem isEqualWith_sound {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Sound isZero' isZeroSpec) : Sound (isEqualWith isZero') isEqualSpec := by
  intro n env xy _ hc
  simp [isEqualWith] at hc
  have hspec := hz n env (xy.1 - xy.2) trivial hc
  simp [isZeroSpec] at hspec
  simp [isEqualSpec, isEqualWith]
  rw [hspec]
  simp [sub_eq_zero]

theorem isEqualWith_complete {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Complete isZero' isZeroSpec) : Complete (isEqualWith isZero') isEqualSpec := by
  intro n h env xy _ _ hh
  simp [isEqualWith] at hh ⊢
  exact hz n h env (xy.1 - xy.2) trivial trivial hh

theorem isEqualWith_implements {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) : Implements (isEqualWith isZero') isEqualSpec :=
  ⟨isEqualWith_sound hz.sound, isEqualWith_complete hz.complete⟩

end Lurk
