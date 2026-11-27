module

public import LurkProofs.Tactics
public import Lurk.Gadgets.Basic

/-!
# Single-pass 4-mode verification of `isZero`
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

theorem isZero_causal {F H : Type} [PrimeField F] :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) isZero := by
  intro n x hx
  simp only [isZero, allWires_single] at hx ⊢
  refine ⟨?_, by simp⟩
  simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
    opsCausal_enforce_circuit, opsCausal_pure, size_alloc, and_true]
  exact ⟨GenCausal.of_lin_map (fun _ v => v⁻¹) hx,
    GenCausal.of_lin_map (fun _ v => if v = 0 then 1 else 0) (hx.mono (by omega))⟩

variable {F H : Type} [FieldModel F]

/-- The output is one if the input is zero, and zero otherwise. -/
def isZeroSpec : Spec F H Single Single where
  post x b := b = if x = 0 then 1 else 0

theorem isZero_relocVerified :
    (isZeroSpec (F := F) (H := H)).RelocVerified isZero := by
  apply cwp_to_relocVerified
  intro x
  unfold isZero isZeroSpec
  circuit_verify

@[spec] theorem isZero_spec (x : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (isZero (H := H) x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal b => x.wfBelow b n) ∧
        ∀ (out : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => out.eval env = if x.eval env = 0 then 1 else 0
            | .causal b => out.wfBelow b m) →
          post out mode m)
      post eposts := by
  have ht := (isZero_relocVerified (F := F) (H := H)).spec x post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, hcont⟩
  | complete _ _ => exact ⟨⟨trivial, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem isZero_implements : Implements (isZero (F := F) (H := H)) isZeroSpec :=
  isZero_relocVerified.implements
theorem isZero_sound : Sound (isZero (F := F) (H := H)) isZeroSpec :=
  isZero_relocVerified.sound
theorem isZero_complete : Complete (isZero (F := F) (H := H)) isZeroSpec :=
  isZero_relocVerified.complete

end Lurk
