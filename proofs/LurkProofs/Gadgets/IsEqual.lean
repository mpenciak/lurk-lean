module

public import LurkProofs.Gadgets.IsZero

/-!
# `isEqualWith` and `isEqual`: single-pass 4-mode compositional verification

Proves `isEqualWith` against `isZeroSpec` alone (without unfolding the zero test), demonstrating
refinement (D12), and specializes to `isEqual` with an automatic `@[spec]` triple.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

section PrimeFieldCausality

variable {F H : Type}

theorem isEqualWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := Pair) (Out := Single) (isEqualWith isZero') := by
  intro n xy hxy
  simp only [isEqualWith, allWires_both, allWires_single] at hxy ⊢
  simpa [opsCausal_scope, output_scope, size_scope] using hz n (xy.1 - xy.2) ⟨hxy.1, hxy.2⟩

theorem isEqual_causal [PrimeField F] :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => isEqual xy.1 xy.2) :=
  isEqualWith_causal isZero_causal

end PrimeFieldCausality

variable {F H : Type} [FieldModel F]

/-- The output is one if the two inputs are equal, and zero otherwise. -/
def isEqualSpec : Spec F H (Both Single Single) Single where
  post xy b := b = if xy.1 = xy.2 then 1 else 0

theorem isEqualWith_relocVerified_core {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (isEqualSpec (F := F) (H := H)).RelocVerified (isEqualWith isZero') := by
  have hspec := hz.spec
  apply cwp_to_relocVerified
  intro xy
  unfold isZeroSpec at hspec
  unfold isEqualWith isEqualSpec
  circuit_verify [hspec]

theorem isEqualWith_sound {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Sound isZero' isZeroSpec) : Sound (isEqualWith isZero') isEqualSpec := by
  intro n env xy _ hc
  simp only [isEqualWith, ops_scope, constraintsHold_enter, constraintsHold_append,
    constraintsHold_exit, constraintsHold_nil, and_true] at hc
  have hspec := hz n env (xy.1 - xy.2) trivial hc
  simp only [isZeroSpec, evalShape_single, Lin.eval_sub] at hspec
  simp only [isEqualSpec, evalShape_both, evalShape_single, isEqualWith, output_scope]
  grind

theorem isEqualWith_complete {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Complete isZero' isZeroSpec) : Complete (isEqualWith isZero') isEqualSpec := by
  intro n h env xy _ _ hh
  simp only [isEqualWith, ops_scope, honest_enter, honest_append, honest_exit, honest_nil,
    constraintsHold_enter, constraintsHold_append, constraintsHold_exit, constraintsHold_nil,
    and_true] at hh ⊢
  exact hz n h env (xy.1 - xy.2) trivial trivial hh

theorem isEqualWith_implements {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : Implements isZero' isZeroSpec) : Implements (isEqualWith isZero') isEqualSpec :=
  ⟨isEqualWith_sound hz.sound, isEqualWith_complete hz.complete⟩

theorem isEqual_relocVerified :
    (isEqualSpec (F := F) (H := H)).RelocVerified (fun xy => isEqual (H := H) xy.1 xy.2) :=
  isEqualWith_relocVerified_core isZero_relocVerified

@[spec] theorem isEqual_spec (a b : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (isEqual (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal noPub => a.wfBelow noPub n ∧ b.wfBelow noPub n) ∧
        ∀ (out : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => out.eval env = if a.eval env = b.eval env then 1 else 0
            | .causal noPub => out.wfBelow noPub m) →
          post out mode m)
      post eposts := by
  have ht := (isEqual_relocVerified (F := F) (H := H)).spec (a, b) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, hcont⟩
  | complete _ _ => exact ⟨⟨trivial, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem isEqual_verified :
    (isEqualSpec (F := F) (H := H)).Verified (fun xy => isEqual (H := H) xy.1 xy.2) :=
  isEqual_relocVerified.verified

end Lurk
