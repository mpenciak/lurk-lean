module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.IsEqual

/-!
# Example: swapping one implementation of a spec for another

`isZeroNaive` tests for zero with three constraints where `isZero` uses two. Both implement
`isZeroSpec`. Because `isEqualWith` was proved against that spec alone, the equality test built on
either one implements `isEqualSpec` with no further proof. This is refinement in the first sense of
docs/decisions.md, D12: replace a gadget by a cheaper one and keep every theorem above it.
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [FieldModel F]

/-- A zero test with a redundant constraint that the output is zero or one. Three constraints. -/
def isZeroNaive (x : Lin F) : Circuit F H (Lin F) := scope "isZeroNaive" do
  let inv ← alloc fun _ env => (x.eval env)⁻¹
  let b ← alloc fun _ env => if x.eval env = 0 then 1 else 0
  assertBool b
  enforce x inv (1 - b)
  enforce x b 0
  pure b

theorem isZeroNaive_implements : Implements (isZeroNaive (F := F) (H := H)) isZeroSpec where
  sound := by
    intro n env x _ hc
    simp [isZeroNaive, assertBool] at hc
    simp [isZeroSpec, isZeroNaive, assertBool]
    obtain ⟨_, h1, h2⟩ := hc
    by_cases hx : x.eval env = 0
    · rw [hx, zero_mul] at h1
      simp only [hx, ↓reduceIte]
      linear_combination h1
    · simp only [hx, ↓reduceIte]
      exact h2.resolve_left hx
  complete := by
    intro n h env x _ _ hh
    simp [isZeroNaive, assertBool] at hh ⊢
    obtain ⟨hinv, hb⟩ := hh
    rw [hinv, hb]
    by_cases hx : x.eval env = 0 <;> simp [hx]

/-- The equality test built on the two-constraint zero test. `isEqual x y` is by definition
`isEqualWith isZero (x, y)`. -/
theorem isEqual_implements :
    Implements (isEqualWith (isZero (F := F) (H := H))) isEqualSpec :=
  isEqualWith_implements isZero_implements

/-- The equality test built on the three-constraint zero test satisfies the same spec, by the same
theorem. -/
theorem isEqualNaive_implements :
    Implements (isEqualWith (isZeroNaive (F := F) (H := H))) isEqualSpec :=
  isEqualWith_implements isZeroNaive_implements

/-! ## Single-pass 4-mode `Std.WP` + `vcgen` + `SymM` + `grind` verification (§3, §5.1)

The proofs below demonstrate `cwp_to_relocVerified`, `vcgen` / `circuit_verify`, `lurk_sym_simp`,
`sym_lift_lets`, `RelocVerified.spec`, and `LawfulShape` / `selectShape` / `assertShapeEq`
discharging all four `CMode` branches (`.sound`, `.complete`, `.causal false`, `.causal true`)
in a single pass with zero `maxHeartbeats` overrides and only standard Lean axioms. -/

section SinglePassDemo

set_option experimental.vcgen true
open scoped Std.WP

/-- Single-pass 4-mode `RelocVerified` proof for `isZeroNaive` via `cwp_to_relocVerified`,
`vcgen`, `lurk_sym_simp`, and `grind`. -/
theorem isZeroNaive_relocVerified :
    (isZeroSpec (F := F) (H := H)).RelocVerified isZeroNaive := by
  apply cwp_to_relocVerified
  intro x
  unfold isZeroNaive isZeroSpec
  circuit_verify

/-- Compositional single-pass 4-mode proof of `isEqualWith`: lifts any `isZeroSpec.RelocVerified`
child gadget via `RelocVerified.spec` directly inside `vcgen`. -/
theorem isEqualWith_relocVerified {z : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified z) :
    (isEqualSpec (F := F) (H := H)).RelocVerified (isEqualWith z) := by
  have hspec := hz.spec
  apply cwp_to_relocVerified
  intro ab
  unfold isZeroSpec at hspec
  unfold isEqualWith isEqualSpec
  circuit_verify [hspec]

/-- Refinement instantiation: `isEqualWith isZeroNaive` inherits full 4-mode `RelocVerified`
(soundness, completeness, causality, and relocation safety) with zero extra proof. -/
theorem isEqualNaive_relocVerified :
    (isEqualSpec (F := F) (H := H)).RelocVerified (isEqualWith (isZeroNaive (F := F) (H := H))) :=
  isEqualWith_relocVerified isZeroNaive_relocVerified

/-- Projection from `RelocVerified` to standard 3-mode `Spec.Verified`. -/
theorem isEqualNaive_verified :
    (isEqualSpec (F := F) (H := H)).Verified (isEqualWith (isZeroNaive (F := F) (H := H))) :=
  isEqualNaive_relocVerified.verified

/-- Example structured-shape gadget exercising `guard`, `selectShape`, `assertShapeEq`, `mul`,
and `LawfulShape` over `Ptr`. -/
def ptrMuxChecked (c : Lin F) (a b : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) := do
  guard true "mux guard"
  let out₁ ← selectShape c a b
  let out₂ ← selectShape c a b
  assertShapeEq out₁ out₂ "mux determinism"
  let _ ← mul c out₁.tag
  pure out₁

/-- Specification for `ptrMuxChecked`. -/
def ptrMuxCheckedSpec : Spec F H (Both Single (Both Ptr Ptr)) Ptr where
  pre cab := cab.1 = 0 ∨ cab.1 = 1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

/-- Single-pass 4-mode `RelocVerified` proof for `ptrMuxChecked` exercising `LawfulShape`,
`guard_spec`, `selectShape_spec`, `assertShapeEq_spec`, `mul_spec`, and `sym_lift_lets`. -/
theorem ptrMuxChecked_relocVerified :
    (ptrMuxCheckedSpec (F := F) (H := H)).RelocVerified
      (fun cab => ptrMuxChecked cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro cab
  unfold ptrMuxChecked ptrMuxCheckedSpec
  sym_lift_lets
  circuit_verify

end SinglePassDemo

end Lurk
