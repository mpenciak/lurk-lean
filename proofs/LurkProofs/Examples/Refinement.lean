module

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

end Lurk
