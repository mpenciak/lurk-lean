module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Gadgets.Bool

/-!
# Witness causality and `Verified` bundles for boolean gadgets (`Lurk/Gadgets/Bool.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
`boolNot`, `boolAnd`, `boolOr`, `boolXor`, `assertNotZero`, `assertNotEqual`, `divUnchecked`,
`divChecked`, `isNonZeroWith`, `isNonZero`, and `condSwap`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

theorem boolNot_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) boolNot := by
  intro n b hb
  simp only [boolNot, allWires_single] at hb ⊢
  simpa using hb

theorem boolAnd_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolAnd ab.1 ab.2) := by
  intro n ab hab
  simpa [boolAnd, opsCausal_scope, output_scope, size_scope] using mul_causal n ab hab

theorem boolOr_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolOr ab.1 ab.2) := by
  intro n ab hab
  simp only [boolOr, allWires_both, allWires_single] at hab ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₂_map (fun _ a b => a + b - a * b) hab.1 hab.2
  · simp

theorem boolXor_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolXor ab.1 ab.2) := by
  intro n ab hab
  simp only [boolXor, allWires_both, allWires_single] at hab ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₂_map (fun _ a b => a + b - ((2 : Nat) : F) * a * b) hab.1 hab.2
  · simp

theorem assertNotZero_causal (label : String := "x * inv = 1") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := UnitShape)
      (fun x => assertNotZero x label) := by
  intro n x hx
  simp only [assertNotZero, allWires_single, allWires_const] at hx ⊢
  refine ⟨?_, trivial⟩
  simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
    opsCausal_enforce_circuit, and_true]
  exact GenCausal.of_lin_map (fun _ v => v⁻¹) hx

theorem assertNotEqual_causal (label : String := "(x - y) * inv = 1") :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := UnitShape)
      (fun xy => assertNotEqual xy.1 xy.2 label) := by
  intro n xy hxy
  simp only [assertNotEqual, allWires_both, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hxy ⊢
  exact assertNotZero_causal label n (xy.1 - xy.2) ⟨hxy.1, hxy.2⟩

theorem divUnchecked_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => divUnchecked xy.1 xy.2) := by
  intro n xy hxy
  simp only [divUnchecked, allWires_both, allWires_single] at hxy ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₂_map (fun _ x y => x * y⁻¹) hxy.1 hxy.2
  · simp

theorem divChecked_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => divChecked xy.1 xy.2) := by
  intro n xy hxy
  simp only [divChecked, allWires_both, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hxy ⊢
  have hnz := assertNotZero_causal (F := F) (H := H) "divisor is non-zero" n xy.2 hxy.2
  refine causal_seq (Q := fun m (r : Lin F) => r.auxBelow m) hnz.1 fun m hm => ?_
  exact divUnchecked_causal m (xy.1, xy.2) ⟨hxy.1.mono hm, hxy.2.mono hm⟩

theorem isNonZeroWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := Single) (Out := Single) (isNonZeroWith isZero') := by
  intro n x hx
  simp only [isNonZeroWith, allWires_single] at hx ⊢
  have ⟨ho, hbound⟩ := hz n x hx
  refine ⟨?_, ?_⟩
  · simp [ho]
  · simpa [output_scope, size_scope, Circuit.output_bind, Circuit.size_bind] using hbound

theorem isNonZero_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) isNonZero :=
  isNonZeroWith_causal isZero_causal

theorem condSwap_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Pair)
      (fun x => condSwap x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [condSwap, allWires_both, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₃_map (fun _ c a b => c * (b - a)) hx.1 hx.2.1 hx.2.2
  · simp only [output_scope, size_scope, Circuit.output_bind, Circuit.size_bind,
      output_alloc, size_alloc, size_enforce, Circuit.output_pure, Circuit.size_pure,
      Nat.add_zero, Lin.auxBelow_add, Lin.auxBelow_sub, Lin.auxBelow_var_aux]
    exact ⟨⟨hx.2.1.mono (by omega), by omega⟩, ⟨hx.2.2.mono (by omega), by omega⟩⟩

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem boolNot_verified :
    (boolNotSpec (F := F) (H := H)).Verified (boolNot (F := F) (H := H)) :=
  ⟨boolNot_implements, boolNot_causal⟩

theorem boolAnd_verified :
    (boolAndSpec (F := F) (H := H)).Verified (fun ab => boolAnd (H := H) ab.1 ab.2) :=
  ⟨boolAnd_implements, boolAnd_causal⟩

theorem boolOr_verified :
    (boolOrSpec (F := F) (H := H)).Verified (fun ab => boolOr (H := H) ab.1 ab.2) :=
  ⟨boolOr_implements, boolOr_causal⟩

theorem boolXor_verified :
    (boolXorSpec (F := F) (H := H)).Verified (fun ab => boolXor (H := H) ab.1 ab.2) :=
  ⟨boolXor_implements, boolXor_causal⟩

theorem assertNotZero_verified (label : String := "x * inv = 1") :
    (assertNotZeroSpec (F := F) (H := H)).Verified (fun x => assertNotZero (H := H) x label) :=
  ⟨assertNotZero_implements label, assertNotZero_causal label⟩

theorem assertNotEqual_verified (label : String := "(x - y) * inv = 1") :
    (assertNotEqualSpec (F := F) (H := H)).Verified
      (fun xy => assertNotEqual (H := H) xy.1 xy.2 label) :=
  ⟨assertNotEqual_implements label, assertNotEqual_causal label⟩

theorem divUnchecked_verified :
    (divUncheckedSpec (F := F) (H := H)).Verified
      (fun xy => divUnchecked (H := H) xy.1 xy.2) :=
  ⟨divUnchecked_implements, divUnchecked_causal⟩

theorem divChecked_verified :
    (divCheckedSpec (F := F) (H := H)).Verified (fun xy => divChecked (H := H) xy.1 xy.2) :=
  ⟨divChecked_implements, divChecked_causal⟩

theorem isNonZeroWith_verified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).Verified isZero') :
    (isNonZeroSpec (F := F) (H := H)).Verified (isNonZeroWith isZero') :=
  ⟨isNonZeroWith_implements hz.implements, isNonZeroWith_causal hz.causal⟩

theorem isNonZero_verified :
    (isNonZeroSpec (F := F) (H := H)).Verified (isNonZero (F := F) (H := H)) :=
  ⟨isNonZero_implements, isNonZero_causal⟩

theorem condSwap_verified :
    (condSwapSpec (F := F) (H := H)).Verified
      (fun cab => condSwap (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨condSwap_implements, condSwap_causal⟩

end Verified

end Lurk
