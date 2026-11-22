module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.IsZero
public import LurkProofs.Gadgets.IsEqual

/-!
# Witness causality and `Verified` bundles for basic gadgets (`Lurk/Gadgets/Basic.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
`assertEq`, `assertBool`, `mul`, `square`, `isZero`, `isEqualWith`, `isEqual`, `select`,
`materialize`, and `materializeIfLarge`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

theorem assertEq_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := UnitShape)
      (fun xy => assertEq xy.1 xy.2 label) := by
  intro n xy _
  simp [assertEq]

theorem assertBool_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := UnitShape)
      (fun b => assertBool b label) := by
  intro n b _
  simp [assertBool]

theorem mul_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => mul xy.1 xy.2) := by
  intro n xy hxy
  simp only [mul, allWires_both, allWires_single] at hxy ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
      opsCausal_pure, and_true]
    exact GenCausal.of_lin₂_map (fun _ a b => a * b) hxy.1 hxy.2
  · simp

theorem square_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) square := by
  intro n x hx
  exact mul_causal n (x, x) ⟨hx, hx⟩

theorem isZero_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) isZero := by
  intro n x hx
  simp only [isZero, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, size_alloc, and_true]
    exact ⟨GenCausal.of_lin_map (fun _ v => v⁻¹) hx,
      GenCausal.of_lin_map (fun _ v => if v = 0 then 1 else 0) (hx.mono (by omega))⟩
  · simp

omit [PrimeField F] in
theorem isEqualWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := Pair) (Out := Single) (isEqualWith isZero') := by
  intro n xy hxy
  simp only [isEqualWith, allWires_both, allWires_single] at hxy ⊢
  simpa [opsCausal_scope, output_scope, size_scope] using hz n (xy.1 - xy.2) ⟨hxy.1, hxy.2⟩

theorem isEqual_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => isEqual xy.1 xy.2) :=
  isEqualWith_causal isZero_causal

theorem select_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Single)
      (fun x => select x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [select, allWires_both, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₃_map (fun _ c a b => if c = 0 then b else a) hx.1 hx.2.1 hx.2.2
  · simp

theorem materialize_causal (label : String := "materialize") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single)
      (fun x => materialize (F := F) (H := H) x label) := by
  intro n x hx
  simp only [materialize, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
      opsCausal_pure, and_true]
    exact GenCausal.of_lin hx
  · simp

theorem materializeIfLarge_causal (threshold : Nat) (label : String := "materialize") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single)
      (fun x => materializeIfLarge (F := F) (H := H) threshold x label) := by
  intro n x hx
  by_cases h : x.size ≤ threshold
  · simpa [materializeIfLarge, h] using hx
  · simp only [materializeIfLarge, h, ↓reduceIte]
    exact materialize_causal label n x hx

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem assertEq_verified (label : String := "") :
    (assertEqSpec (F := F) (H := H)).Verified (fun xy => assertEq (H := H) xy.1 xy.2 label) :=
  ⟨assertEq_implements label, assertEq_causal label⟩

theorem assertBool_verified (label : String := "") :
    (assertBoolSpec (F := F) (H := H)).Verified (fun b => assertBool (H := H) b label) :=
  ⟨assertBool_implements label, assertBool_causal label⟩

theorem mul_verified :
    (mulSpec (F := F) (H := H)).Verified (fun xy => mul (H := H) xy.1 xy.2) :=
  ⟨mul_implements, mul_causal⟩

theorem square_verified :
    (squareSpec (F := F) (H := H)).Verified (square (F := F) (H := H)) :=
  ⟨square_implements, square_causal⟩

theorem isZero_verified :
    (isZeroSpec (F := F) (H := H)).Verified (isZero (F := F) (H := H)) :=
  ⟨isZero_implements, isZero_causal⟩

theorem isEqualWith_verified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).Verified isZero') :
    (isEqualSpec (F := F) (H := H)).Verified (isEqualWith isZero') :=
  ⟨isEqualWith_implements hz.implements, isEqualWith_causal hz.causal⟩

theorem isEqual_verified :
    (isEqualSpec (F := F) (H := H)).Verified (fun xy => isEqual (H := H) xy.1 xy.2) :=
  ⟨⟨fun n env xy => (isEqualWith_implements (isZero_implements (F := F) (H := H))).sound n env xy,
    fun n h env xy => (isEqualWith_implements (isZero_implements (F := F) (H := H))).complete n h env xy⟩,
   isEqual_causal⟩

theorem select_verified :
    (selectSpec (F := F) (H := H)).Verified
      (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨select_implements, select_causal⟩

theorem materialize_verified (label : String := "materialize") :
    (materializeSpec (F := F) (H := H)).Verified
      (fun x : Lin F => materialize (F := F) (H := H) x label) :=
  ⟨materialize_implements label, materialize_causal label⟩

theorem materializeIfLarge_verified (threshold : Nat) (label : String := "materialize") :
    (materializeSpec (F := F) (H := H)).Verified
      (fun x : Lin F => materializeIfLarge (F := F) (H := H) threshold x label) :=
  ⟨materializeIfLarge_implements threshold label, materializeIfLarge_causal threshold label⟩

end Verified

end Lurk
