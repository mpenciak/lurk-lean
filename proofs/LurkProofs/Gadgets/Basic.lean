module

public meta import Lean
public import LurkProofs.Tactics
public import Lurk.Gadgets.Basic

/-!
# Verification of basic gadgets

Specifies and proves single-pass 4-mode `RelocVerified` (`Sound`, `Complete`, `GadgetCausal`,
`Reloc.OpsNoPub`, and `Reloc.OpsAuxOnlyCausal`) for the foundational gadgets in
`Lurk/Gadgets/Basic.lean`: `assertEq`, `assertBool`, `mul`, `square`, `select`, `materialize`,
and `materializeIfLarge`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

/-- A field element is boolean when it is `0` or `1`. -/
@[grind =] def IsBool {F : Type} [Zero F] [One F] (x : F) : Prop :=
  x = 0 ∨ x = 1

theorem IsBool.zero {F : Type} [Zero F] [One F] : IsBool (0 : F) := Or.inl rfl
theorem IsBool.one {F : Type} [Zero F] [One F] : IsBool (1 : F) := Or.inr rfl

theorem IsBool.ite {F : Type} [Zero F] [One F] (P : Prop) [Decidable P] :
    IsBool (if P then (1 : F) else 0) := by
  split_ifs <;> simp [IsBool]

/-! ## `Lin.compact` / `Lin.compactIfLarge` structural preservation (`noPub`, `wfBelow`) -/

private theorem lin_noPub_iff_varPred {F : Type} (l : Lin F) :
    l.noPub ↔ l.varPred (fun v => match v with | .pub _ => False | .aux _ => True) := by
  induction l with
  | var v => cases v <;> rfl
  | const _ => rfl
  | add a b iha ihb => exact and_congr iha ihb
  | sub a b iha ihb => exact and_congr iha ihb
  | neg a iha => exact iha
  | scale _ a iha => exact iha

@[grind ←] theorem Lin.noPub_compact {F : Type} [PrimeField F] {l : Lin F} (hl : l.noPub) :
    l.compact.noPub :=
  (lin_noPub_iff_varPred l.compact).mpr
    (Lin.varPred_compact _ ((lin_noPub_iff_varPred l).mp hl))

@[grind ←] theorem Lin.noPub_compactIfLarge {F : Type} [PrimeField F] (threshold : Nat)
    {l : Lin F} (hl : l.noPub) : (l.compactIfLarge threshold).noPub := by
  unfold Lin.compactIfLarge
  split_ifs
  · exact hl
  · exact Lin.noPub_compact hl

@[grind ←] theorem Lin.wfBelow_compact {F : Type} [PrimeField F] {noPub : Bool} {k : Nat}
    {l : Lin F} (hl : l.wfBelow noPub k) : l.compact.wfBelow noPub k := by
  cases noPub with
  | false => exact ⟨trivial, Lin.auxBelow_compact k hl.2⟩
  | true => exact ⟨Lin.noPub_compact hl.1, Lin.auxBelow_compact k hl.2⟩

@[grind ←] theorem Lin.wfBelow_compactIfLarge {F : Type} [PrimeField F] {noPub : Bool}
    (k threshold : Nat) {l : Lin F} (hl : l.wfBelow noPub k) :
    (l.compactIfLarge threshold).wfBelow noPub k := by
  cases noPub with
  | false => exact ⟨trivial, Lin.auxBelow_compactIfLarge k threshold hl.2⟩
  | true => exact ⟨Lin.noPub_compactIfLarge threshold hl.1, Lin.auxBelow_compactIfLarge k threshold hl.2⟩

/-! ## Fast causal `Lin.wfBelow` discharge for multi-step circuits -/

/-- Recursively destructure all conjunction (`And`) hypotheses in the local context (including
inaccessible hypotheses introduced by `vcgen`/`split_cmode`). -/
syntax (name := splitAndHypsTactic) "split_and_hyps" : tactic

meta section
open Lean Meta Elab Tactic in
@[tactic splitAndHypsTactic]
def elabSplitAndHypsTactic : Tactic := fun _ => do
  let mut progress := true
  while progress do
    progress := false
    let mvarId ← getMainGoal
    let found? ← mvarId.withContext do
      let lctx ← getLCtx
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if ty.isAppOfArity ``And 2 then
          return some decl.fvarId
      return none
    if let some fvarId := found? then
      let subgoals ← mvarId.cases fvarId
      replaceMainGoal (subgoals.toList.map (·.mvarId))
      progress := true
end

/-- Discharge conjunctions of `Lin.wfBelow` goals over arbitrary-length chains of `≤` wire bounds
without hitting `grind`'s term-generation depth limit. -/
macro "solve_wfBelow" : tactic => `(tactic| (
  try simp only [Lin.wfBelow_add, Lin.wfBelow_sub, Lin.wfBelow_neg, Lin.wfBelow_scale,
    Lin.wfBelow_const, Lin.wfBelow_one, Lin.wfBelow_zero, Lin.wfBelow_natCast,
    true_and, and_true]
  split_and_hyps
  repeat' first
    | exact trivial
    | (apply Lin.wfBelow.mono <;> first | assumption | omega)
    | apply Lin.wfBelow_compact
    | apply Lin.wfBelow_compactIfLarge
    | apply And.intro
  done))

/-! ## `[PrimeField F]` causality projections (for downstream `[PrimeField F]` callers) -/

section PrimeFieldCausality

variable {F H : Type} [PrimeField F]

theorem assertEq_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := UnitShape)
      (fun xy => assertEq xy.1 xy.2 label) := by
  intro n _ _; simp [assertEq]

theorem mul_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => mul xy.1 xy.2) := by
  intro n xy hxy
  simp only [mul, allWires_both, allWires_single] at hxy ⊢
  exact ⟨by simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
      opsCausal_pure, and_true]; exact GenCausal.of_lin₂_map (fun _ a b => a * b) hxy.1 hxy.2,
    by simp⟩

theorem square_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) square :=
  fun n x hx => mul_causal n (x, x) ⟨hx, hx⟩

theorem select_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Single)
      (fun x => select x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [select, allWires_both, allWires_single] at hx ⊢
  exact ⟨by simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]; exact GenCausal.of_lin₃_map (fun _ c a b => if c = 0 then b else a) hx.1 hx.2.1 hx.2.2,
    by simp⟩

theorem materialize_causal (label : String := "materialize") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single)
      (fun x => materialize (F := F) (H := H) x label) := by
  intro n x hx
  simp only [materialize, allWires_single] at hx ⊢
  exact ⟨by simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
      opsCausal_pure, and_true]; exact GenCausal.of_lin hx, by simp⟩

end PrimeFieldCausality

section FieldModelGadgets

variable {F H : Type} [FieldModel F]

/-! ## `assertEq` -/

/-- Enforces equality of two wires. Soundness assumes nothing on the inputs; completeness assumes
the two inputs are equal. -/
def assertEqSpec : AssertSpec F H Pair where
  prop xy := xy.1 = xy.2

theorem assertEq_relocVerified (label : String := "") :
    (assertEqSpec (F := F) (H := H)).RelocVerified (fun xy => assertEq (H := H) xy.1 xy.2 label) := by
  apply cwp_to_assert_relocVerified; intro xy; unfold assertEqSpec; circuit_verify

theorem assertEq_sound (label : String := "") :
    (assertEqSpec (F := F) (H := H)).Sound (fun xy => assertEq (H := H) xy.1 xy.2 label) :=
  (assertEq_relocVerified label).sound

theorem assertEq_complete (label : String := "") :
    (assertEqSpec (F := F) (H := H)).Complete (fun xy => assertEq (H := H) xy.1 xy.2 label) :=
  (assertEq_relocVerified label).complete

/-! ## `assertBool` -/

/-- Enforces that a wire is `0` or `1`. Soundness assumes nothing on the input; completeness
assumes the input is boolean. -/
def assertBoolSpec : AssertSpec F H Single where
  prop b := IsBool b

theorem assertBool_relocVerified (label : String := "") :
    (assertBoolSpec (F := F) (H := H)).RelocVerified (fun b => assertBool (H := H) b label) := by
  apply cwp_to_assert_relocVerified; intro b; unfold assertBoolSpec; circuit_verify

theorem assertBool_sound (label : String := "") :
    (assertBoolSpec (F := F) (H := H)).Sound (fun b => assertBool (H := H) b label) :=
  (assertBool_relocVerified label).sound

theorem assertBool_complete (label : String := "") :
    (assertBoolSpec (F := F) (H := H)).Complete (fun b => assertBool (H := H) b label) :=
  (assertBool_relocVerified label).complete

/-! ## `mul` -/

/-- The output is the product of the two inputs. -/
def mulSpec : Spec F H Pair Single where
  post xy z := z = xy.1 * xy.2

theorem mul_relocVerified :
    (mulSpec (F := F) (H := H)).RelocVerified (fun xy => mul (H := H) xy.1 xy.2) := by
  apply cwp_to_relocVerified; intro xy; unfold mulSpec; circuit_verify

theorem mul_verified : (mulSpec (F := F) (H := H)).Verified (fun xy => mul (H := H) xy.1 xy.2) :=
  mul_relocVerified.verified
theorem mul_implements : (mulSpec (F := F) (H := H)).Implements (fun xy => mul (H := H) xy.1 xy.2) :=
  mul_relocVerified.implements
theorem mul_sound : (mulSpec (F := F) (H := H)).Sound (fun xy => mul (H := H) xy.1 xy.2) :=
  mul_relocVerified.sound
theorem mul_complete : (mulSpec (F := F) (H := H)).Complete (fun xy => mul (H := H) xy.1 xy.2) :=
  mul_relocVerified.complete

/-! ## `square` -/

/-- The output is the square of the input. -/
def squareSpec : Spec F H Single Single where
  post x z := z = x * x

theorem square_relocVerified :
    (squareSpec (F := F) (H := H)).RelocVerified (square (F := F) (H := H)) := by
  apply cwp_to_relocVerified; intro x; unfold squareSpec; circuit_verify

theorem square_sound : (squareSpec (F := F) (H := H)).Sound (square (F := F) (H := H)) :=
  square_relocVerified.sound
theorem square_complete : (squareSpec (F := F) (H := H)).Complete (square (F := F) (H := H)) :=
  square_relocVerified.complete

/-! ## `select` -/

/-- Under a boolean selector `cond`, the output is `a` if `cond = 1` and `b` if `cond = 0`. -/
def selectSpec : Spec F H (Triple Single Single Single) Single where
  pre cab := IsBool cab.1
  post cab r := r = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem select_relocVerified :
    (selectSpec (F := F) (H := H)).RelocVerified
      (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified; intro cab; unfold selectSpec; circuit_verify

theorem select_implements :
    (selectSpec (F := F) (H := H)).Implements (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) :=
  select_relocVerified.implements
theorem select_sound :
    (selectSpec (F := F) (H := H)).Sound (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) :=
  select_relocVerified.sound
theorem select_complete :
    (selectSpec (F := F) (H := H)).Complete (fun cab => select (H := H) cab.1 cab.2.1 cab.2.2) :=
  select_relocVerified.complete

/-! ## `materialize` and `materializeIfLarge` -/

/-- Specification for `materialize`: output wire evaluates to the same field value as `x`. -/
def materializeSpec : Spec F H Single Single where
  post x y := y = x

theorem materialize_relocVerified (label : String := "materialize") :
    (materializeSpec (F := F) (H := H)).RelocVerified
      (fun x : Lin F => materialize (F := F) (H := H) x label) := by
  apply cwp_to_relocVerified; intro x; unfold materializeSpec; circuit_verify

theorem materialize_implements (label : String := "materialize") :
    Implements (fun x : Lin F => materialize (F := F) (H := H) x label) materializeSpec :=
  (materialize_relocVerified label).implements
theorem materialize_sound (label : String := "materialize") :
    Sound (fun x : Lin F => materialize (F := F) (H := H) x label) materializeSpec :=
  (materialize_relocVerified label).sound

theorem materializeIfLarge_relocVerified (threshold : Nat) (label : String := "materialize") :
    (materializeSpec (F := F) (H := H)).RelocVerified
      (fun x : Lin F => materializeIfLarge (F := F) (H := H) threshold x label) := by
  apply cwp_to_relocVerified; intro x; unfold materializeSpec; circuit_verify

end FieldModelGadgets

end Lurk
