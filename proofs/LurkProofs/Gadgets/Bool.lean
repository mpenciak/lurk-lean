module

public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.IsZero
public import Lurk.Gadgets.Bool

/-!
# Single-pass 4-mode verification of boolean, comparison, division, and swap gadgets

Verifies `boolNot`, `boolAnd`, `boolOr`, `boolXor`, `assertNotZero`, `assertNotEqual`,
`divUnchecked`, `divChecked`, `isNonZeroWith`, `isNonZero`, and `condSwap` from
`Lurk/Gadgets/Bool.lean` in a single `vcgen` + `grind` pass (`RelocVerified`, D85).
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

section PrimeFieldCausality

variable {F H : Type} [PrimeField F]

theorem boolAnd_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolAnd ab.1 ab.2) := fun n ab hab => by
  simpa [boolAnd, opsCausal_scope, output_scope, size_scope] using mul_causal n ab hab

end PrimeFieldCausality

variable {F H : Type} [FieldModel F]

/-! ## `boolNot` -/

/-- Logical negation of a boolean wire. -/
def boolNotSpec : Spec F H Single Single where
  pre b := IsBool b
  post b r := r = if b = 1 then 0 else 1

theorem boolNot_relocVerified :
    (boolNotSpec (F := F) (H := H)).RelocVerified (boolNot (F := F) (H := H)) := by
  apply cwp_to_relocVerified
  intro b
  unfold boolNot boolNotSpec
  circuit_verify

/-! ## `boolAnd` -/

/-- Logical conjunction of two boolean wires. -/
def boolAndSpec : Spec F H Pair Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 = 1 ∧ ab.2 = 1 then 1 else 0

theorem boolAnd_relocVerified :
    (boolAndSpec (F := F) (H := H)).RelocVerified (fun ab => boolAnd (H := H) ab.1 ab.2) := by
  apply cwp_to_relocVerified
  intro ab
  unfold boolAnd boolAndSpec
  circuit_verify

@[spec] theorem boolAnd_spec (a b : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (boolAnd (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (a.eval env) ∧ IsBool (b.eval env)
          | .causal noPub => a.wfBelow noPub n ∧ b.wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = if a.eval env = 1 ∧ b.eval env = 1 then 1 else 0
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (boolAnd_relocVerified (F := F) (H := H)).spec (a, b) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨hpre, hcont⟩
  | complete _ _ => exact ⟨⟨hpre, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem boolAnd_implements :
    (boolAndSpec (F := F) (H := H)).Implements (fun ab => boolAnd (H := H) ab.1 ab.2) :=
  boolAnd_relocVerified.implements
theorem boolAnd_sound :
    (boolAndSpec (F := F) (H := H)).Sound (fun ab => boolAnd (H := H) ab.1 ab.2) :=
  boolAnd_relocVerified.sound
/-! ## `boolOr` -/

/-- Logical disjunction of two boolean wires. -/
def boolOrSpec : Spec F H Pair Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 = 1 ∨ ab.2 = 1 then 1 else 0

theorem boolOr_relocVerified :
    (boolOrSpec (F := F) (H := H)).RelocVerified (fun ab => boolOr (H := H) ab.1 ab.2) := by
  apply cwp_to_relocVerified
  intro ab
  unfold boolOr boolOrSpec
  circuit_verify

@[spec] theorem boolOr_spec (a b : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (boolOr (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (a.eval env) ∧ IsBool (b.eval env)
          | .causal noPub => a.wfBelow noPub n ∧ b.wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = if a.eval env = 1 ∨ b.eval env = 1 then 1 else 0
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (boolOr_relocVerified (F := F) (H := H)).spec (a, b) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨hpre, hcont⟩
  | complete _ _ => exact ⟨⟨hpre, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem boolOr_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single) (fun ab => boolOr ab.1 ab.2) :=
  boolOr_relocVerified.causal

/-! ## `boolXor` -/

/-- Logical exclusive-or of two boolean wires. -/
def boolXorSpec : Spec F H Pair Single where
  pre ab := IsBool ab.1 ∧ IsBool ab.2
  post ab r := r = if ab.1 ≠ ab.2 then 1 else 0

theorem boolXor_relocVerified :
    (boolXorSpec (F := F) (H := H)).RelocVerified (fun ab => boolXor (H := H) ab.1 ab.2) := by
  apply cwp_to_relocVerified
  intro ab
  unfold boolXor boolXorSpec
  circuit_verify

/-! ## `assertNotZero` and `assertNotEqual` -/

/-- Enforces that a wire is non-zero. Soundness assumes nothing on the input; completeness
assumes the input is non-zero. -/
def assertNotZeroSpec : AssertSpec F H Single where
  prop x := x ≠ 0

theorem assertNotZero_relocVerified (label : String := "x * inv = 1") :
    (assertNotZeroSpec (F := F) (H := H)).RelocVerified
      (fun x => assertNotZero (H := H) x label) := by
  apply cwp_to_assert_relocVerified
  intro x
  unfold assertNotZero assertNotZeroSpec
  circuit_verify

/-- Enforces that two wires are unequal (`x ≠ y`). Soundness assumes nothing; completeness assumes
`x ≠ y`. -/
def assertNotEqualSpec : AssertSpec F H Pair where
  prop xy := xy.1 ≠ xy.2

theorem assertNotEqual_relocVerified (label : String := "(x - y) * inv = 1") :
    (assertNotEqualSpec (F := F) (H := H)).RelocVerified
      (fun xy => assertNotEqual (H := H) xy.1 xy.2 label) := by
  have hnz := (assertNotZero_relocVerified (F := F) (H := H) label).spec
  apply cwp_to_assert_relocVerified
  intro xy
  unfold assertNotZeroSpec at hnz
  unfold assertNotEqual assertNotEqualSpec
  circuit_verify [hnz]

/-! ## `divUnchecked` and `divChecked` -/

/-- Field division `x / y` under precondition `y ≠ 0` (no zero-check constraints emitted). -/
def divUncheckedSpec : Spec F H Pair Single where
  pre xy := xy.2 ≠ 0
  post xy q := q = xy.1 / xy.2

theorem divUnchecked_relocVerified :
    (divUncheckedSpec (F := F) (H := H)).RelocVerified
      (fun xy => divUnchecked (H := H) xy.1 xy.2) := by
  apply cwp_to_relocVerified
  intro xy
  unfold divUnchecked divUncheckedSpec
  circuit_verify

theorem divUnchecked_implements :
    (divUncheckedSpec (F := F) (H := H)).Implements (fun xy => divUnchecked (H := H) xy.1 xy.2) :=
  divUnchecked_relocVerified.implements
theorem divUnchecked_sound :
    (divUncheckedSpec (F := F) (H := H)).Sound (fun xy => divUnchecked (H := H) xy.1 xy.2) :=
  divUnchecked_relocVerified.sound
theorem divUnchecked_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => divUnchecked xy.1 xy.2) :=
  divUnchecked_relocVerified.causal

/-- Checked field division: unconditionally enforces `y ≠ 0` and outputs `x / y`.
Completeness assumes `y ≠ 0` in `advice` (excluded from `Sound`). -/
def divCheckedSpec : Spec F H Pair Single where
  advice _ xy := xy.2 ≠ 0
  post xy q := xy.2 ≠ 0 ∧ q = xy.1 / xy.2

theorem divChecked_relocVerified :
    (divCheckedSpec (F := F) (H := H)).RelocVerified
      (fun xy => divChecked (H := H) xy.1 xy.2) := by
  have hnz := (assertNotZero_relocVerified (F := F) (H := H) "divisor is non-zero").spec
  have hdiv := (divUnchecked_relocVerified (F := F) (H := H)).spec
  apply cwp_to_relocVerified
  intro xy
  unfold assertNotZeroSpec at hnz
  unfold divUncheckedSpec at hdiv
  unfold divChecked divCheckedSpec
  circuit_verify [hnz, hdiv]

/-! ## `isNonZeroWith` and `isNonZero` -/

/-- The output is `1` if the input is non-zero, and `0` otherwise. -/
def isNonZeroSpec : Spec F H Single Single where
  post x b := b = if x ≠ 0 then 1 else 0

theorem isNonZeroWith_relocVerified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified isZero') :
    (isNonZeroSpec (F := F) (H := H)).RelocVerified (isNonZeroWith isZero') := by
  have hspec := hz.spec
  apply cwp_to_relocVerified
  intro x
  unfold isZeroSpec at hspec
  unfold isNonZeroWith isNonZeroSpec
  circuit_verify [hspec]

theorem isNonZero_relocVerified :
    (isNonZeroSpec (F := F) (H := H)).RelocVerified (isNonZero (F := F) (H := H)) :=
  isNonZeroWith_relocVerified isZero_relocVerified

/-! ## `condSwap` -/

/-- Under a boolean selector `cond`, swaps `(a, b)` to `(b, a)` when `cond = 1` and keeps `(a, b)`
when `cond = 0`. -/
def condSwapSpec : Spec F H (Triple Single Single Single) Pair where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then (cab.2.2, cab.2.1) else (cab.2.1, cab.2.2)

theorem condSwap_relocVerified :
    (condSwapSpec (F := F) (H := H)).RelocVerified
      (fun cab => condSwap (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro cab
  unfold condSwap condSwapSpec
  circuit_verify

theorem condSwap_implements :
    (condSwapSpec (F := F) (H := H)).Implements
      (fun cab => condSwap (H := H) cab.1 cab.2.1 cab.2.2) :=
  condSwap_relocVerified.implements
theorem condSwap_sound :
    (condSwapSpec (F := F) (H := H)).Sound
      (fun cab => condSwap (H := H) cab.1 cab.2.1 cab.2.2) :=
  condSwap_relocVerified.sound
theorem condSwap_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Pair)
      (fun x => condSwap x.1 x.2.1 x.2.2) :=
  condSwap_relocVerified.causal

end Lurk
