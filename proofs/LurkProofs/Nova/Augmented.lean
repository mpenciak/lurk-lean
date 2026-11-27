module

public import LurkProofs.PastaField
public import LurkProofs.PublicInput
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.IsZero
public import LurkProofs.Gadgets.NovaFold
public import LurkProofs.Gadgets.NovaAugmented
public import LurkProofs.Nova.StepContract
public import Lurk.Nova.Augmented

/-!
# Formal Verification of Nova's Primary and Secondary Augmented Step Circuits (AUD-23(a), AUD-31, D85)

Formally verifies both mutually recursive Nova IVC augmented step circuits in
`Lurk/Nova/Augmented.lean` (`secondaryAugmentedBody` over `PallasFp` and `primaryAugmentedBody`
over `VestaFp`) in a single `Std.WP` + `vcgen` pass per circuit (with zero `sorry`, zero
`Causality/*` imports, and standard Lean axioms only):

1. **Concrete Pasta parameter instantiations (AUD-31)**: machine-checks all numeric side conditions
   at `(w, cw, k, fullBits, challBits, hashBits) = (64, 66, 4, 255, 128, 250)` on both `VestaFp`
   (`m = Pasta.p`, `pLimbsVesta`) and `PallasFp` (`m = Pasta.q`, `qLimbsPallas`), instantiating
   `cycleNovaNIFSVerifyCheckedCompact_relocVerified`, `ivcStateHashCompact_relocVerified`, and
   `assertNativeMatchesLimbs_relocVerified`.
2. **Single-pass witness-allocation specs**: 4-mode `Std.WP.Triple` rules for `allocVec`,
   `allocLimbs`, `allocCurvePoint`, `allocCycleRelaxed`, and `allocCycleR1CS`.
3. **Secondary augmented step circuit (`secondaryAugmentedBody`)**: defines `secondaryAugmentedSpec`
   (`AssertSpec PallasFp SecondaryAdvice (Vec 2)`), proves `secondaryAugmentedBody_relocVerified` in
   one `vcgen` pass, and derives `secondaryAugmentedBody_{sound,complete,causal,verified}` plus
   end-to-end `compileSecondaryAugmented_{sound,sound_raw,complete}`.
4. **Primary augmented step circuit (`primaryAugmentedBody step`)**: parameterized by any
   `LawfulStepCircuit step stepSpec` (`StepContract.lean`), proves one unified `Std.WP.Triple` via
   `vcgen` covering soundness, both `primaryAugmentedAdvice` and `exactPrimaryAdvice` (`D78`)
   completeness, and causality, deriving `primaryAugmentedBody_{sound,complete,complete_exact,causal,verified}`
   and end-to-end `compilePrimaryAugmented{,Pure}_{sound,sound_raw,complete,complete_exact}`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk
open scoped Std.WP

/-! ## Concrete Pasta Cycle Parameter Instantiations (AUD-31) -/

section PastaParams

/-- `2 ^ 64 ≤ FieldModel.modulus VestaFp = Pasta.q`. -/
theorem vesta_two_pow_64_le : 2 ^ 64 ≤ FieldModel.modulus VestaFp := by
  change 2 ^ 64 ≤ Pasta.q; decide

/-- `2 ^ 65 ≤ FieldModel.modulus VestaFp = Pasta.q`. -/
theorem vesta_two_pow_65_le : 2 ^ (64 + 1) ≤ FieldModel.modulus VestaFp := by
  change 2 ^ 65 ≤ Pasta.q; decide

/-- `2 ^ (64 + 66) ≤ FieldModel.modulus VestaFp = Pasta.q`. -/
theorem vesta_two_pow_130_le : 2 ^ (64 + 66) ≤ FieldModel.modulus VestaFp := by
  change 2 ^ 130 ≤ Pasta.q; decide

/-- `2 ^ 250 ≤ FieldModel.modulus VestaFp = Pasta.q`. -/
theorem vesta_two_pow_250_le : 2 ^ novaHashBits ≤ FieldModel.modulus VestaFp := by
  change 2 ^ 250 ≤ Pasta.q; decide

/-- `FieldModel.modulus VestaFp ≤ 2 ^ 255`. -/
theorem vesta_modulus_le_two_pow_255 : FieldModel.modulus VestaFp ≤ 2 ^ 255 := by
  change Pasta.q ≤ 2 ^ 255; decide

/-- `Pasta.p < FieldModel.modulus VestaFp = Pasta.q` (enables injective forwarding of Secondary
outputs `u2.x[1] < Pasta.p` into `VestaFp`). -/
theorem pasta_p_lt_vesta_modulus : Pasta.p < FieldModel.modulus VestaFp := by
  change Pasta.p < Pasta.q; decide

/-- `pLimbsVesta` has `64`-bounded limbs in `VestaFp`. -/
theorem limbsBounded_pLimbsVesta : limbsBounded 64 pLimbsVesta :=
  limbsBounded_natToLimbs vesta_two_pow_64_le Pasta.p

/-- `pLimbsVesta` decodes to `Pasta.p`. -/
@[simp] theorem limbsToNat_pLimbsVesta : limbsToNat 64 pLimbsVesta = Pasta.p :=
  limbsToNat_natToLimbs vesta_two_pow_64_le (by decide : Pasta.p < (2 ^ 64) ^ 4)

/-- `0 < limbsToNat 64 pLimbsVesta`. -/
theorem limbsToNat_pLimbsVesta_pos : 0 < limbsToNat 64 pLimbsVesta := by
  rw [limbsToNat_pLimbsVesta]; decide

/-- `2 ^ 128 ≤ limbsToNat 64 pLimbsVesta`. -/
theorem two_pow_128_le_pLimbsVesta : 2 ^ 128 ≤ limbsToNat 64 pLimbsVesta := by
  rw [limbsToNat_pLimbsVesta]; decide

/-- Concrete `RelocVerified` instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `VestaFp`. -/
theorem vesta_cycleNovaNIFSVerifyCheckedCompact_relocVerified {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).RelocVerified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := VestaFp) (H := H) (rate := 2)
        (by omega) Vesta.poseidonT3Params Vesta.b 64 66 pLimbsVesta 255 128 (by omega)) :=
  cycleNovaNIFSVerifyCheckedCompact_relocVerified (by omega) Vesta.poseidonT3Params Vesta.b 64 66
    pLimbsVesta 255 128 (by omega)
    (by decide) (by decide) vesta_two_pow_130_le limbsBounded_pLimbsVesta
    limbsToNat_pLimbsVesta_pos vesta_two_pow_65_le vesta_modulus_le_two_pow_255
    (by decide) two_pow_128_le_pLimbsVesta

/-- Concrete verified instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `VestaFp` with
production Pasta parameters `(rate = 2, w = 64, cw = 66, k = 4, m = Pasta.p, fullBits = 255,
challBits = 128)` (AUD-31). -/
theorem vesta_cycleNovaNIFSVerifyCheckedCompact_verified {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).Verified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := VestaFp) (H := H) (rate := 2)
        (by omega) Vesta.poseidonT3Params Vesta.b 64 66 pLimbsVesta 255 128 (by omega)) :=
  vesta_cycleNovaNIFSVerifyCheckedCompact_relocVerified.verified

/-- Concrete `Implements` instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `VestaFp`
(AUD-31). -/
theorem vesta_cycleNovaNIFSVerifyCheckedCompact_implements {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).Implements
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := VestaFp) (H := H) (rate := 2)
        (by omega) Vesta.poseidonT3Params Vesta.b 64 66 pLimbsVesta 255 128 (by omega)) :=
  vesta_cycleNovaNIFSVerifyCheckedCompact_relocVerified.implements

/-- Concrete `RelocVerified` instantiation of `ivcStateHashCompact` on `VestaFp`. -/
theorem vesta_ivcStateHashCompact_relocVerified {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := VestaFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) 64
        novaHashBits).RelocVerified
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := VestaFp) (H := H)
        (rate := 2) (by omega) Vesta.poseidonT3Params) :=
  ivcStateHashCompact_relocVerified (by omega) Vesta.poseidonT3Params
    vesta_modulus_le_two_pow_255 vesta_two_pow_250_le

/-- Concrete verified instantiation of `ivcStateHashCompact` on `VestaFp` (AUD-31). -/
theorem vesta_ivcStateHashCompact_verified {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := VestaFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) 64
        novaHashBits).Verified
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := VestaFp) (H := H)
        (rate := 2) (by omega) Vesta.poseidonT3Params) :=
  vesta_ivcStateHashCompact_relocVerified.verified

/-- Concrete `Implements` instantiation of `ivcStateHashCompact` on `VestaFp` (AUD-31). -/
theorem vesta_ivcStateHashCompact_implements {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := VestaFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) 64
        novaHashBits).Implements
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := VestaFp) (H := H)
        (rate := 2) (by omega) Vesta.poseidonT3Params) :=
  vesta_ivcStateHashCompact_relocVerified.implements

/-- `2 ^ 64 ≤ FieldModel.modulus PallasFp = Pasta.p`. -/
theorem pallas_two_pow_64_le : 2 ^ 64 ≤ FieldModel.modulus PallasFp := by
  change 2 ^ 64 ≤ Pasta.p; decide

/-- `2 ^ 65 ≤ FieldModel.modulus PallasFp = Pasta.p`. -/
theorem pallas_two_pow_65_le : 2 ^ (64 + 1) ≤ FieldModel.modulus PallasFp := by
  change 2 ^ 65 ≤ Pasta.p; decide

/-- `2 ^ (64 + 66) ≤ FieldModel.modulus PallasFp = Pasta.p`. -/
theorem pallas_two_pow_130_le : 2 ^ (64 + 66) ≤ FieldModel.modulus PallasFp := by
  change 2 ^ 130 ≤ Pasta.p; decide

/-- `2 ^ 250 ≤ FieldModel.modulus PallasFp = Pasta.p`. -/
theorem pallas_two_pow_250_le : 2 ^ novaHashBits ≤ FieldModel.modulus PallasFp := by
  change 2 ^ 250 ≤ Pasta.p; decide

/-- `FieldModel.modulus PallasFp ≤ 2 ^ 255`. -/
theorem pallas_modulus_le_two_pow_255 : FieldModel.modulus PallasFp ≤ 2 ^ 255 := by
  change Pasta.p ≤ 2 ^ 255; decide

/-- `qLimbsPallas` has `64`-bounded limbs in `PallasFp`. -/
theorem limbsBounded_qLimbsPallas : limbsBounded 64 qLimbsPallas :=
  limbsBounded_natToLimbs pallas_two_pow_64_le Pasta.q

/-- `qLimbsPallas` decodes to `Pasta.q`. -/
@[simp] theorem limbsToNat_qLimbsPallas : limbsToNat 64 qLimbsPallas = Pasta.q :=
  limbsToNat_natToLimbs pallas_two_pow_64_le (by decide : Pasta.q < (2 ^ 64) ^ 4)

/-- `0 < limbsToNat 64 qLimbsPallas`. -/
theorem limbsToNat_qLimbsPallas_pos : 0 < limbsToNat 64 qLimbsPallas := by
  rw [limbsToNat_qLimbsPallas]; decide

/-- `2 ^ 128 ≤ limbsToNat 64 qLimbsPallas`. -/
theorem two_pow_128_le_qLimbsPallas : 2 ^ 128 ≤ limbsToNat 64 qLimbsPallas := by
  rw [limbsToNat_qLimbsPallas]; decide

/-- Concrete `RelocVerified` instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `PallasFp`. -/
theorem pallas_cycleNovaNIFSVerifyCheckedCompact_relocVerified {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := PallasFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Pallas.poseidonT3Params) Pallas.b 64 qLimbsPallas 128).RelocVerified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := PallasFp) (H := H) (rate := 2)
        (by omega) Pallas.poseidonT3Params Pallas.b 64 66 qLimbsPallas 255 128 (by omega)) :=
  cycleNovaNIFSVerifyCheckedCompact_relocVerified (by omega) Pallas.poseidonT3Params Pallas.b 64 66
    qLimbsPallas 255 128 (by omega)
    (by decide) (by decide) pallas_two_pow_130_le limbsBounded_qLimbsPallas
    limbsToNat_qLimbsPallas_pos pallas_two_pow_65_le pallas_modulus_le_two_pow_255
    (by decide) two_pow_128_le_qLimbsPallas

/-- Concrete verified instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `PallasFp` with
production Pasta parameters `(rate = 2, w = 64, cw = 66, k = 4, m = Pasta.q, fullBits = 255,
challBits = 128)` (AUD-31). -/
theorem pallas_cycleNovaNIFSVerifyCheckedCompact_verified {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := PallasFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Pallas.poseidonT3Params) Pallas.b 64 qLimbsPallas 128).Verified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := PallasFp) (H := H) (rate := 2)
        (by omega) Pallas.poseidonT3Params Pallas.b 64 66 qLimbsPallas 255 128 (by omega)) :=
  pallas_cycleNovaNIFSVerifyCheckedCompact_relocVerified.verified

/-- Concrete `Implements` instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `PallasFp`
(AUD-31). -/
theorem pallas_cycleNovaNIFSVerifyCheckedCompact_implements {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := PallasFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Pallas.poseidonT3Params) Pallas.b 64 qLimbsPallas 128).Implements
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := PallasFp) (H := H) (rate := 2)
        (by omega) Pallas.poseidonT3Params Pallas.b 64 66 qLimbsPallas 255 128 (by omega)) :=
  pallas_cycleNovaNIFSVerifyCheckedCompact_relocVerified.implements

/-- Concrete `RelocVerified` instantiation of `ivcStateHashCompact` on `PallasFp`. -/
theorem pallas_ivcStateHashCompact_relocVerified {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := PallasFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params) 64
        novaHashBits).RelocVerified
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := PallasFp) (H := H)
        (rate := 2) (by omega) Pallas.poseidonT3Params) :=
  ivcStateHashCompact_relocVerified (by omega) Pallas.poseidonT3Params
    pallas_modulus_le_two_pow_255 pallas_two_pow_250_le

/-- Concrete verified instantiation of `ivcStateHashCompact` on `PallasFp` (AUD-31). -/
theorem pallas_ivcStateHashCompact_verified {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := PallasFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params) 64
        novaHashBits).Verified
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := PallasFp) (H := H)
        (rate := 2) (by omega) Pallas.poseidonT3Params) :=
  pallas_ivcStateHashCompact_relocVerified.verified

/-- Concrete `Implements` instantiation of `ivcStateHashCompact` on `PallasFp` (AUD-31). -/
theorem pallas_ivcStateHashCompact_implements {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := PallasFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params) 64
        novaHashBits).Implements
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := PallasFp) (H := H)
        (rate := 2) (by omega) Pallas.poseidonT3Params) :=
  pallas_ivcStateHashCompact_relocVerified.implements

/-- Concrete `RelocVerified` instantiation of `assertNativeMatchesLimbs 64 novaHashBits` on
`PallasFp`. -/
theorem pallas_assertNativeMatchesLimbs_relocVerified {H : Type} :
    (assertNativeMatchesLimbsSpec (F := PallasFp) (H := H) (k := 4) 64 novaHashBits).RelocVerified
      (fun xl => assertNativeMatchesLimbs (H := H) 64 novaHashBits xl.1 xl.2) :=
  assertNativeMatchesLimbs_relocVerified 64 novaHashBits (by decide) pallas_two_pow_250_le
    pallas_two_pow_64_le

/-- Concrete verified instantiation of `assertNativeMatchesLimbs 64 novaHashBits` on `PallasFp`
(AUD-31). -/
theorem pallas_assertNativeMatchesLimbs_verified {H : Type} :
    (assertNativeMatchesLimbsSpec (F := PallasFp) (H := H) (k := 4) 64 novaHashBits).Verified
      (fun xl => assertNativeMatchesLimbs (H := H) 64 novaHashBits xl.1 xl.2) :=
  pallas_assertNativeMatchesLimbs_relocVerified.verified

/-- Unconditional soundness of the prover-input checks (`onCurve` on `fresh.commW`/`commT`, and
canonical `fresh.x < m`) at the start of `cycleNovaNIFSVerifyCheckedCompact`. Holds with **no**
`RunningValid` precondition on `inp.running`. -/
theorem cycleNovaNIFSVerifyCheckedCompact_proverChecks_sound
    {F H : Type} [FieldModel F] {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (n : Nat) (env : Env F) (inp : CycleNovaNIFSInput arity k (Lin F))
    (hc : ConstraintsHold env
      ((cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle inp).ops n)) :
    (onCurve b (evalShape (In := CurvePoint) env inp.fresh.commW) ∧
      onCurve b (evalShape (In := CurvePoint) env inp.commT)) ∧
    (∀ j (hj : j < arity),
      limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
      limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs) := by
  dsimp only [cycleNovaNIFSVerifyCheckedCompact, cycleNovaNIFSVerifyCheckedWith] at hc
  simp only [constraintsHold_scope, Circuit.constraintsHold_bind_eq] at hc
  obtain ⟨hc1, hc2, hc3, _⟩ := hc
  have h1 := (assertOnCurve_sound (F := F) (H := H) b).apply (n := n) (env := env)
    (x := inp.fresh.commW) trivial hc1
  have h2 := (assertOnCurve_sound (F := F) (H := H) b).apply (env := env)
    (x := inp.commT) trivial hc2
  have hcanon := (assertLimbsCanonicalFast_implements (F := F) (H := H) (k := k) (w := w)
    (mLimbs := mLimbs) hw hmBd).sound
  refine ⟨⟨h1, h2⟩, fun j hj => ?_⟩
  obtain ⟨m', hm'⟩ := Circuit.constraintsHold_forVec_get env _ inp.fresh.x
    (assertLimbsCanonicalFast w mLimbs) hc3 j hj
  exact hcanon.apply (n := m') (env := env) (x := inp.fresh.x[j]) trivial hm'

end PastaParams

/-! ## Running-Instance Validity and Default Helpers -/

section RunningAndDefaults

variable {F : Type} [FieldModel F]

/-- Running-instance validity invariant carried inductively across Nova IVC steps: both commitment
points are canonical points on `y² = x³ + b`, and all `arity` non-native public-input limb vectors
are `w`-bounded. -/
def CycleRunningValid {arity k : Nat} (b : F) (w : Nat)
    (U : CycleRelaxedR1CSInstance arity k F) : Prop :=
  onCurve b U.commW ∧ onCurve b U.commE ∧
    ∀ (j : Nat) (hj : j < arity), limbsBounded w U.x[j]

theorem cycleRunningValid_default (b : F) (w arity k : Nat) :
    CycleRunningValid b w (defaultCycleRelaxedInstance (F := F) arity k) :=
  ⟨onCurve_inf b, onCurve_inf b, limbsBounded_defaultCycleRelaxedInstance w arity k⟩

@[simp] theorem evalShape_defaultZeroLimbsLin (k : Nat) (env : Env F) :
    evalShape (In := Limbs k) env (defaultZeroLimbsLin (F := F) k) =
      defaultZeroLimbs k := by
  simp [defaultZeroLimbsLin, defaultZeroLimbs]

theorem defaultZeroLimbsLin_auxBelow (k n : Nat) :
    AllWires.all (T := Limbs k) (Lin.auxBelow n) (defaultZeroLimbsLin (F := F) k) := by
  intro i hi
  simp [defaultZeroLimbsLin]

theorem defaultZeroLimbsLin_wfBelow (b : Bool) (k n : Nat) :
    AllWires.all (T := Limbs k) (Lin.wfBelow b n) (defaultZeroLimbsLin (F := F) k) := by
  intro i hi
  simp [defaultZeroLimbsLin, Lin.wfBelow_zero]

theorem defaultCycleRelaxedInstanceLin_wfBelow (b : Bool) (arity k n : Nat) :
    AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b n)
      (defaultCycleRelaxedInstanceLin (F := F) arity k) := by
  refine ⟨⟨by simp [defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Lin.wfBelow_zero],
           by simp [defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Lin.wfBelow_zero],
           by simp [defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Lin.wfBelow_one]⟩,
          ⟨by simp [defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Lin.wfBelow_zero],
           by simp [defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Lin.wfBelow_zero],
           by simp [defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Lin.wfBelow_one]⟩,
          by simp [defaultCycleRelaxedInstanceLin, Lin.wfBelow_zero],
          fun j hj => fun i hi => by
            simp [defaultCycleRelaxedInstanceLin, Lin.wfBelow_zero]⟩

theorem limbsBounded_defaultZeroLimbs (w k : Nat) :
    limbsBounded w (defaultZeroLimbs (F := F) k) := by
  intro i hi
  simp [defaultZeroLimbs, FieldModel.primeField_toNat, Nat.two_pow_pos w]

private theorem limbsToNatAux_zero_vec (w k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      limbsToNatAux w (Vector.replicate k (0 : F)) m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by
    simp [limbsToNatAux, FieldModel.primeField_toNat,
      limbsToNatAux_zero_vec w k m (Nat.le_of_succ_le hm)]

@[simp] theorem limbsToNat_defaultZeroLimbs (w k : Nat) :
    limbsToNat w (defaultZeroLimbs (F := F) k) = 0 :=
  limbsToNatAux_zero_vec w k k (Nat.le_refl k)

private theorem limbsToField_wfBelow {F' : Type} [PrimeField F'] (w : Nat) {k : Nat}
    {b : Bool} {n : Nat} {x : Limbs k (Lin F')} (hx : AllWires.all (Lin.wfBelow b n) x) :
    (limbsToField w x).wfBelow b n := by
  unfold limbsToField
  suffices ∀ (m : Nat) (hm : m ≤ k),
      (limbsToFieldAux w x.limbs m hm).wfBelow b n from this k (Nat.le_refl k)
  intro m
  induction m with
  | zero => intro _; simp [limbsToFieldAux, Lin.wfBelow_zero]
  | succ m ih =>
      intro hm
      simp only [limbsToFieldAux]
      exact (Lin.wfBelow_add b n ..).mpr
        ⟨ih (Nat.le_of_succ_le hm), (Lin.wfBelow_scale b n ..).mpr (hx m (by omega))⟩

end RunningAndDefaults

/-! ## Single-Pass 4-Mode `@[spec]` Rules for Witness Allocation Helpers & NIFS -/

section AllocSpecs

variable {F H : Type} [PrimeField F]

/-- Single-pass 4-mode `Std.WP.Triple` for `allocVec`. -/
private theorem allocVec_spec (k : Nat) (get : H → Vector F k)
    (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocVec (F := F) (H := H) k get)
      (fun mode n =>
        ∀ (ws : Vector (Lin F) k) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env => evalShape (In := Vec k) env ws = get h
            | .causal b => AllWires.all (T := Vec k) (Lin.wfBelow b m) ws) →
          post ws mode m)
      post eposts := by
  unfold allocVec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        all_goals intro _ _ _ _; rfl
    · tactic =>
        split_cmode
        case sound =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → True → post _ _ _)
          exact h _ _ (by omega) trivial
        case complete =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          have hws := (by assumption : _ ∧ evalShape (In := Vec k) _ _ = _)
          exact h _ _ (by omega) hws.2
        case causal.false | causal.true =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          exact h _ _ (by omega) (by assumption)

/-- Single-pass 4-mode `Std.WP.Triple` for `allocLimbs`. -/
private theorem allocLimbs_spec (k : Nat) (get : H → Limbs k F)
    (post : Limbs k (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocLimbs (F := F) (H := H) k get)
      (fun mode n =>
        ∀ (x : Limbs k (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env => evalShape (In := Limbs k) env x = get h
            | .causal b => AllWires.all (T := Limbs k) (Lin.wfBelow b m) x) →
          post x mode m)
      post eposts := by
  unfold allocLimbs
  sym =>
    vcgen
    · tactic =>
        split_cmode
        all_goals intro _ _ _ _; rfl
    · tactic =>
        split_cmode
        case sound =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → True → post _ _ _)
          exact h _ _ (by omega) trivial
        case complete =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          have hws := (by assumption : _ ∧ evalShape (In := Vec k) _ _ = _)
          apply h _ _ (by omega)
          have hv := hws.2
          cases hget : get _ with
          | mk limbs =>
              rw [hget] at hv
              simpa [evalShape_limbs, evalShape_vec] using congrArg Limbs.mk hv
        case causal.false | causal.true =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          exact h _ _ (by omega) (by assumption)

/-- Single-pass 4-mode `Std.WP.Triple` for `allocCurvePoint`. -/
private theorem allocCurvePoint_spec (get : H → CurvePoint F)
    (post : CurvePoint (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocCurvePoint (F := F) (H := H) get)
      (fun mode n =>
        ∀ (p : CurvePoint (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env => evalShape (In := CurvePoint) env p = get h
            | .causal b => AllWires.all (T := CurvePoint) (Lin.wfBelow b m) p) →
          post p mode m)
      post eposts := by
  unfold allocCurvePoint
  sym =>
    vcgen
    · tactic =>
        split_cmode
        all_goals intro _ _ _ _; rfl
    · tactic =>
        split_cmode
        case sound =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → True → post _ _ _)
          exact h _ _ (by omega) trivial
        case complete =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          have hws := (by assumption : (∀ (i : Nat) (hi : i < 3), _) ∧ _)
          apply h _ _ (by omega)
          have h0 := hws.1 0 (by omega)
          have h1 := hws.1 1 (by omega)
          have h2 := hws.1 2 (by omega)
          cases hget : get _ with
          | mk x y isInf =>
              simp only [hget, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
                List.getElem_cons_succ] at h0 h1 h2
              simp [h0, h1, h2]
        case causal.false | causal.true =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          have hws := (by assumption : ∀ (i : Nat) (hi : i < 3), Lin.wfBelow _ _ _)
          exact h _ _ (by omega) ⟨hws 0 (by omega), hws 1 (by omega), hws 2 (by omega)⟩

/-- Single-pass 4-mode `Std.WP.Triple` for `Circuit.mapVec (Vector.ofFn id) (fun j => allocLimbs ...)`. -/
private theorem mapVec_allocLimbs_spec (arity k : Nat) (get : H → Vector (Limbs k F) arity)
    (post : Vector (Limbs k (Lin F)) arity → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple
      (Circuit.mapVec (Vector.ofFn id) fun j : Fin arity =>
        allocLimbs (F := F) (H := H) k fun h => (get h)[j])
      (fun mode n =>
        ∀ (xs : Vector (Limbs k (Lin F)) arity) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env => evalShape (In := VecOf (Limbs k) arity) env xs = get h
            | .causal b => AllWires.all (T := VecOf (Limbs k) arity) (Lin.wfBelow b m) xs) →
          post xs mode m)
      post eposts := by
  let Inv : Nat → List (Limbs k (Lin F)) → CMode F H → Nat → Prop :=
    fun idx acc mode cur =>
      acc.length = idx ∧
      (match mode with
        | .sound _ => True
        | .complete h env =>
            ∀ (j : Nat) (hj : j < acc.length) (hja : j < arity),
              evalShape (In := Limbs k) env acc[j] = (get h)[j]
        | .causal b =>
            ∀ (j : Nat) (hj : j < acc.length),
              AllWires.all (T := Limbs k) (Lin.wfBelow b cur) acc[j]) ∧
      ∀ (xs : Vector (Limbs k (Lin F)) arity) (m : Nat), cur ≤ m →
        (match mode with
          | .sound _ => True
          | .complete h env => evalShape (In := VecOf (Limbs k) arity) env xs = get h
          | .causal b => AllWires.all (T := VecOf (Limbs k) arity) (Lin.wfBelow b m) xs) →
        post xs mode m
  have hm := mapVec_spec (Vector.ofFn (n := arity) id)
    (fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h)[j])
    Inv post eposts
    (fun i hi acc hlen => by
      have hsub := allocLimbs_spec k (fun h => (get h)[(Vector.ofFn (n := arity) id)[i]])
        (fun y => Inv (i + 1) (acc ++ [y])) eposts
      refine Std.WP.Triple.intro fun mode n hInv => ?_
      apply hsub.le_wp mode n
      intro y m hnm hy
      refine ⟨by simp [hlen], ?_, fun xs m' hmm' hxs => hInv.2.2 xs m' (Nat.le_trans hnm hmm') hxs⟩
      cases mode with
      | sound _ => trivial
      | complete h env =>
          intro j hj hja
          by_cases hji : j < acc.length
          · have hacc := hInv.2.1 j hji hja
            simpa [List.getElem_append_left hji] using hacc
          · have hjeq : j = i := by simp at hj; omega
            subst hjeq
            have hge : acc.length ≤ j := by omega
            simpa [List.getElem_append_right hge, hlen] using hy
      | causal b =>
          intro j hj
          by_cases hji : j < acc.length
          · have hacc := hInv.2.1 j hji
            rw [List.getElem_append_left hji]
            exact LawfulShape.all_wfBelow_mono hnm hacc
          · have hjeq : j = i := by simp at hj; omega
            subst hjeq
            have hge : acc.length ≤ j := by omega
            simpa [List.getElem_append_right hge, hlen] using hy)
    (fun ys mode m hInv => by
      apply hInv.2.2 ys m (Nat.le_refl m)
      cases mode with
      | sound _ => trivial
      | complete h env =>
          apply Vector.ext
          intro j hj
          have hj' := hInv.2.1 j (by simpa using hj) hj
          simpa [evalShape_vecOf] using hj'
      | causal b =>
          intro j hj
          have h1 := hInv.2.1 j (by simpa using hj)
          have hEq : ys.toList[j]'(by simpa using hj) = ys[j] := by simp
          rwa [hEq] at h1)
  refine Std.WP.Triple.intro fun mode n hpre => hm.le_wp mode n ⟨rfl, ?_, hpre⟩
  cases mode with
  | sound _ => trivial
  | complete _ _ => intro _ hj; simp at hj
  | causal _ => intro _ hj; simp at hj

/-- Single-pass 4-mode `Std.WP.Triple` for `allocCycleRelaxed`. -/
private theorem allocCycleRelaxed_spec (arity k : Nat)
    (get : H → CycleRelaxedR1CSInstance arity k F)
    (post : CycleRelaxedR1CSInstance arity k (Lin F) → CMode F H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocCycleRelaxed (F := F) (H := H) arity k get)
      (fun mode n =>
        ∀ (U : CycleRelaxedR1CSInstance arity k (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env => evalShape (In := CycleRelaxedR1CSInstance arity k) env U = get h
            | .causal b =>
                AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b m) U) →
          post U mode m)
      post eposts := by
  unfold allocCycleRelaxed
  sym =>
    vcgen [allocCurvePoint_spec, mapVec_allocLimbs_spec]
    · tactic =>
        split_cmode
        all_goals intro _ _ _ _; rfl
    · tactic =>
        split_cmode
        case sound =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → True → post _ _ _)
          exact h _ _ (by omega) trivial
        case complete =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          have hW := (by assumption : evalShape (In := CurvePoint) _ _ = (get _).commW)
          have hE := (by assumption : evalShape (In := CurvePoint) _ _ = (get _).commE)
          have hu := (by assumption : Lin.eval _ _ = (get _).u)
          have hxs := (by assumption : evalShape (In := VecOf (Limbs k) arity) _ _ = (get _).x)
          apply h _ _ (by omega)
          change CycleRelaxedR1CSInstance.mk (evalShape (In := CurvePoint) _ _)
            (evalShape (In := CurvePoint) _ _) (Lin.eval _ _)
            (evalShape (In := VecOf (Limbs k) arity) _ _) = get _
          rw [hW, hE, hu, hxs]
        case causal.false | causal.true =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          exact h _ _ (by omega) (by grind)

/-- Single-pass 4-mode `Std.WP.Triple` for `allocCycleR1CS`. -/
private theorem allocCycleR1CS_spec (arity k : Nat)
    (get : H → CycleR1CSInstance arity k F)
    (post : CycleR1CSInstance arity k (Lin F) → CMode F H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocCycleR1CS (F := F) (H := H) arity k get)
      (fun mode n =>
        ∀ (u : CycleR1CSInstance arity k (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env => evalShape (In := CycleR1CSInstance arity k) env u = get h
            | .causal b =>
                AllWires.all (T := CycleR1CSInstance arity k) (Lin.wfBelow b m) u) →
          post u mode m)
      post eposts := by
  unfold allocCycleR1CS
  sym =>
    vcgen [allocCurvePoint_spec, mapVec_allocLimbs_spec]
    · tactic =>
        split_cmode
        case sound =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → True → post _ _ _)
          exact h _ _ (by omega) trivial
        case complete =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          have hW := (by assumption : evalShape (In := CurvePoint) _ _ = (get _).commW)
          have hxs := (by assumption : evalShape (In := VecOf (Limbs k) arity) _ _ = (get _).x)
          apply h _ _ (by omega)
          change CycleR1CSInstance.mk (evalShape (In := CurvePoint) _ _)
            (evalShape (In := VecOf (Limbs k) arity) _ _) = get _
          rw [hW, hxs]
        case causal.false | causal.true =>
          have h := (by assumption : ∀ _ _, _ ≤ _ → _ → post _ _ _)
          exact h _ _ (by omega) (by grind)

/-- Combined 4-mode `Std.WP.Triple` for `cycleNovaNIFSVerifyCheckedCompact` inside augmented
circuits: in `.sound` mode requires **no** `CycleRunningValid` precondition and delivers both
unconditional prover-input checks (`onCurve`, canonical `fresh.x < m`) and the conditional NIFS
fold postcondition; in `.complete` and `.causal` modes delegates directly to `RelocVerified`. -/
private theorem cycleNovaNIFSVerifyCheckedCompact_augSpec
    {F' H' : Type} [FieldModel F'] {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F' (rate + 1)) (b : F') (w cw : Nat) (mLimbs : Limbs k F')
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F') (hmBd : limbsBounded w mLimbs)
    (hv : (cycleNovaNIFSVerifyCheckedSpec (F := F') (H := H') (arity := arity) (rate := rate) hr
        (poseidonPerm params) b w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F') (H := H') hr params b w cw
        mLimbs fullBits challBits hle))
    (inp : CycleNovaNIFSInput arity k (Lin F'))
    (post : CycleRelaxedR1CSInstance arity k (Lin F') → CMode F' H' → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F') (H := H') hr params b w cw
        mLimbs fullBits challBits hle inp)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete h env =>
              (cycleNovaNIFSVerifyCheckedSpec (H := H') hr (poseidonPerm params) b w mLimbs
                challBits).pre (evalShape env inp) ∧
              (cycleNovaNIFSVerifyCheckedSpec (H := H') hr (poseidonPerm params) b w mLimbs
                challBits).advice h (evalShape env inp)
          | .causal b' => AllWires.all (Lin.wfBelow b' n) inp) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env =>
                (onCurve b (evalShape (In := CurvePoint) env inp.fresh.commW) ∧
                  onCurve b (evalShape (In := CurvePoint) env inp.commT)) ∧
                (∀ j (hj : j < arity),
                  limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
                  limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs) ∧
                (CycleRunningValid b w
                  (evalShape (In := CycleRelaxedR1CSInstance arity k) env inp.running) →
                  (cycleNovaNIFSVerifyCheckedSpec (H := H') hr (poseidonPerm params) b w mLimbs
                    challBits).post (evalShape env inp) (evalShape env out))
            | .complete _ env =>
                (cycleNovaNIFSVerifyCheckedSpec (H := H') hr (poseidonPerm params) b w mLimbs
                  challBits).post (evalShape env inp) (evalShape env out)
            | .causal b' => AllWires.all (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  cases mode with
  | sound env =>
      intro hc
      have hchk := cycleNovaNIFSVerifyCheckedCompact_proverChecks_sound hr params b w cw mLimbs
        fullBits challBits hle hw hmBd n env inp hc
      exact hcont _ _ (Nat.le_add_right n _) ⟨hchk.1, hchk.2, fun hrun => hv.sound n env inp hrun hc⟩
  | complete h env =>
      intro hh
      have hc := hv.complete n h env inp hpre.1 hpre.2 hh
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (hv.sound n env inp hpre.1 hc)⟩
  | causal b' =>
      cases b' with
      | false =>
          have ⟨hc, hout⟩ := hv.causal n inp (LawfulShape.all_wfBelow_false_iff.mp hpre)
          exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
      | true =>
          exact ⟨hv.noPub_ops n inp hpre, hv.auxOnlyCausal n inp hpre,
            hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n inp hpre)⟩

private theorem condAssertCycleRelaxedEq_spec {F' H' : Type} [FieldModel F'] {arity k : Nat}
    (cond : Lin F') (a b : CycleRelaxedR1CSInstance arity k (Lin F'))
    (post : Unit → CMode F' H' → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertCycleRelaxedEq (H := H') cond a b)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env =>
              cond.eval env = 0 ∨
                evalShape (In := CycleRelaxedR1CSInstance arity k) env a =
                  evalShape (In := CycleRelaxedR1CSInstance arity k) env b
          | .causal b' =>
              cond.wfBelow b' n ∧
              AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b' n) b) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                cond.eval env = 0 ∨
                  evalShape (In := CycleRelaxedR1CSInstance arity k) env a =
                    evalShape (In := CycleRelaxedR1CSInstance arity k) env b
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := (condAssertCycleRelaxedEq_relocVerified (F := F') (H := H') (arity := arity) (k := k)).spec
    (cond, (a, b)) post eposts
  refine Std.WP.Triple.intro fun mode n ⟨hpre, hcont⟩ => h.le_wp mode n ⟨?_, hcont⟩
  cases mode with
  | sound _ => trivial
  | complete _ _ => exact ⟨trivial, hpre, trivial⟩
  | causal _ => exact hpre

private theorem condAssertLimbsEq_spec {F' H' : Type} [FieldModel F'] {k : Nat}
    (cond : Lin F') (a b : Limbs k (Lin F'))
    (post : Unit → CMode F' H' → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertLimbsEq (H := H') cond a b)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env =>
              cond.eval env = 0 ∨
                evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b
          | .causal b' =>
              cond.wfBelow b' n ∧
              AllWires.all (T := Limbs k) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := Limbs k) (Lin.wfBelow b' n) b) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                cond.eval env = 0 ∨
                  evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := (condAssertLimbsEq_relocVerified (F := F') (H := H') (k := k)).spec (cond, (a, b)) post eposts
  refine Std.WP.Triple.intro fun mode n ⟨hpre, hcont⟩ => h.le_wp mode n ⟨?_, hcont⟩
  cases mode with
  | sound _ => trivial
  | complete _ _ => exact ⟨trivial, hpre, trivial⟩
  | causal _ => exact hpre

private theorem condAssertVecEq_spec {F' H' : Type} [FieldModel F'] {m : Nat}
    (cond : Lin F') (a b : Vector (Lin F') m)
    (post : Unit → CMode F' H' → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertVecEq (H := H') cond a b)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env =>
              cond.eval env = 0 ∨
                evalShape (In := Vec m) env a = evalShape (In := Vec m) env b
          | .causal b' =>
              cond.wfBelow b' n ∧
              AllWires.all (T := Vec m) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := Vec m) (Lin.wfBelow b' n) b) ∧
        ∀ k, n ≤ k →
          (match mode with
            | .sound env | .complete _ env =>
                cond.eval env = 0 ∨
                  evalShape (In := Vec m) env a = evalShape (In := Vec m) env b
            | .causal _ => True) →
          post () mode k)
      post eposts := by
  have h := (condAssertVecEq_relocVerified (F := F') (H := H') (m := m)).spec (cond, (a, b)) post eposts
  refine Std.WP.Triple.intro fun mode n ⟨hpre, hcont⟩ => h.le_wp mode n ⟨?_, hcont⟩
  cases mode with
  | sound _ => trivial
  | complete _ _ => exact ⟨trivial, hpre, trivial⟩
  | causal _ => exact hpre

private theorem selectCycleRelaxed_spec {F' H' : Type} [FieldModel F'] {arity k : Nat}
    (cond : Lin F') (a b : CycleRelaxedR1CSInstance arity k (Lin F'))
    (post : CycleRelaxedR1CSInstance arity k (Lin F') → CMode F' H' → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectCycleRelaxed (H := H') cond a b)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (cond.eval env)
          | .causal b' =>
              cond.wfBelow b' n ∧
              AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := CycleRelaxedR1CSInstance arity k) env out =
                  if cond.eval env = 1 then evalShape (In := CycleRelaxedR1CSInstance arity k) env a
                  else evalShape (In := CycleRelaxedR1CSInstance arity k) env b
            | .causal b' =>
                AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts := by
  have h := (selectCycleRelaxed_relocVerified (F := F') (H := H') (arity := arity) (k := k)).spec
    (cond, (a, b)) post eposts
  refine Std.WP.Triple.intro fun mode n ⟨hpre, hcont⟩ => h.le_wp mode n ⟨?_, hcont⟩
  cases mode with
  | sound _ => exact hpre
  | complete _ _ => exact ⟨hpre, trivial⟩
  | causal _ => exact hpre

private theorem select_curried_spec {F' H' : Type} [FieldModel F']
    (cond a b : Lin F')
    (post : Lin F' → CMode F' H' → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (select (H := H') cond a b)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (cond.eval env)
          | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                out.eval env = if cond.eval env = 1 then a.eval env else b.eval env
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts := by
  have h := (select_relocVerified (F := F') (H := H')).spec (cond, (a, b)) post eposts
  refine Std.WP.Triple.intro fun mode n ⟨hpre, hcont⟩ => h.le_wp mode n ⟨?_, hcont⟩
  cases mode with
  | sound _ => exact hpre
  | complete _ _ => exact ⟨hpre, trivial⟩
  | causal _ => exact hpre

private theorem pallas_assertNativeMatchesLimbs_spec {H' : Type}
    (x : Lin PallasFp) (l : Limbs 4 (Lin PallasFp))
    (post : Unit → CMode PallasFp H' → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertNativeMatchesLimbs (F := PallasFp) (H := H') 64 novaHashBits x l)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env =>
              FieldModel.toNat (x.eval env) < 2 ^ novaHashBits ∧
              limbsBounded 64 (evalShape (In := Limbs 4) env l) ∧
              limbsToNat 64 (evalShape (In := Limbs 4) env l) = FieldModel.toNat (x.eval env)
          | .causal b' => x.wfBelow b' n ∧ AllWires.all (T := Limbs 4) (Lin.wfBelow b' n) l) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                FieldModel.toNat (x.eval env) < 2 ^ novaHashBits ∧
                limbsBounded 64 (evalShape (In := Limbs 4) env l) ∧
                limbsToNat 64 (evalShape (In := Limbs 4) env l) = FieldModel.toNat (x.eval env)
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := (pallas_assertNativeMatchesLimbs_relocVerified (H := H')).spec (x, l) post eposts
  refine Std.WP.Triple.intro fun mode n ⟨hpre, hcont⟩ => h.le_wp mode n ⟨?_, ?_⟩
  · cases mode with
    | sound _ => trivial
    | complete _ _ => exact ⟨trivial, hpre, trivial⟩
    | causal _ => exact hpre
  · intro m hnm hp
    cases mode <;> exact hcont m hnm hp

private theorem assertEq_curried_spec {F' H' : Type} [FieldModel F']
    (a b : Lin F') (label : String)
    (post : Unit → CMode F' H' → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertEq (H := H') a b label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => a.eval env = b.eval env
          | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => a.eval env = b.eval env
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := (assertEq_relocVerified (F := F') (H := H') label).spec (a, b) post eposts
  refine Std.WP.Triple.intro fun mode n ⟨hpre, hcont⟩ => h.le_wp mode n ⟨?_, hcont⟩
  cases mode with
  | sound _ => trivial
  | complete _ _ => exact ⟨trivial, hpre, trivial⟩
  | causal _ => exact hpre

end AllocSpecs

/-! ## Concrete Native Folding & IVC Hash Abbreviations -/

section NativeAbbrs

/-- Native Primary IVC state hash on a field-element step counter `i : VestaFp`
(matches `ivcHashPrimaryOut` when `i = VestaFp.ofNat n`). -/
def primaryIVCHashOut {arity : Nat} (ppDigest i : VestaFp)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (r : VestaFp) : IVCHashOut 4 VestaFp :=
  ivcStateHash (F := VestaFp) (rate := 2) (by omega) Vesta.poseidonT3Params
    ⟨ppDigest, i, z0, zi, U2, r⟩

@[simp] theorem primaryIVCHashOut_ofNat {arity : Nat} (ppDigest : VestaFp) (n : Nat)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (r : VestaFp) :
    primaryIVCHashOut ppDigest (VestaFp.ofNat n) z0 zi U2 r =
      ivcHashPrimaryOut ppDigest n z0 zi U2 r := rfl

theorem primaryIVCHashOut_props {arity : Nat} (ppDigest i : VestaFp)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (r : VestaFp) :
    let out := primaryIVCHashOut ppDigest i z0 zi U2 r
    limbsBounded 64 out.hLimbs ∧
    limbsToNat 64 out.hLimbs = out.hNative.toNat ∧
    out.hNative.toNat < 2 ^ novaHashBits := by
  have h := ivcStateHashWith_props (F := VestaFp) (rate := 2) (by omega)
    (poseidonPerm Vesta.poseidonT3Params) 64 novaHashBits (by decide) vesta_two_pow_250_le
    vesta_two_pow_64_le ⟨ppDigest, i, z0, zi, U2, r⟩
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Native Secondary IVC state hash on a field-element step counter `i : PallasFp`
(matches `ivcHashSecondaryOut` when `i = PallasFp.ofNat n`). -/
def secondaryIVCHashOut (ppDigest i : PallasFp)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp)
    (r : PallasFp) : IVCHashOut 4 PallasFp :=
  ivcStateHash (F := PallasFp) (stateArity := 0) (rate := 2) (by omega) Pallas.poseidonT3Params
    ⟨ppDigest, i, #v[], #v[], U1, r⟩

@[simp] theorem secondaryIVCHashOut_ofNat (ppDigest : PallasFp) (n : Nat)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp) :
    secondaryIVCHashOut ppDigest (PallasFp.ofNat n) U1 r =
      ivcHashSecondaryOut ppDigest n U1 r := rfl

theorem secondaryIVCHashOut_props (ppDigest i : PallasFp)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp) :
    let out := secondaryIVCHashOut ppDigest i U1 r
    limbsBounded 64 out.hLimbs ∧
    limbsToNat 64 out.hLimbs = out.hNative.toNat ∧
    out.hNative.toNat < 2 ^ novaHashBits := by
  have h := ivcStateHashWith_props (F := PallasFp) (stateArity := 0) (rate := 2) (by omega)
    (poseidonPerm Pallas.poseidonT3Params) 64 novaHashBits (by decide) pallas_two_pow_250_le
    pallas_two_pow_64_le ⟨ppDigest, i, #v[], #v[], U1, r⟩
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Concrete native NIFS fold performed by `primaryAugmentedBody` (over `VestaFp`, mod `Pasta.p`). -/
def primaryNIFSFold (ppDigest : VestaFp) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (u2 : CycleR1CSInstance 2 4 VestaFp) (commT2 : CurvePoint VestaFp) :
    CycleRelaxedR1CSInstance 2 4 VestaFp :=
  cycleNovaNIFSVerifyWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
    64 pLimbsVesta 128 ⟨ppDigest, U2, u2, commT2⟩

/-- Concrete native NIFS challenge scalar computed by `primaryAugmentedBody`. -/
def primaryNIFSChallenge (ppDigest : VestaFp) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (u2 : CycleR1CSInstance 2 4 VestaFp) (commT2 : CurvePoint VestaFp) : VestaFp :=
  cycleNovaNIFSChallengeWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
    ⟨ppDigest, U2, u2, commT2⟩

/-- Concrete native NIFS fold performed by `secondaryAugmentedBody` (over `PallasFp`, mod `Pasta.q`). -/
def secondaryNIFSFold (ppDigest : PallasFp) (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp)
    (u1 : CycleR1CSInstance 2 4 PallasFp) (commT1 : CurvePoint PallasFp) :
    CycleRelaxedR1CSInstance 2 4 PallasFp :=
  cycleNovaNIFSVerifyWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
    64 qLimbsPallas 128 ⟨ppDigest, U1, u1, commT1⟩

/-- Concrete native NIFS challenge scalar computed by `secondaryAugmentedBody`. -/
def secondaryNIFSChallenge (ppDigest : PallasFp) (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp)
    (u1 : CycleR1CSInstance 2 4 PallasFp) (commT1 : CurvePoint PallasFp) : PallasFp :=
  cycleNovaNIFSChallengeWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
    ⟨ppDigest, U1, u1, commT1⟩

/-- Next running Secondary instance computed by `primaryAugmentedBody`: `default` in the base case
(`i = 0`), and `primaryNIFSFold` otherwise. -/
def primaryNextU2 (ppDigest i : VestaFp) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (u2 : CycleR1CSInstance 2 4 VestaFp) (commT2 : CurvePoint VestaFp) :
    CycleRelaxedR1CSInstance 2 4 VestaFp :=
  if i = 0 then defaultCycleRelaxedInstance 2 4
  else primaryNIFSFold ppDigest U2 u2 commT2

end NativeAbbrs

/-! ## Verification of `secondaryAugmentedBody` (`PallasFp`) -/

section SecondaryAugmented

/-- Soundness property enforced by `secondaryAugmentedBody` on public outputs
`pubIO : Vector PallasFp 2`. -/
def secondaryAugmentedProp (pubIO : Vector PallasFp 2) : Prop :=
  ∃ (ppDigest i : PallasFp)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp)
    (u1 : CycleR1CSInstance 2 4 PallasFp)
    (commT1 : CurvePoint PallasFp)
    (ri rNext : PallasFp)
    (U1Next : CycleRelaxedR1CSInstance 2 4 PallasFp),
    (i = 0 → U1 = defaultCycleRelaxedInstance 2 4 ∧ u1.x[1] = defaultZeroLimbs 4) ∧
    (i ≠ 0 → u1.x[1] = (secondaryIVCHashOut ppDigest i U1 ri).hLimbs) ∧
    (onCurve Pallas.b u1.commW ∧ onCurve Pallas.b commT1) ∧
    (∀ j (hj : j < 2), limbsBounded 64 u1.x[j] ∧ limbsToNat 64 u1.x[j] < Pasta.q) ∧
    (CycleRunningValid Pallas.b 64 U1 →
      U1Next = secondaryNIFSFold ppDigest U1 u1 commT1 ∧
      CycleRunningValid Pallas.b 64 U1Next ∧
      (∀ j (hj : j < 2), limbsToNat 64 U1Next.x[j] < Pasta.q) ∧
      (U1.u.toNat + 2 ^ 128 < Pasta.p →
        U1Next.u.toNat =
          U1.u.toNat + (secondaryNIFSChallenge ppDigest U1 u1 commT1).toNat % 2 ^ 128 ∧
        U1Next.u.toNat < Pasta.q)) ∧
    (pubIO[0].toNat < 2 ^ novaHashBits ∧
      limbsBounded 64 u1.x[0] ∧
      limbsToNat 64 u1.x[0] = pubIO[0].toNat) ∧
    pubIO[1] = (secondaryIVCHashOut ppDigest (i + 1) U1Next rNext).hNative

/-- Completeness advice contract for `secondaryAugmentedBody`. -/
def secondaryAugmentedAdvice (h : SecondaryAdvice) (pubIO : Vector PallasFp 2) : Prop :=
  (h.i = 0 → h.U1 = defaultCycleRelaxedInstance 2 4 ∧ h.u1.x[1] = defaultZeroLimbs 4) ∧
  (h.i ≠ 0 → h.u1.x[1] = (secondaryIVCHashOut h.ppDigest h.i h.U1 h.ri).hLimbs) ∧
  CycleRunningValid Pallas.b 64 h.U1 ∧
  (∀ j (hj : j < 2), limbsToNat 64 h.U1.x[j] < Pasta.q) ∧
  (onCurve Pallas.b h.u1.commW ∧ onCurve Pallas.b h.commT1) ∧
  (∀ j (hj : j < 2), limbsBounded 64 h.u1.x[j] ∧ limbsToNat 64 h.u1.x[j] < Pasta.q) ∧
  (pubIO[0].toNat < 2 ^ novaHashBits ∧ limbsToNat 64 h.u1.x[0] = pubIO[0].toNat) ∧
  pubIO[1] =
    (secondaryIVCHashOut h.ppDigest (h.i + 1)
      (secondaryNIFSFold h.ppDigest h.U1 h.u1 h.commT1) h.rNext).hNative

/-- `AssertSpec` for `secondaryAugmentedBody` over `PallasFp` with public outputs `Vec 2`. -/
def secondaryAugmentedSpec : AssertSpec PallasFp SecondaryAdvice (Vec 2) where
  advice := secondaryAugmentedAdvice
  prop := secondaryAugmentedProp

private theorem evalShape_cycleR1CS_x {F : Type} [PrimeField F] {a k : Nat} {env : Env F}
    {u : CycleR1CSInstance a k (Lin F)} {v : CycleR1CSInstance a k F}
    (h : evalShape (In := CycleR1CSInstance a k) env u = v) (j : Nat) (hj : j < a) :
    evalShape (In := Limbs k) env u.x[j] = v.x[j] := by
  have hx := congrArg (fun w : CycleR1CSInstance a k F => w.x[j]) h
  simpa [evalShape_cycleR1CS, Vector.getElem_map] using hx

private theorem wfBelow_step {F : Type} {b : Bool} {m n : Nat} {l : Lin F}
    (hl : l.wfBelow b m) (h : m ≤ n) : l.wfBelow b n := hl.mono h

private theorem allWires_step {F : Type} {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {b : Bool} {m n : Nat} {x : S (Lin F)}
    (hx : AllWires.all (T := S) (Lin.wfBelow b m) x) (h : m ≤ n) :
    AllWires.all (T := S) (Lin.wfBelow b n) x :=
  LawfulShape.all_wfBelow_mono h hx

private theorem wfBelow_vec_elem_step {F : Type} {b : Bool} {m n k i : Nat} {v : Vector (Lin F) k}
    (hv : AllWires.all (T := Vec k) (Lin.wfBelow b m) v) (hi : i < k) (h : m ≤ n) :
    v[i].wfBelow b n := (hv i hi).mono h

private theorem wfBelow_r1cs_x_step {F : Type} {b : Bool} {m n a k i : Nat}
    {u : CycleR1CSInstance a k (Lin F)}
    (hu : AllWires.all (T := CycleR1CSInstance a k) (Lin.wfBelow b m) u)
    (hi : i < a) (h : m ≤ n) :
    AllWires.all (T := Limbs k) (Lin.wfBelow b n) u.x[i] :=
  fun j hj => (hu.2 i hi j hj).mono h

private theorem wfBelow_ivcOut_nat_step {F : Type} {b : Bool} {m n k : Nat}
    {out : IVCHashOut k (Lin F)}
    (ho : AllWires.all (T := IVCHashOut k) (Lin.wfBelow b m) out) (h : m ≤ n) :
    out.hNative.wfBelow b n := ho.1.mono h

private theorem wfBelow_ivcOut_limbs_step {F : Type} {b : Bool} {m n k : Nat}
    {out : IVCHashOut k (Lin F)}
    (ho : AllWires.all (T := IVCHashOut k) (Lin.wfBelow b m) out) (h : m ≤ n) :
    AllWires.all (T := Limbs k) (Lin.wfBelow b n) out.hLimbs :=
  fun j hj => (ho.2 j hj).mono h

private theorem wfBelow_limbsToField_r1cs_step {F : Type} [PrimeField F] {b : Bool}
    {m n a k i limbBits : Nat} {u : CycleR1CSInstance a k (Lin F)}
    (hu : AllWires.all (T := CycleR1CSInstance a k) (Lin.wfBelow b m) u)
    (hi : i < a) (h : m ≤ n) :
    (limbsToField limbBits u.x[i]).wfBelow b n :=
  limbsToField_wfBelow limbBits fun j hj => (hu.2 i hi j hj).mono h

private theorem allWires_vec_step {F : Type} {b : Bool} {m n k : Nat} {v : Vector (Lin F) k}
    (hv : AllWires.all (T := Vec k) (Lin.wfBelow b m) v) (h : m ≤ n) :
    AllWires.all (T := Vec k) (Lin.wfBelow b n) v :=
  fun j hj => (hv j hj).mono h

private theorem allWires_vec_of_and {F : Type} {b : Bool} {m n k : Nat} {P : Prop}
    {v : Vector (Lin F) k} (hv : P ∧ AllWires.all (T := Vec k) (Lin.wfBelow b m) v)
    (h : m ≤ n) : AllWires.all (T := Vec k) (Lin.wfBelow b n) v :=
  fun j hj => (hv.2 j hj).mono h

private theorem wfBelow_vec_of_and {F : Type} {b : Bool} {m n k i : Nat} {P : Prop}
    {v : Vector (Lin F) k} (hv : P ∧ AllWires.all (T := Vec k) (Lin.wfBelow b m) v)
    (hi : i < k) (h : m ≤ n) : v[i].wfBelow b n := (hv.2 i hi).mono h

private theorem wfBelow_vec_of_and2 {F : Type} {b : Bool} {m n k i : Nat} {P Q : Prop}
    {v : Vector (Lin F) k} (hv : P ∧ Q ∧ AllWires.all (T := Vec k) (Lin.wfBelow b m) v)
    (hi : i < k) (h : m ≤ n) : v[i].wfBelow b n := (hv.2.2 i hi).mono h

private theorem false_of_true_eq_false_and {P Q : Prop} (h : true = false ∧ P) : Q :=
  False.elim (Bool.noConfusion h.1)

/-- Discharge `.causal` `AllWires.all (Lin.wfBelow ...)` verification conditions while keeping
structured shapes (`CycleRelaxedR1CSInstance`, `CycleR1CSInstance`, `CurvePoint`, `Limbs`, `Vec`)
folded so each struct takes one `omega` call instead of 16+. -/
local macro "solve_wfBelow" : tactic =>
  `(tactic|
    ((try dsimp +zetaDelta only);
     (try simp only [allWires_ivcStateHashInput, allWires_cycleNovaNIFSInput, allWires_both_iff,
       allWires_single_iff, Lin.wfBelow_add, Lin.wfBelow_sub, Lin.wfBelow_neg,
       Lin.wfBelow_scale, Lin.wfBelow_one, Lin.wfBelow_zero, Lin.wfBelow_const,
       Lin.wfBelow_natCast]);
     repeat' (first
       | trivial
       | (unfold GenWf; (try split); all_goals (intro _ _ _ _; rfl))
       | (exact Lurk.Nova.defaultCycleRelaxedInstanceLin_wfBelow _ _ _ _)
       | (exact Lurk.Nova.defaultZeroLimbsLin_wfBelow _ _ _)
       | (apply wfBelow_step; assumption; omega)
       | (apply allWires_step; assumption; omega)
       | (apply allWires_vec_step; assumption; omega)
       | (apply allWires_vec_of_and; assumption; omega)
       | (apply wfBelow_vec_elem_step; assumption; omega)
       | (apply wfBelow_vec_of_and; assumption; omega)
       | (apply wfBelow_vec_of_and2; assumption; omega)
       | (apply wfBelow_r1cs_x_step; assumption; omega)
       | (apply wfBelow_ivcOut_nat_step; assumption; omega)
       | (apply wfBelow_ivcOut_limbs_step; assumption; omega)
       | (apply wfBelow_limbsToField_r1cs_step; assumption; omega)
       | (intro _ (_ : _ < _))
       | (exfalso; omega)
       | (refine ⟨?_, ?_⟩))))

/-- Single-pass 4-mode `Std.WP.Triple` for `secondaryAugmentedBody` (note `.complete` requires
only `secondaryAugmentedAdvice`, not `secondaryAugmentedProp`, so `secondaryAugmentedProp_of_advice`
follows immediately). -/
private theorem secondaryAugmentedBody_triple (pubIO : Vector (Lin PallasFp) 2) :
    Std.WP.Triple (secondaryAugmentedBody pubIO)
      (fun mode n =>
        match mode with
        | .sound _ => True
        | .complete h env => secondaryAugmentedAdvice h (evalShape (In := Vec 2) env pubIO)
        | .causal b => AllWires.all (T := Vec 2) (Lin.wfBelow b n) pubIO)
      (fun _ mode _ =>
        match mode with
        | .sound env => secondaryAugmentedProp (evalShape (In := Vec 2) env pubIO)
        | .complete _ _ | .causal _ => True)
      Std.WP.EStackEnd.mk := by
  have hHash := (pallas_ivcStateHashCompact_relocVerified (stateArity := 0) (ioArity := 2)
    (H := SecondaryAdvice)).spec
  have hNifs := cycleNovaNIFSVerifyCheckedCompact_augSpec (by omega) Pallas.poseidonT3Params
    Pallas.b 64 66 qLimbsPallas 255 128 (by omega) pallas_two_pow_64_le limbsBounded_qLimbsPallas
    (pallas_cycleNovaNIFSVerifyCheckedCompact_relocVerified (arity := 2) (H := SecondaryAdvice))
  unfold secondaryAugmentedBody
  vcgen [allocCycleRelaxed_spec, allocCycleR1CS_spec, allocCurvePoint_spec,
    condAssertCycleRelaxedEq_spec, condAssertLimbsEq_spec, hHash, hNifs,
    pallas_assertNativeMatchesLimbs_spec, assertEq_curried_spec]
  all_goals
    clear hHash hNifs
    cases ‹CMode PallasFp SecondaryAdvice›
    all_goals first
      | (have _hb : Bool := by assumption
         clear _hb
         dsimp only at *
         solve_wfBelow)
      | (dsimp only at *; try trivial)
  case vc6.complete =>
    rename_i h env hadv _ hi hU1 _ _ _ _ hisBase
    rw [hisBase, hi, hU1, evalShape_defaultCycleRelaxedInstanceLin]
    exact if hi0 : h.i = 0 then Or.inr (hadv.1 hi0).1 else Or.inl (by simp [hi0])
  case vc7.complete =>
    rename_i h env hadv _ hi _ hu1 _ _ _ hisBase _
    have hu1x1 : evalShape (In := Limbs 4) env u1.x[1] = h.u1.x[1] := by
      simpa [evalShape_cycleR1CS, Vector.getElem_map] using
        congrArg (fun u : CycleR1CSInstance 2 4 PallasFp => u.x[1]) hu1
    rw [hisBase, hi, hu1x1, evalShape_defaultZeroLimbsLin]
    exact if hi0 : h.i = 0 then Or.inr (hadv.1 hi0).2 else Or.inl (by simp [hi0])
  case vc9.complete =>
    rename_i h env hadv hpp hi hU1 hu1 _ hri _ hisBase _ _ hhIn
    have hu1x1 : evalShape (In := Limbs 4) env u1.x[1] = h.u1.x[1] := by
      simpa [evalShape_cycleR1CS, Vector.getElem_map] using
        congrArg (fun u : CycleR1CSInstance 2 4 PallasFp => u.x[1]) hu1
    have hInL : evalShape (In := Limbs 4) env hIn.hLimbs =
        (secondaryIVCHashOut h.ppDigest h.i h.U1 h.ri).hLimbs := by
      simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
        hpp, hi, hU1, hri] at hhIn
      simpa [secondaryIVCHashOut, ivcStateHash] using congrArg IVCHashOut.hLimbs hhIn.1
    rw [Lin.eval_sub, Lin.eval_one, hisBase, hi, hu1x1, hInL]
    exact if hi0 : h.i = 0 then Or.inl (by simp [hi0]) else Or.inr (hadv.2.1 hi0)
  case vc10.complete =>
    rename_i h env hadv _ _ hU1 hu1 hcommT1 _ _ _ _ _ _ _
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      limbsToNat_qLimbsPallas, hU1, hu1, hcommT1]
    exact ⟨hadv.2.2.1, hadv.2.2.2.2.1, hadv.2.2.2.2.2.1, hadv.2.2.2.1⟩
  case vc12.complete =>
    rename_i h env hadv _ _ _ hu1 _ _ _ _ _ _ _ _ _ _
    have hu1x0 : evalShape (In := Limbs 4) env u1.x[0] = h.u1.x[0] := by
      simpa [evalShape_cycleR1CS, Vector.getElem_map] using
        congrArg (fun u : CycleR1CSInstance 2 4 PallasFp => u.x[0]) hu1
    have hPub0 := hadv.2.2.2.2.2.2.1
    simp only [evalShape_vec, Vector.getElem_map] at hPub0
    rw [hu1x0]
    exact ⟨hPub0.1, (hadv.2.2.2.2.2.1 0 (by omega)).1, hPub0.2⟩
  case vc13.complete =>
    rename_i h env hadv hpp hi hU1 hu1 hcommT1 _ hrNext _ _ _ _ _ hFold hhOut _
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      hpp, hU1, hu1, hcommT1] at hFold
    have hU1NextEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1Next =
        secondaryNIFSFold h.ppDigest h.U1 h.u1 h.commT1 := hFold.2.2.1
    simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
      Lin.eval_add, Lin.eval_one, hpp, hi, hU1NextEq, hrNext] at hhOut
    have hOutNat : Lin.eval env hOut.hNative =
        (secondaryIVCHashOut h.ppDigest (h.i + 1)
          (secondaryNIFSFold h.ppDigest h.U1 h.u1 h.commT1) h.rNext).hNative := by
      simpa [secondaryIVCHashOut, ivcStateHash] using congrArg IVCHashOut.hNative hhOut.1
    have hPub1 := hadv.2.2.2.2.2.2.2
    simp only [evalShape_vec, Vector.getElem_map] at hPub1
    rw [hOutNat]; exact hPub1
  case vc14.sound =>
    rename_i env _ _ _ _ _ _ _ _ hisBase hU1Base hu1x1Base hhIn hu1x1Rec hNifsRes hhOut hMatchRes hPub1
    obtain ⟨hOnC, hFreshX, hFold⟩ := hNifsRes
    simp only [limbsToNat_qLimbsPallas] at hFreshX
    simp only [evalShape_defaultCycleRelaxedInstanceLin, evalShape_defaultZeroLimbsLin,
      ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
      Lin.eval_sub, Lin.eval_one, Lin.eval_add] at hU1Base hu1x1Base hhIn hu1x1Rec hhOut
    refine ⟨Lin.eval env ppDigest, Lin.eval env i,
      evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1,
      evalShape (In := CycleR1CSInstance 2 4) env u1,
      evalShape (In := CurvePoint) env commT1,
      Lin.eval env ri, Lin.eval env rNext,
      evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1Next,
      ?_, ?_, hOnC, ?_, ?_, ?_, ?_⟩
    · intro hi0
      have his1 : Lin.eval env isBase = (1 : PallasFp) := by simp [hisBase, hi0]
      exact ⟨eq_of_cond_one hU1Base his1, by
        simpa [evalShape_cycleR1CS, Vector.getElem_map] using eq_of_cond_one hu1x1Base his1⟩
    · intro hiNe
      have his0 : Lin.eval env isBase = (0 : PallasFp) := by simp [hisBase, hiNe]
      have h1sub : (1 : PallasFp) - Lin.eval env isBase = 1 := by simp [his0]
      have heq := eq_of_cond_one hu1x1Rec h1sub
      have hInLimbs := congrArg IVCHashOut.hLimbs hhIn.1
      simpa [evalShape_cycleR1CS, Vector.getElem_map, secondaryIVCHashOut, ivcStateHash] using
        heq.trans hInLimbs
    · intro j hj
      simpa [evalShape_cycleR1CS, Vector.getElem_map] using hFreshX j hj
    · intro hrun
      have hpost := hFold hrun
      simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
        limbsToNat_qLimbsPallas] at hpost
      obtain ⟨_, _, hEqF, hW', hE', hX', hU'⟩ := hpost
      refine ⟨hEqF, ⟨hW', hE', fun j hj => (hX' j hj).1⟩, fun j hj => (hX' j hj).2, fun hnw => ?_⟩
      exact hU' ⟨hnw, Nat.lt_trans hnw (by decide : Pasta.p < Pasta.q)⟩
    · have htoNat : ∀ x : PallasFp, FieldModel.toNat x = x.toNat :=
        fun x => (FieldModel.primeField_toNat x).symm
      simpa [evalShape_vec, evalShape_cycleR1CS, Vector.getElem_map, htoNat] using hMatchRes
    · have hOutNat := congrArg IVCHashOut.hNative hhOut.1
      simpa [evalShape_vec, Vector.getElem_map, secondaryIVCHashOut, ivcStateHash] using
        hPub1.trans hOutNat

/-- Single-pass 4-mode `RelocVerified` proof for `secondaryAugmentedBody`. -/
theorem secondaryAugmentedBody_relocVerified :
    secondaryAugmentedSpec.RelocVerified secondaryAugmentedBody := by
  apply cwp_to_assert_relocVerified
  intro pubIO
  refine Std.WP.Triple.intro fun mode n hpre => ?_
  have hwp := (secondaryAugmentedBody_triple pubIO).le_wp mode n
  rw [wp_circuit_eq] at hwp ⊢
  cases mode with
  | sound env => exact hwp trivial
  | complete h env =>
      intro hh
      exact ⟨(hwp hpre.2.2 hh).1, hpre.2.1⟩
  | causal b => cases b <;> exact hwp hpre

theorem secondaryAugmentedBody_verified :
    secondaryAugmentedSpec.Verified secondaryAugmentedBody :=
  secondaryAugmentedBody_relocVerified.verified

theorem secondaryAugmentedBody_sound :
    secondaryAugmentedSpec.Sound secondaryAugmentedBody :=
  secondaryAugmentedBody_relocVerified.sound

theorem secondaryAugmentedBody_complete :
    secondaryAugmentedSpec.Complete secondaryAugmentedBody :=
  secondaryAugmentedBody_relocVerified.complete

theorem secondaryAugmentedBody_causal :
    GadgetCausal (F := PallasFp) (H := SecondaryAdvice) (In := Vec 2) (Out := UnitShape)
      secondaryAugmentedBody :=
  secondaryAugmentedBody_relocVerified.causal

/-- Any valid `SecondaryAdvice` satisfies `secondaryAugmentedSpec.prop`. -/
theorem secondaryAugmentedProp_of_advice {h : SecondaryAdvice} {pubIO : Vector PallasFp 2}
    (hadv : secondaryAugmentedAdvice h pubIO) :
    secondaryAugmentedProp pubIO := by
  let wires := PubShape.pubWires (T := Vec 2) (F := PallasFp) 0
  let ops := (secondaryAugmentedBody wires).ops 0
  have hcausal : OpsCausal 0 ops :=
    (secondaryAugmentedBody_causal 0 wires (LawfulPubShape.pubWires_auxBelow (T := Vec 2) 0)).1
  let pub := PubShape.encodePub (T := Vec 2) pubIO
  let aux := (extractWitness ops).foldl (runWitStep h pub) #[]
  let env := Env.ofArrays pub aux
  have hsteps : StepsHonest h env 0 (extractWitness ops) :=
    foldl_runWitStep_stepsHonest h pub (extractWitness ops) #[]
      ((opsCausal_iff_witStepsCausal 0 ops).mp hcausal)
  have hh : Honest h env 0 ops := (honest_iff_stepsHonest h env 0 ops).mpr hsteps
  have heval : evalShape (In := Vec 2) env wires = pubIO :=
    LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 2) pubIO aux
  have hwp := (secondaryAugmentedBody_triple wires).le_wp (.complete h env) 0
    (by show secondaryAugmentedAdvice h (evalShape (In := Vec 2) env wires); rw [heval]; exact hadv)
  rw [wp_circuit_eq] at hwp
  have hprop := secondaryAugmentedBody_sound 0 env wires trivial (hwp hh).1
  rwa [heval] at hprop

/-- End-to-end compiled **Soundness** of `compileSecondaryAugmented`: any satisfying witness `aux`
for public outputs `pubIO : Vector PallasFp 2` implies `secondaryAugmentedProp pubIO`. -/
theorem compileSecondaryAugmented_sound {c : Compiled PallasFp SecondaryAdvice}
    (hcomp : compileSecondaryAugmented = .ok c)
    {aux : Array PallasFp} {pubIO : Vector PallasFp 2}
    (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec 2) pubIO)) = true) :
    secondaryAugmentedProp pubIO :=
  secondaryAugmentedBody_verified.compilePub_sound_isSat hcomp haux trivial hsat

/-- End-to-end compiled **Soundness** of `compileSecondaryAugmented` on an arbitrary public-input
array `pub : Array PallasFp` of length `2`. -/
theorem compileSecondaryAugmented_sound_raw {c : Compiled PallasFp SecondaryAdvice}
    (hcomp : compileSecondaryAugmented = .ok c)
    {aux pub : Array PallasFp}
    (haux : aux.size = c.shape.numAux)
    (hpub : pub.size = 2)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    secondaryAugmentedProp (PubShape.decodePub (T := Vec 2) pub 0) :=
  secondaryAugmentedBody_verified.compilePub_sound_isSat_raw hcomp haux hpub trivial hsat

/-- End-to-end compiled **Completeness** of `compileSecondaryAugmented`: honest witness generation
`c.witgen h (encodePub pubIO)` satisfies the compiled Secondary R1CS whenever `h` satisfies
`secondaryAugmentedAdvice h pubIO`. -/
theorem compileSecondaryAugmented_complete {c : Compiled PallasFp SecondaryAdvice}
    (hcomp : compileSecondaryAugmented = .ok c)
    {h : SecondaryAdvice} {pubIO : Vector PallasFp 2}
    (hadv : secondaryAugmentedAdvice h pubIO) :
    c.isSat h (PubShape.encodePub (T := Vec 2) pubIO) = true :=
  secondaryAugmentedBody_verified.compilePub_complete_isSat hcomp trivial
    (secondaryAugmentedProp_of_advice hadv) hadv

/-- Base-case (`i = 0`) constructor for `secondaryAugmentedAdvice` using `SecondaryAdvice.mkBase`. -/
theorem secondaryAugmentedAdvice_mkBase (ppDigest : PallasFp)
    (u1 : CycleR1CSInstance 2 4 PallasFp) (commT1 : CurvePoint PallasFp) (rNext pub0 : PallasFp)
    (hu1x1 : u1.x[1] = defaultZeroLimbs 4)
    (honC : onCurve Pallas.b u1.commW ∧ onCurve Pallas.b commT1)
    (hu1x0Bd : limbsBounded 64 u1.x[0])
    (hpub0Lt : pub0.toNat < 2 ^ novaHashBits)
    (hpub0Eq : limbsToNat 64 u1.x[0] = pub0.toNat) :
    secondaryAugmentedAdvice (SecondaryAdvice.mkBase ppDigest u1 commT1 rNext)
      #v[pub0, ivcHashSecondary ppDigest 1
        (secondaryNIFSFold ppDigest (defaultCycleRelaxedInstance 2 4) u1 commT1) rNext] := by
  refine ⟨fun _ => ⟨rfl, hu1x1⟩, fun hne => absurd rfl hne,
    cycleRunningValid_default Pallas.b 64 2 4,
    fun j hj => by
      simp only [SecondaryAdvice.mkBase]
      rw [limbsToNat_defaultCycleRelaxedInstance]; decide,
    honC, fun j hj => ?_, ⟨hpub0Lt, hpub0Eq⟩, ?_⟩
  · simp only [SecondaryAdvice.mkBase]
    match j with
    | 0 =>
      exact ⟨hu1x0Bd, Nat.lt_trans (hpub0Eq ▸ hpub0Lt) (by decide : 2 ^ novaHashBits < Pasta.q)⟩
    | 1 =>
      rw [hu1x1]
      exact ⟨limbsBounded_defaultZeroLimbs 64 4, by rw [limbsToNat_defaultZeroLimbs]; decide⟩
    | j + 2 => omega
  · have h1 : (0 : PallasFp) + 1 = PallasFp.ofNat 1 := by
      rw [zero_add]
      exact (Nat.cast_one (R := PallasFp)).symm
    simp [SecondaryAdvice.mkBase, ivcHashSecondary, ivcHashSecondaryOut, secondaryIVCHashOut, h1]

end SecondaryAugmented

/-! ## Verification of `primaryAugmentedBody` (`VestaFp`) -/

section PrimaryAugmented

variable {arity : Nat} {UserH : Type}

/-- Soundness property enforced by `primaryAugmentedBody step` against `stepSpec` on public outputs
`pubIO : Vector VestaFp 2`. -/
def primaryAugmentedProp (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity))
    (pubIO : Vector VestaFp 2) : Prop :=
  ∃ (ppDigest i : VestaFp)
    (z0 zi : Vector VestaFp arity)
    (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (u2 : CycleR1CSInstance 2 4 VestaFp)
    (commT2 : CurvePoint VestaFp)
    (ri rNext : VestaFp)
    (U2Next : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (zNext : Vector VestaFp arity),
    (i = 0 → zi = z0 ∧ U2Next = defaultCycleRelaxedInstance 2 4 ∧ pubIO[1] = 0) ∧
    (i ≠ 0 →
      u2.x[0] = (primaryIVCHashOut ppDigest i z0 zi U2 ri).hLimbs ∧
      pubIO[1] = ((limbsToNat 64 u2.x[1] : Nat) : VestaFp) ∧
      pubIO[1].toNat = limbsToNat 64 u2.x[1]) ∧
    (onCurve Vesta.b u2.commW ∧ onCurve Vesta.b commT2) ∧
    (∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p) ∧
    (i ≠ 0 → CycleRunningValid Vesta.b 64 U2 →
      U2Next = primaryNIFSFold ppDigest U2 u2 commT2 ∧
      CycleRunningValid Vesta.b 64 U2Next ∧
      (∀ j (hj : j < 2), limbsToNat 64 U2Next.x[j] < Pasta.p) ∧
      (U2.u.toNat + 2 ^ 128 < Pasta.p →
        U2Next.u.toNat =
          U2.u.toNat + (primaryNIFSChallenge ppDigest U2 u2 commT2).toNat % 2 ^ 128 ∧
        U2Next.u.toNat < Pasta.p)) ∧
    (stepSpec.pre zi → stepSpec.post zi zNext) ∧
    pubIO[0] = (primaryIVCHashOut ppDigest (i + 1) z0 zNext U2Next rNext).hNative

/-- Completeness advice contract for `primaryAugmentedBody step` against `stepSpec`. -/
def primaryAugmentedAdvice (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity))
    (h : PrimaryAdvice arity UserH) (pubIO : Vector VestaFp 2) : Prop :=
  (h.i = 0 → h.zi = h.z0) ∧
  (h.i ≠ 0 → h.u2.x[0] = (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs) ∧
  CycleRunningValid Vesta.b 64 h.U2 ∧
  (∀ j (hj : j < 2), limbsToNat 64 h.U2.x[j] < Pasta.p) ∧
  (onCurve Vesta.b h.u2.commW ∧ onCurve Vesta.b h.commT2) ∧
  (∀ j (hj : j < 2), limbsBounded 64 h.u2.x[j] ∧ limbsToNat 64 h.u2.x[j] < Pasta.p) ∧
  stepSpec.pre h.zi ∧
  stepSpec.advice h.userAdvice h.zi ∧
  (∀ zNext, stepSpec.post h.zi zNext →
    pubIO[0] =
      (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0 zNext
        (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative) ∧
  pubIO[1] = if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp)

/-- Exact Primary augmented-circuit completeness advice at a concrete next state `zNext` (`D78`),
replacing `∀ z', stepSpec.post h.zi z' → ...` with `ExactHonestStep step h.userAdvice h.zi zNext`. -/
def exactPrimaryAdvice (step : StepCircuitWithAdvice arity UserH)
    (h : PrimaryAdvice arity UserH) (zNext : Vector VestaFp arity) (pubIO : Vector VestaFp 2) : Prop :=
  (h.i = 0 → h.zi = h.z0) ∧
  (h.i ≠ 0 → h.u2.x[0] = (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs) ∧
  CycleRunningValid Vesta.b 64 h.U2 ∧
  (∀ j (hj : j < 2), limbsToNat 64 h.U2.x[j] < Pasta.p) ∧
  (onCurve Vesta.b h.u2.commW ∧ onCurve Vesta.b h.commT2) ∧
  (∀ j (hj : j < 2), limbsBounded 64 h.u2.x[j] ∧ limbsToNat 64 h.u2.x[j] < Pasta.p) ∧
  ExactHonestStep step h.userAdvice h.zi zNext ∧
  pubIO[0] = (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0 zNext
    (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative ∧
  pubIO[1] = if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp)

/-- `AssertSpec` for `primaryAugmentedBody step` over `VestaFp` with public outputs `Vec 2`. -/
def primaryAugmentedSpec (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)) :
    AssertSpec VestaFp (PrimaryAdvice arity UserH) (Vec 2) where
  advice := primaryAugmentedAdvice stepSpec
  prop := primaryAugmentedProp stepSpec

/-- Unified honest-step completion condition parameterized over `pub0` so a single `vcgen` pass
covers both `primaryAugmentedAdvice` (via `LawfulStepCircuit`) and `exactPrimaryAdvice` (`D78`). -/
private def PrimaryStepCompleteHook (step : StepCircuitWithAdvice arity UserH)
    (h : PrimaryAdvice arity UserH) (env : Env VestaFp) (pub0 : VestaFp) : Prop :=
  ∀ (m : Nat) (zi : Vector (Lin VestaFp) arity),
    evalShape (In := Vec arity) env zi = h.zi →
    Honest h env m ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).ops m) →
    ConstraintsHold env ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).ops m) ∧
    pub0 = (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0
      (evalShape (In := Vec arity) env
        ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).output m))
      (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative

/-- Mode-indexed `Std.WP.Triple` adapter for `step.synthesize PrimaryAdvice.userAdvice zi`. -/
private theorem stepSynthesize_augSpec (step : StepCircuitWithAdvice arity UserH)
    (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity))
    (pub0 : Env VestaFp → VestaFp)
    (zi : Vector (Lin VestaFp) arity)
    (post : Vector (Lin VestaFp) arity → CMode VestaFp (PrimaryAdvice arity UserH) → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi)
      (fun mode n =>
        (match mode with
          | .sound env =>
              ConstraintsHold env ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).ops n) →
                stepSpec.pre (evalShape env zi) →
                stepSpec.post (evalShape env zi)
                  (evalShape env ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).output n))
          | .complete h env =>
              evalShape (In := Vec arity) env zi = h.zi ∧
              PrimaryStepCompleteHook step h env (pub0 env)
          | .causal b =>
              b = false ∧
              OpsCausal n ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).ops n) ∧
              AllWires.all (T := Vec arity)
                (Lin.auxBelow (n + (step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).size n))
                ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).output n)) ∧
        ∀ zNext m, n ≤ m →
          (match mode with
            | .sound env => stepSpec.pre (evalShape env zi) → stepSpec.post (evalShape env zi) (evalShape env zNext)
            | .complete h env =>
                pub0 env = (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0
                  (evalShape (In := Vec arity) env zNext)
                  (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative
            | .causal b => b = false ∧ AllWires.all (T := Vec arity) (Lin.wfBelow false m) zNext) →
          post zNext mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  cases mode with
  | sound env =>
      intro hc
      exact hcont _ _ (Nat.le_add_right n _) (hpre hc)
  | complete h env =>
      intro hh
      obtain ⟨hc, hpub0⟩ := hpre.2 n zi hpre.1 hh
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) hpub0⟩
  | causal b =>
      obtain ⟨rfl, hc, hout⟩ := hpre
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _)
        ⟨rfl, LawfulShape.all_wfBelow_false_iff.mpr hout⟩⟩

/-- Assemble `primaryAugmentedProp` from the postconditions collected in `primaryAugmentedBody_triple`
(factored out so `primaryAugmentedBody_triple` stays well within default heartbeat limits). -/
private theorem primaryAugmentedProp_of_vc {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pubIO : Vector VestaFp 2}
    {ppDigest i isBase ri rNext secOut : VestaFp}
    {z0 zi zNext : Vector VestaFp arity}
    {U2 U2Folded U2Next : CycleRelaxedR1CSInstance 2 4 VestaFp}
    {u2 : CycleR1CSInstance 2 4 VestaFp}
    {commT2 : CurvePoint VestaFp}
    {hIn hOut : IVCHashOut 4 VestaFp}
    (hisBase : isBase = if i = 0 then 1 else 0)
    (hziBase : isBase = 0 ∨ zi = z0)
    (hhIn : hIn = primaryIVCHashOut ppDigest i z0 zi U2 ri)
    (hu2x0Rec : 1 - isBase = 0 ∨ u2.x[0] = hIn.hLimbs)
    (hOnC : onCurve Vesta.b u2.commW ∧ onCurve Vesta.b commT2)
    (hFreshX : ∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p)
    (hFold : CycleRunningValid Vesta.b 64 U2 →
      (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (rate := 2)
        (by omega) (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).post
        ⟨ppDigest, U2, u2, commT2⟩ U2Folded)
    (hSelU2Res : U2Next = if isBase = 1 then defaultCycleRelaxedInstance 2 4 else U2Folded)
    (hzNext : stepSpec.pre zi → stepSpec.post zi zNext)
    (hhOut : hOut = primaryIVCHashOut ppDigest (i + 1) z0 zNext U2Next rNext)
    (hPub0 : pubIO[0] = hOut.hNative)
    (hSecOut : secOut = if isBase = 1 then (0 : VestaFp) else ((limbsToNat 64 u2.x[1] : Nat) : VestaFp))
    (hPub1 : pubIO[1] = secOut) :
    primaryAugmentedProp stepSpec pubIO := by
  refine ⟨ppDigest, i, z0, zi, U2, u2, commT2, ri, rNext, U2Next, zNext,
    ?_, ?_, hOnC, hFreshX, ?_, hzNext, ?_⟩
  · intro hi0
    have his1 : isBase = 1 := by simp [hisBase, hi0]
    exact ⟨eq_of_cond_one hziBase his1, by simpa [his1] using hSelU2Res,
      by rw [hPub1, hSecOut, his1]; simp⟩
  · intro hiNe
    have his0 : isBase = 0 := by simp [hisBase, hiNe]
    have h1sub : (1 : VestaFp) - isBase = 1 := by simp [his0]
    have heq := eq_of_cond_one hu2x0Rec h1sub
    have hpub1Eq : pubIO[1] = ((limbsToNat 64 u2.x[1] : Nat) : VestaFp) := by
      rw [hPub1, hSecOut, his0]; simp
    have hltQ : limbsToNat 64 u2.x[1] < FieldModel.modulus VestaFp :=
      Nat.lt_trans (hFreshX 1 (by omega)).2 pasta_p_lt_vesta_modulus
    refine ⟨heq.trans (congrArg IVCHashOut.hLimbs hhIn), hpub1Eq, ?_⟩
    rw [hpub1Eq]
    exact FieldModel.toNat_natCast_of_lt hltQ
  · intro hiNe hrun
    have his0 : isBase = 0 := by simp [hisBase, hiNe]
    have hNextEq : U2Next = U2Folded := by simpa [his0] using hSelU2Res
    have hpost := hFold hrun
    simp only [cycleNovaNIFSVerifyCheckedSpec, limbsToNat_pLimbsVesta] at hpost
    obtain ⟨_, _, hEqF, hW', hE', hX', hU'⟩ := hpost
    rw [hNextEq]
    refine ⟨hEqF, ⟨hW', hE', fun j hj => (hX' j hj).1⟩, fun j hj => (hX' j hj).2, fun hnw => ?_⟩
    exact hU' ⟨Nat.lt_trans hnw pasta_p_lt_vesta_modulus, hnw⟩
  · exact hPub0.trans (congrArg IVCHashOut.hNative hhOut)

/-- Wrapper around `primaryAugmentedProp_of_vc` taking the raw `Lin`-level postconditions emitted
by `vcgen` in `primaryAugmentedBody_triple`. -/
private theorem primaryAugmentedProp_of_vc_lin
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {env : Env VestaFp} {pubIO : Vector (Lin VestaFp) 2}
    {ppDigest i isBase ri rNext secOut : Lin VestaFp}
    {z0 zi zNext : Vector (Lin VestaFp) arity}
    {U2 U2Folded U2Next : CycleRelaxedR1CSInstance 2 4 (Lin VestaFp)}
    {u2 : CycleR1CSInstance 2 4 (Lin VestaFp)}
    {commT2 : CurvePoint (Lin VestaFp)}
    {hIn hOut : IVCHashOut 4 (Lin VestaFp)}
    (hisBase : Lin.eval env isBase = if Lin.eval env i = 0 then 1 else 0)
    (hziBase : Lin.eval env isBase = 0 ∨
      evalShape (In := Vec arity) env zi = evalShape (In := Vec arity) env z0)
    (hhIn : (ivcStateHashSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (stateArity := arity)
      (ioArity := 2) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) 64 novaHashBits).post
      (evalShape env (IVCStateHashInput.mk ppDigest i z0 zi U2 ri))
      (evalShape (In := IVCHashOut 4) env hIn))
    (hu2x0Rec : Lin.eval env (1 - isBase) = 0 ∨
      evalShape (In := Limbs 4) env u2.x[0] = evalShape (In := Limbs 4) env hIn.hLimbs)
    (hNifsRes : (onCurve Vesta.b (evalShape (In := CurvePoint) env u2.commW) ∧
        onCurve Vesta.b (evalShape (In := CurvePoint) env commT2)) ∧
      (∀ j (hj : j < 2),
        limbsBounded 64 (evalShape (In := Limbs 4) env u2.x[j]) ∧
        limbsToNat 64 (evalShape (In := Limbs 4) env u2.x[j]) < limbsToNat 64 pLimbsVesta) ∧
      (CycleRunningValid Vesta.b 64 (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2) →
        (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (rate := 2)
          (by omega) (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).post
          (evalShape env (CycleNovaNIFSInput.mk ppDigest U2 u2 commT2))
          (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Folded)))
    (hSelU2Res : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next =
      if Lin.eval env isBase = 1
      then evalShape (In := CycleRelaxedR1CSInstance 2 4) env (defaultCycleRelaxedInstanceLin 2 4)
      else evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Folded)
    (hzNext : stepSpec.pre (evalShape (In := Vec arity) env zi) →
      stepSpec.post (evalShape (In := Vec arity) env zi) (evalShape (In := Vec arity) env zNext))
    (hhOut : (ivcStateHashSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (stateArity := arity)
      (ioArity := 2) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) 64 novaHashBits).post
      (evalShape env (IVCStateHashInput.mk ppDigest (i + 1) z0 zNext U2Next rNext))
      (evalShape (In := IVCHashOut 4) env hOut))
    (hPub0 : Lin.eval env pubIO[0] = Lin.eval env hOut.hNative)
    (hSecOut : Lin.eval env secOut =
      if Lin.eval env isBase = 1 then Lin.eval env 0 else Lin.eval env (limbsToField 64 u2.x[1]))
    (hPub1 : Lin.eval env pubIO[1] = Lin.eval env secOut) :
    primaryAugmentedProp stepSpec (evalShape (In := Vec 2) env pubIO) := by
  obtain ⟨hOnC, hFreshX, hFold⟩ := hNifsRes
  simp only [limbsToNat_pLimbsVesta] at hFreshX
  rw [evalShape_defaultCycleRelaxedInstanceLin] at hSelU2Res
  rw [Lin.eval_sub, Lin.eval_one] at hu2x0Rec
  rw [Lin.eval_zero, limbsToField_eval] at hSecOut
  have hhIn' : evalShape (In := IVCHashOut 4) env hIn =
      primaryIVCHashOut (Lin.eval env ppDigest) (Lin.eval env i)
        (Vector.map (Lin.eval env) z0) (Vector.map (Lin.eval env) zi)
        (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2) (Lin.eval env ri) := by
    rw [evalShape_ivcStateHashInput] at hhIn; exact hhIn.1
  have hhOut' : evalShape (In := IVCHashOut 4) env hOut =
      primaryIVCHashOut (Lin.eval env ppDigest) (Lin.eval env i + 1)
        (Vector.map (Lin.eval env) z0) (Vector.map (Lin.eval env) zNext)
        (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next) (Lin.eval env rNext) := by
    rw [evalShape_ivcStateHashInput, Lin.eval_add, Lin.eval_one] at hhOut; exact hhOut.1
  have hpub0' : (evalShape (In := Vec 2) env pubIO)[0] =
      (evalShape (In := IVCHashOut 4) env hOut).hNative := by
    rw [evalShape_vec, Vector.getElem_map]; exact hPub0
  have hpub1' : (evalShape (In := Vec 2) env pubIO)[1] = Lin.eval env secOut := by
    rw [evalShape_vec, Vector.getElem_map]; exact hPub1
  have hu2x0' : 1 - Lin.eval env isBase = 0 ∨
      (evalShape (In := CycleR1CSInstance 2 4) env u2).x[0] =
        (evalShape (In := IVCHashOut 4) env hIn).hLimbs := by
    rw [evalShape_cycleR1CS, Vector.getElem_map]; exact hu2x0Rec
  have hSecOut' : Lin.eval env secOut =
      if Lin.eval env isBase = 1 then (0 : VestaFp)
      else ((limbsToNat 64 (evalShape (In := CycleR1CSInstance 2 4) env u2).x[1] : Nat) : VestaFp) := by
    rw [evalShape_cycleR1CS, Vector.getElem_map]; exact hSecOut
  have hFreshX' : ∀ j (hj : j < 2),
      limbsBounded 64 (evalShape (In := CycleR1CSInstance 2 4) env u2).x[j] ∧
      limbsToNat 64 (evalShape (In := CycleR1CSInstance 2 4) env u2).x[j] < Pasta.p := by
    intro j hj; rw [evalShape_cycleR1CS, Vector.getElem_map]; exact hFreshX j hj
  have hFold' : CycleRunningValid Vesta.b 64 (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2) →
      (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (rate := 2)
        (by omega) (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).post
        ⟨Lin.eval env ppDigest, evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2,
          evalShape (In := CycleR1CSInstance 2 4) env u2, evalShape (In := CurvePoint) env commT2⟩
        (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Folded) := by
    intro hrun
    have hf := hFold hrun
    rw [evalShape_cycleNovaNIFSInput] at hf
    exact hf
  exact primaryAugmentedProp_of_vc (u2 := evalShape (In := CycleR1CSInstance 2 4) env u2)
    hisBase hziBase hhIn' hu2x0' hOnC hFreshX' hFold' hSelU2Res hzNext hhOut' hpub0' hSecOut' hpub1'

/-- Unified single-pass `Std.WP.Triple` for `primaryAugmentedBody step` covering:
- `.sound env`: soundness against `primaryAugmentedProp stepSpec`,
- `.complete h env`: completeness under `PrimaryStepCompleteHook` (instantiated by both
  `primaryAugmentedAdvice` and `exactPrimaryAdvice`),
- `.causal false`: `GadgetCausal` from `GadgetCausal (step.synthesize PrimaryAdvice.userAdvice)`. -/
private theorem primaryAugmentedBody_triple (step : StepCircuitWithAdvice arity UserH)
    (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity))
    (pubIO : Vector (Lin VestaFp) 2) :
    Std.WP.Triple (primaryAugmentedBody step pubIO)
      (fun mode n =>
        match mode with
        | .sound _ =>
            (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).Sound
              (step.synthesize (PrimaryAdvice.userAdvice (arity := arity)))
        | .complete h env =>
            (h.i = 0 → h.zi = h.z0) ∧
            (h.i ≠ 0 → h.u2.x[0] = (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs) ∧
            CycleRunningValid Vesta.b 64 h.U2 ∧
            (∀ j (hj : j < 2), limbsToNat 64 h.U2.x[j] < Pasta.p) ∧
            (onCurve Vesta.b h.u2.commW ∧ onCurve Vesta.b h.commT2) ∧
            (∀ j (hj : j < 2), limbsBounded 64 h.u2.x[j] ∧ limbsToNat 64 h.u2.x[j] < Pasta.p) ∧
            pubIO[1].eval env =
              (if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp)) ∧
            PrimaryStepCompleteHook step h env (pubIO[0].eval env)
        | .causal b =>
            b = false ∧
            GadgetCausal (F := VestaFp) (H := PrimaryAdvice arity UserH) (In := Vec arity)
              (Out := Vec arity) (step.synthesize (PrimaryAdvice.userAdvice (arity := arity))) ∧
            AllWires.all (T := Vec 2) (Lin.wfBelow false n) pubIO)
      (fun _ mode _ =>
        match mode with
        | .sound env => primaryAugmentedProp stepSpec (evalShape (In := Vec 2) env pubIO)
        | .complete _ _ | .causal _ => True)
      Std.WP.EStackEnd.mk := by
  have hHash := (vesta_ivcStateHashCompact_relocVerified (stateArity := arity) (ioArity := 2)
    (H := PrimaryAdvice arity UserH)).spec
  have hNifs := cycleNovaNIFSVerifyCheckedCompact_augSpec (by omega) Vesta.poseidonT3Params
    Vesta.b 64 66 pLimbsVesta 255 128 (by omega) vesta_two_pow_64_le limbsBounded_pLimbsVesta
    (vesta_cycleNovaNIFSVerifyCheckedCompact_relocVerified (arity := 2)
      (H := PrimaryAdvice arity UserH))
  have hStep := stepSynthesize_augSpec step stepSpec (fun env => pubIO[0].eval env)
  unfold primaryAugmentedBody
  vcgen [allocVec_spec, allocCycleRelaxed_spec, allocCycleR1CS_spec, allocCurvePoint_spec,
    condAssertVecEq_spec, condAssertLimbsEq_spec, hHash, hNifs, selectCycleRelaxed_spec, hStep,
    assertEq_curried_spec, select_curried_spec]
  all_goals
    clear hHash hNifs hStep
    cases ‹CMode VestaFp (PrimaryAdvice arity UserH)›
    all_goals first
      | (have _hb : Bool := by assumption
         clear _hb
         cases ‹Bool› <;>
           (dsimp only at *;
            try (first
              | (apply false_of_true_eq_false_and; assumption)
              | (intro _ _ _ _; rfl)
              | ((try simp only [allWires_ivcStateHashInput, allWires_cycleNovaNIFSInput,
                   Lin.wfBelow_add, Lin.wfBelow_sub, Lin.wfBelow_one, Lin.wfBelow_zero]);
                 repeat' (first
                   | trivial
                   | (exact Lurk.Nova.defaultCycleRelaxedInstanceLin_wfBelow _ _ _ _)
                   | (apply wfBelow_step; assumption; omega)
                   | (apply allWires_step; assumption; omega)
                   | (apply allWires_vec_step; assumption; omega)
                   | (apply allWires_vec_of_and; assumption; omega)
                   | (apply wfBelow_vec_of_and2; assumption; omega)
                   | (apply wfBelow_r1cs_x_step; assumption; omega)
                   | (apply wfBelow_ivcOut_nat_step; assumption; omega)
                   | (dsimp +zetaDelta only; apply wfBelow_limbsToField_r1cs_step; assumption; omega)
                   | (intro _ (_ : _ < _))
                   | (refine ⟨?_, ?_⟩));
                 done))))
      | (dsimp only at *; try trivial)
  case vc6.complete =>
    rename_i h env hPre _ hi hz0 hzi _ _ _ _ _ hisBase
    rw [hisBase, hi, hzi, hz0]
    exact if hi0 : h.i = 0 then Or.inr (hPre.1 hi0) else Or.inl (by simp [hi0])
  case vc8.complete =>
    rename_i h env hPre hpp hi hz0 hzi hU2 hu2 _ hri _ hisBase _ hhIn
    have hu2x0 := evalShape_cycleR1CS_x hu2 0 (by omega)
    have hInL : evalShape (In := Limbs 4) env hIn.hLimbs =
        (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs := by
      rw [evalShape_vec] at hz0 hzi
      rw [evalShape_ivcStateHashInput, evalShape_ivcHashOut, hpp, hi, hz0, hzi, hU2, hri] at hhIn
      exact congrArg IVCHashOut.hLimbs hhIn.1
    rw [Lin.eval_sub, Lin.eval_one, hisBase, hi, hu2x0, hInL]
    exact if hi0 : h.i = 0 then Or.inl (by simp [hi0]) else Or.inr (hPre.2.1 hi0)
  case vc9.complete =>
    rename_i h env hPre _ _ _ _ hU2 hu2 hcommT2 _ _ _ _ _ _
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      limbsToNat_pLimbsVesta, hU2, hu2, hcommT2]
    exact ⟨hPre.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1, hPre.2.2.2.1⟩
  case vc10.sound =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ hisBase _ _ _ _
    rw [hisBase]; exact IsBool.ite _
  case vc10.complete =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ hisBase _ _ _ _
    rw [hisBase]; exact IsBool.ite _
  case vc11.sound =>
    rename_i env hStepSound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    intro hc hpre
    exact hStepSound _ env _ hpre hc
  case vc11.complete =>
    rename_i h env hPre _ _ _ hzi _ _ _ _ _ _ _ _ _ _ _
    exact ⟨hzi, hPre.2.2.2.2.2.2.2⟩
  case vc11.causal.false =>
    rename_i hPre _ _ _ hzi _ _ _ _ _ _ _ _ _ _ _
    exact ⟨rfl, hPre.2.1 _ _ fun j hj => (hzi j hj).2.mono (by omega)⟩
  case vc13.complete =>
    rename_i h env hPre hpp hi hz0 _ hU2 hu2 hcommT2 _ hrNext hisBase _ _ _ hFold hSelU2Res hPub0Step hhOut
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      hpp, hU2, hu2, hcommT2] at hFold
    have hU2FoldedEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Folded =
        primaryNIFSFold h.ppDigest h.U2 h.u2 h.commT2 := hFold.2.2.1
    have hU2NextEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next =
        primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2 := by
      rw [hSelU2Res, hisBase, hi, evalShape_defaultCycleRelaxedInstanceLin, hU2FoldedEq]
      unfold primaryNextU2; by_cases hi0 : h.i = 0 <;> simp [hi0]
    have hOutNat : Lin.eval env hOut.hNative =
        (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0
          (evalShape (In := Vec arity) env zNext)
          (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative := by
      rw [evalShape_vec] at hz0
      rw [evalShape_ivcStateHashInput, evalShape_ivcHashOut, Lin.eval_add, Lin.eval_one,
        hpp, hi, hz0, hU2NextEq, hrNext] at hhOut
      exact congrArg IVCHashOut.hNative hhOut.1
    rw [hOutNat]; exact hPub0Step
  case vc14.sound =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ hisBase _ _ _ _ _ _ _ _
    rw [hisBase]; exact IsBool.ite _
  case vc14.complete =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ hisBase _ _ _ _ _ _ _ _
    rw [hisBase]; exact IsBool.ite _
  case vc15.complete =>
    rename_i h env hPre _ hi _ _ _ hu2 _ _ _ hisBase _ _ _ _ _ _ _ _ hSecOut
    have hu2x1 := evalShape_cycleR1CS_x hu2 1 (by omega)
    have hSecOutEq : Lin.eval env secOut =
        if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp) := by
      rw [hSecOut, hisBase, hi, Lin.eval_zero, limbsToField_eval, hu2x1]
      by_cases hi0 : h.i = 0 <;> simp [hi0]
    have hPub1 := hPre.2.2.2.2.2.2.1
    rw [hSecOutEq]; exact hPub1
  case vc16.sound =>
    rename_i env _ _ _ _ _ _ _ _ _ _ hisBase hziBase hhIn hu2x0Rec hNifsRes hSelU2Res hzNext hhOut hPub0 hSecOut hPub1
    exact primaryAugmentedProp_of_vc_lin hisBase hziBase hhIn hu2x0Rec hNifsRes hSelU2Res hzNext
      hhOut hPub0 hSecOut hPub1

theorem primaryAugmentedBody_sound {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    (primaryAugmentedSpec stepSpec).Sound (primaryAugmentedBody step) := by
  intro n env pubIO _ hc
  have hwp := (primaryAugmentedBody_triple step stepSpec pubIO).le_wp (.sound env) n
    hStep.verified_primary.sound
  rw [wp_circuit_eq] at hwp
  exact hwp hc

theorem primaryAugmentedBody_complete_exact {step : StepCircuitWithAdvice arity UserH}
    (n : Nat) (h : PrimaryAdvice arity UserH) (env : Env VestaFp) (pubIO : Vector (Lin VestaFp) 2)
    {zNext : Vector VestaFp arity}
    (hadv : exactPrimaryAdvice step h zNext (evalShape (In := Vec 2) env pubIO))
    (hh : Honest h env n ((primaryAugmentedBody step pubIO).ops n)) :
    ConstraintsHold env ((primaryAugmentedBody step pubIO).ops n) := by
  obtain ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hExact, hPub0Eq, hPub1Eq⟩ := hadv
  simp only [evalShape_vec, Vector.getElem_map] at hPub0Eq hPub1Eq
  have hwp := (primaryAugmentedBody_triple step
      ⟨fun _ => True, fun _ _ => True, fun _ _ => True⟩ pubIO).le_wp (.complete h env) n
    ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hPub1Eq, fun m zi hzi hhStep => by
      obtain ⟨hcStep, hzNextEq⟩ := hExact PrimaryAdvice.userAdvice m h env zi rfl hzi hhStep
      exact ⟨hcStep, hzNextEq.symm ▸ hPub0Eq⟩⟩
  rw [wp_circuit_eq] at hwp
  exact (hwp hh).1

theorem primaryAugmentedBody_complete {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    (primaryAugmentedSpec stepSpec).Complete (primaryAugmentedBody step) := by
  intro n h env pubIO _ _ hadv hh
  obtain ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hStepPre, hStepAdv, hPub0Eq, hPub1Eq⟩ := hadv
  simp only [evalShape_vec, Vector.getElem_map] at hPub0Eq hPub1Eq
  have hwp := (primaryAugmentedBody_triple step stepSpec pubIO).le_wp (.complete h env) n
    ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hPub1Eq, fun m zi hzi hhStep => by
      have hpre' : (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).pre
          (evalShape (In := Vec arity) env zi) := by simp only [Spec.mapAdvice_pre, hzi]; exact hStepPre
      have hadv' : (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).advice h
          (evalShape (In := Vec arity) env zi) := by simp only [Spec.mapAdvice_advice, hzi]; exact hStepAdv
      have hcStep := hStep.verified_primary.complete m h env zi hpre' hadv' hhStep
      have hpost' := hStep.verified_primary.sound m env zi hpre' hcStep
      simp only [Spec.mapAdvice_post, hzi] at hpost'
      exact ⟨hcStep, hPub0Eq _ hpost'⟩⟩
  rw [wp_circuit_eq] at hwp
  exact (hwp hh).1

theorem primaryAugmentedBody_causal {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    GadgetCausal (F := VestaFp) (H := PrimaryAdvice arity UserH) (In := Vec 2) (Out := UnitShape)
      (primaryAugmentedBody step) := by
  intro n pubIO hpubIO
  have hwp := (primaryAugmentedBody_triple step stepSpec pubIO).le_wp (.causal false) n
    ⟨rfl, hStep.verified_primary.causal, LawfulShape.all_wfBelow_false_iff.mpr hpubIO⟩
  rw [wp_circuit_eq] at hwp
  exact ⟨hwp.1, trivial⟩

/-- Bundled verification (`Sound`, `Complete`, `GadgetCausal`) for `primaryAugmentedBody step`
given `LawfulStepCircuit step stepSpec`. -/
theorem primaryAugmentedBody_verified {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    (primaryAugmentedSpec stepSpec).Verified (primaryAugmentedBody step) :=
  ⟨⟨primaryAugmentedBody_sound hStep, primaryAugmentedBody_complete hStep⟩,
   primaryAugmentedBody_causal hStep⟩

/-- Any valid `PrimaryAdvice` satisfies `primaryAugmentedSpec.prop` whenever `step` is a
`LawfulStepCircuit`. -/
theorem primaryAugmentedProp_of_advice {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {h : PrimaryAdvice arity UserH} {pubIO : Vector VestaFp 2}
    (hadv : primaryAugmentedAdvice stepSpec h pubIO) :
    primaryAugmentedProp stepSpec pubIO := by
  let wires := PubShape.pubWires (T := Vec 2) (F := VestaFp) 0
  let ops := (primaryAugmentedBody step wires).ops 0
  have hcausal : OpsCausal 0 ops :=
    (primaryAugmentedBody_causal hStep 0 wires (LawfulPubShape.pubWires_auxBelow (T := Vec 2) 0)).1
  let pub := PubShape.encodePub (T := Vec 2) pubIO
  let aux := (extractWitness ops).foldl (runWitStep h pub) #[]
  let env := Env.ofArrays pub aux
  have hsteps : StepsHonest h env 0 (extractWitness ops) :=
    foldl_runWitStep_stepsHonest h pub (extractWitness ops) #[]
      ((opsCausal_iff_witStepsCausal 0 ops).mp hcausal)
  have hh : Honest h env 0 ops := (honest_iff_stepsHonest h env 0 ops).mpr hsteps
  have heval : evalShape (In := Vec 2) env wires = pubIO :=
    LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 2) pubIO aux
  have ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hStepPre, hStepAdv, hPub0Eq, hPub1Eq⟩ := hadv
  simp only [← heval] at hPub0Eq hPub1Eq
  simp only [evalShape_vec, Vector.getElem_map] at hPub0Eq hPub1Eq
  have hwp := (primaryAugmentedBody_triple step stepSpec wires).le_wp (.complete h env) 0
    ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hPub1Eq, fun m zi hzi hhStep => by
      have hpre' : (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).pre
          (evalShape (In := Vec arity) env zi) := by simp only [Spec.mapAdvice_pre, hzi]; exact hStepPre
      have hadv' : (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).advice h
          (evalShape (In := Vec arity) env zi) := by simp only [Spec.mapAdvice_advice, hzi]; exact hStepAdv
      have hcStep := hStep.verified_primary.complete m h env zi hpre' hadv' hhStep
      have hpost' := hStep.verified_primary.sound m env zi hpre' hcStep
      simp only [Spec.mapAdvice_post, hzi] at hpost'
      exact ⟨hcStep, hPub0Eq _ hpost'⟩⟩
  rw [wp_circuit_eq] at hwp
  have hprop := primaryAugmentedBody_sound hStep 0 env wires trivial (hwp hh).1
  rwa [heval] at hprop

/-- For any `LawfulStepCircuit`, `compilePrimaryAugmented` reduces directly to
`compileWithPubShape (In := Vec 2) (primaryAugmentedBody step)` because `step.validateNoPub`
always succeeds (`LawfulStepCircuit.validateNoPub_ok`). -/
theorem compilePrimaryAugmented_eq_compileWithPubShape {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    compilePrimaryAugmented step =
      compileWithPubShape (In := Vec 2) (primaryAugmentedBody step) := by
  unfold compilePrimaryAugmented
  rw [hStep.validateNoPub_ok]
  rfl

/-- End-to-end compiled **Soundness** of `compilePrimaryAugmented`: for any `LawfulStepCircuit`,
any satisfying witness `aux` for public outputs `pubIO : Vector VestaFp 2` implies
`primaryAugmentedProp stepSpec pubIO`. -/
theorem compilePrimaryAugmented_sound {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c)
    {aux : Array VestaFp} {pubIO : Vector VestaFp 2}
    (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec 2) pubIO)) = true) :
    primaryAugmentedProp stepSpec pubIO := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  exact (primaryAugmentedBody_verified hStep).compilePub_sound_isSat hcomp haux trivial hsat

/-- End-to-end compiled **Soundness** of `compilePrimaryAugmented` on an arbitrary public-input
array `pub : Array VestaFp` of length `2`. -/
theorem compilePrimaryAugmented_sound_raw {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c)
    {aux pub : Array VestaFp}
    (haux : aux.size = c.shape.numAux)
    (hpub : pub.size = 2)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    primaryAugmentedProp stepSpec (PubShape.decodePub (T := Vec 2) pub 0) := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  exact (primaryAugmentedBody_verified hStep).compilePub_sound_isSat_raw hcomp haux hpub trivial
    hsat

/-- End-to-end compiled **Completeness** of `compilePrimaryAugmented`: for any `LawfulStepCircuit`,
honest witness generation `c.witgen h (encodePub pubIO)` satisfies the compiled Primary R1CS
whenever `h` satisfies `primaryAugmentedAdvice stepSpec h pubIO`. -/
theorem compilePrimaryAugmented_complete {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c)
    {h : PrimaryAdvice arity UserH} {pubIO : Vector VestaFp 2}
    (hadv : primaryAugmentedAdvice stepSpec h pubIO) :
    c.isSat h (PubShape.encodePub (T := Vec 2) pubIO) = true := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  exact (primaryAugmentedBody_verified hStep).compilePub_complete_isSat hcomp trivial
    (primaryAugmentedProp_of_advice hStep hadv) hadv

/-- End-to-end compiled **Completeness** of `compilePrimaryAugmented` under `exactPrimaryAdvice`
(`D78`, without requiring `StepDeterministic`). -/
theorem compilePrimaryAugmented_complete_exact {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c)
    {h : PrimaryAdvice arity UserH} {zNext : Vector VestaFp arity} {pubIO : Vector VestaFp 2}
    (hadv : exactPrimaryAdvice step h zNext pubIO) :
    c.isSat h (PubShape.encodePub (T := Vec 2) pubIO) = true := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  unfold compileWithPubShape Circuit.compile at hcomp
  obtain ⟨_, _, hwit, _, _, _, _, _⟩ := compileOps_spec hcomp
  let wires : Vector (Lin VestaFp) 2 := PubShape.pubWires (T := Vec 2) 0
  let ops := (primaryAugmentedBody step wires).ops 0
  let pub := PubShape.encodePub (T := Vec 2) pubIO
  let aux := c.witgen h pub
  let env := Env.ofArrays pub aux
  have haux : aux.size = c.shape.numAux := compileOps_witgen_size hcomp h pub
  have hpub : pub.size = PubShape.pubWidth (T := Vec 2) :=
    LawfulPubShape.encodePub_size (T := Vec 2) pubIO
  have hcausal : OpsCausal 0 ops :=
    (primaryAugmentedBody_causal hStep 0 wires
      (by intro i hi; simp [wires, PubShape.pubWires, allWires_single])).1
  have hauxEq : aux = (extractWitness ops).foldl (runWitStep h pub) #[] := by
    change c.witness.foldl (runWitStep h pub) #[] = _
    rw [← Array.foldl_toList, hwit]
  have hsteps : StepsHonest h env 0 (extractWitness ops) := by
    have h1 := foldl_runWitStep_stepsHonest h pub (extractWitness ops) #[]
      ((opsCausal_iff_witStepsCausal 0 ops).mp hcausal)
    simpa [env, hauxEq] using h1
  have hh : Honest h env 0 ops := (honest_iff_stepsHonest h env 0 ops).mpr hsteps
  have heval : evalShape (In := Vec 2) env wires = pubIO :=
    LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 2) pubIO aux
  have hc : ConstraintsHold env ops :=
    primaryAugmentedBody_complete_exact 0 h env wires (heval.symm ▸ hadv) hh
  have hsat := (compileOps_isSat_iff_constraintsHold hcomp haux hpub).mpr hc
  simpa [Compiled.isSat, Compiled.assignment, aux, pub] using hsat

/-- Base-case (`i = 0`) constructor for `primaryAugmentedAdvice` using `PrimaryAdvice.mkBase`. -/
theorem primaryAugmentedAdvice_mkBase {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (userAdvice : UserH) (ppDigest : VestaFp) (z0 : Vector VestaFp arity) (rNext pub0 : VestaFp)
    (hPre : stepSpec.pre z0)
    (hAdv : stepSpec.advice userAdvice z0)
    (hPub0 : ∀ zNext, stepSpec.post z0 zNext →
      pub0 = ivcHashPrimary ppDigest 1 z0 zNext (defaultCycleRelaxedInstance 2 4) rNext) :
    primaryAugmentedAdvice stepSpec
      (PrimaryAdvice.mkBase userAdvice ppDigest z0 rNext) #v[pub0, 0] := by
  refine ⟨fun _ => rfl, fun hne => absurd rfl hne,
    cycleRunningValid_default Vesta.b 64 2 4,
    fun j hj => by
      simp only [PrimaryAdvice.mkBase]
      rw [limbsToNat_defaultCycleRelaxedInstance]; decide,
    ⟨onCurve_inf Vesta.b, onCurve_inf Vesta.b⟩,
    fun j hj => by
      simp only [PrimaryAdvice.mkBase, defaultCycleR1CSInstance, Vector.getElem_replicate]
      exact ⟨limbsBounded_defaultZeroLimbs 64 4, by rw [limbsToNat_defaultZeroLimbs]; decide⟩,
    hPre, hAdv, fun zNext hPost => ?_, by simp [PrimaryAdvice.mkBase]⟩
  have h1 : (0 : VestaFp) + 1 = VestaFp.ofNat 1 := by
    rw [zero_add]
    exact (Nat.cast_one (R := VestaFp)).symm
  simpa [PrimaryAdvice.mkBase, primaryNextU2, ivcHashPrimary, ivcHashPrimaryOut,
    primaryIVCHashOut, h1] using hPub0 zNext hPost

/-- Base-case (`i = 0`) constructor for `exactPrimaryAdvice` using `PrimaryAdvice.mkBase` (`D78`). -/
theorem exactPrimaryAdvice_mkBase {step : StepCircuitWithAdvice arity UserH}
    (userAdvice : UserH) (ppDigest : VestaFp) (z0 zNext : Vector VestaFp arity) (rNext pub0 : VestaFp)
    (hExact : ExactHonestStep step userAdvice z0 zNext)
    (hPub0 : pub0 = ivcHashPrimary ppDigest 1 z0 zNext (defaultCycleRelaxedInstance 2 4) rNext) :
    exactPrimaryAdvice step
      (PrimaryAdvice.mkBase userAdvice ppDigest z0 rNext) zNext #v[pub0, 0] := by
  refine ⟨fun _ => rfl, fun hne => absurd rfl hne,
    cycleRunningValid_default Vesta.b 64 2 4,
    fun j hj => by
      simp only [PrimaryAdvice.mkBase]
      rw [limbsToNat_defaultCycleRelaxedInstance]; decide,
    ⟨onCurve_inf Vesta.b, onCurve_inf Vesta.b⟩,
    fun j hj => by
      simp only [PrimaryAdvice.mkBase, defaultCycleR1CSInstance, Vector.getElem_replicate]
      exact ⟨limbsBounded_defaultZeroLimbs 64 4, by rw [limbsToNat_defaultZeroLimbs]; decide⟩,
    hExact, ?_, by simp [PrimaryAdvice.mkBase]⟩
  have h1 : (0 : VestaFp) + 1 = VestaFp.ofNat 1 := by
    rw [zero_add]
    exact (Nat.cast_one (R := VestaFp)).symm
  simpa [PrimaryAdvice.mkBase, primaryNextU2, ivcHashPrimary, ivcHashPrimaryOut,
    primaryIVCHashOut, h1] using hPub0

/-- Convenience corollary: end-to-end **Soundness** of `compilePrimaryAugmentedPure` for a pure
`StepCircuit`. -/
theorem compilePrimaryAugmentedPure_sound {step : StepCircuit arity}
    {stepSpec : Spec VestaFp Unit (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step.withUnitAdvice stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity Unit)}
    (hcomp : compilePrimaryAugmentedPure step = .ok c)
    {aux : Array VestaFp} {pubIO : Vector VestaFp 2}
    (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec 2) pubIO)) = true) :
    primaryAugmentedProp stepSpec pubIO :=
  compilePrimaryAugmented_sound hStep hcomp haux hsat

/-- Convenience corollary: end-to-end **Completeness** of `compilePrimaryAugmentedPure` for a pure
`StepCircuit`. -/
theorem compilePrimaryAugmentedPure_complete {step : StepCircuit arity}
    {stepSpec : Spec VestaFp Unit (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step.withUnitAdvice stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity Unit)}
    (hcomp : compilePrimaryAugmentedPure step = .ok c)
    {h : PrimaryAdvice arity Unit} {pubIO : Vector VestaFp 2}
    (hadv : primaryAugmentedAdvice stepSpec h pubIO) :
    c.isSat h (PubShape.encodePub (T := Vec 2) pubIO) = true :=
  compilePrimaryAugmented_complete hStep hcomp hadv

end PrimaryAugmented

end Lurk.Nova
