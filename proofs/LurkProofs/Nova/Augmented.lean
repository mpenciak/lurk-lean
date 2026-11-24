module

public import LurkProofs.PastaField
public import LurkProofs.PublicInput
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.NovaFold
public import LurkProofs.Causality.NovaAugmented
public import LurkProofs.Nova.StepContract
public import Lurk.Nova.Augmented

/-!
# Formal Verification of Nova's Primary and Secondary Augmented Step Circuits (AUD-23(a), AUD-31)

Formally verifies both mutually recursive Nova IVC augmented step circuits in
`Lurk/Nova/Augmented.lean` (`secondaryAugmentedBody` over `PallasFp` and `primaryAugmentedBody`
over `VestaFp`) with zero `sorry` and standard Lean axioms only:

1. **Concrete Pasta parameter instantiations (AUD-31)**: machine-checks all numeric side conditions
   at `(w, cw, k, fullBits, challBits, hashBits) = (64, 66, 4, 255, 128, 250)` on both `VestaFp`
   (`m = Pasta.p`, `pLimbsVesta`) and `PallasFp` (`m = Pasta.q`, `qLimbsPallas`), instantiating
   `cycleNovaNIFSVerifyCheckedCompact_verified`, `ivcStateHashCompact_verified`, and
   `assertNativeMatchesLimbs_verified`.
2. **Witness-allocation lemmas**: causality (`OpsCausal` + `auxBelow`), trivial `ConstraintsHold`,
   and `Honest` evaluation equalities for `alloc` (advice-only), `allocVec`, `allocLimbs`,
   `allocCurvePoint`, `allocCycleRelaxed`, and `allocCycleR1CS`.
3. **Secondary augmented step circuit (`secondaryAugmentedBody`)**: defines `secondaryAugmentedSpec`
   (`AssertSpec PallasFp SecondaryAdvice (Vec 2)`), proves `secondaryAugmentedBody_verified`, and
   derives end-to-end `compileSecondaryAugmented_sound` and `compileSecondaryAugmented_complete`
   via `AssertSpec.Verified.compilePub_{sound,complete}_isSat`.
4. **Primary augmented step circuit (`primaryAugmentedBody step`)**: parameterized by any
   `LawfulStepCircuit step stepSpec` (`StepContract.lean`), defines `primaryAugmentedSpec stepSpec`
   (`AssertSpec VestaFp (PrimaryAdvice arity UserH) (Vec 2)`), proves `primaryAugmentedBody_verified`,
   and derives end-to-end `compilePrimaryAugmented_sound` and `compilePrimaryAugmented_complete`
   via `AssertSpec.Verified.compilePub_{sound,complete}_isSat`.
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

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

/-- Concrete verified instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `VestaFp` with
production Pasta parameters `(rate = 2, w = 64, cw = 66, k = 4, m = Pasta.p, fullBits = 255,
challBits = 128)` (AUD-31). -/
theorem vesta_cycleNovaNIFSVerifyCheckedCompact_verified {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).Verified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := VestaFp) (H := H) (rate := 2)
        (by omega) Vesta.poseidonT3Params Vesta.b 64 66 pLimbsVesta 255 128 (by omega)) :=
  cycleNovaNIFSVerifyCheckedCompact_verified (by omega) Vesta.poseidonT3Params Vesta.b 64 66
    pLimbsVesta 255 128 (by omega)
    (by decide) (by decide) vesta_two_pow_130_le limbsBounded_pLimbsVesta
    limbsToNat_pLimbsVesta_pos vesta_two_pow_65_le vesta_modulus_le_two_pow_255
    (by decide) two_pow_128_le_pLimbsVesta

/-- Concrete `Implements` instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `VestaFp`
(AUD-31). -/
theorem vesta_cycleNovaNIFSVerifyCheckedCompact_implements {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64 pLimbsVesta 128).Implements
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := VestaFp) (H := H) (rate := 2)
        (by omega) Vesta.poseidonT3Params Vesta.b 64 66 pLimbsVesta 255 128 (by omega)) :=
  vesta_cycleNovaNIFSVerifyCheckedCompact_verified.implements

/-- Concrete verified instantiation of `ivcStateHashCompact` on `VestaFp` (AUD-31). -/
theorem vesta_ivcStateHashCompact_verified {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := VestaFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) 64
        novaHashBits).Verified
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := VestaFp) (H := H)
        (rate := 2) (by omega) Vesta.poseidonT3Params) :=
  ivcStateHashCompact_verified (by omega) Vesta.poseidonT3Params
    vesta_modulus_le_two_pow_255 vesta_two_pow_250_le

/-- Concrete `Implements` instantiation of `ivcStateHashCompact` on `VestaFp` (AUD-31). -/
theorem vesta_ivcStateHashCompact_implements {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := VestaFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) 64
        novaHashBits).Implements
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := VestaFp) (H := H)
        (rate := 2) (by omega) Vesta.poseidonT3Params) :=
  vesta_ivcStateHashCompact_verified.implements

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

/-- Concrete verified instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `PallasFp` with
production Pasta parameters `(rate = 2, w = 64, cw = 66, k = 4, m = Pasta.q, fullBits = 255,
challBits = 128)` (AUD-31). -/
theorem pallas_cycleNovaNIFSVerifyCheckedCompact_verified {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := PallasFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Pallas.poseidonT3Params) Pallas.b 64 qLimbsPallas 128).Verified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := PallasFp) (H := H) (rate := 2)
        (by omega) Pallas.poseidonT3Params Pallas.b 64 66 qLimbsPallas 255 128 (by omega)) :=
  cycleNovaNIFSVerifyCheckedCompact_verified (by omega) Pallas.poseidonT3Params Pallas.b 64 66
    qLimbsPallas 255 128 (by omega)
    (by decide) (by decide) pallas_two_pow_130_le limbsBounded_qLimbsPallas
    limbsToNat_qLimbsPallas_pos pallas_two_pow_65_le pallas_modulus_le_two_pow_255
    (by decide) two_pow_128_le_qLimbsPallas

/-- Concrete `Implements` instantiation of `cycleNovaNIFSVerifyCheckedCompact` on `PallasFp`
(AUD-31). -/
theorem pallas_cycleNovaNIFSVerifyCheckedCompact_implements {arity : Nat} {H : Type} :
    (cycleNovaNIFSVerifyCheckedSpec (F := PallasFp) (H := H) (arity := arity) (rate := 2) (by omega)
        (poseidonPerm Pallas.poseidonT3Params) Pallas.b 64 qLimbsPallas 128).Implements
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := PallasFp) (H := H) (rate := 2)
        (by omega) Pallas.poseidonT3Params Pallas.b 64 66 qLimbsPallas 255 128 (by omega)) :=
  pallas_cycleNovaNIFSVerifyCheckedCompact_verified.implements

/-- Concrete verified instantiation of `ivcStateHashCompact` on `PallasFp` (AUD-31). -/
theorem pallas_ivcStateHashCompact_verified {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := PallasFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params) 64
        novaHashBits).Verified
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := PallasFp) (H := H)
        (rate := 2) (by omega) Pallas.poseidonT3Params) :=
  ivcStateHashCompact_verified (by omega) Pallas.poseidonT3Params
    pallas_modulus_le_two_pow_255 pallas_two_pow_250_le

/-- Concrete `Implements` instantiation of `ivcStateHashCompact` on `PallasFp` (AUD-31). -/
theorem pallas_ivcStateHashCompact_implements {stateArity ioArity : Nat} {H : Type} :
    (ivcStateHashSpec (F := PallasFp) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params) 64
        novaHashBits).Implements
      (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := PallasFp) (H := H)
        (rate := 2) (by omega) Pallas.poseidonT3Params) :=
  pallas_ivcStateHashCompact_verified.implements

/-- Concrete verified instantiation of `assertNativeMatchesLimbs 64 novaHashBits` on `PallasFp`
(AUD-31). -/
theorem pallas_assertNativeMatchesLimbs_verified {H : Type} :
    (assertNativeMatchesLimbsSpec (F := PallasFp) (H := H) (k := 4) 64 novaHashBits).Verified
      (fun xl => assertNativeMatchesLimbs (H := H) 64 novaHashBits xl.1 xl.2) :=
  assertNativeMatchesLimbs_verified 64 novaHashBits (by decide) pallas_two_pow_250_le
    pallas_two_pow_64_le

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

end RunningAndDefaults

/-! ## Witness Allocation Helpers: Causality, Constraints, and Honest Evaluation -/

section AllocProofs

variable {F H : Type} [PrimeField F]

omit [PrimeField F] in
private theorem limbs_auxBelow_mono {k m₁ m₂ : Nat} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.auxBelow m₁) x) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) x := by
  intro i hi
  exact (hx i hi).mono hle

omit [PrimeField F] in
private theorem curvePoint_auxBelow_mono' {m₁ m₂ : Nat} {p : CurvePoint (Lin F)}
    (hp : AllWires.all (Lin.auxBelow m₁) p) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) p :=
  ⟨hp.1.mono hle, hp.2.1.mono hle, hp.2.2.mono hle⟩

omit [PrimeField F] in
private theorem vec_auxBelow_mono {k m₁ m₂ : Nat} {v : Vector (Lin F) k}
    (hv : AllWires.all (T := Vec k) (Lin.auxBelow m₁) v) (hle : m₁ ≤ m₂) :
    AllWires.all (T := Vec k) (Lin.auxBelow m₂) v :=
  fun i hi => (hv i hi).mono hle

omit [PrimeField F] in
private theorem cycleRelaxed_auxBelow_mono {arity k m₁ m₂ : Nat}
    {U : CycleRelaxedR1CSInstance arity k (Lin F)}
    (hU : AllWires.all (Lin.auxBelow m₁) U) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) U :=
  ⟨curvePoint_auxBelow_mono' hU.1 hle, curvePoint_auxBelow_mono' hU.2.1 hle,
   hU.2.2.1.mono hle, fun j hj => limbs_auxBelow_mono (hU.2.2.2 j hj) hle⟩

omit [PrimeField F] in
private theorem cycleR1CS_auxBelow_mono {arity k m₁ m₂ : Nat}
    {u : CycleR1CSInstance arity k (Lin F)}
    (hu : AllWires.all (Lin.auxBelow m₁) u) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) u :=
  ⟨curvePoint_auxBelow_mono' hu.1 hle, fun j hj => limbs_auxBelow_mono (hu.2 j hj) hle⟩

omit [PrimeField F] in
private theorem mapList_causal_limbs_local {α : Type} {k : Nat}
    (n : Nat) (xs : List α) (f : α → Circuit F H (Limbs k (Lin F)))
    (hstep : ∀ x ∈ xs, ∀ m, n ≤ m →
      OpsCausal m ((f x).ops m) ∧
        AllWires.all (Lin.auxBelow (m + (f x).size m)) ((f x).output m)) :
    OpsCausal n ((Circuit.mapList xs f).ops n) ∧
      ∀ (i : Nat) (hi : i < ((Circuit.mapList xs f).output n).length),
        AllWires.all (Lin.auxBelow (n + (Circuit.mapList xs f).size n))
          (((Circuit.mapList xs f).output n)[i]) := by
  induction xs generalizing n with
  | nil =>
      refine ⟨by simp, fun i hi => ?_⟩
      simp at hi
  | cons x xs ih =>
      have h1 := hstep x (by simp) n (Nat.le_refl n)
      have hrest := ih (n + (f x).size n) (fun y hy m hm =>
        hstep y (by simp [hy]) m (Nat.le_trans (Nat.le_add_right _ _) hm))
      have hsz : (Circuit.mapList (x :: xs) f).size n =
          (f x).size n + (Circuit.mapList xs f).size (n + (f x).size n) := by
        simp [Circuit.size]
      refine ⟨?_, ?_⟩
      · simp only [Circuit.ops_mapList_cons, opsCausal_append, Circuit.allocCount_ops]
        exact ⟨h1.1, hrest.1⟩
      · intro i hi
        simp only [Circuit.output_mapList_cons, List.length_cons] at hi ⊢
        rw [hsz, ← Nat.add_assoc]
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero]
            exact limbs_auxBelow_mono h1.2 (Nat.le_add_right _ _)
        | succ j =>
            simp only [List.getElem_cons_succ]
            exact hrest.2 j (by simpa [Circuit.length_output_mapList] using Nat.lt_of_succ_lt_succ hi)

omit [PrimeField F] in
private theorem output_mapList_get_of_honest {α β : Type}
    (h : H) (env : Env F) (n : Nat)
    (xs : List α) (f : α → Circuit F H β) (R : α → β → Prop)
    (hh : Honest h env n ((Circuit.mapList xs f).ops n))
    (heval : ∀ x ∈ xs, ∀ m, Honest h env m ((f x).ops m) → R x ((f x).output m))
    (i : Nat) (hi : i < xs.length) :
    R xs[i] (((Circuit.mapList xs f).output n)[i]'(by rw [Circuit.length_output_mapList]; exact hi)) := by
  induction xs generalizing n i with
  | nil => cases hi
  | cons x xs ih =>
      simp only [Circuit.ops_mapList_cons, honest_append, Circuit.allocCount_ops] at hh
      cases i with
      | zero =>
          simpa [Circuit.output_mapList_cons] using heval x (by simp) n hh.1
      | succ j =>
          have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
          simpa [Circuit.output_mapList_cons] using
            ih (n + (f x).size n) hh.2 (fun y hy => heval y (by simp [hy])) j hj

omit [PrimeField F] in
private theorem output_mapVec_get_of_honest {α β : Type} {k : Nat}
    (h : H) (env : Env F) (n : Nat)
    (xs : Vector α k) (f : α → Circuit F H β) (R : α → β → Prop)
    (hh : Honest h env n ((Circuit.mapVec xs f).ops n))
    (heval : ∀ (i : Nat) (hi : i < k), ∀ m, Honest h env m ((f xs[i]).ops m) → R xs[i] ((f xs[i]).output m))
    (i : Nat) (hi : i < k) :
    R xs[i] ((Circuit.mapVec xs f).output n)[i] := by
  have hh' : Honest h env n ((Circuit.mapList xs.toList f).ops n) := by
    simpa [Circuit.ops_mapVec] using hh
  have hget := output_mapList_get_of_honest h env n xs.toList f R hh'
    (fun x hx m hm => by
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hjk : j < k := by simpa using hj
      have hxj : xs.toList[j] = xs[j] := by simp
      rw [hxj] at hm ⊢
      exact heval j hjk m hm)
    i (by simpa using hi)
  have hxi : xs.toList[i]'(by simpa using hi) = xs[i] := by simp
  have hout : ((Circuit.mapVec xs f).output n)[i] =
      ((Circuit.mapList xs.toList f).output n)[i]'(by
        rw [Circuit.length_output_mapList]; simpa using hi) := by
    simp [← Circuit.toList_output_mapVec]
  rw [hxi, ← hout] at hget
  exact hget

/-! ### Scalar `alloc` (advice-only) -/

theorem constraintsHold_allocConst (get : H → F) (env : Env F) (n : Nat) :
    ConstraintsHold env ((alloc (F := F) (H := H) fun h _ => get h).ops n) := by
  simp [ops_alloc]

theorem honest_eval_allocConst (get : H → F) (h : H) (env : Env F) (n : Nat)
    (hh : Honest h env n ((alloc (F := F) (H := H) fun h _ => get h).ops n)) :
    ((alloc (F := F) (H := H) fun h _ => get h).output n).eval env = get h := by
  simp [ops_alloc, output_alloc] at hh ⊢
  exact hh

omit [PrimeField F] in
theorem allocConst_causal (get : H → F) (n : Nat) :
    OpsCausal n ((alloc (F := F) (H := H) fun h _ => get h).ops n) ∧
      ((alloc (F := F) (H := H) fun h _ => get h).output n).auxBelow
        (n + (alloc (F := F) (H := H) fun h _ => get h).size n) := by
  simp [GenCausal]

/-! ### `allocVec` -/

theorem constraintsHold_allocVec (k : Nat) (get : H → Vector F k) (env : Env F) (n : Nat) :
    ConstraintsHold env ((allocVec (F := F) (H := H) k get).ops n) := by
  simp [allocVec]

theorem honest_eval_allocVec (k : Nat) (get : H → Vector F k) (h : H) (env : Env F) (n : Nat)
    (hh : Honest h env n ((allocVec (F := F) (H := H) k get).ops n)) :
    evalShape (In := Vec k) env ((allocVec (F := F) (H := H) k get).output n) = get h := by
  simpa [allocVec] using evalShape_allocN_of_honest h env n k (fun h _ => get h) hh

omit [PrimeField F] in
theorem allocVec_causal (k : Nat) (get : H → Vector F k) (n : Nat) :
    OpsCausal n ((allocVec (F := F) (H := H) k get).ops n) ∧
      AllWires.all (T := Vec k)
        (Lin.auxBelow (n + (allocVec (F := F) (H := H) k get).size n))
        ((allocVec (F := F) (H := H) k get).output n) := by
  refine ⟨by simp [allocVec, GenCausal], fun i hi => ?_⟩
  simp [allocVec, allWires_single]
  omega

/-! ### `allocLimbs` -/

theorem constraintsHold_allocLimbs (k : Nat) (get : H → Limbs k F) (env : Env F) (n : Nat) :
    ConstraintsHold env ((allocLimbs (F := F) (H := H) k get).ops n) := by
  simp [allocLimbs]

theorem honest_eval_allocLimbs (k : Nat) (get : H → Limbs k F) (h : H) (env : Env F) (n : Nat)
    (hh : Honest h env n ((allocLimbs (F := F) (H := H) k get).ops n)) :
    evalShape (In := Limbs k) env ((allocLimbs (F := F) (H := H) k get).output n) = get h := by
  simp only [allocLimbs, Circuit.honest_bind_eq, Circuit.ops_pure, honest_nil, and_true] at hh
  have hv := evalShape_allocN_of_honest h env n k (fun h _ => (get h).limbs) hh
  simp only [allocLimbs, Circuit.output_bind_eq, Circuit.output_pure, evalShape_limbs]
  simp only [evalShape_vec] at hv
  cases hget : get h with
  | mk limbs =>
      rw [hget] at hv
      exact congrArg Limbs.mk hv

omit [PrimeField F] in
theorem allocLimbs_causal (k : Nat) (get : H → Limbs k F) (n : Nat) :
    OpsCausal n ((allocLimbs (F := F) (H := H) k get).ops n) ∧
      AllWires.all (T := Limbs k)
        (Lin.auxBelow (n + (allocLimbs (F := F) (H := H) k get).size n))
        ((allocLimbs (F := F) (H := H) k get).output n) := by
  refine ⟨by simp [allocLimbs, GenCausal], fun i hi => ?_⟩
  simp [allocLimbs]
  omega

/-! ### `allocCurvePoint` -/

theorem constraintsHold_allocCurvePoint (get : H → CurvePoint F) (env : Env F) (n : Nat) :
    ConstraintsHold env ((allocCurvePoint (F := F) (H := H) get).ops n) := by
  simp [allocCurvePoint]

theorem honest_eval_allocCurvePoint (get : H → CurvePoint F) (h : H) (env : Env F) (n : Nat)
    (hh : Honest h env n ((allocCurvePoint (F := F) (H := H) get).ops n)) :
    evalShape (In := CurvePoint) env ((allocCurvePoint (F := F) (H := H) get).output n) = get h := by
  simp only [allocCurvePoint, Circuit.honest_bind_eq, Circuit.ops_pure, honest_nil, and_true] at hh
  have h0 := eval_allocN_get_of_honest n h env 3 _ hh 0 (by omega)
  have h1 := eval_allocN_get_of_honest n h env 3 _ hh 1 (by omega)
  have h2 := eval_allocN_get_of_honest n h env 3 _ hh 2 (by omega)
  simp only [allocCurvePoint, Circuit.output_bind_eq, Circuit.output_pure, evalShape_curvePoint]
  cases hget : get h with
  | mk x y isInf =>
      simp only [hget, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ] at h0 h1 h2
      rw [h0, h1, h2]

omit [PrimeField F] in
theorem allocCurvePoint_causal (get : H → CurvePoint F) (n : Nat) :
    OpsCausal n ((allocCurvePoint (F := F) (H := H) get).ops n) ∧
      AllWires.all (T := CurvePoint)
        (Lin.auxBelow (n + (allocCurvePoint (F := F) (H := H) get).size n))
        ((allocCurvePoint (F := F) (H := H) get).output n) := by
  refine ⟨by simp [allocCurvePoint, GenCausal], ?_⟩
  simp [allocCurvePoint, allWires_curvePoint]

/-! ### `allocCycleRelaxed` -/

theorem constraintsHold_allocCycleRelaxed (arity k : Nat)
    (get : H → CycleRelaxedR1CSInstance arity k F) (env : Env F) (n : Nat) :
    ConstraintsHold env ((allocCycleRelaxed (F := F) (H := H) arity k get).ops n) := by
  simp only [allocCycleRelaxed, Circuit.constraintsHold_bind_eq,
    constraintsHold_allocCurvePoint, constraintsHold_allocConst, Circuit.ops_pure,
    constraintsHold_nil, true_and, and_true]
  rw [Circuit.ops_mapVec]
  let f : Fin arity → Circuit F H (Limbs k (Lin F)) := fun j =>
    allocLimbs k fun h => (get h).x[j]
  suffices ∀ (xs : List (Fin arity)) (m : Nat),
      ConstraintsHold env ((Circuit.mapList xs f).ops m) by
    exact this _ _
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons j rest ih =>
      intro m
      simp only [Circuit.ops_mapList_cons, constraintsHold_append]
      exact ⟨constraintsHold_allocLimbs k _ env m, ih _⟩

theorem honest_eval_allocCycleRelaxed (arity k : Nat)
    (get : H → CycleRelaxedR1CSInstance arity k F) (h : H) (env : Env F) (n : Nat)
    (hh : Honest h env n ((allocCycleRelaxed (F := F) (H := H) arity k get).ops n)) :
    evalShape (In := CycleRelaxedR1CSInstance arity k) env
      ((allocCycleRelaxed (F := F) (H := H) arity k get).output n) = get h := by
  dsimp only [allocCycleRelaxed] at hh ⊢
  simp only [Circuit.honest_bind_eq, Circuit.output_bind_eq, Circuit.ops_pure, honest_nil,
    Circuit.output_pure, and_true] at hh ⊢
  obtain ⟨hhW, hhE, hhu, hhx⟩ := hh
  have hW := honest_eval_allocCurvePoint (fun h => (get h).commW) h env n hhW
  have hE := honest_eval_allocCurvePoint (fun h => (get h).commE) h env _ hhE
  have hu := honest_eval_allocConst (fun h => (get h).u) h env _ hhu
  have hxGet := output_mapVec_get_of_honest h env _ (Vector.ofFn (n := arity) id)
    (fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j])
    (fun j out => evalShape (In := Limbs k) env out = (get h).x[j])
    hhx (fun i hi m hhm =>
      honest_eval_allocLimbs k (fun h => (get h).x[(Vector.ofFn (n := arity) id)[i]]) h env m hhm)
  simp only [evalShape_cycleRelaxedR1CS]
  cases hget : get h with
  | mk commW commE u x =>
      rw [hget] at hW hE hu
      refine CycleRelaxedR1CSInstance.ext hW hE hu ?_
      apply Vector.ext
      intro j hj
      have hj' := hxGet j hj
      simp only [Vector.getElem_map, Vector.getElem_ofFn, id_eq, hget] at hj' ⊢
      exact hj'

omit [PrimeField F] in
theorem allocCycleRelaxed_causal (arity k : Nat)
    (get : H → CycleRelaxedR1CSInstance arity k F) (n : Nat) :
    OpsCausal n ((allocCycleRelaxed (F := F) (H := H) arity k get).ops n) ∧
      AllWires.all (T := CycleRelaxedR1CSInstance arity k)
        (Lin.auxBelow (n + (allocCycleRelaxed (F := F) (H := H) arity k get).size n))
        ((allocCycleRelaxed (F := F) (H := H) arity k get).output n) := by
  dsimp only [allocCycleRelaxed]
  let Qout : Nat → CycleRelaxedR1CSInstance arity k (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (allocCurvePoint_causal (fun h => (get h).commW) n) fun m1 commW hm01 hW => ?_
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (allocCurvePoint_causal (fun h => (get h).commE) m1) fun m2 commE hm12 hE => ?_
  refine causal_bind_lin (Q := Qout)
    (allocConst_causal (fun h => (get h).u) m2) fun m3 u hm23 hu => ?_
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  let xs : Vector (Fin arity) arity := Vector.ofFn id
  have hmap := mapList_causal_limbs_local m3 xs.toList
    (fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j])
    (fun j _ m _ => allocLimbs_causal k (fun h => (get h).x[j]) m)
  have hvec : OpsCausal m3 ((Circuit.mapVec xs
      fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).ops m3) ∧
      AllWires.all (T := VecOf (Limbs k) arity)
        (Lin.auxBelow (m3 + (Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).size m3))
        ((Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).output m3) := by
    refine ⟨?_, ?_⟩
    · rw [Circuit.ops_mapVec]; exact hmap.1
    · intro j hj
      have hget : ((Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).output m3)[j] =
          ((Circuit.mapList xs.toList
            fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).output m3)[j]'(by
              rw [Circuit.length_output_mapList]; simpa using hj) := by
        simp [← Circuit.toList_output_mapVec]
      have hsz : (Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).size m3 =
          (Circuit.mapList xs.toList
            fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).size m3 := by
        simp [Circuit.size, Circuit.ops_mapVec]
      rw [hget, hsz]
      exact hmap.2 j (by rw [Circuit.length_output_mapList]; simpa using hj)
  refine causal_bind (P := fun m v => AllWires.all (T := VecOf (Limbs k) arity) (Lin.auxBelow m) v)
    (Q := Qout) hvec fun m4 x hm34 hx => ?_
  have hm14 : m1 ≤ m4 := Nat.le_trans hm13 hm34
  have hm24 : m2 ≤ m4 := Nat.le_trans hm23 hm34
  simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
    Qout, allWires_cycleRelaxedR1CS]
  exact ⟨curvePoint_auxBelow_mono' hW hm14, curvePoint_auxBelow_mono' hE hm24,
    hu.mono hm34, hx⟩

/-! ### `allocCycleR1CS` -/

theorem constraintsHold_allocCycleR1CS (arity k : Nat)
    (get : H → CycleR1CSInstance arity k F) (env : Env F) (n : Nat) :
    ConstraintsHold env ((allocCycleR1CS (F := F) (H := H) arity k get).ops n) := by
  simp only [allocCycleR1CS, Circuit.constraintsHold_bind_eq,
    constraintsHold_allocCurvePoint, Circuit.ops_pure, constraintsHold_nil, true_and, and_true]
  rw [Circuit.ops_mapVec]
  let f : Fin arity → Circuit F H (Limbs k (Lin F)) := fun j =>
    allocLimbs k fun h => (get h).x[j]
  suffices ∀ (xs : List (Fin arity)) (m : Nat),
      ConstraintsHold env ((Circuit.mapList xs f).ops m) by
    exact this _ _
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons j rest ih =>
      intro m
      simp only [Circuit.ops_mapList_cons, constraintsHold_append]
      exact ⟨constraintsHold_allocLimbs k _ env m, ih _⟩

theorem honest_eval_allocCycleR1CS (arity k : Nat)
    (get : H → CycleR1CSInstance arity k F) (h : H) (env : Env F) (n : Nat)
    (hh : Honest h env n ((allocCycleR1CS (F := F) (H := H) arity k get).ops n)) :
    evalShape (In := CycleR1CSInstance arity k) env
      ((allocCycleR1CS (F := F) (H := H) arity k get).output n) = get h := by
  dsimp only [allocCycleR1CS] at hh ⊢
  simp only [Circuit.honest_bind_eq, Circuit.output_bind_eq, Circuit.ops_pure, honest_nil,
    Circuit.output_pure, and_true] at hh ⊢
  obtain ⟨hhW, hhx⟩ := hh
  have hW := honest_eval_allocCurvePoint (fun h => (get h).commW) h env n hhW
  have hxGet := output_mapVec_get_of_honest h env _ (Vector.ofFn (n := arity) id)
    (fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j])
    (fun j out => evalShape (In := Limbs k) env out = (get h).x[j])
    hhx (fun i hi m hhm =>
      honest_eval_allocLimbs k (fun h => (get h).x[(Vector.ofFn (n := arity) id)[i]]) h env m hhm)
  simp only [evalShape_cycleR1CS]
  cases hget : get h with
  | mk commW x =>
      rw [hget] at hW
      have hxEq : Vector.map (evalShape (In := Limbs k) env)
          ((Circuit.mapVec (Vector.ofFn id) fun j : Fin arity =>
              allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).output
            (n + (allocCurvePoint fun h => (get h).commW).size n)) = x := by
        apply Vector.ext
        intro j hj
        have hj' := hxGet j hj
        simp only [Vector.getElem_map, Vector.getElem_ofFn, id_eq, hget] at hj' ⊢
        exact hj'
      rw [hW, hxEq]

omit [PrimeField F] in
theorem allocCycleR1CS_causal (arity k : Nat)
    (get : H → CycleR1CSInstance arity k F) (n : Nat) :
    OpsCausal n ((allocCycleR1CS (F := F) (H := H) arity k get).ops n) ∧
      AllWires.all (T := CycleR1CSInstance arity k)
        (Lin.auxBelow (n + (allocCycleR1CS (F := F) (H := H) arity k get).size n))
        ((allocCycleR1CS (F := F) (H := H) arity k get).output n) := by
  dsimp only [allocCycleR1CS]
  let Qout : Nat → CycleR1CSInstance arity k (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (allocCurvePoint_causal (fun h => (get h).commW) n) fun m1 commW hm01 hW => ?_
  let xs : Vector (Fin arity) arity := Vector.ofFn id
  have hmap := mapList_causal_limbs_local m1 xs.toList
    (fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j])
    (fun j _ m _ => allocLimbs_causal k (fun h => (get h).x[j]) m)
  have hvec : OpsCausal m1 ((Circuit.mapVec xs
      fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).ops m1) ∧
      AllWires.all (T := VecOf (Limbs k) arity)
        (Lin.auxBelow (m1 + (Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).size m1))
        ((Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).output m1) := by
    refine ⟨?_, ?_⟩
    · rw [Circuit.ops_mapVec]; exact hmap.1
    · intro j hj
      have hget : ((Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).output m1)[j] =
          ((Circuit.mapList xs.toList
            fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).output m1)[j]'(by
              rw [Circuit.length_output_mapList]; simpa using hj) := by
        simp [← Circuit.toList_output_mapVec]
      have hsz : (Circuit.mapVec xs
          fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).size m1 =
          (Circuit.mapList xs.toList
            fun j : Fin arity => allocLimbs (F := F) (H := H) k fun h => (get h).x[j]).size m1 := by
        simp [Circuit.size, Circuit.ops_mapVec]
      rw [hget, hsz]
      exact hmap.2 j (by rw [Circuit.length_output_mapList]; simpa using hj)
  refine causal_bind (P := fun m v => AllWires.all (T := VecOf (Limbs k) arity) (Lin.auxBelow m) v)
    (Q := Qout) hvec fun m2 x hm12 hx => ?_
  simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
    Qout, allWires_cycleR1CS]
  exact ⟨curvePoint_auxBelow_mono' hW hm12, hx⟩

end AllocProofs

/-! ## Compositional Bind Helpers for Augmented Circuit Proofs -/

section BindHelpers

private theorem bind_alloc_sound {F H α : Type} [PrimeField F] {n : Nat} {env : Env F}
    {c : Circuit F H α} {f : α → Circuit F H Unit} {P : Prop}
    (hc : ConstraintsHold env ((Bind.bind c f).ops n))
    (hf : ∀ (a : α) (m : Nat), ConstraintsHold env ((f a).ops m) → P) : P := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  exact hf (c.output n) (n + c.size n) hc.2

private theorem bind_sound_unit {F H : Type} [PrimeField F] {In Out : Type → Type}
    [Shape In] [Shape Out] {n : Nat} {env : Env F}
    {g : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hs : Sound g S)
    {x : In (Lin F)} {f : Out (Lin F) → Circuit F H Unit} {P : Prop}
    (hc : ConstraintsHold env ((Bind.bind (g x) f).ops n))
    (hpre : S.pre (evalShape env x))
    (hf : ∀ (y : Out (Lin F)) (m : Nat),
      S.post (evalShape env x) (evalShape env y) →
      ConstraintsHold env ((f y).ops m) → P) : P := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  exact hf ((g x).output n) (n + (g x).size n) (hs n env x hpre hc.1) hc.2

private theorem bind_cond_sound_unit {F H : Type} [PrimeField F] {In Out : Type → Type}
    [Shape In] [Shape Out] {n : Nat} {env : Env F}
    {g : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    {x : In (Lin F)} {f : Out (Lin F) → Circuit F H Unit} {P : Prop}
    (hs : Sound g S)
    (hc : ConstraintsHold env ((Bind.bind (g x) f).ops n))
    (hf : ∀ (y : Out (Lin F)) (m : Nat),
      (S.pre (evalShape env x) → S.post (evalShape env x) (evalShape env y)) →
      ConstraintsHold env ((f y).ops m) → P) : P := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  exact hf ((g x).output n) (n + (g x).size n) (fun hpre => hs n env x hpre hc.1) hc.2

private theorem bind_assert_sound {F H : Type} [PrimeField F] {In : Type → Type}
    [Shape In] {n : Nat} {env : Env F}
    {g : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hs : A.Sound g)
    {x : In (Lin F)} {f : Unit → Circuit F H Unit} {P : Prop}
    (hc : ConstraintsHold env ((Bind.bind (g x) f).ops n))
    (hpre : A.pre (evalShape env x))
    (hf : ∀ (m : Nat), A.prop (evalShape env x) → ConstraintsHold env ((f ()).ops m) → P) : P := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  exact hf (n + (g x).size n) (hs n env x hpre hc.1) hc.2

private theorem bind_nifs_sound {F H : Type} [FieldModel F] {arity k rate : Nat} (hr : 0 < rate)
    {params : PoseidonParams F (rate + 1)} {b : F} {w cw : Nat} {mLimbs : Limbs k F}
    {fullBits challBits : Nat} {hle : challBits ≤ fullBits}
    {n : Nat} {env : Env F}
    {inp : CycleNovaNIFSInput arity k (Lin F)}
    {f : CycleRelaxedR1CSInstance arity k (Lin F) → Circuit F H Unit} {P : Prop}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hs : Sound (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle)
      (cycleNovaNIFSVerifyCheckedSpec hr (poseidonPerm params) b w mLimbs challBits))
    (hc : ConstraintsHold env ((Bind.bind
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle inp) f).ops n))
    (hf : ∀ (out : CycleRelaxedR1CSInstance arity k (Lin F)) (m : Nat),
      (onCurve b (evalShape (In := CurvePoint) env inp.fresh.commW) ∧
        onCurve b (evalShape (In := CurvePoint) env inp.commT)) →
      (∀ j (hj : j < arity),
        limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
        limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs) →
      (CycleRunningValid b w (evalShape (In := CycleRelaxedR1CSInstance arity k) env inp.running) →
        (cycleNovaNIFSVerifyCheckedSpec (H := H) hr (poseidonPerm params) b w mLimbs challBits).post
          (evalShape (In := CycleNovaNIFSInput arity k) env inp)
          (evalShape (In := CycleRelaxedR1CSInstance arity k) env out)) →
      ConstraintsHold env ((f out).ops m) → P) : P := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  have hchecks := cycleNovaNIFSVerifyCheckedCompact_proverChecks_sound hr params b w cw mLimbs
    fullBits challBits hle hw hmBd n env inp hc.1
  exact hf _ _ hchecks.1 hchecks.2 (fun hrun => hs n env inp hrun hc.1) hc.2

private theorem bind_alloc_lin_complete {F H : Type} [PrimeField F] {n : Nat} {h : H} {env : Env F}
    {get : H → F} {f : Lin F → Circuit F H Unit}
    (hh : Honest h env n ((Bind.bind (alloc fun h _ => get h) f).ops n))
    (hf : ∀ (a : Lin F) (m : Nat), a.eval env = get h → Honest h env m ((f a).ops m) →
      ConstraintsHold env ((f a).ops m)) :
    ConstraintsHold env ((Bind.bind (alloc fun h _ => get h) f).ops n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  exact ⟨constraintsHold_allocConst get env n,
    hf _ (n + (alloc fun h _ => get h).size n) (honest_eval_allocConst get h env n hh.1) hh.2⟩

private theorem bind_alloc_shape_complete {F H : Type} [PrimeField F] {Out : Type → Type} [Shape Out]
    {n : Nat} {h : H} {env : Env F}
    {c : Circuit F H (Out (Lin F))} {val : Out F} {f : Out (Lin F) → Circuit F H Unit}
    (hc : ∀ m, ConstraintsHold env (c.ops m))
    (heval : ∀ m, Honest h env m (c.ops m) → evalShape (In := Out) env (c.output m) = val)
    (hh : Honest h env n ((Bind.bind c f).ops n))
    (hf : ∀ (a : Out (Lin F)) (m : Nat), evalShape (In := Out) env a = val →
      Honest h env m ((f a).ops m) → ConstraintsHold env ((f a).ops m)) :
    ConstraintsHold env ((Bind.bind c f).ops n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  exact ⟨hc n, hf (c.output n) (n + c.size n) (heval n hh.1) hh.2⟩

private theorem bind_assert_complete {F H : Type} [PrimeField F] {In : Type → Type}
    [Shape In] {n : Nat} {h : H} {env : Env F}
    {g : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hcomp : A.Complete g)
    {x : In (Lin F)} {f : Unit → Circuit F H Unit}
    (hh : Honest h env n ((Bind.bind (g x) f).ops n))
    (hpre : A.pre (evalShape env x))
    (hprop : A.prop (evalShape env x))
    (hadv : A.advice h (evalShape env x))
    (hf : ∀ (m : Nat), Honest h env m ((f ()).ops m) →
      ConstraintsHold env ((f ()).ops m)) :
    ConstraintsHold env ((Bind.bind (g x) f).ops n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  exact ⟨hcomp n h env x hpre hprop hadv hh.1, hf (n + (g x).size n) hh.2⟩

private theorem limbsToField_auxBelow {F : Type} [PrimeField F] (w : Nat) {k n : Nat}
    {x : Limbs k (Lin F)} (hx : AllWires.all (Lin.auxBelow n) x) :
    (limbsToField w x).auxBelow n := by
  have h := (limbsToFieldGadget_causal (F := F) (H := Unit) w n x hx).2
  simpa [limbsToFieldGadget, Circuit.output_pure, Circuit.size_pure] using h

end BindHelpers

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
`pubIO : Vector PallasFp 2`: there exist private witnesses
`(ppDigest, i, U1, u1, commT1, ri, rNext, U1Next)` satisfying:
- base case (`i = 0`): `U1 = defaultCycleRelaxedInstance 2 4` and `u1.x[1] = defaultZeroLimbs 4`;
- recursive case (`i ≠ 0`): `u1.x[1] = (secondaryIVCHashOut ppDigest i U1 ri).hLimbs`;
- unconditional prover-input checks: `onCurve Pallas.b u1.commW`, `onCurve Pallas.b commT1`, and
  canonical `u1.x[j] < Pasta.q` with `64`-bounded limbs for `j < 2`;
- conditional NIFS fold & running-invariant preservation (whenever `CycleRunningValid Pallas.b 64 U1`,
  discharged unconditionally in the base case and inductively in recursive steps): exact NIFS fold
  `U1Next = secondaryNIFSFold ppDigest U1 u1 commT1`, `CycleRunningValid Pallas.b 64 U1Next`,
  `U1Next.x[j] < Pasta.q`, and the no-wrap `u'` equation;
- exact 250-bit cross-field forwarding on `pubIO[0]` (`assertNativeMatchesLimbs 64 250`);
- outgoing blinded Secondary IVC state hash on `pubIO[1]`. -/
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

theorem secondaryAugmentedBody_sound :
    secondaryAugmentedSpec.Sound secondaryAugmentedBody := by
  intro n env pubIO _ hc
  dsimp only [secondaryAugmentedBody] at hc
  simp only [constraintsHold_scope] at hc
  refine bind_alloc_sound hc fun ppDigest _ hc => ?_
  refine bind_alloc_sound hc fun i _ hc => ?_
  refine bind_alloc_sound hc fun U1 _ hc => ?_
  refine bind_alloc_sound hc fun u1 _ hc => ?_
  refine bind_alloc_sound hc fun commT1 _ hc => ?_
  refine bind_alloc_sound hc fun ri _ hc => ?_
  refine bind_alloc_sound hc fun rNext _ hc => ?_
  refine bind_sound_unit (isZero_sound (F := PallasFp) (H := SecondaryAdvice)) hc trivial
    fun isBase _ hisBase hc => ?_
  refine bind_assert_sound
    (condAssertCycleRelaxedEq_sound (F := PallasFp) (H := SecondaryAdvice))
    (x := (isBase, (U1, defaultCycleRelaxedInstanceLin 2 4))) hc trivial
    fun _ hU1Base hc => ?_
  refine bind_assert_sound
    (condAssertLimbsEq_sound (F := PallasFp) (H := SecondaryAdvice))
    (x := (isBase, (u1.x[1], defaultZeroLimbsLin 4))) hc trivial
    fun _ hu1x1Base hc => ?_
  refine bind_sound_unit
    (pallas_ivcStateHashCompact_verified (stateArity := 0) (ioArity := 2)
      (H := SecondaryAdvice)).sound hc trivial fun hIn _ hhIn hc => ?_
  refine bind_assert_sound
    (condAssertLimbsEq_sound (F := PallasFp) (H := SecondaryAdvice))
    (x := (1 - isBase, (u1.x[1], hIn.hLimbs))) hc trivial
    fun _ hu1x1Rec hc => ?_
  refine bind_nifs_sound (by omega) pallas_two_pow_64_le limbsBounded_qLimbsPallas
    (pallas_cycleNovaNIFSVerifyCheckedCompact_verified (arity := 2) (H := SecondaryAdvice)).sound
    hc fun U1Next _ hOnC hFreshX hFold hc => ?_
  refine bind_sound_unit
    (pallas_ivcStateHashCompact_verified (stateArity := 0) (ioArity := 2)
      (H := SecondaryAdvice)).sound hc trivial fun hOut _ hhOut hc => ?_
  refine bind_assert_sound
    (pallas_assertNativeMatchesLimbs_verified (H := SecondaryAdvice)).sound
    (x := (pubIO[0], u1.x[0])) hc trivial
    fun _ hMatch hc => ?_
  have hPub1 := (assertEq_sound (F := PallasFp) (H := SecondaryAdvice) "secondary output hash").apply
    (env := env) (x := (pubIO[1], hOut.hNative)) trivial hc
  simp only [isZeroSpec, condAssertCycleRelaxedEqSpec, condAssertLimbsEqSpec, ivcStateHashSpec,
    assertNativeMatchesLimbsSpec, assertEqSpec, evalShape_both, evalShape_single,
    evalShape_defaultCycleRelaxedInstanceLin, evalShape_defaultZeroLimbsLin,
    evalShape_ivcStateHashInput, evalShape_ivcHashOut, Lin.eval_sub, Lin.eval_one,
    Lin.eval_add] at hisBase hU1Base hu1x1Base hhIn hu1x1Rec hhOut hMatch hPub1
  simp only [limbsToNat_qLimbsPallas] at hFreshX
  refine ⟨ppDigest.eval env, i.eval env,
    evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1,
    evalShape (In := CycleR1CSInstance 2 4) env u1,
    evalShape (In := CurvePoint) env commT1,
    ri.eval env, rNext.eval env,
    evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1Next,
    ?_, ?_, hOnC, ?_, ?_, ?_, ?_⟩
  · intro hi0
    have his1 : isBase.eval env = 1 := by simp [hisBase, hi0]
    exact ⟨eq_of_cond_one hU1Base his1, by
      simpa [evalShape_cycleR1CS, Vector.getElem_map] using eq_of_cond_one hu1x1Base his1⟩
  · intro hiNe
    have his0 : isBase.eval env = 0 := by simp [hisBase, hiNe]
    have h1sub : (1 : PallasFp) - isBase.eval env = 1 := by simp [his0]
    have heq := eq_of_cond_one hu1x1Rec h1sub
    have hInLimbs : evalShape (In := Limbs 4) env hIn.hLimbs =
        (secondaryIVCHashOut (ppDigest.eval env) (i.eval env)
          (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1) (ri.eval env)).hLimbs := by
      have := congrArg IVCHashOut.hLimbs hhIn.1
      simpa [secondaryIVCHashOut, ivcStateHash] using this
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using heq.trans hInLimbs
  · intro j hj
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using hFreshX j hj
  · intro hrun
    have hpost := hFold hrun
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      limbsToNat_qLimbsPallas] at hpost
    obtain ⟨_, _, hEq, hW', hE', hX', hU'⟩ := hpost
    refine ⟨hEq, ⟨hW', hE', fun j hj => (hX' j hj).1⟩, fun j hj => (hX' j hj).2, fun hnw => ?_⟩
    have hpLtQ : Pasta.p < Pasta.q := by decide
    have hnw' : FieldModel.toNat (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1).u + 2 ^ 128 <
        FieldModel.modulus PallasFp ∧
        FieldModel.toNat (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1).u + 2 ^ 128 < Pasta.q := by
      change (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1).u.toNat + 2 ^ 128 < Pasta.p ∧ _
      exact ⟨hnw, Nat.lt_trans hnw hpLtQ⟩
    exact hU' hnw'
  · simp only [evalShape_vec, evalShape_cycleR1CS, Vector.getElem_map]
    exact hMatch
  · have hOutNat : hOut.hNative.eval env =
        (secondaryIVCHashOut (ppDigest.eval env) (i.eval env + 1)
          (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1Next) (rNext.eval env)).hNative := by
      have := congrArg IVCHashOut.hNative hhOut.1
      simpa [secondaryIVCHashOut, ivcStateHash] using this
    simpa [evalShape_vec, Vector.getElem_map] using hPub1.trans hOutNat

private theorem secondaryAugmentedBody_complete_raw (n : Nat) (h : SecondaryAdvice)
    (env : Env PallasFp) (pubIO : Vector (Lin PallasFp) 2)
    (hadv : secondaryAugmentedAdvice h (evalShape (In := Vec 2) env pubIO))
    (hh : Honest h env n ((secondaryAugmentedBody pubIO).ops n)) :
    ConstraintsHold env ((secondaryAugmentedBody pubIO).ops n) := by
  obtain ⟨hBase, hRec, hU1Run, hU1Lt, hu1OnC, hu1Canon, ⟨hPub0Lt, hPub0Eq⟩, hPub1Eq⟩ := hadv
  simp only [evalShape_vec, Vector.getElem_map] at hPub0Lt hPub0Eq hPub1Eq
  dsimp only [secondaryAugmentedBody] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_alloc_lin_complete hh fun ppDigest _ hpp hh => ?_
  refine bind_alloc_lin_complete hh fun i _ hi hh => ?_
  refine bind_alloc_shape_complete (Out := CycleRelaxedR1CSInstance 2 4)
    (constraintsHold_allocCycleRelaxed 2 4 SecondaryAdvice.U1 env)
    (honest_eval_allocCycleRelaxed 2 4 SecondaryAdvice.U1 h env) hh fun U1 _ hU1 hh => ?_
  refine bind_alloc_shape_complete (Out := CycleR1CSInstance 2 4)
    (constraintsHold_allocCycleR1CS 2 4 SecondaryAdvice.u1 env)
    (honest_eval_allocCycleR1CS 2 4 SecondaryAdvice.u1 h env) hh fun u1 _ hu1 hh => ?_
  refine bind_alloc_shape_complete (Out := CurvePoint)
    (constraintsHold_allocCurvePoint SecondaryAdvice.commT1 env)
    (honest_eval_allocCurvePoint SecondaryAdvice.commT1 h env) hh fun commT1 _ hcommT1 hh => ?_
  refine bind_alloc_lin_complete hh fun ri _ hri hh => ?_
  refine bind_alloc_lin_complete hh fun rNext _ hrNext hh => ?_
  refine bind_complete_step (isZero_implements (F := PallasFp) (H := SecondaryAdvice)) hh trivial
    trivial fun isBase _ hisBase hh => ?_
  simp only [isZeroSpec, evalShape_single, hi] at hisBase
  have hu1x0 : evalShape (In := Limbs 4) env u1.x[0] = h.u1.x[0] := by
    have := congrArg (fun u : CycleR1CSInstance 2 4 PallasFp => u.x[0]) hu1
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using this
  have hu1x1 : evalShape (In := Limbs 4) env u1.x[1] = h.u1.x[1] := by
    have := congrArg (fun u : CycleR1CSInstance 2 4 PallasFp => u.x[1]) hu1
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using this
  have hCondU1 : (condAssertCycleRelaxedEqSpec (F := PallasFp) (H := SecondaryAdvice)
      (arity := 2) (k := 4)).prop
      (evalShape (In := Triple Single (CycleRelaxedR1CSInstance 2 4) (CycleRelaxedR1CSInstance 2 4))
        env (isBase, (U1, defaultCycleRelaxedInstanceLin 2 4))) := by
    simp only [condAssertCycleRelaxedEqSpec, evalShape_both, evalShape_single,
      evalShape_defaultCycleRelaxedInstanceLin, hisBase, hU1]
    by_cases hi0 : h.i = 0
    · exact Or.inr (hBase hi0).1
    · exact Or.inl (by simp [hi0])
  refine bind_assert_complete
    (condAssertCycleRelaxedEq_complete (F := PallasFp) (H := SecondaryAdvice))
    (x := (isBase, (U1, defaultCycleRelaxedInstanceLin 2 4))) hh trivial hCondU1
    trivial fun _ hh => ?_
  have hCondU1x1Base : (condAssertLimbsEqSpec (F := PallasFp) (H := SecondaryAdvice) (k := 4)).prop
      (evalShape (In := Triple Single (Limbs 4) (Limbs 4))
        env (isBase, (u1.x[1], defaultZeroLimbsLin 4))) := by
    simp only [condAssertLimbsEqSpec, evalShape_both, evalShape_single,
      evalShape_defaultZeroLimbsLin, hisBase, hu1x1]
    by_cases hi0 : h.i = 0
    · exact Or.inr (hBase hi0).2
    · exact Or.inl (by simp [hi0])
  refine bind_assert_complete
    (condAssertLimbsEq_complete (F := PallasFp) (H := SecondaryAdvice))
    (x := (isBase, (u1.x[1], defaultZeroLimbsLin 4))) hh trivial hCondU1x1Base
    trivial fun _ hh => ?_
  refine bind_complete_step
    (pallas_ivcStateHashCompact_implements (stateArity := 0) (ioArity := 2) (H := SecondaryAdvice))
    hh trivial trivial fun hIn _ hhIn hh => ?_
  simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
    hpp, hi, hU1, hri] at hhIn
  have hInLimbs : evalShape (In := Limbs 4) env hIn.hLimbs =
      (secondaryIVCHashOut h.ppDigest h.i h.U1 h.ri).hLimbs := by
    have := congrArg IVCHashOut.hLimbs hhIn.1
    simpa [secondaryIVCHashOut, ivcStateHash] using this
  have hCondU1x1Rec : (condAssertLimbsEqSpec (F := PallasFp) (H := SecondaryAdvice) (k := 4)).prop
      (evalShape (In := Triple Single (Limbs 4) (Limbs 4)) env (1 - isBase, (u1.x[1], hIn.hLimbs))) := by
    simp only [condAssertLimbsEqSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one,
      hisBase, hu1x1, hInLimbs]
    by_cases hi0 : h.i = 0
    · exact Or.inl (by simp [hi0])
    · exact Or.inr (hRec hi0)
  refine bind_assert_complete
    (condAssertLimbsEq_complete (F := PallasFp) (H := SecondaryAdvice))
    (x := (1 - isBase, (u1.x[1], hIn.hLimbs))) hh trivial hCondU1x1Rec
    trivial fun _ hh => ?_
  have hNifsPre : (cycleNovaNIFSVerifyCheckedSpec (F := PallasFp) (H := SecondaryAdvice)
      (arity := 2) (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params) Pallas.b 64
      qLimbsPallas 128).pre
      (evalShape (In := CycleNovaNIFSInput 2 4) env ⟨ppDigest, U1, u1, commT1⟩) := by
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput, hU1]
    exact hU1Run
  have hNifsAdv : (cycleNovaNIFSVerifyCheckedSpec (F := PallasFp) (H := SecondaryAdvice)
      (arity := 2) (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params) Pallas.b 64
      qLimbsPallas 128).advice h
      (evalShape (In := CycleNovaNIFSInput 2 4) env ⟨ppDigest, U1, u1, commT1⟩) := by
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      limbsToNat_qLimbsPallas, hU1, hu1, hcommT1]
    exact ⟨hu1OnC, hu1Canon, hU1Lt⟩
  refine bind_complete_step
    (pallas_cycleNovaNIFSVerifyCheckedCompact_implements (arity := 2) (H := SecondaryAdvice))
    hh hNifsPre hNifsAdv fun U1Next _ hFold hh => ?_
  simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
    hpp, hU1, hu1, hcommT1] at hFold
  have hU1NextEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U1Next =
      secondaryNIFSFold h.ppDigest h.U1 h.u1 h.commT1 := hFold.2.2.1
  refine bind_complete_step
    (pallas_ivcStateHashCompact_implements (stateArity := 0) (ioArity := 2) (H := SecondaryAdvice))
    hh trivial trivial fun hOut _ hhOut hh => ?_
  simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
    Lin.eval_add, Lin.eval_one, hpp, hi, hU1NextEq, hrNext] at hhOut
  have hOutNative : hOut.hNative.eval env =
      (secondaryIVCHashOut h.ppDigest (h.i + 1)
        (secondaryNIFSFold h.ppDigest h.U1 h.u1 h.commT1) h.rNext).hNative := by
    have := congrArg IVCHashOut.hNative hhOut.1
    simpa [secondaryIVCHashOut, ivcStateHash] using this
  have hMatchProp : (assertNativeMatchesLimbsSpec (F := PallasFp) (H := SecondaryAdvice) (k := 4)
      64 novaHashBits).prop (evalShape (In := Both Single (Limbs 4)) env (pubIO[0], u1.x[0])) := by
    simp only [assertNativeMatchesLimbsSpec, evalShape_both, evalShape_single, hu1x0]
    exact ⟨hPub0Lt, (hu1Canon 0 (by omega)).1, hPub0Eq⟩
  refine bind_assert_complete
    (pallas_assertNativeMatchesLimbs_verified (H := SecondaryAdvice)).complete
    (x := (pubIO[0], u1.x[0])) hh trivial
    hMatchProp trivial fun m hh => ?_
  exact (assertEq_complete (F := PallasFp) (H := SecondaryAdvice) "secondary output hash").apply
    (n := m) (h := h) (env := env) (x := (pubIO[1], hOut.hNative)) trivial
    (by simp [assertEqSpec, hPub1Eq, hOutNative]) trivial hh

theorem secondaryAugmentedBody_complete :
    secondaryAugmentedSpec.Complete secondaryAugmentedBody :=
  fun n h env pubIO _ _ hadv hh => secondaryAugmentedBody_complete_raw n h env pubIO hadv hh

theorem secondaryAugmentedBody_causal :
    GadgetCausal (F := PallasFp) (H := SecondaryAdvice) (In := Vec 2) (Out := UnitShape)
      secondaryAugmentedBody := by
  intro n pubIO hpubIO
  dsimp only [secondaryAugmentedBody]
  simp only [opsCausal_scope, output_scope, size_scope, allWires_vecOf, allWires_single,
    allWires_const] at hpubIO ⊢
  let Qunit : Nat → Unit → Prop := fun _ _ => True
  refine causal_bind_lin (Q := Qunit) (allocConst_causal SecondaryAdvice.ppDigest n)
    fun m1 ppDigest hm01 hpp => ?_
  refine causal_bind_lin (Q := Qunit) (allocConst_causal SecondaryAdvice.i m1)
    fun m2 i hm12 hi => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind (P := fun m U => AllWires.all (Lin.auxBelow m) U) (Q := Qunit)
    (allocCycleRelaxed_causal 2 4 SecondaryAdvice.U1 m2) fun m3 U1 hm23 hU1 => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  refine causal_bind (P := fun m u => AllWires.all (Lin.auxBelow m) u) (Q := Qunit)
    (allocCycleR1CS_causal 2 4 SecondaryAdvice.u1 m3) fun m4 u1 hm34 hu1 => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm03 hm34
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qunit)
    (allocCurvePoint_causal SecondaryAdvice.commT1 m4) fun m5 commT1 hm45 hcommT1 => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  refine causal_bind_lin (Q := Qunit) (allocConst_causal SecondaryAdvice.ri m5)
    fun m6 ri hm56 hri => ?_
  have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
  refine causal_bind_lin (Q := Qunit) (allocConst_causal SecondaryAdvice.rNext m6)
    fun m7 rNext hm67 hrNext => ?_
  have hm07 : n ≤ m7 := Nat.le_trans hm06 hm67
  have hm17 : m1 ≤ m7 := by omega
  have hm27 : m2 ≤ m7 := by omega
  have hm37 : m3 ≤ m7 := by omega
  have hm47 : m4 ≤ m7 := by omega
  have hm57 : m5 ≤ m7 := by omega
  have hm67' : m6 ≤ m7 := hm67
  refine causal_bind_lin (Q := Qunit)
    (isZero_causal (F := PallasFp) (H := SecondaryAdvice) m7 i (hi.mono hm27))
    fun m8 isBase hm78 hisBase => ?_
  have hm38 : m3 ≤ m8 := Nat.le_trans hm37 hm78
  refine causal_seq (Q := Qunit)
    (condAssertCycleRelaxedEq_causal (F := PallasFp) (H := SecondaryAdvice) m8
      (isBase, (U1, defaultCycleRelaxedInstanceLin 2 4))
      ⟨hisBase, cycleRelaxed_auxBelow_mono hU1 hm38,
        defaultCycleRelaxedInstanceLin_auxBelow 2 4 m8⟩).1
    fun m9 hm89 => ?_
  have hm49 : m4 ≤ m9 := by omega
  refine causal_seq (Q := Qunit)
    (condAssertLimbsEq_causal (F := PallasFp) (H := SecondaryAdvice) m9
      (isBase, (u1.x[1], defaultZeroLimbsLin 4))
      ⟨hisBase.mono hm89, limbs_auxBelow_mono (hu1.2 1 (by omega)) hm49,
        defaultZeroLimbsLin_auxBelow 4 m9⟩).1
    fun m10 hm910 => ?_
  have hm110 : m1 ≤ m10 := by omega
  have hm210 : m2 ≤ m10 := by omega
  have hm310 : m3 ≤ m10 := by omega
  have hm610 : m6 ≤ m10 := by omega
  have hhInPre : AllWires.all (T := IVCStateHashInput 0 2 4) (Lin.auxBelow m10)
      ⟨ppDigest, i, #v[], #v[], U1, ri⟩ := by
    simp only [allWires_ivcStateHashInput]
    exact ⟨hpp.mono hm110, hi.mono hm210, fun _ hj => by omega, fun _ hj => by omega,
      cycleRelaxed_auxBelow_mono hU1 hm310, hri.mono hm610⟩
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out) (Q := Qunit)
    (ivcStateHashCompact_causal (F := PallasFp) (H := SecondaryAdvice) (stateArity := 0)
      (ioArity := 2) (rate := 2) (by omega) Pallas.poseidonT3Params m10 _ hhInPre)
    fun m11 hIn hm1011 hhIn => ?_
  have hm411 : m4 ≤ m11 := by omega
  have hm811 : m8 ≤ m11 := by omega
  refine causal_seq (Q := Qunit)
    (condAssertLimbsEq_causal (F := PallasFp) (H := SecondaryAdvice) m11
      (1 - isBase, (u1.x[1], hIn.hLimbs))
      ⟨⟨trivial, hisBase.mono hm811⟩, limbs_auxBelow_mono (hu1.2 1 (by omega)) hm411, hhIn.2⟩).1
    fun m12 hm1112 => ?_
  have hm112 : m1 ≤ m12 := by omega
  have hm312 : m3 ≤ m12 := by omega
  have hm412 : m4 ≤ m12 := by omega
  have hm512 : m5 ≤ m12 := by omega
  have hNifsPre : AllWires.all (T := CycleNovaNIFSInput 2 4) (Lin.auxBelow m12)
      ⟨ppDigest, U1, u1, commT1⟩ := by
    simp only [allWires_cycleNovaNIFSInput]
    exact ⟨hpp.mono hm112, cycleRelaxed_auxBelow_mono hU1 hm312,
      cycleR1CS_auxBelow_mono hu1 hm412, curvePoint_auxBelow_mono' hcommT1 hm512⟩
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out) (Q := Qunit)
    (cycleNovaNIFSVerifyCheckedCompact_causal (F := PallasFp) (H := SecondaryAdvice)
      (arity := 2) (rate := 2) (by omega) Pallas.poseidonT3Params Pallas.b 64 66 qLimbsPallas
      255 128 (by omega) m12 _ hNifsPre)
    fun m13 U1Next hm1213 hU1Next => ?_
  have hm113 : m1 ≤ m13 := by omega
  have hm213 : m2 ≤ m13 := by omega
  have hm713 : m7 ≤ m13 := by omega
  have hhOutPre : AllWires.all (T := IVCStateHashInput 0 2 4) (Lin.auxBelow m13)
      ⟨ppDigest, i + 1, #v[], #v[], U1Next, rNext⟩ := by
    simp only [allWires_ivcStateHashInput]
    exact ⟨hpp.mono hm113, ⟨hi.mono hm213, trivial⟩, fun _ hj => by omega, fun _ hj => by omega,
      hU1Next, hrNext.mono hm713⟩
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out) (Q := Qunit)
    (ivcStateHashCompact_causal (F := PallasFp) (H := SecondaryAdvice) (stateArity := 0)
      (ioArity := 2) (rate := 2) (by omega) Pallas.poseidonT3Params m13 _ hhOutPre)
    fun m14 hOut hm1314 hhOut => ?_
  have hm014 : n ≤ m14 := by omega
  have hm414 : m4 ≤ m14 := by omega
  refine causal_seq (Q := Qunit)
    (assertNativeMatchesLimbs_causal (F := PallasFp) (H := SecondaryAdvice) 64 novaHashBits m14
      (pubIO[0], u1.x[0])
      ⟨(hpubIO 0 (by omega)).mono hm014, limbs_auxBelow_mono (hu1.2 0 (by omega)) hm414⟩).1
    fun m15 hm1415 => ?_
  have hm015 : n ≤ m15 := by omega
  exact assertEq_causal (F := PallasFp) (H := SecondaryAdvice) "secondary output hash" m15
    (pubIO[1], hOut.hNative) ⟨(hpubIO 1 (by omega)).mono hm015, hhOut.1.mono hm1415⟩

/-- Bundled verification (`Sound`, `Complete`, `GadgetCausal`) for `secondaryAugmentedBody`. -/
theorem secondaryAugmentedBody_verified :
    secondaryAugmentedSpec.Verified secondaryAugmentedBody :=
  ⟨⟨secondaryAugmentedBody_sound, secondaryAugmentedBody_complete⟩,
   secondaryAugmentedBody_causal⟩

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
  have hc : ConstraintsHold env ops :=
    secondaryAugmentedBody_complete_raw 0 h env wires (heval.symm ▸ hadv) hh
  have hprop := secondaryAugmentedBody_sound 0 env wires trivial hc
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
`pubIO : Vector VestaFp 2`: there exist private witnesses
`(ppDigest, i, z0, zi, U2, u2, commT2, ri, rNext, U2Next, zNext)` satisfying:
- base case (`i = 0`): `zi = z0`, `U2Next = defaultCycleRelaxedInstance 2 4` (unconditionally
  valid running instance), and `pubIO[1] = 0`;
- recursive case (`i ≠ 0`): `u2.x[0] = (primaryIVCHashOut ppDigest i z0 zi U2 ri).hLimbs`,
  and `pubIO[1]` is the exact injective field embedding of `u2.x[1]` (`pubIO[1] = limbsToNat 64 u2.x[1]`
  both in `VestaFp` and as `Nat`, because `limbsToNat 64 u2.x[1] < Pasta.p < Pasta.q`);
- unconditional prover-input checks: `onCurve Vesta.b u2.commW`, `onCurve Vesta.b commT2`, and
  canonical `u2.x[j] < Pasta.p` with `64`-bounded limbs for `j < 2`;
- conditional NIFS fold & running-invariant preservation (recursive case `i ≠ 0`, whenever
  `CycleRunningValid Vesta.b 64 U2`): exact fold `U2Next = primaryNIFSFold ppDigest U2 u2 commT2`,
  `CycleRunningValid Vesta.b 64 U2Next`, `U2Next.x[j] < Pasta.p`, and the no-wrap `u'` equation;
- user step transition: `stepSpec.pre zi → stepSpec.post zi zNext`;
- outgoing blinded Primary IVC state hash on `pubIO[0]`. -/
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

theorem primaryAugmentedBody_sound {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    (primaryAugmentedSpec stepSpec).Sound (primaryAugmentedBody step) := by
  intro n env pubIO _ hc
  dsimp only [primaryAugmentedBody] at hc
  simp only [constraintsHold_scope] at hc
  refine bind_alloc_sound hc fun ppDigest _ hc => ?_
  refine bind_alloc_sound hc fun i _ hc => ?_
  refine bind_alloc_sound hc fun z0 _ hc => ?_
  refine bind_alloc_sound hc fun zi _ hc => ?_
  refine bind_alloc_sound hc fun U2 _ hc => ?_
  refine bind_alloc_sound hc fun u2 _ hc => ?_
  refine bind_alloc_sound hc fun commT2 _ hc => ?_
  refine bind_alloc_sound hc fun ri _ hc => ?_
  refine bind_alloc_sound hc fun rNext _ hc => ?_
  refine bind_sound_unit (isZero_sound (F := VestaFp) (H := PrimaryAdvice arity UserH)) hc trivial
    fun isBase _ hisBase hc => ?_
  refine bind_assert_sound
    (condAssertVecEq_sound (F := VestaFp) (H := PrimaryAdvice arity UserH) (m := arity))
    (x := (isBase, (zi, z0))) hc trivial fun _ hziBase hc => ?_
  refine bind_sound_unit
    (vesta_ivcStateHashCompact_verified (stateArity := arity) (ioArity := 2)
      (H := PrimaryAdvice arity UserH)).sound hc trivial fun hIn _ hhIn hc => ?_
  refine bind_assert_sound
    (condAssertLimbsEq_sound (F := VestaFp) (H := PrimaryAdvice arity UserH) (k := 4))
    (x := (1 - isBase, (u2.x[0], hIn.hLimbs))) hc trivial fun _ hu2x0Rec hc => ?_
  refine bind_nifs_sound (by omega) vesta_two_pow_64_le limbsBounded_pLimbsVesta
    (vesta_cycleNovaNIFSVerifyCheckedCompact_verified (arity := 2)
      (H := PrimaryAdvice arity UserH)).sound
    hc fun U2Folded _ hOnC hFreshX hFold hc => ?_
  have hisBaseBool : IsBool (isBase.eval env) := by
    simp only [isZeroSpec, evalShape_single] at hisBase
    rw [hisBase]
    exact IsBool.ite _
  refine bind_sound_unit
    (selectCycleRelaxed_implements (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (k := 4)).sound
    (x := (isBase, (defaultCycleRelaxedInstanceLin 2 4, U2Folded))) hc
    (by simpa [selectCycleRelaxedSpec, evalShape_both, evalShape_single] using hisBaseBool)
    fun U2Next _ hSelU2 hc => ?_
  refine bind_cond_sound_unit hStep.verified_primary.sound hc fun zNext _ hzNext hc => ?_
  refine bind_sound_unit
    (vesta_ivcStateHashCompact_verified (stateArity := arity) (ioArity := 2)
      (H := PrimaryAdvice arity UserH)).sound hc trivial fun hOut _ hhOut hc => ?_
  refine bind_assert_sound
    (assertEq_sound (F := VestaFp) (H := PrimaryAdvice arity UserH) "primary output hash")
    (x := (pubIO[0], hOut.hNative)) hc trivial fun _ hPub0 hc => ?_
  refine bind_sound_unit
    (select_sound (F := VestaFp) (H := PrimaryAdvice arity UserH))
    (x := (isBase, (0, limbsToField 64 u2.x[1]))) hc
    (by simpa [selectSpec, evalShape_both, evalShape_single] using hisBaseBool)
    fun secOut _ hSecOut hc => ?_
  have hPub1 := (assertEq_sound (F := VestaFp) (H := PrimaryAdvice arity UserH)
    "secondary forwarded hash").apply (env := env) (x := (pubIO[1], secOut)) trivial hc
  simp only [isZeroSpec, condAssertVecEqSpec, condAssertLimbsEqSpec, ivcStateHashSpec,
    selectCycleRelaxedSpec, selectSpec, assertEqSpec, evalShape_both, evalShape_single,
    evalShape_defaultCycleRelaxedInstanceLin, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
    Lin.eval_sub, Lin.eval_one, Lin.eval_zero, Lin.eval_add, limbsToField_eval,
    Spec.mapAdvice_pre, Spec.mapAdvice_post] at hisBase hziBase hhIn hu2x0Rec hSelU2 hzNext hhOut hPub0 hSecOut hPub1
  simp only [limbsToNat_pLimbsVesta] at hFreshX
  refine ⟨ppDigest.eval env, i.eval env,
    evalShape (In := Vec arity) env z0,
    evalShape (In := Vec arity) env zi,
    evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2,
    evalShape (In := CycleR1CSInstance 2 4) env u2,
    evalShape (In := CurvePoint) env commT2,
    ri.eval env, rNext.eval env,
    evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next,
    evalShape (In := Vec arity) env zNext,
    ?_, ?_, hOnC, ?_, ?_, hzNext, ?_⟩
  · intro hi0
    have his1 : isBase.eval env = 1 := by simp [hisBase, hi0]
    refine ⟨eq_of_cond_one hziBase his1, ?_, ?_⟩
    · simpa [his1] using hSelU2
    · have hp1 : pubIO[1].eval env = 0 := by simpa [his1] using hPub1.trans hSecOut
      simpa [evalShape_vec, Vector.getElem_map] using hp1
  · intro hiNe
    have his0 : isBase.eval env = 0 := by simp [hisBase, hiNe]
    have h1sub : (1 : VestaFp) - isBase.eval env = 1 := by simp [his0]
    have h0ne1 : (0 : VestaFp) ≠ 1 := zero_ne_one
    have hu2x0Eq : evalShape (In := Limbs 4) env u2.x[0] =
        (primaryIVCHashOut (ppDigest.eval env) (i.eval env)
          (evalShape (In := Vec arity) env z0) (evalShape (In := Vec arity) env zi)
          (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2) (ri.eval env)).hLimbs := by
      have heq := eq_of_cond_one hu2x0Rec h1sub
      have hInL := congrArg IVCHashOut.hLimbs hhIn.1
      simpa [primaryIVCHashOut, ivcStateHash] using heq.trans hInL
    have hp1Eq : pubIO[1].eval env =
        ((limbsToNat 64 (evalShape (In := Limbs 4) env u2.x[1]) : Nat) : VestaFp) := by
      simpa [his0, h0ne1] using hPub1.trans hSecOut
    have hu2x1LtP : limbsToNat 64 (evalShape (In := Limbs 4) env u2.x[1]) < Pasta.p :=
      (hFreshX 1 (by omega)).2
    have hu2x1LtQ : limbsToNat 64 (evalShape (In := Limbs 4) env u2.x[1]) < FieldModel.modulus VestaFp :=
      Nat.lt_trans hu2x1LtP pasta_p_lt_vesta_modulus
    have hp1ToNat : (pubIO[1].eval env).toNat =
        limbsToNat 64 (evalShape (In := Limbs 4) env u2.x[1]) := by
      rw [hp1Eq]
      exact FieldModel.toNat_natCast_of_lt (F := VestaFp) hu2x1LtQ
    refine ⟨?_, ?_, ?_⟩
    · simpa [evalShape_cycleR1CS, Vector.getElem_map] using hu2x0Eq
    · simpa [evalShape_vec, evalShape_cycleR1CS, Vector.getElem_map] using hp1Eq
    · simpa [evalShape_vec, evalShape_cycleR1CS, Vector.getElem_map] using hp1ToNat
  · intro j hj
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using hFreshX j hj
  · intro hiNe hrun
    have his0 : isBase.eval env = 0 := by simp [hisBase, hiNe]
    have h0ne1 : (0 : VestaFp) ≠ 1 := zero_ne_one
    have hNextEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next =
        evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Folded := by
      simpa [his0, h0ne1] using hSelU2
    have hpost := hFold hrun
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      limbsToNat_pLimbsVesta] at hpost
    obtain ⟨_, _, hEq, hW', hE', hX', hU'⟩ := hpost
    rw [hNextEq]
    refine ⟨hEq, ⟨hW', hE', fun j hj => (hX' j hj).1⟩, fun j hj => (hX' j hj).2, fun hnw => ?_⟩
    have hnw' : FieldModel.toNat (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2).u + 2 ^ 128 <
        FieldModel.modulus VestaFp ∧
        FieldModel.toNat (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2).u + 2 ^ 128 < Pasta.p :=
      ⟨Nat.lt_trans hnw pasta_p_lt_vesta_modulus, hnw⟩
    exact hU' hnw'
  · have hOutNat : hOut.hNative.eval env =
        (primaryIVCHashOut (ppDigest.eval env) (i.eval env + 1)
          (evalShape (In := Vec arity) env z0) (evalShape (In := Vec arity) env zNext)
          (evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next) (rNext.eval env)).hNative :=
      congrArg IVCHashOut.hNative hhOut.1
    simpa [evalShape_vec, Vector.getElem_map] using hPub0.trans hOutNat

private theorem primaryAugmentedBody_complete_core {step : StepCircuitWithAdvice arity UserH}
    (n : Nat) (h : PrimaryAdvice arity UserH) (env : Env VestaFp) (pubIO : Vector (Lin VestaFp) 2)
    (hBase : h.i = 0 → h.zi = h.z0)
    (hRec : h.i ≠ 0 → h.u2.x[0] = (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs)
    (hU2Run : CycleRunningValid Vesta.b 64 h.U2)
    (hU2Lt : ∀ j (hj : j < 2), limbsToNat 64 h.U2.x[j] < Pasta.p)
    (hu2OnC : onCurve Vesta.b h.u2.commW ∧ onCurve Vesta.b h.commT2)
    (hu2Canon : ∀ j (hj : j < 2), limbsBounded 64 h.u2.x[j] ∧ limbsToNat 64 h.u2.x[j] < Pasta.p)
    (hPub1Eq : pubIO[1].eval env =
      if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp))
    (hStepHonest : ∀ (m : Nat) (zi : Vector (Lin VestaFp) arity),
      evalShape (In := Vec arity) env zi = h.zi →
      Honest h env m ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).ops m) →
      ConstraintsHold env ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).ops m) ∧
      pubIO[0].eval env =
        (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0
          (evalShape (In := Vec arity) env
            ((step.synthesize (PrimaryAdvice.userAdvice (arity := arity)) zi).output m))
          (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative)
    (hh : Honest h env n ((primaryAugmentedBody step pubIO).ops n)) :
    ConstraintsHold env ((primaryAugmentedBody step pubIO).ops n) := by
  dsimp only [primaryAugmentedBody] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_alloc_lin_complete hh fun ppDigest _ hpp hh => ?_
  refine bind_alloc_lin_complete hh fun i _ hi hh => ?_
  refine bind_alloc_shape_complete (Out := Vec arity)
    (constraintsHold_allocVec arity PrimaryAdvice.z0 env)
    (honest_eval_allocVec arity PrimaryAdvice.z0 h env) hh fun z0 _ hz0 hh => ?_
  refine bind_alloc_shape_complete (Out := Vec arity)
    (constraintsHold_allocVec arity PrimaryAdvice.zi env)
    (honest_eval_allocVec arity PrimaryAdvice.zi h env) hh fun zi _ hzi hh => ?_
  refine bind_alloc_shape_complete (Out := CycleRelaxedR1CSInstance 2 4)
    (constraintsHold_allocCycleRelaxed 2 4 PrimaryAdvice.U2 env)
    (honest_eval_allocCycleRelaxed 2 4 PrimaryAdvice.U2 h env) hh fun U2 _ hU2 hh => ?_
  refine bind_alloc_shape_complete (Out := CycleR1CSInstance 2 4)
    (constraintsHold_allocCycleR1CS 2 4 PrimaryAdvice.u2 env)
    (honest_eval_allocCycleR1CS 2 4 PrimaryAdvice.u2 h env) hh fun u2 _ hu2 hh => ?_
  refine bind_alloc_shape_complete (Out := CurvePoint)
    (constraintsHold_allocCurvePoint PrimaryAdvice.commT2 env)
    (honest_eval_allocCurvePoint PrimaryAdvice.commT2 h env) hh fun commT2 _ hcommT2 hh => ?_
  refine bind_alloc_lin_complete hh fun ri _ hri hh => ?_
  refine bind_alloc_lin_complete hh fun rNext _ hrNext hh => ?_
  refine bind_complete_step (isZero_implements (F := VestaFp) (H := PrimaryAdvice arity UserH))
    hh trivial trivial fun isBase _ hisBase hh => ?_
  simp only [isZeroSpec, evalShape_single, hi] at hisBase
  have hisBaseBool : IsBool (isBase.eval env) := by rw [hisBase]; exact IsBool.ite _
  have hu2x0 : evalShape (In := Limbs 4) env u2.x[0] = h.u2.x[0] := by
    have := congrArg (fun u : CycleR1CSInstance 2 4 VestaFp => u.x[0]) hu2
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using this
  have hu2x1 : evalShape (In := Limbs 4) env u2.x[1] = h.u2.x[1] := by
    have := congrArg (fun u : CycleR1CSInstance 2 4 VestaFp => u.x[1]) hu2
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using this
  have hCondZi : (condAssertVecEqSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (m := arity)).prop
      (evalShape (In := Triple Single (Vec arity) (Vec arity)) env (isBase, (zi, z0))) := by
    simp only [condAssertVecEqSpec, evalShape_both, evalShape_single, hisBase, hzi, hz0]
    by_cases hi0 : h.i = 0
    · exact Or.inr (hBase hi0)
    · exact Or.inl (by simp [hi0])
  refine bind_assert_complete
    (condAssertVecEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH) (m := arity))
    (x := (isBase, (zi, z0))) hh trivial hCondZi trivial fun _ hh => ?_
  refine bind_complete_step
    (vesta_ivcStateHashCompact_implements (stateArity := arity) (ioArity := 2)
      (H := PrimaryAdvice arity UserH))
    hh trivial trivial fun hIn _ hhIn hh => ?_
  have hz0Map : z0.map (Lin.eval env) = h.z0 := hz0
  have hziMap : zi.map (Lin.eval env) = h.zi := hzi
  simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
    hpp, hi, hz0Map, hziMap, hU2, hri] at hhIn
  have hInLimbs : evalShape (In := Limbs 4) env hIn.hLimbs =
      (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs := by
    have := congrArg IVCHashOut.hLimbs hhIn.1
    simpa [primaryIVCHashOut, ivcStateHash] using this
  have hCondU2x0 : (condAssertLimbsEqSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (k := 4)).prop
      (evalShape (In := Triple Single (Limbs 4) (Limbs 4)) env (1 - isBase, (u2.x[0], hIn.hLimbs))) := by
    simp only [condAssertLimbsEqSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one,
      hisBase, hu2x0, hInLimbs]
    by_cases hi0 : h.i = 0
    · exact Or.inl (by simp [hi0])
    · exact Or.inr (hRec hi0)
  refine bind_assert_complete
    (condAssertLimbsEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH) (k := 4))
    (x := (1 - isBase, (u2.x[0], hIn.hLimbs))) hh trivial hCondU2x0 trivial fun _ hh => ?_
  have hNifsPre : (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64
      pLimbsVesta 128).pre
      (evalShape (In := CycleNovaNIFSInput 2 4) env ⟨ppDigest, U2, u2, commT2⟩) := by
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput, hU2]
    exact hU2Run
  have hNifsAdv : (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64
      pLimbsVesta 128).advice h
      (evalShape (In := CycleNovaNIFSInput 2 4) env ⟨ppDigest, U2, u2, commT2⟩) := by
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      limbsToNat_pLimbsVesta, hU2, hu2, hcommT2]
    exact ⟨hu2OnC, hu2Canon, hU2Lt⟩
  refine bind_complete_step
    (vesta_cycleNovaNIFSVerifyCheckedCompact_implements (arity := 2)
      (H := PrimaryAdvice arity UserH))
    hh hNifsPre hNifsAdv fun U2Folded _ hFold hh => ?_
  simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
    hpp, hU2, hu2, hcommT2] at hFold
  have hU2FoldedEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Folded =
      primaryNIFSFold h.ppDigest h.U2 h.u2 h.commT2 := hFold.2.2.1
  refine bind_complete_step
    (selectCycleRelaxed_implements (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (k := 4))
    (x := (isBase, (defaultCycleRelaxedInstanceLin 2 4, U2Folded)))
    hh (by simpa [selectCycleRelaxedSpec, evalShape_both, evalShape_single] using hisBaseBool)
    trivial fun U2Next _ hSelU2 hh => ?_
  have hU2NextEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next =
      primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2 := by
    simp only [selectCycleRelaxedSpec, evalShape_both, evalShape_single,
      evalShape_defaultCycleRelaxedInstanceLin, hisBase, hU2FoldedEq] at hSelU2
    rw [hSelU2]
    unfold primaryNextU2
    by_cases hi0 : h.i = 0 <;> simp [hi0]
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  obtain ⟨hcStep, hPub0Step⟩ := hStepHonest _ zi hzi hh.1
  refine ⟨hcStep, ?_⟩
  have hh' := hh.2
  refine bind_complete_step
    (vesta_ivcStateHashCompact_implements (stateArity := arity) (ioArity := 2)
      (H := PrimaryAdvice arity UserH))
    hh' trivial trivial fun hOut _ hhOut hh => ?_
  simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
    Lin.eval_add, Lin.eval_one, hpp, hi, hz0Map, hU2NextEq, hrNext] at hhOut
  have hOutNative : hOut.hNative.eval env =
      (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0
        (evalShape (In := Vec arity) env ((step.synthesize PrimaryAdvice.userAdvice zi).output _))
        (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative :=
    congrArg IVCHashOut.hNative hhOut.1
  have hPub0Prop : (assertEqSpec (F := VestaFp) (H := PrimaryAdvice arity UserH)).prop
      (evalShape (In := Pair) env (pubIO[0], hOut.hNative)) := by
    simp only [assertEqSpec, evalShape_both, evalShape_single, hOutNative]
    exact hPub0Step
  refine bind_assert_complete
    (assertEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH) "primary output hash")
    (x := (pubIO[0], hOut.hNative)) hh trivial hPub0Prop trivial fun _ hh => ?_
  refine bind_complete_step (select_implements (F := VestaFp) (H := PrimaryAdvice arity UserH))
    (x := (isBase, (0, limbsToField 64 u2.x[1]))) hh
    (by simpa [selectSpec, evalShape_both, evalShape_single] using hisBaseBool) trivial
    fun secOut m hSecOut hh => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, Lin.eval_zero, limbsToField_eval,
    hisBase, hu2x1] at hSecOut
  have hSecOutEq : secOut.eval env =
      if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp) := by
    rw [hSecOut]
    by_cases hi0 : h.i = 0 <;> simp [hi0]
  exact (assertEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH)
    "secondary forwarded hash").apply (n := m) (h := h) (env := env) (x := (pubIO[1], secOut))
    trivial (by simp [assertEqSpec, hPub1Eq, hSecOutEq]) trivial hh

private theorem primaryAugmentedBody_complete_raw {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    (n : Nat) (h : PrimaryAdvice arity UserH) (env : Env VestaFp) (pubIO : Vector (Lin VestaFp) 2)
    (hadv : primaryAugmentedAdvice stepSpec h (evalShape (In := Vec 2) env pubIO))
    (hh : Honest h env n ((primaryAugmentedBody step pubIO).ops n)) :
    ConstraintsHold env ((primaryAugmentedBody step pubIO).ops n) := by
  obtain ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hStepPre, hStepAdv, hPub0Eq, hPub1Eq⟩ := hadv
  simp only [evalShape_vec, Vector.getElem_map] at hPub0Eq hPub1Eq
  refine primaryAugmentedBody_complete_core n h env pubIO hBase hRec hU2Run hU2Lt hu2OnC hu2Canon
    hPub1Eq (fun m zi hzi hhStep => ?_) hh
  have hpre' : (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).pre
      (evalShape (In := Vec arity) env zi) := by
    simp only [Spec.mapAdvice_pre, hzi]; exact hStepPre
  have hadv' : (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).advice h
      (evalShape (In := Vec arity) env zi) := by
    simp only [Spec.mapAdvice_advice, hzi]; exact hStepAdv
  have hcStep := hStep.verified_primary.complete m h env zi hpre' hadv' hhStep
  have hpost' := hStep.verified_primary.sound m env zi hpre' hcStep
  simp only [Spec.mapAdvice_post, hzi] at hpost'
  exact ⟨hcStep, hPub0Eq _ hpost'⟩

theorem primaryAugmentedBody_complete_exact {step : StepCircuitWithAdvice arity UserH}
    (n : Nat) (h : PrimaryAdvice arity UserH) (env : Env VestaFp) (pubIO : Vector (Lin VestaFp) 2)
    {zNext : Vector VestaFp arity}
    (hadv : exactPrimaryAdvice step h zNext (evalShape (In := Vec 2) env pubIO))
    (hh : Honest h env n ((primaryAugmentedBody step pubIO).ops n)) :
    ConstraintsHold env ((primaryAugmentedBody step pubIO).ops n) := by
  obtain ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hExact, hPub0Eq, hPub1Eq⟩ := hadv
  simp only [evalShape_vec, Vector.getElem_map] at hPub0Eq hPub1Eq
  refine primaryAugmentedBody_complete_core n h env pubIO hBase hRec hU2Run hU2Lt hu2OnC hu2Canon
    hPub1Eq (fun m zi hzi hhStep => ?_) hh
  obtain ⟨hcStep, hzNextEq⟩ := hExact PrimaryAdvice.userAdvice m h env zi rfl hzi hhStep
  exact ⟨hcStep, hzNextEq.symm ▸ hPub0Eq⟩

theorem primaryAugmentedBody_complete {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    (primaryAugmentedSpec stepSpec).Complete (primaryAugmentedBody step) :=
  fun n h env pubIO _ _ hadv hh => primaryAugmentedBody_complete_raw hStep n h env pubIO hadv hh

theorem primaryAugmentedBody_causal {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) :
    GadgetCausal (F := VestaFp) (H := PrimaryAdvice arity UserH) (In := Vec 2) (Out := UnitShape)
      (primaryAugmentedBody step) := by
  intro n pubIO hpubIO
  dsimp only [primaryAugmentedBody]
  simp only [opsCausal_scope, output_scope, size_scope, allWires_vecOf, allWires_single,
    allWires_const] at hpubIO ⊢
  let Qunit : Nat → Unit → Prop := fun _ _ => True
  refine causal_bind_lin (Q := Qunit) (allocConst_causal PrimaryAdvice.ppDigest n)
    fun m1 ppDigest hm01 hpp => ?_
  refine causal_bind_lin (Q := Qunit) (allocConst_causal PrimaryAdvice.i m1)
    fun m2 i hm12 hi => ?_
  refine causal_bind_vec (Q := Qunit) (allocVec_causal arity PrimaryAdvice.z0 m2)
    fun m3 z0 hm23 hz0 => ?_
  refine causal_bind_vec (Q := Qunit) (allocVec_causal arity PrimaryAdvice.zi m3)
    fun m4 zi hm34 hzi => ?_
  refine causal_bind (P := fun m U => AllWires.all (Lin.auxBelow m) U) (Q := Qunit)
    (allocCycleRelaxed_causal 2 4 PrimaryAdvice.U2 m4) fun m5 U2 hm45 hU2 => ?_
  refine causal_bind (P := fun m u => AllWires.all (Lin.auxBelow m) u) (Q := Qunit)
    (allocCycleR1CS_causal 2 4 PrimaryAdvice.u2 m5) fun m6 u2 hm56 hu2 => ?_
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qunit)
    (allocCurvePoint_causal PrimaryAdvice.commT2 m6) fun m7 commT2 hm67 hcommT2 => ?_
  refine causal_bind_lin (Q := Qunit) (allocConst_causal PrimaryAdvice.ri m7)
    fun m8 ri hm78 hri => ?_
  refine causal_bind_lin (Q := Qunit) (allocConst_causal PrimaryAdvice.rNext m8)
    fun m9 rNext hm89 hrNext => ?_
  have hm29 : m2 ≤ m9 := by omega
  refine causal_bind_lin (Q := Qunit)
    (isZero_causal (F := VestaFp) (H := PrimaryAdvice arity UserH) m9 i (hi.mono hm29))
    fun m10 isBase hm910 hisBase => ?_
  have hm310 : m3 ≤ m10 := by omega
  have hm410 : m4 ≤ m10 := by omega
  refine causal_seq (Q := Qunit)
    (condAssertVecEq_causal (F := VestaFp) (H := PrimaryAdvice arity UserH) (m := arity) m10
      (isBase, (zi, z0))
      ⟨hisBase, vec_auxBelow_mono hzi hm410, vec_auxBelow_mono hz0 hm310⟩).1
    fun m11 hm1011 => ?_
  have hm111 : m1 ≤ m11 := by omega
  have hm211 : m2 ≤ m11 := by omega
  have hm311 : m3 ≤ m11 := by omega
  have hm411 : m4 ≤ m11 := by omega
  have hm511 : m5 ≤ m11 := by omega
  have hm811 : m8 ≤ m11 := by omega
  have hhInPre : AllWires.all (T := IVCStateHashInput arity 2 4) (Lin.auxBelow m11)
      ⟨ppDigest, i, z0, zi, U2, ri⟩ := by
    simp only [allWires_ivcStateHashInput]
    exact ⟨hpp.mono hm111, hi.mono hm211, vec_auxBelow_mono hz0 hm311,
      vec_auxBelow_mono hzi hm411, cycleRelaxed_auxBelow_mono hU2 hm511, hri.mono hm811⟩
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out) (Q := Qunit)
    (ivcStateHashCompact_causal (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (stateArity := arity) (ioArity := 2) (rate := 2) (by omega) Vesta.poseidonT3Params
      m11 _ hhInPre)
    fun m12 hIn hm1112 hhIn => ?_
  have hm612 : m6 ≤ m12 := by omega
  have hm1012 : m10 ≤ m12 := by omega
  refine causal_seq (Q := Qunit)
    (condAssertLimbsEq_causal (F := VestaFp) (H := PrimaryAdvice arity UserH) (k := 4) m12
      (1 - isBase, (u2.x[0], hIn.hLimbs))
      ⟨⟨trivial, hisBase.mono hm1012⟩, limbs_auxBelow_mono (hu2.2 0 (by omega)) hm612, hhIn.2⟩).1
    fun m13 hm1213 => ?_
  have hm113 : m1 ≤ m13 := by omega
  have hm513 : m5 ≤ m13 := by omega
  have hm613 : m6 ≤ m13 := by omega
  have hm713 : m7 ≤ m13 := by omega
  have hNifsPre : AllWires.all (T := CycleNovaNIFSInput 2 4) (Lin.auxBelow m13)
      ⟨ppDigest, U2, u2, commT2⟩ := by
    simp only [allWires_cycleNovaNIFSInput]
    exact ⟨hpp.mono hm113, cycleRelaxed_auxBelow_mono hU2 hm513,
      cycleR1CS_auxBelow_mono hu2 hm613, curvePoint_auxBelow_mono' hcommT2 hm713⟩
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out) (Q := Qunit)
    (cycleNovaNIFSVerifyCheckedCompact_causal (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (rate := 2) (by omega) Vesta.poseidonT3Params Vesta.b 64 66 pLimbsVesta
      255 128 (by omega) m13 _ hNifsPre)
    fun m14 U2Folded hm1314 hU2Folded => ?_
  have hm1014 : m10 ≤ m14 := by omega
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out) (Q := Qunit)
    (selectCycleRelaxed_causal (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (k := 4) m14 (isBase, (defaultCycleRelaxedInstanceLin 2 4, U2Folded))
      ⟨hisBase.mono hm1014, defaultCycleRelaxedInstanceLin_auxBelow 2 4 m14, hU2Folded⟩)
    fun m15 U2Next hm1415 hU2Next => ?_
  have hm415 : m4 ≤ m15 := by omega
  refine causal_bind_vec (Q := Qunit)
    (hStep.verified_primary.causal m15 zi (vec_auxBelow_mono hzi hm415))
    fun m16 zNext hm1516 hzNext => ?_
  have hm116 : m1 ≤ m16 := by omega
  have hm216 : m2 ≤ m16 := by omega
  have hm316 : m3 ≤ m16 := by omega
  have hm916 : m9 ≤ m16 := by omega
  have hhOutPre : AllWires.all (T := IVCStateHashInput arity 2 4) (Lin.auxBelow m16)
      ⟨ppDigest, i + 1, z0, zNext, U2Next, rNext⟩ := by
    simp only [allWires_ivcStateHashInput]
    exact ⟨hpp.mono hm116, ⟨hi.mono hm216, trivial⟩, vec_auxBelow_mono hz0 hm316, hzNext,
      cycleRelaxed_auxBelow_mono hU2Next hm1516, hrNext.mono hm916⟩
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out) (Q := Qunit)
    (ivcStateHashCompact_causal (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (stateArity := arity) (ioArity := 2) (rate := 2) (by omega) Vesta.poseidonT3Params
      m16 _ hhOutPre)
    fun m17 hOut hm1617 hhOut => ?_
  have hm017 : n ≤ m17 := by omega
  refine causal_seq (Q := Qunit)
    (assertEq_causal (F := VestaFp) (H := PrimaryAdvice arity UserH) "primary output hash" m17
      (pubIO[0], hOut.hNative) ⟨(hpubIO 0 (by omega)).mono hm017, hhOut.1⟩).1
    fun m18 hm1718 => ?_
  have hm618 : m6 ≤ m18 := by omega
  have hm1018 : m10 ≤ m18 := by omega
  refine causal_bind_lin (Q := Qunit)
    (select_causal (F := VestaFp) (H := PrimaryAdvice arity UserH) m18
      (isBase, (0, limbsToField 64 u2.x[1]))
      ⟨hisBase.mono hm1018, trivial,
        limbsToField_auxBelow 64 (limbs_auxBelow_mono (hu2.2 1 (by omega)) hm618)⟩)
    fun m19 secOut hm1819 hSecOut => ?_
  have hm019 : n ≤ m19 := by omega
  exact assertEq_causal (F := VestaFp) (H := PrimaryAdvice arity UserH)
    "secondary forwarded hash" m19 (pubIO[1], secOut)
    ⟨(hpubIO 1 (by omega)).mono hm019, hSecOut⟩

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
  have hc : ConstraintsHold env ops :=
    primaryAugmentedBody_complete_raw hStep 0 h env wires (heval.symm ▸ hadv) hh
  have hprop := primaryAugmentedBody_sound hStep 0 env wires trivial hc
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
