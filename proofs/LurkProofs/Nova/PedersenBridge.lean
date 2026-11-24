module

public import LurkProofs.Curve.MSM
public import LurkProofs.Nova.IVC

/-!
# Concrete Pedersen Commitment Bridge for Nova (`AUD-31`)

Discharges the abstract `Lurk.Nova.Pallas.PedersenHomomorphic` and
`Lurk.Nova.Vesta.PedersenHomomorphic` interfaces directly from the verified signed-bucket
Pippenger MSM & Pedersen commitment proofs in `LurkProofs.Curve.MSM` and the native curve
homomorphism proofs in `LurkProofs.Nova.NIFS`:

- `Lurk.Nova.Pallas.mkPedersenHomomorphic` / `Lurk.Nova.Pallas.mkPedersenHomomorphic_of_valid`
- `Lurk.Nova.Vesta.mkPedersenHomomorphic` / `Lurk.Nova.Vesta.mkPedersenHomomorphic_of_valid`
- `Lurk.Nova.Pallas.commitBlindedAffine_homomorphic_toMathlib` /
  `Lurk.Nova.Vesta.commitBlindedAffine_homomorphic_toMathlib`
- `Lurk.Nova.RecursiveSNARK.init_complete_of_generators`,
  `Lurk.Nova.RecursiveSNARK.step_complete_of_generators`, and
  `Lurk.Nova.RecursiveSNARK.proveSteps_complete_of_generators` (`StepDeterministic`)
- `Lurk.Nova.RecursiveSNARK.init_complete_exact_of_generators`,
  `Lurk.Nova.RecursiveSNARK.step_complete_exact_of_generators`, and
  `Lurk.Nova.RecursiveSNARK.proveSteps_complete_exact_of_generators` (`ExactHonestStep`, `D78`)

Callers of Nova's `RecursiveSNARK` completeness theorems no longer need to supply abstract
`PedersenHomomorphic` witnesses: concrete `GeneratorParams` validity (`isValidPackedBases`,
on-curve generators, `gens.size * 64 < USize.size`) and the Pasta curve group-order identities
suffice directly.
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

/-! ## Section 1: Pallas Pedersen Homomorphism Bridge -/

namespace Pallas

/-- Any group-order identity stated over on-curve `Lurk.Pallas.Affine` points lifts to all
points of Mathlib's `PallasCurve` (`(shortWeierstrass Pallas.b).toAffine.Point`). -/
theorem curveOrder_of_affine
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0) :
    ∀ P : PallasCurve, Pasta.q • P = 0 := by
  intro P
  have h := hord (Lurk.Pallas.Affine.ofWeierstrass P) (Lurk.Pallas.Affine.isOnCurve_ofWeierstrass P)
  rwa [Lurk.Pallas.Affine.toWeierstrass_ofWeierstrass P] at h

/-- Discharge `Lurk.Nova.Pallas.PedersenHomomorphic ck` from `ck.Valid` (`LurkProofs.Curve.MSM`),
`ck.gens.size * 64 < USize.size`, and the Pallas curve group-order identity. -/
theorem mkPedersenHomomorphic_of_valid (ck : Lurk.Pallas.GeneratorParams)
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0) :
    PedersenHomomorphic ck where
  toCurveHomomorphic := mkCurveHomomorphic (curveOrder_of_affine hord)
  gens_onCurve := hv.1
  h_onCurve := hv.2.1
  commitBlindedAffine_isOnCurve := fun v r hlen =>
    Lurk.Pallas.commitBlindedAffine_isOnCurve ck v r hv hlen
      (lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS)
  commitBlindedAffine_toMathlib := fun v r hlen => by
    have hUSv : v.size * 64 < USize.size :=
      lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS
    have hon := Lurk.Pallas.commitBlindedAffine_isOnCurve ck v r hv hlen hUSv
    rw [toMathlib_eq_toWeierstrass hon,
      Lurk.Pallas.commitBlindedAffine_toWeierstrass ck v r hv hlen hUSv,
      toMathlib_eq_toWeierstrass hv.2.1]
    congr 1
    let f : Nat → PallasCurve := fun i =>
      if hi : i < v.size then
        v[i].toNat •
          (ck.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hfin :
        (∑ i : Fin v.size,
          v[i.val].toNat •
            (ck.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
              (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) =
        ∑ i : Fin v.size, f i.val :=
      Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]
    rw [hfin, Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < v.size := Finset.mem_range.mp hi
    have hig : i < ck.gens.size := lt_of_lt_of_le hilt hlen
    have hvGet : v.getD i 0 = v[i] := by simp [Array.getD, hilt]
    have hgGet : ck.gens.getD i Lurk.Pallas.Affine.inf = ck.gens[i] := by simp [Array.getD, hig]
    simp only [f, hilt, ↓reduceDIte, hvGet, hgGet]
    rw [toMathlib_eq_toWeierstrass (hv.1 i hig)]

/-- Discharge `Lurk.Nova.Pallas.PedersenHomomorphic ck` directly from `ck.isValidPackedBases = true`,
on-curve generator checks, `ck.gens.size * 64 < USize.size`, and the Pallas curve group-order
identity `∀ P, P.isOnCurve = true → Pasta.q • P.toWeierstrass = 0`. -/
theorem mkPedersenHomomorphic (ck : Lurk.Pallas.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0) :
    PedersenHomomorphic ck :=
  mkPedersenHomomorphic_of_valid ck
    (Lurk.Pallas.GeneratorParams.valid_of_packBases_beq ck hgens hh hpacked) hUS hord

/-- Direct `toMathlib` homomorphism corollary of `Lurk.Pallas.commitBlindedAffine_homomorphic`
under concrete `GeneratorParams` validity and the Pallas curve group-order identity. -/
theorem commitBlindedAffine_homomorphic_toMathlib (ck : Lurk.Pallas.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (v1 v2 vFold : Array VestaFp) (r1 r2 r : VestaFp)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ ck.gens.size) :
    toMathlib (Lurk.Pallas.commitBlindedAffine ck vFold (r1 + r * r2)) =
      toMathlib (Lurk.Pallas.commitBlindedAffine ck v1 r1) +
        r.toNat • toMathlib (Lurk.Pallas.commitBlindedAffine ck v2 r2) := by
  have hv := Lurk.Pallas.GeneratorParams.valid_of_packBases_beq ck hgens hh hpacked
  have hUSv : v1.size * 64 < USize.size := lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS
  have h1 := Lurk.Pallas.commitBlindedAffine_isOnCurve ck v1 r1 hv hlen hUSv
  have h2 := Lurk.Pallas.commitBlindedAffine_isOnCurve ck v2 r2 hv (heq ▸ hlen) (heq ▸ hUSv)
  have hf := Lurk.Pallas.commitBlindedAffine_isOnCurve ck vFold (r1 + r * r2) hv
    (hfold_sz ▸ hlen) (hfold_sz ▸ hUSv)
  rw [toMathlib_eq_toWeierstrass hf, toMathlib_eq_toWeierstrass h1, toMathlib_eq_toWeierstrass h2]
  exact Lurk.Pallas.commitBlindedAffine_homomorphic ck v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get
    hlen hUSv (fun i hi => hord _ (hv.1 i (lt_of_lt_of_le hi hlen))) (hord _ hv.2.1)

end Pallas

/-! ## Section 2: Vesta Pedersen Homomorphism Bridge -/

namespace Vesta

/-- Any group-order identity stated over on-curve `Lurk.Vesta.Affine` points lifts to all
points of Mathlib's `VestaCurve` (`(shortWeierstrass Vesta.b).toAffine.Point`). -/
theorem curveOrder_of_affine
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0) :
    ∀ P : VestaCurve, Pasta.p • P = 0 := by
  intro P
  have h := hord (Lurk.Vesta.Affine.ofWeierstrass P) (Lurk.Vesta.Affine.isOnCurve_ofWeierstrass P)
  rwa [Lurk.Vesta.Affine.toWeierstrass_ofWeierstrass P] at h

/-- Discharge `Lurk.Nova.Vesta.PedersenHomomorphic ck` from `ck.Valid` (`LurkProofs.Curve.MSM`),
`ck.gens.size * 64 < USize.size`, and the Vesta curve group-order identity. -/
theorem mkPedersenHomomorphic_of_valid (ck : Lurk.Vesta.GeneratorParams)
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0) :
    PedersenHomomorphic ck where
  toCurveHomomorphic := mkCurveHomomorphic (curveOrder_of_affine hord)
  gens_onCurve := hv.1
  h_onCurve := hv.2.1
  commitBlindedAffine_isOnCurve := fun v r hlen =>
    Lurk.Vesta.commitBlindedAffine_isOnCurve ck v r hv hlen
      (lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS)
  commitBlindedAffine_toMathlib := fun v r hlen => by
    have hUSv : v.size * 64 < USize.size :=
      lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS
    have hon := Lurk.Vesta.commitBlindedAffine_isOnCurve ck v r hv hlen hUSv
    rw [toMathlib_eq_toWeierstrass hon,
      Lurk.Vesta.commitBlindedAffine_toWeierstrass ck v r hv hlen hUSv,
      toMathlib_eq_toWeierstrass hv.2.1]
    congr 1
    let f : Nat → VestaCurve := fun i =>
      if hi : i < v.size then
        v[i].toNat •
          (ck.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hfin :
        (∑ i : Fin v.size,
          v[i.val].toNat •
            (ck.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
              (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) =
        ∑ i : Fin v.size, f i.val :=
      Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]
    rw [hfin, Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < v.size := Finset.mem_range.mp hi
    have hig : i < ck.gens.size := lt_of_lt_of_le hilt hlen
    have hvGet : v.getD i 0 = v[i] := by simp [Array.getD, hilt]
    have hgGet : ck.gens.getD i Lurk.Vesta.Affine.inf = ck.gens[i] := by simp [Array.getD, hig]
    simp only [f, hilt, ↓reduceDIte, hvGet, hgGet]
    rw [toMathlib_eq_toWeierstrass (hv.1 i hig)]

/-- Discharge `Lurk.Nova.Vesta.PedersenHomomorphic ck` directly from `ck.isValidPackedBases = true`,
on-curve generator checks, `ck.gens.size * 64 < USize.size`, and the Vesta curve group-order
identity `∀ P, P.isOnCurve = true → Pasta.p • P.toWeierstrass = 0`. -/
theorem mkPedersenHomomorphic (ck : Lurk.Vesta.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0) :
    PedersenHomomorphic ck :=
  mkPedersenHomomorphic_of_valid ck
    (Lurk.Vesta.GeneratorParams.valid_of_packBases_beq ck hgens hh hpacked) hUS hord

/-- Direct `toMathlib` homomorphism corollary of `Lurk.Vesta.commitBlindedAffine_homomorphic`
under concrete `GeneratorParams` validity and the Vesta curve group-order identity. -/
theorem commitBlindedAffine_homomorphic_toMathlib (ck : Lurk.Vesta.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (v1 v2 vFold : Array PallasFp) (r1 r2 r : PallasFp)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ ck.gens.size) :
    toMathlib (Lurk.Vesta.commitBlindedAffine ck vFold (r1 + r * r2)) =
      toMathlib (Lurk.Vesta.commitBlindedAffine ck v1 r1) +
        r.toNat • toMathlib (Lurk.Vesta.commitBlindedAffine ck v2 r2) := by
  have hv := Lurk.Vesta.GeneratorParams.valid_of_packBases_beq ck hgens hh hpacked
  have hUSv : v1.size * 64 < USize.size := lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS
  have h1 := Lurk.Vesta.commitBlindedAffine_isOnCurve ck v1 r1 hv hlen hUSv
  have h2 := Lurk.Vesta.commitBlindedAffine_isOnCurve ck v2 r2 hv (heq ▸ hlen) (heq ▸ hUSv)
  have hf := Lurk.Vesta.commitBlindedAffine_isOnCurve ck vFold (r1 + r * r2) hv
    (hfold_sz ▸ hlen) (hfold_sz ▸ hUSv)
  rw [toMathlib_eq_toWeierstrass hf, toMathlib_eq_toWeierstrass h1, toMathlib_eq_toWeierstrass h2]
  exact Lurk.Vesta.commitBlindedAffine_homomorphic ck v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get
    hlen hUSv (fun i hi => hord _ (hv.1 i (lt_of_lt_of_le hi hlen))) (hord _ hv.2.1)

end Vesta

/-! ## Section 3: Concrete `RecursiveSNARK` Completeness Without Abstract `PedersenHomomorphic` -/

namespace RecursiveSNARK

/-- Base-step (`0 → 1`) completeness of `RecursiveSNARK.init` instantiated directly from concrete
`GeneratorParams` validity and the Pasta curve group-order identities (`isValidPackedBases` is
extracted automatically from `hComp.valid`). -/
theorem init_complete_of_generators {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hDet : StepDeterministic stepSpec)
    (hGens1 : ∀ i (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ i (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (z0 : Vector VestaFp arity) (userAdvice : UserH)
    (hPre : stepSpec.pre z0) (hAdv : stepSpec.advice userAdvice z0)
    (blinding : BlindingSchedule := {}) :
    ∃ snark : RecursiveSNARK arity,
      init pp z0 userAdvice blinding = .ok snark ∧
      IVCInvariant stepSpec pp z0 1 snark := by
  obtain ⟨_, _, _, _, _, _, _, hpb1, hpb2, _⟩ := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  exact init_complete hComp hStep hDet
    (Pallas.mkPedersenHomomorphic pp.ckPrimary hpb1 hGens1 hH1 hUS1 hOrd1)
    (Vesta.mkPedersenHomomorphic pp.ckSecondary hpb2 hGens2 hH2 hUS2 hOrd2)
    z0 userAdvice hPre hAdv blinding

/-- Recursive-step (`k → k + 1`) completeness of `RecursiveSNARK.step` instantiated directly from
concrete `GeneratorParams` validity and the Pasta curve group-order identities. -/
theorem step_complete_of_generators {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hDet : StepDeterministic stepSpec)
    (hGens1 : ∀ i (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ i (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    {z0 : Vector VestaFp arity} {k : Nat} {snark : RecursiveSNARK arity}
    (hinv : IVCInvariant stepSpec pp z0 k snark)
    (hNoWrapNext : (k + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (userAdvice : UserH)
    (hPre : stepSpec.pre snark.zi) (hAdv : stepSpec.advice userAdvice snark.zi)
    (blinding : BlindingSchedule := {}) :
    ∃ snark' : RecursiveSNARK arity,
      RecursiveSNARK.step pp snark userAdvice blinding = .ok snark' ∧
      IVCInvariant stepSpec pp z0 (k + 1) snark' := by
  obtain ⟨_, _, _, _, _, _, _, hpb1, hpb2, _⟩ := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  exact step_complete hComp hStep hDet
    (Pallas.mkPedersenHomomorphic pp.ckPrimary hpb1 hGens1 hH1 hUS1 hOrd1)
    (Vesta.mkPedersenHomomorphic pp.ckSecondary hpb2 hGens2 hH2 hUS2 hOrd2)
    hinv hNoWrapNext userAdvice hPre hAdv blinding

/-- **End-to-end multi-step `RecursiveSNARK` completeness without abstract `PedersenHomomorphic`**:
instantiates `RecursiveSNARK.proveSteps_complete` directly from `CompiledPublicParams`,
on-curve generator checks, `USize` bounds, and the Pasta curve group-order identities
(`isValidPackedBases` is discharged automatically from `hComp.valid`). -/
theorem proveSteps_complete_of_generators {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hDet : StepDeterministic stepSpec)
    (hGens1 : ∀ i (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ i (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (z0 : Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z')
    (hAdvs : ∀ t z, StepChain stepSpec.post t z0 z → stepSpec.pre z → stepSpec.advice (advs t) z)
    (extraSteps : Nat)
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK arity,
      proveSteps pp z0 advs blinds extraSteps = .ok snark ∧
      IVCInvariant stepSpec pp z0 (extraSteps + 1) snark ∧
      verify pp snark (extraSteps + 1) z0 = .ok snark.zi ∧
      verifyChecked pp snark (extraSteps + 1) z0 = .ok snark.zi := by
  obtain ⟨_, _, _, _, _, _, _, hpb1, hpb2, _⟩ := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  exact proveSteps_complete hComp hStep hDet
    (Pallas.mkPedersenHomomorphic pp.ckPrimary hpb1 hGens1 hH1 hUS1 hOrd1)
    (Vesta.mkPedersenHomomorphic pp.ckSecondary hpb2 hGens2 hH2 hUS2 hOrd2)
    z0 advs blinds hPre0 hPrePres hAdvs extraSteps hNoWrap

/-- Base-step (`0 → 1`) completeness of `RecursiveSNARK.init` under `ExactHonestStep` (`D78`),
instantiated directly from concrete `GeneratorParams` validity and the Pasta curve group-order
identities (`isValidPackedBases` is extracted automatically from `hComp.valid`). -/
theorem init_complete_exact_of_generators {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGens1 : ∀ i (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ i (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (z0 z1 : Vector VestaFp arity) (userAdvice : UserH)
    (hPre : stepSpec.pre z0)
    (hExact : ExactHonestStep step userAdvice z0 z1)
    (blinding : BlindingSchedule := {}) :
    ∃ snark : RecursiveSNARK arity,
      init pp z0 userAdvice blinding = .ok snark ∧
      snark.zi = z1 ∧
      IVCInvariant stepSpec pp z0 1 snark := by
  obtain ⟨_, _, _, _, _, _, _, hpb1, hpb2, _⟩ := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  exact init_complete_exact hComp hStep
    (Pallas.mkPedersenHomomorphic pp.ckPrimary hpb1 hGens1 hH1 hUS1 hOrd1)
    (Vesta.mkPedersenHomomorphic pp.ckSecondary hpb2 hGens2 hH2 hUS2 hOrd2)
    z0 z1 userAdvice hPre hExact blinding

/-- Recursive-step (`k → k + 1`) completeness of `RecursiveSNARK.step` under `ExactHonestStep`
(`D78`), instantiated directly from concrete `GeneratorParams` validity and the Pasta curve
group-order identities. -/
theorem step_complete_exact_of_generators {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGens1 : ∀ i (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ i (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    {z0 zNext : Vector VestaFp arity} {k : Nat} {snark : RecursiveSNARK arity}
    (hinv : IVCInvariant stepSpec pp z0 k snark)
    (hNoWrapNext : (k + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (userAdvice : UserH)
    (hPre : stepSpec.pre snark.zi)
    (hExact : ExactHonestStep step userAdvice snark.zi zNext)
    (blinding : BlindingSchedule := {}) :
    ∃ snark' : RecursiveSNARK arity,
      RecursiveSNARK.step pp snark userAdvice blinding = .ok snark' ∧
      snark'.zi = zNext ∧
      IVCInvariant stepSpec pp z0 (k + 1) snark' := by
  obtain ⟨_, _, _, _, _, _, _, hpb1, hpb2, _⟩ := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  exact step_complete_exact hComp hStep
    (Pallas.mkPedersenHomomorphic pp.ckPrimary hpb1 hGens1 hH1 hUS1 hOrd1)
    (Vesta.mkPedersenHomomorphic pp.ckSecondary hpb2 hGens2 hH2 hUS2 hOrd2)
    hinv hNoWrapNext userAdvice hPre hExact blinding

/-- **End-to-end multi-step `RecursiveSNARK` completeness under `ExactHonestStep` without abstract
`PedersenHomomorphic`** (`D78`): instantiates `RecursiveSNARK.proveSteps_complete_exact` directly
from `CompiledPublicParams`, on-curve generator checks, `USize` bounds, and the Pasta curve
group-order identities (`isValidPackedBases` is discharged automatically from `hComp.valid`). -/
theorem proveSteps_complete_exact_of_generators {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hGens1 : ∀ i (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ i (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (traj : Nat → Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hPre : ∀ j, j ≤ extraSteps → stepSpec.pre (traj j))
    (hExact : ∀ j, j ≤ extraSteps → ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK arity,
      proveSteps pp (traj 0) advs blinds extraSteps = .ok snark ∧
      snark.zi = traj (extraSteps + 1) ∧
      IVCInvariant stepSpec pp (traj 0) (extraSteps + 1) snark ∧
      verify pp snark (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) ∧
      verifyChecked pp snark (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, hpb1, hpb2, _⟩ := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  exact proveSteps_complete_exact hComp hStep
    (Pallas.mkPedersenHomomorphic pp.ckPrimary hpb1 hGens1 hH1 hUS1 hOrd1)
    (Vesta.mkPedersenHomomorphic pp.ckSecondary hpb2 hGens2 hH2 hUS2 hOrd2)
    traj advs blinds extraSteps hPre hExact hNoWrap

end RecursiveSNARK

end Lurk.Nova
