module

public import LurkProofs.Curve.Pasta
public import LurkProofs.Nova.RelaxedR1CS
public import LurkProofs.Nova.Augmented
public import Lurk.Nova.NIFS

/-!
# Formal Verification of Native Nova NIFS & Native ↔ In-Circuit Equivalence (AUD-23)

Formally verifies `Lurk/Nova/NIFS.lean` on both sides of the Pallas/Vesta cycle (`Lurk.Nova.Pallas`
and `Lurk.Nova.Vesta`) with zero `sorry` and standard Lean axioms only:

1. **`CurveHomomorphic` instantiation from `LurkProofs.Curve.Pasta`**:
   - Proves `toMathlib_eq_toWeierstrass`, `scalarMul_toAffine_isOnCurve`,
     `scalarMul_toAffine_toMathlib`, and `foldPair_spec_of_pasta` unconditionally from
     `LurkProofs.Curve.Pasta` on both Pallas and Vesta.
   - Instantiates `Pallas.CurveHomomorphic` (parameterized only by the curve group-order identity
     `∀ P : PallasCurve, Pasta.q • P = 0`) and `Vesta.CurveHomomorphic` (parameterized only by
     `∀ P : VestaCurve, Pasta.p • P = 0`).
2. **Unconditional native ↔ in-circuit NIFS equivalence (`Pallas` & `Vesta`)**:
   - Proves Fiat-Shamir challenge equality (`NIFS.challengeFull` ↔ `cycleNovaNIFSChallengeWith`),
     128-bit truncation bounds (`NIFS.challenge_toNat`, `NIFS.challenge_lt`), and `toCycleInstanceWith`
     compatibility with `default` and `CycleRunningValid`.
   - Proves `toCycleInstanceWith arity (RelaxedR1CSInstance.fold U1 u2 commT r) =
     cycleNovaNIFSVerifyWith ... (toCycleNIFSInputWith arity ppDigest U1 u2 commT)` bit-for-bit on
     both Pallas and Vesta under `isOnCurve`, matching arity, and the `D39` cycle `u` no-wrap bound
     (requiring NO group-order hypothesis).
3. **Native `NIFS.prove`, `NIFS.proveChecked`, and `NIFS.verify` completeness (`Pallas` & `Vesta`)**:
   - Exact `= .ok` iff characterizations for `NIFS.proveChecked` and `NIFS.verify`.
   - Full `NIFS.prove_verify_complete`: under `PedersenHomomorphic ck`, `isSatRelaxed`, `isSat`,
     and the `D39` no-wrap bound, `NIFS.prove` / `NIFS.proveChecked` / `NIFS.verify` succeed,
     preserve `isSatRelaxed`, advance `u` without wrapping, preserve `isOnCurve`, and match
     `cycleNovaNIFSVerifyWith` bit-for-bit.
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

/-! ## Section 1: Polymorphic Helpers for Bits, Limbs, Curve Folding, and `Except` -/

section PolymorphicHelpers

private theorem except_error_bind_nifs {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

private theorem getD_of_lt {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem pallasFp_ofNat_toNat (x : PallasFp) : PallasFp.ofNat x.toNat = x := by
  apply FieldModel.toNat_injective (F := PallasFp)
  change (PallasFp.ofNat x.toNat).toNat = x.toNat
  have hlt : x.toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) x
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hlt]

private theorem vestaFp_ofNat_toNat (x : VestaFp) : VestaFp.ofNat x.toNat = x := by
  apply FieldModel.toNat_injective (F := VestaFp)
  change (VestaFp.ofNat x.toNat).toNat = x.toNat
  have hlt : x.toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) x
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt]

private theorem bitsToNat_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    bitsToNat (Vector.ofFn fun i : Fin k => if n.testBit i.val then (1 : F) else 0) =
      n % 2 ^ k := by
  have hmod : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
  refine bitsToNat_of_testBit (F := F) (n % 2 ^ k) hmod _ (fun i hi => ?_)
  simp only [Vector.getElem_ofFn, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

private theorem isBool_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    ∀ (i : Nat) (hi : i < k),
      IsBool ((Vector.ofFn fun j : Fin k => if n.testBit j.val then (1 : F) else 0)[i]) := by
  intro i hi
  simp only [Vector.getElem_ofFn]
  by_cases h : n.testBit i = true
  · simp only [h]; exact Or.inr rfl
  · simp only [h]; exact Or.inl rfl

private theorem natToLimbs_zero_eq_default {F : Type} [FieldModel F] (k w : Nat) :
    natToLimbs (F := F) k w 0 = defaultZeroLimbs k := by
  unfold natToLimbs defaultZeroLimbs
  congr 1
  ext i hi
  simp only [Vector.getElem_ofFn, Vector.getElem_replicate, Nat.zero_div, Nat.zero_mod]
  exact Nat.cast_zero

private theorem natToLimbs_limbsToNat_of_lt {F : Type} [FieldModel F]
    {k w n : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) (hn : n < (2 ^ w) ^ k) :
    limbsToNat w (natToLimbs (F := F) k w n) = n :=
  limbsToNat_natToLimbs hw hn

private theorem fold_curvePoint_eq_inCircuit {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    {p q res : CurvePoint F}
    (hp : onCurve b p) (hq : onCurve b q) (hres : onCurve b res)
    {chBits : Nat} (rBits : Vector F chBits) (hbits : ∀ (i : Nat) (hi : i < chBits), IsBool rBits[i])
    (rNat : Nat) (hr : rNat = bitsToNat rBits)
    (hmath : toWeierstrassPoint h3 hb res hres =
      toWeierstrassPoint h3 hb p hp + rNat • toWeierstrassPoint h3 hb q hq) :
    res = pointAdd p (scalarMulBits q rBits) := by
  have hsc : onCurve b (scalarMulBits q rBits) := onCurve_scalarMulBits hq
  have hadd : onCurve b (pointAdd p (scalarMulBits q rBits)) := onCurve_pointAdd hp hsc
  apply toWeierstrassPoint_injective h3 hb hres hadd
  rw [hmath, hr, toWeierstrassPoint_add h3 hb hp hsc,
    toWeierstrassPoint_scalarMulBits h3 hb q hq rBits hbits]

private theorem two_pow_128_lt_p : 2 ^ nifsChallBits < Pasta.p := by
  change 2 ^ 128 < Pasta.p; decide

private theorem two_pow_128_lt_q : 2 ^ nifsChallBits < Pasta.q := by
  change 2 ^ 128 < Pasta.q; decide

private theorem pasta_p_lt_2_256 : Pasta.p < (2 ^ 64) ^ 4 := by decide

private theorem pasta_q_lt_2_256 : Pasta.q < (2 ^ 64) ^ 4 := by decide

end PolymorphicHelpers

/-! ## Section 2: Pallas-Side `CurveHomomorphic`, Native ↔ In-Circuit NIFS, and Completeness -/

namespace Pallas

/-! ### Instantiating `Pallas.CurveHomomorphic` from `LurkProofs.Curve.Pasta` -/

/-- `Pallas.toMathlib` agrees with `Lurk.Pallas.Affine.toWeierstrass` on every on-curve point. -/
theorem toMathlib_eq_toWeierstrass {p : Lurk.Pallas.Affine} (hp : p.isOnCurve = true) :
    toMathlib p = p.toWeierstrass hp := by
  unfold toMathlib toWeierstrassOrZero Lurk.Pallas.Affine.toWeierstrass
  simp only [hp, ↓reduceDIte]

/-- `Lurk.Pallas.Affine.scalarMul` followed by `toAffine` stays on curve. -/
theorem scalarMul_toAffine_isOnCurve (P : Lurk.Pallas.Affine) (r : VestaFp)
    (hP : P.isOnCurve = true) :
    (P.scalarMul r).toAffine.isOnCurve = true :=
  Lurk.Pallas.Jacobian.isOnCurve_toAffine (Lurk.Pallas.Affine.isOnCurve_scalarMul hP r)

/-- `Lurk.Pallas.Affine.scalarMul` followed by `toAffine` computes `r.toNat • toMathlib P`. -/
theorem scalarMul_toAffine_toMathlib (P : Lurk.Pallas.Affine) (r : VestaFp)
    (hP : P.isOnCurve = true) :
    toMathlib (P.scalarMul r).toAffine = r.toNat • toMathlib P := by
  have hjac : (P.scalarMul r).isOnCurve = true := Lurk.Pallas.Affine.isOnCurve_scalarMul hP r
  have haff : (P.scalarMul r).toAffine.isOnCurve = true :=
    Lurk.Pallas.Jacobian.isOnCurve_toAffine hjac
  rw [toMathlib_eq_toWeierstrass haff, toMathlib_eq_toWeierstrass hP]
  exact Lurk.Pallas.Affine.toWeierstrass_scalarMul hP r

private theorem foldSingle_spec (P Q : Lurk.Pallas.Affine) (r : VestaFp)
    (hP : P.isOnCurve = true) (hQ : Q.isOnCurve = true) :
    let j := if r == VestaFp.zero then P.toJacobian else P.toJacobian.add (Q.scalarMul r)
    j.isOnCurve = true ∧
    toMathlib j.toAffine = toMathlib P + r.toNat • toMathlib Q := by
  by_cases hr : r = VestaFp.zero
  · have hrb : (r == VestaFp.zero) = true := beq_iff_eq.mpr hr
    have hr0 : r.toNat = 0 := by rw [hr]; exact FieldModel.toNat_zero (F := VestaFp)
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrb)]
    have hj : P.toJacobian.isOnCurve = true := Lurk.Pallas.Jacobian.isOnCurve_ofAffine hP
    refine ⟨hj, ?_⟩
    rw [Lurk.Pallas.Jacobian.toAffine_ofAffine hP, hr0, zero_nsmul, add_zero]
  · have hrb : (r == VestaFp.zero) = false := beq_false_of_ne hr
    dsimp only
    simp only [hrb, Bool.false_eq_true, ↓reduceIte]
    have hPj : P.toJacobian.isOnCurve = true := Lurk.Pallas.Jacobian.isOnCurve_ofAffine hP
    have hQr : (Q.scalarMul r).isOnCurve = true := Lurk.Pallas.Affine.isOnCurve_scalarMul hQ r
    have hadd : (P.toJacobian.add (Q.scalarMul r)).isOnCurve = true :=
      Lurk.Pallas.Jacobian.isOnCurve_add hPj hQr
    have haff : (P.toJacobian.add (Q.scalarMul r)).toAffine.isOnCurve = true :=
      Lurk.Pallas.Jacobian.isOnCurve_toAffine hadd
    refine ⟨hadd, ?_⟩
    rw [toMathlib_eq_toWeierstrass haff, toMathlib_eq_toWeierstrass hP,
      toMathlib_eq_toWeierstrass hQ]
    change (P.toJacobian.add (Q.scalarMul r)).toWeierstrass hadd =
      P.toWeierstrass hP + r.toNat • Q.toWeierstrass hQ
    rw [Lurk.Pallas.Jacobian.toWeierstrass_add hPj hQr,
      Lurk.Pallas.Jacobian.toWeierstrass_ofAffine P hP,
      Lurk.Pallas.Affine.toWeierstrass_scalarMul hQ r]

/-- Unconditional proof of `Pallas.CurveHomomorphic.foldPair_spec` from `LurkProofs.Curve.Pasta`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : Lurk.Pallas.Affine) (r : VestaFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == VestaFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == VestaFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Pallas.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Pallas.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Pallas.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 := by
  intro j1 j2 aff
  have h1 := foldSingle_spec P1 Q1 r hP1 hQ1
  have h2 := foldSingle_spec P2 Q2 r hP2 hQ2
  have hsz : aff.size = 2 := Lurk.Pallas.batchToAffine_size #[j1, j2]
  have ha0 : aff.getD 0 Lurk.Pallas.Affine.inf = j1.toAffine := by
    have hlt : 0 < aff.size := by omega
    rw [getD_of_lt _ _ hlt]
    simpa [aff] using Lurk.Pallas.batchToAffine_getElem #[j1, j2] 0 (by simp)
  have ha1 : aff.getD 1 Lurk.Pallas.Affine.inf = j2.toAffine := by
    have hlt : 1 < aff.size := by omega
    rw [getD_of_lt _ _ hlt]
    simpa [aff] using Lurk.Pallas.batchToAffine_getElem #[j1, j2] 1 (by simp)
  rw [ha0, ha1]
  exact ⟨Lurk.Pallas.Jacobian.isOnCurve_toAffine h1.1,
    Lurk.Pallas.Jacobian.isOnCurve_toAffine h2.1, h1.2, h2.2⟩

/-- Instantiate `Pallas.CurveHomomorphic` from `LurkProofs.Curve.Pasta` (parameterized only by the
prime curve order identity `#E_Pallas(𝔽_p) = Pasta.q`). -/
theorem mkCurveHomomorphic (hord : ∀ P : PallasCurve, Pasta.q • P = 0) :
    CurveHomomorphic where
  order_dvd := hord
  scalarMul_isOnCurve := fun P r hP => scalarMul_toAffine_isOnCurve P r hP
  scalarMul_toMathlib := fun P r hP => scalarMul_toAffine_toMathlib P r hP
  foldPair_spec := foldPair_spec_of_pasta

/-! ### `toCycleInstanceWith` & `default` / `CycleRunningValid` Bridges -/

/-- `Pallas.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := PallasFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith
    defaultCycleRelaxedInstance
  have hinf : Lurk.Pallas.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [Lurk.Pallas.Affine.toCurvePoint, Lurk.Pallas.Affine.inf]
  have hu0 : PallasFp.ofNat VestaFp.zero.toNat = 0 := by
    have h0 : VestaFp.zero.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [h0]; rfl
  have hx :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := PallasFp) 4 64
          ((Array.replicate arity VestaFp.zero).getD j.val VestaFp.zero).toNat) =
      Vector.replicate arity (defaultZeroLimbs (F := PallasFp) 4) := by
    ext j hj
    have hlt : j < (Array.replicate arity VestaFp.zero).size := by simpa using hj
    simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
    rw [getD_of_lt _ _ hlt, Array.getElem_replicate]
    have h0 : VestaFp.zero.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [h0]
    exact natToLimbs_zero_eq_default (F := PallasFp) 4 64
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0) hx

/-- Every on-curve `Pallas.RelaxedR1CSInstance` satisfies `CycleRunningValid Pallas.b 64` after
`toCycleInstanceWith`. -/
theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid Lurk.Pallas.b 64 (U.toCycleInstanceWith arity) := by
  refine ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun j hj => ?_⟩
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact limbsBounded_natToLimbs pallas_two_pow_64_le _

/-- Every `Pallas.R1CSInstance` produces canonical `< Pasta.q` 64-bit limbs after
`toCycleInstanceWith`. -/
theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltQ : (u.x.getD j VestaFp.zero).toNat < Pasta.q :=
    FieldModel.toNat_lt (F := VestaFp) _
  refine ⟨limbsBounded_natToLimbs pallas_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
  exact hltQ

/-- Every `Pallas.RelaxedR1CSInstance` produces canonical `< Pasta.q` 64-bit limbs after
`toCycleInstanceWith`. -/
theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltQ : (U.x.getD j VestaFp.zero).toNat < Pasta.q :=
    FieldModel.toNat_lt (F := VestaFp) _
  refine ⟨limbsBounded_natToLimbs pallas_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
  exact hltQ

/-- `ofCycleInstance` is a left inverse to `toCycleInstanceWith` on on-curve `Pallas.R1CSInstance`s
of length `arity`. -/
theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  congr 1
  · exact Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hW
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltQ : xs[i].toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) xs[i]
      rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
      exact vestaFp_ofNat_toNat xs[i]

/-- `ofCycleInstance` is a left inverse to `toCycleInstanceWith` on on-curve
`Pallas.RelaxedR1CSInstance`s with `U.u.toNat < Pasta.p` and `U.x.size = arity`. -/
theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true)
    (hu : U.u.toNat < Pasta.p) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hu hx ⊢
  congr 1
  · exact Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hW
  · exact Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hE
  · rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hu]
    exact vestaFp_ofNat_toNat u
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltQ : xs[i].toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) xs[i]
      rw [limbsToNat_natToLimbs pallas_two_pow_64_le (lt_trans hltQ pasta_q_lt_2_256)]
      exact vestaFp_ofNat_toNat xs[i]

/-! ### Native ↔ In-Circuit NIFS Equivalence on Pallas -/

namespace NIFS

/-- `Pallas.NIFS.challengeFull` agrees identically with `cycleNovaNIFSChallengeWith` whenever
`U1.x.size = arity`. -/
theorem challengeFull_eq {arity : Nat} (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine)
    (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params)
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx
  rfl

/-- `Pallas.NIFS.challenge` has exact `toNat` equal to the low 128 bits of `challengeFull`. -/
theorem challenge_toNat (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat =
      (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge
  rw [VestaFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_q)

/-- `Pallas.NIFS.challenge` is strictly below `2 ^ 128`. -/
theorem challenge_lt (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem fold_x_toCycle_eq {arity : Nat}
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (rFull : PallasFp) (r : VestaFp)
    (hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits) :
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := PallasFp) 4 64 ((vecAddScaled U1.x u2.x r).getD j.val VestaFp.zero).toNat) =
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := PallasFp) 4 64
        ((limbsToNat 64 (U1.toCycleInstanceWith arity).x[j] +
          limbsToNat 64 (natToLimbs (F := PallasFp) 4 64 (PrimeField.toNat rFull % 2 ^ nifsChallBits)) *
          limbsToNat 64 (u2.toCycleInstanceWith arity).x[j]) %
          limbsToNat 64 qLimbsPallas)) := by
  refine Vector.ext fun j hj => ?_
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  unfold RelaxedR1CSInstance.toCycleInstanceWith R1CSInstance.toCycleInstanceWith
  dsimp only
  rw [Fin.getElem_fin, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_ofFn, limbsToNat_qLimbsPallas]
  have hlt1 : (U1.x.getD j VestaFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := VestaFp) _) pasta_q_lt_2_256
  have hlt2 : (u2.x.getD j VestaFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := VestaFp) _) pasta_q_lt_2_256
  have hltR : (PrimeField.toNat rFull % 2 ^ nifsChallBits) < (2 ^ 64) ^ 4 :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (lt_trans two_pow_128_lt_q pasta_q_lt_2_256)
  rw [limbsToNat_natToLimbs pallas_two_pow_64_le hlt1,
    limbsToNat_natToLimbs pallas_two_pow_64_le hlt2,
    limbsToNat_natToLimbs pallas_two_pow_64_le hltR]
  have hval : ((vecAddScaled U1.x u2.x r).getD j VestaFp.zero).toNat =
      ((U1.x.getD j VestaFp.zero).toNat +
        (PrimeField.toNat rFull % 2 ^ nifsChallBits) * (u2.x.getD j VestaFp.zero).toNat) % Pasta.q := by
    have hxget : (vecAddScaled U1.x u2.x r).getD j VestaFp.zero =
        U1.x.getD j VestaFp.zero + r * u2.x.getD j VestaFp.zero :=
      vecAddScaled_getD U1.x u2.x r j
    rw [hxget]
    have h1 : FieldModel.toNat (U1.x.getD j VestaFp.zero + r * u2.x.getD j VestaFp.zero) =
        ((U1.x.getD j VestaFp.zero).toNat + (r * u2.x.getD j VestaFp.zero).toNat) % Pasta.q :=
      FieldModel.toNat_add _ _
    have h2 : (r * u2.x.getD j VestaFp.zero).toNat =
        (r.toNat * (u2.x.getD j VestaFp.zero).toNat) % Pasta.q :=
      FieldModel.toNat_mul (F := VestaFp) r (u2.x.getD j VestaFp.zero)
    change FieldModel.toNat (U1.x.getD j VestaFp.zero + r * u2.x.getD j VestaFp.zero) = _
    rw [h1, h2, Nat.add_mod_mod, hrNat]
    rfl
  rw [hval]

/-- **Native ↔ In-Circuit NIFS equivalence on Pallas (unconditional, no group-order hypothesis)**:
folding natively via `Pallas.RelaxedR1CSInstance.fold` with `r = Pallas.NIFS.challenge` and
converting via `toCycleInstanceWith arity` equals `cycleNovaNIFSVerifyWith` bit-for-bit, preserves
`isOnCurve` on both commitments, and advances `u.toNat` without wrapping. -/
theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Pallas.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only
  set r := challenge ppDigest U1 u2 commT
  set rFull := challengeFull ppDigest U1 u2 commT
  set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits := challenge_toNat ppDigest U1 u2 commT
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hW'_on : U'.commW.isOnCurve = true := hPair.1
  have hE'_on : U'.commE.isOnCurve = true := hPair.2.1
  have hW'_math : toMathlib U'.commW = toMathlib U1.commW + r.toNat • toMathlib u2.commW :=
    hPair.2.2.1
  have hE'_math : toMathlib U'.commE = toMathlib U1.commE + r.toNat • toMathlib commT :=
    hPair.2.2.2
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    change (U1.u + r).toNat = U1.u.toNat + r.toNat
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.q :=
      FieldModel.toNat_add U1.u r
    have hltQ : U1.u.toNat + r.toNat < Pasta.q := by omega
    rw [hadd, Nat.mod_eq_of_lt hltQ]
  have hU'_x : U'.x.size = arity := by
    change (vecAddScaled U1.x u2.x r).size = arity
    rw [vecAddScaled_size, hX1, hX2, max_self]
  refine ⟨hW'_on, hE'_on, hU'_u, hU'_x, ?_⟩
  unfold cycleNovaNIFSVerifyWith cycleNovaFold
  have hchall : cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
      (poseidonPerm Lurk.Pallas.poseidonT3Params)
      (toCycleNIFSInputWith arity ppDigest U1 u2 commT) = rFull :=
    (challengeFull_eq ppDigest U1 u2 commT hX1).symm
  rw [hchall]
  set rBits : Vector PallasFp nifsChallBits :=
    Vector.ofFn fun i : Fin nifsChallBits => if (PrimeField.toNat rFull).testBit i.val then 1 else 0
  have hbitsNat : bitsToNat rBits = r.toNat := by
    rw [hrNat]
    exact bitsToNat_ofFn_testBit (F := PallasFp) rFull.toNat nifsChallBits
  have hbitsBool : ∀ (i : Nat) (hi : i < nifsChallBits), IsBool rBits[i] :=
    isBool_ofFn_testBit (F := PallasFp) rFull.toNat nifsChallBits
  have hcommW_eq : U'.commW.toCurvePoint = pointAdd U1.commW.toCurvePoint (scalarMulBits u2.commW.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit pallas_three_lt_p pallas_b_ne_zero
      (onCurve_toCurvePoint hW1) (onCurve_toCurvePoint hW2) (onCurve_toCurvePoint hW'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have hm1 : toWeierstrassPoint pallas_three_lt_p pallas_b_ne_zero U'.commW.toCurvePoint
        (onCurve_toCurvePoint hW'_on) = toMathlib U'.commW := by
      unfold toMathlib toWeierstrassOrZero; simp only [hW'_on, ↓reduceDIte]
    have hm2 : toWeierstrassPoint pallas_three_lt_p pallas_b_ne_zero U1.commW.toCurvePoint
        (onCurve_toCurvePoint hW1) = toMathlib U1.commW := by
      unfold toMathlib toWeierstrassOrZero; simp only [hW1, ↓reduceDIte]
    have hm3 : toWeierstrassPoint pallas_three_lt_p pallas_b_ne_zero u2.commW.toCurvePoint
        (onCurve_toCurvePoint hW2) = toMathlib u2.commW := by
      unfold toMathlib toWeierstrassOrZero; simp only [hW2, ↓reduceDIte]
    rw [hm1, hm2, hm3, hW'_math]
  have hcommE_eq : U'.commE.toCurvePoint = pointAdd U1.commE.toCurvePoint (scalarMulBits commT.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit pallas_three_lt_p pallas_b_ne_zero
      (onCurve_toCurvePoint hE1) (onCurve_toCurvePoint hT) (onCurve_toCurvePoint hE'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have hm1 : toWeierstrassPoint pallas_three_lt_p pallas_b_ne_zero U'.commE.toCurvePoint
        (onCurve_toCurvePoint hE'_on) = toMathlib U'.commE := by
      unfold toMathlib toWeierstrassOrZero; simp only [hE'_on, ↓reduceDIte]
    have hm2 : toWeierstrassPoint pallas_three_lt_p pallas_b_ne_zero U1.commE.toCurvePoint
        (onCurve_toCurvePoint hE1) = toMathlib U1.commE := by
      unfold toMathlib toWeierstrassOrZero; simp only [hE1, ↓reduceDIte]
    have hm3 : toWeierstrassPoint pallas_three_lt_p pallas_b_ne_zero commT.toCurvePoint
        (onCurve_toCurvePoint hT) = toMathlib commT := by
      unfold toMathlib toWeierstrassOrZero; simp only [hT, ↓reduceDIte]
    rw [hm1, hm2, hm3, hE'_math]
  have hu_eq : PallasFp.ofNat U'.u.toNat =
      PallasFp.ofNat U1.u.toNat + ((bitsToNat rBits : Nat) : PallasFp) := by
    rw [hU'_u, hbitsNat]
    exact Nat.cast_add (R := PallasFp) U1.u.toNat r.toNat
  have hx_eq :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := PallasFp) 4 64 (U'.x.getD j.val VestaFp.zero).toNat) =
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := PallasFp) 4 nifsLimbWidth
          ((limbsToNat nifsLimbWidth (toCycleNIFSInputWith arity ppDigest U1 u2 commT).running.x[j] +
            limbsToNat nifsLimbWidth (natToLimbs (F := PallasFp) 4 nifsLimbWidth (PrimeField.toNat rFull % 2 ^ nifsChallBits)) *
            limbsToNat nifsLimbWidth (toCycleNIFSInputWith arity ppDigest U1 u2 commT).fresh.x[j]) %
            limbsToNat nifsLimbWidth qLimbsPallas)) :=
    fold_x_toCycle_eq U1 u2 rFull r hrNat
  unfold RelaxedR1CSInstance.toCycleInstanceWith
  dsimp only
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hcommW_eq) hcommE_eq) hu_eq) hx_eq

/-- Exact iff characterization of `Pallas.NIFS.verify`. -/
theorem verify_eq_ok_iff (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧
      U1.commE.isOnCurve = true ∧
      u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧
      U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  unfold verify
  cases hW1 : U1.commW.isOnCurve
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hE1 : U1.commE.isOnCurve
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hW2 : u2.commW.isOnCurve
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        cases hT : proof.commT.isOnCurve
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hX : U1.x.size = u2.x.size
          · simp only [hX, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hU : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q
            · have hUge : ¬ U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by omega
              simp only [hUge, ↓reduceIte, hU, true_and, pure, Except.pure, Except.ok.injEq]
              exact eq_comm
            · have hUge : U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by omega
              simp only [hUge, ↓reduceIte, hU, false_and,
                throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
          · simp only [bne_iff_ne.mpr hX, ↓reduceIte, hX, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]

/-- Any accepting `Pallas.NIFS.verify` call produces an on-curve folded instance matching
`cycleNovaNIFSVerifyWith` bit-for-bit. -/
theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : PallasFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

/-! ### `Pallas.NIFS.prove`, `proveChecked`, and `verify` Completeness -/

/-- Exact iff characterization of `Pallas.NIFS.proveChecked`: succeeds iff all shape/key/length
checks pass, returning `Pallas.NIFS.prove`. -/
theorem proveChecked_eq_ok_iff (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧
      shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧
      W1.E.size = shape.numCons ∧
      W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧
      u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  unfold proveChecked prove
  cases hwf : shape.isWellFormed
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hck : shape.minGenerators ≤ ck.gens.size
    · have hckf : ¬ shape.minGenerators > ck.gens.size := by omega
      simp only [hckf, ↓reduceIte, hck, true_and]
      by_cases hW1 : W1.W.size = shape.numAux
      · simp only [hW1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hE1 : W1.E.size = shape.numCons
        · simp only [hE1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hW2 : W2.W.size = shape.numAux
          · simp only [hW2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hX1 : U1.x.size = shape.numPub
            · simp only [hX1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
              by_cases hX2 : u2.x.size = shape.numPub
              · simp only [hX2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
                have hCT : commitTChecked shape ck U1 W1 u2 W2 rT =
                    .ok (commitT shape ck U1 W1 u2 W2 rT) :=
                  (commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩
                rw [hCT]
                have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
                  unfold commitT
                  split_ifs
                  · simp
                  · dsimp only; rw [computeCrossTermFast_eq, computeCrossTerm_size]
                have hFoldW : W1.foldChecked W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
                    (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) =
                    .ok (W1.fold W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)) :=
                  (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr
                    ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
                have hFoldU : U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
                    (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) =
                    .ok (U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)) :=
                  (RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hX1.trans hX2.symm, rfl⟩
                have hTask :
                    (Task.spawn fun _ => U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
                    U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
                have hTaskU :
                    (Task.spawn fun _ => U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
                    U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
                simp only [bind, Except.bind, pure, Except.pure]
                rw [hFoldW, hTask, hFoldU, hTaskU]
                simp only [Except.ok.injEq]
                exact eq_comm
              · simp only [bne_iff_ne.mpr hX2, ↓reduceIte, hX2, false_and,
                  throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
            · simp only [bne_iff_ne.mpr hX1, ↓reduceIte, hX1, false_and,
                throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
          · simp only [bne_iff_ne.mpr hW2, ↓reduceIte, hW2, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
        · simp only [bne_iff_ne.mpr hE1, ↓reduceIte, hE1, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
      · simp only [bne_iff_ne.mpr hW1, ↓reduceIte, hW1, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
    · have hckt : shape.minGenerators > ck.gens.size := by omega
      simp only [hckt, ↓reduceIte, hck, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]

/-- **Full Pallas NIFS completeness**: under `PedersenHomomorphic ck`, if `(U1, W1)` satisfies
`Pallas.isSatRelaxed`, `(u2, W2)` satisfies `Pallas.isSat`, and `U1.u` satisfies the `D39` no-wrap
bound, then `NIFS.prove` / `NIFS.proveChecked` / `NIFS.verify` all succeed and agree, preserve
`isSatRelaxed`, preserve `isOnCurve`, advance `u` without wrapping, and match the in-circuit
verifier `cycleNovaNIFSVerifyWith` bit-for-bit. -/
theorem prove_verify_complete {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true)
    (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rT : VestaFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧
    isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  have h1' := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  have h2' := (isSat_eq_true_iff shape ck u2 W2).mp h2
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := h1'
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := h2'
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1
  set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTaskU : (Task.spawn fun _ => U1.fold u2 commT r).get = U1.fold u2 commT r := rfl
  rw [hTaskU]
  have hfold := isSatRelaxed_fold hPed shape h1 h2 rT r
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hTeq : T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assemble W2.W u2.x) := hTspec.1
  have hcommTeq : commT = Lurk.Pallas.commitBlindedAffine ck T rT := hTspec.2
  have hTsz : T.size = shape.numCons := by rw [hTeq, computeCrossTerm_size]
  have hpW1 : U1.commW.isOnCurve = true := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux)
  have hpE1 : U1.commE.isOnCurve = true := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons)
  have hpW2 : u2.commW.isOnCurve = true := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux)
  have hpT : commT.isOnCurve = true := hcommTeq ▸ hPed.commitBlindedAffine_isOnCurve T rT (hTsz ▸ hCons)
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) :=
    (verify_eq_ok_iff ..).mpr ⟨hpW1, hpE1, hpW2, hpT, hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  have hprovChk : proveChecked ppDigest shape ck U1 W1 u2 W2 rT =
      .ok (⟨commT⟩, U1.fold u2 commT r, W1.fold W2 T rT r) := by
    refine (proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, ?_⟩
    unfold prove
    rfl
  exact ⟨hprovChk, hver, hfold.2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS

end Pallas

/-! ## Section 3: Vesta-Side `CurveHomomorphic`, Native ↔ In-Circuit NIFS, and Completeness -/

namespace Vesta

/-! ### Instantiating `Vesta.CurveHomomorphic` from `LurkProofs.Curve.Pasta` -/

/-- `Vesta.toMathlib` agrees with `Lurk.Vesta.Affine.toWeierstrass` on every on-curve point. -/
theorem toMathlib_eq_toWeierstrass {p : Lurk.Vesta.Affine} (hp : p.isOnCurve = true) :
    toMathlib p = p.toWeierstrass hp := by
  unfold toMathlib toWeierstrassOrZero Lurk.Vesta.Affine.toWeierstrass
  simp only [hp, ↓reduceDIte]

/-- `Lurk.Vesta.Affine.scalarMul` followed by `toAffine` stays on curve. -/
theorem scalarMul_toAffine_isOnCurve (P : Lurk.Vesta.Affine) (r : PallasFp)
    (hP : P.isOnCurve = true) :
    (P.scalarMul r).toAffine.isOnCurve = true :=
  Lurk.Vesta.Jacobian.isOnCurve_toAffine (Lurk.Vesta.Affine.isOnCurve_scalarMul hP r)

/-- `Lurk.Vesta.Affine.scalarMul` followed by `toAffine` computes `r.toNat • toMathlib P`. -/
theorem scalarMul_toAffine_toMathlib (P : Lurk.Vesta.Affine) (r : PallasFp)
    (hP : P.isOnCurve = true) :
    toMathlib (P.scalarMul r).toAffine = r.toNat • toMathlib P := by
  have hjac : (P.scalarMul r).isOnCurve = true := Lurk.Vesta.Affine.isOnCurve_scalarMul hP r
  have haff : (P.scalarMul r).toAffine.isOnCurve = true :=
    Lurk.Vesta.Jacobian.isOnCurve_toAffine hjac
  rw [toMathlib_eq_toWeierstrass haff, toMathlib_eq_toWeierstrass hP]
  exact Lurk.Vesta.Affine.toWeierstrass_scalarMul hP r

private theorem foldSingle_spec (P Q : Lurk.Vesta.Affine) (r : PallasFp)
    (hP : P.isOnCurve = true) (hQ : Q.isOnCurve = true) :
    let j := if r == PallasFp.zero then P.toJacobian else P.toJacobian.add (Q.scalarMul r)
    j.isOnCurve = true ∧
    toMathlib j.toAffine = toMathlib P + r.toNat • toMathlib Q := by
  by_cases hr : r = PallasFp.zero
  · have hrb : (r == PallasFp.zero) = true := beq_iff_eq.mpr hr
    have hr0 : r.toNat = 0 := by rw [hr]; exact FieldModel.toNat_zero (F := PallasFp)
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrb)]
    have hj : P.toJacobian.isOnCurve = true := Lurk.Vesta.Jacobian.isOnCurve_ofAffine hP
    refine ⟨hj, ?_⟩
    rw [Lurk.Vesta.Jacobian.toAffine_ofAffine hP, hr0, zero_nsmul, add_zero]
  · have hrb : (r == PallasFp.zero) = false := beq_false_of_ne hr
    dsimp only
    simp only [hrb, Bool.false_eq_true, ↓reduceIte]
    have hPj : P.toJacobian.isOnCurve = true := Lurk.Vesta.Jacobian.isOnCurve_ofAffine hP
    have hQr : (Q.scalarMul r).isOnCurve = true := Lurk.Vesta.Affine.isOnCurve_scalarMul hQ r
    have hadd : (P.toJacobian.add (Q.scalarMul r)).isOnCurve = true :=
      Lurk.Vesta.Jacobian.isOnCurve_add hPj hQr
    have haff : (P.toJacobian.add (Q.scalarMul r)).toAffine.isOnCurve = true :=
      Lurk.Vesta.Jacobian.isOnCurve_toAffine hadd
    refine ⟨hadd, ?_⟩
    rw [toMathlib_eq_toWeierstrass haff, toMathlib_eq_toWeierstrass hP,
      toMathlib_eq_toWeierstrass hQ]
    change (P.toJacobian.add (Q.scalarMul r)).toWeierstrass hadd =
      P.toWeierstrass hP + r.toNat • Q.toWeierstrass hQ
    rw [Lurk.Vesta.Jacobian.toWeierstrass_add hPj hQr,
      Lurk.Vesta.Jacobian.toWeierstrass_ofAffine P hP,
      Lurk.Vesta.Affine.toWeierstrass_scalarMul hQ r]

/-- Unconditional proof of `Vesta.CurveHomomorphic.foldPair_spec` from `LurkProofs.Curve.Pasta`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : Lurk.Vesta.Affine) (r : PallasFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == PallasFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == PallasFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Vesta.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Vesta.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Vesta.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 := by
  intro j1 j2 aff
  have h1 := foldSingle_spec P1 Q1 r hP1 hQ1
  have h2 := foldSingle_spec P2 Q2 r hP2 hQ2
  have hsz : aff.size = 2 := Lurk.Vesta.batchToAffine_size #[j1, j2]
  have ha0 : aff.getD 0 Lurk.Vesta.Affine.inf = j1.toAffine := by
    have hlt : 0 < aff.size := by omega
    rw [getD_of_lt _ _ hlt]
    simpa [aff] using Lurk.Vesta.batchToAffine_getElem #[j1, j2] 0 (by simp)
  have ha1 : aff.getD 1 Lurk.Vesta.Affine.inf = j2.toAffine := by
    have hlt : 1 < aff.size := by omega
    rw [getD_of_lt _ _ hlt]
    simpa [aff] using Lurk.Vesta.batchToAffine_getElem #[j1, j2] 1 (by simp)
  rw [ha0, ha1]
  exact ⟨Lurk.Vesta.Jacobian.isOnCurve_toAffine h1.1,
    Lurk.Vesta.Jacobian.isOnCurve_toAffine h2.1, h1.2, h2.2⟩

/-- Instantiate `Vesta.CurveHomomorphic` from `LurkProofs.Curve.Pasta` (parameterized only by the
prime curve order identity `#E_Vesta(𝔽_q) = Pasta.p`). -/
theorem mkCurveHomomorphic (hord : ∀ P : VestaCurve, Pasta.p • P = 0) :
    CurveHomomorphic where
  order_dvd := hord
  scalarMul_isOnCurve := fun P r hP => scalarMul_toAffine_isOnCurve P r hP
  scalarMul_toMathlib := fun P r hP => scalarMul_toAffine_toMathlib P r hP
  foldPair_spec := foldPair_spec_of_pasta

/-! ### `toCycleInstanceWith` & `default` / `CycleRunningValid` Bridges -/

/-- `Vesta.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := VestaFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith
    defaultCycleRelaxedInstance
  have hinf : Lurk.Vesta.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [Lurk.Vesta.Affine.toCurvePoint, Lurk.Vesta.Affine.inf]
  have hu0 : VestaFp.ofNat PallasFp.zero.toNat = 0 := by
    have h0 : PallasFp.zero.toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
    rw [h0]; rfl
  have hx :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := VestaFp) 4 64
          ((Array.replicate arity PallasFp.zero).getD j.val PallasFp.zero).toNat) =
      Vector.replicate arity (defaultZeroLimbs (F := VestaFp) 4) := by
    ext j hj
    have hlt : j < (Array.replicate arity PallasFp.zero).size := by simpa using hj
    simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
    rw [getD_of_lt _ _ hlt, Array.getElem_replicate]
    have h0 : PallasFp.zero.toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
    rw [h0]
    exact natToLimbs_zero_eq_default (F := VestaFp) 4 64
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0) hx

/-- Every on-curve `Vesta.RelaxedR1CSInstance` satisfies `CycleRunningValid Vesta.b 64` after
`toCycleInstanceWith`. -/
theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid Lurk.Vesta.b 64 (U.toCycleInstanceWith arity) := by
  refine ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun j hj => ?_⟩
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact limbsBounded_natToLimbs vesta_two_pow_64_le _

/-- Every `Vesta.R1CSInstance` produces canonical `< Pasta.p` 64-bit limbs after
`toCycleInstanceWith`. -/
theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltP : (u.x.getD j PallasFp.zero).toNat < Pasta.p :=
    FieldModel.toNat_lt (F := PallasFp) _
  refine ⟨limbsBounded_natToLimbs vesta_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
  exact hltP

/-- Every `Vesta.RelaxedR1CSInstance` produces canonical `< Pasta.p` 64-bit limbs after
`toCycleInstanceWith`. -/
theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance)
    (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  have hltP : (U.x.getD j PallasFp.zero).toNat < Pasta.p :=
    FieldModel.toNat_lt (F := PallasFp) _
  refine ⟨limbsBounded_natToLimbs vesta_two_pow_64_le _, ?_⟩
  rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
  exact hltP

/-- `ofCycleInstance` is a left inverse to `toCycleInstanceWith` on on-curve `Vesta.R1CSInstance`s
of length `arity`. -/
theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  congr 1
  · exact Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hW
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltP : xs[i].toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) xs[i]
      rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
      exact pallasFp_ofNat_toNat xs[i]

/-- `ofCycleInstance` is a left inverse to `toCycleInstanceWith` on on-curve
`Vesta.RelaxedR1CSInstance`s of length `arity` (unconditional on `u` since `Pasta.p < Pasta.q`). -/
theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hx ⊢
  congr 1
  · exact Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hW
  · exact Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hE
  · have huQ : u.toNat < Pasta.q :=
      lt_trans (FieldModel.toNat_lt (F := PallasFp) u) pasta_p_lt_vesta_modulus
    rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt huQ]
    exact pallasFp_ofNat_toNat u
  · apply Array.ext
    · simp [hx]
    · intro i hi1 hi2
      have hiA : i < arity := by simpa [hx] using hi2
      simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
      rw [getD_of_lt _ _ hi2]
      have hltP : xs[i].toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) xs[i]
      rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP pasta_p_lt_2_256)]
      exact pallasFp_ofNat_toNat xs[i]

/-! ### Native ↔ In-Circuit NIFS Equivalence on Vesta -/

namespace NIFS

/-- `Vesta.NIFS.challengeFull` agrees identically with `cycleNovaNIFSChallengeWith` whenever
`U1.x.size = arity`. -/
theorem challengeFull_eq {arity : Nat} (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine)
    (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params)
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx
  rfl

/-- `Vesta.NIFS.challenge` has exact `toNat` equal to the low 128 bits of `challengeFull`. -/
theorem challenge_toNat (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat =
      (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge
  rw [PallasFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_p)

/-- `Vesta.NIFS.challenge` is strictly below `2 ^ 128`. -/
theorem challenge_lt (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem fold_x_toCycle_eq {arity : Nat}
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (rFull : VestaFp) (r : PallasFp)
    (hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits) :
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := VestaFp) 4 64 ((vecAddScaled U1.x u2.x r).getD j.val PallasFp.zero).toNat) =
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := VestaFp) 4 64
        ((limbsToNat 64 (U1.toCycleInstanceWith arity).x[j] +
          limbsToNat 64 (natToLimbs (F := VestaFp) 4 64 (PrimeField.toNat rFull % 2 ^ nifsChallBits)) *
          limbsToNat 64 (u2.toCycleInstanceWith arity).x[j]) %
          limbsToNat 64 pLimbsVesta)) := by
  refine Vector.ext fun j hj => ?_
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  unfold RelaxedR1CSInstance.toCycleInstanceWith R1CSInstance.toCycleInstanceWith
  dsimp only
  rw [Fin.getElem_fin, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_ofFn, limbsToNat_pLimbsVesta]
  have hlt1 : (U1.x.getD j PallasFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := PallasFp) _) pasta_p_lt_2_256
  have hlt2 : (u2.x.getD j PallasFp.zero).toNat < (2 ^ 64) ^ 4 :=
    lt_trans (FieldModel.toNat_lt (F := PallasFp) _) pasta_p_lt_2_256
  have hltR : (PrimeField.toNat rFull % 2 ^ nifsChallBits) < (2 ^ 64) ^ 4 :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (lt_trans two_pow_128_lt_p pasta_p_lt_2_256)
  rw [limbsToNat_natToLimbs vesta_two_pow_64_le hlt1,
    limbsToNat_natToLimbs vesta_two_pow_64_le hlt2,
    limbsToNat_natToLimbs vesta_two_pow_64_le hltR]
  have hval : ((vecAddScaled U1.x u2.x r).getD j PallasFp.zero).toNat =
      ((U1.x.getD j PallasFp.zero).toNat +
        (PrimeField.toNat rFull % 2 ^ nifsChallBits) * (u2.x.getD j PallasFp.zero).toNat) % Pasta.p := by
    have hxget : (vecAddScaled U1.x u2.x r).getD j PallasFp.zero =
        U1.x.getD j PallasFp.zero + r * u2.x.getD j PallasFp.zero :=
      vecAddScaled_getD U1.x u2.x r j
    rw [hxget]
    have h1 : FieldModel.toNat (U1.x.getD j PallasFp.zero + r * u2.x.getD j PallasFp.zero) =
        ((U1.x.getD j PallasFp.zero).toNat + (r * u2.x.getD j PallasFp.zero).toNat) % Pasta.p :=
      FieldModel.toNat_add _ _
    have h2 : (r * u2.x.getD j PallasFp.zero).toNat =
        (r.toNat * (u2.x.getD j PallasFp.zero).toNat) % Pasta.p :=
      FieldModel.toNat_mul (F := PallasFp) r (u2.x.getD j PallasFp.zero)
    change FieldModel.toNat (U1.x.getD j PallasFp.zero + r * u2.x.getD j PallasFp.zero) = _
    rw [h1, h2, Nat.add_mod_mod, hrNat]
    rfl
  rw [hval]

/-- **Native ↔ In-Circuit NIFS equivalence on Vesta (unconditional, no group-order hypothesis)**:
folding natively via `Vesta.RelaxedR1CSInstance.fold` with `r = Vesta.NIFS.challenge` and
converting via `toCycleInstanceWith arity` equals `cycleNovaNIFSVerifyWith` bit-for-bit, preserves
`isOnCurve` on both commitments, and advances `u.toNat` without wrapping. -/
theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Vesta.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only
  set r := challenge ppDigest U1 u2 commT
  set rFull := challengeFull ppDigest U1 u2 commT
  set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrNat : r.toNat = rFull.toNat % 2 ^ nifsChallBits := challenge_toNat ppDigest U1 u2 commT
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hW'_on : U'.commW.isOnCurve = true := hPair.1
  have hE'_on : U'.commE.isOnCurve = true := hPair.2.1
  have hW'_math : toMathlib U'.commW = toMathlib U1.commW + r.toNat • toMathlib u2.commW :=
    hPair.2.2.1
  have hE'_math : toMathlib U'.commE = toMathlib U1.commE + r.toNat • toMathlib commT :=
    hPair.2.2.2
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    change (U1.u + r).toNat = U1.u.toNat + r.toNat
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.p :=
      FieldModel.toNat_add U1.u r
    have hltP : U1.u.toNat + r.toNat < Pasta.p := by omega
    rw [hadd, Nat.mod_eq_of_lt hltP]
  have hU'_x : U'.x.size = arity := by
    change (vecAddScaled U1.x u2.x r).size = arity
    rw [vecAddScaled_size, hX1, hX2, max_self]
  refine ⟨hW'_on, hE'_on, hU'_u, hU'_x, ?_⟩
  unfold cycleNovaNIFSVerifyWith cycleNovaFold
  have hchall : cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
      (poseidonPerm Lurk.Vesta.poseidonT3Params)
      (toCycleNIFSInputWith arity ppDigest U1 u2 commT) = rFull :=
    (challengeFull_eq ppDigest U1 u2 commT hX1).symm
  rw [hchall]
  set rBits : Vector VestaFp nifsChallBits :=
    Vector.ofFn fun i : Fin nifsChallBits => if (PrimeField.toNat rFull).testBit i.val then 1 else 0
  have hbitsNat : bitsToNat rBits = r.toNat := by
    rw [hrNat]
    exact bitsToNat_ofFn_testBit (F := VestaFp) rFull.toNat nifsChallBits
  have hbitsBool : ∀ (i : Nat) (hi : i < nifsChallBits), IsBool rBits[i] :=
    isBool_ofFn_testBit (F := VestaFp) rFull.toNat nifsChallBits
  have hcommW_eq : U'.commW.toCurvePoint = pointAdd U1.commW.toCurvePoint (scalarMulBits u2.commW.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit vesta_three_lt_q vesta_b_ne_zero
      (onCurve_toCurvePoint hW1) (onCurve_toCurvePoint hW2) (onCurve_toCurvePoint hW'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have hm1 : toWeierstrassPoint vesta_three_lt_q vesta_b_ne_zero U'.commW.toCurvePoint
        (onCurve_toCurvePoint hW'_on) = toMathlib U'.commW := by
      unfold toMathlib toWeierstrassOrZero; simp only [hW'_on, ↓reduceDIte]
    have hm2 : toWeierstrassPoint vesta_three_lt_q vesta_b_ne_zero U1.commW.toCurvePoint
        (onCurve_toCurvePoint hW1) = toMathlib U1.commW := by
      unfold toMathlib toWeierstrassOrZero; simp only [hW1, ↓reduceDIte]
    have hm3 : toWeierstrassPoint vesta_three_lt_q vesta_b_ne_zero u2.commW.toCurvePoint
        (onCurve_toCurvePoint hW2) = toMathlib u2.commW := by
      unfold toMathlib toWeierstrassOrZero; simp only [hW2, ↓reduceDIte]
    rw [hm1, hm2, hm3, hW'_math]
  have hcommE_eq : U'.commE.toCurvePoint = pointAdd U1.commE.toCurvePoint (scalarMulBits commT.toCurvePoint rBits) := by
    apply fold_curvePoint_eq_inCircuit vesta_three_lt_q vesta_b_ne_zero
      (onCurve_toCurvePoint hE1) (onCurve_toCurvePoint hT) (onCurve_toCurvePoint hE'_on)
      rBits hbitsBool r.toNat hbitsNat.symm
    have hm1 : toWeierstrassPoint vesta_three_lt_q vesta_b_ne_zero U'.commE.toCurvePoint
        (onCurve_toCurvePoint hE'_on) = toMathlib U'.commE := by
      unfold toMathlib toWeierstrassOrZero; simp only [hE'_on, ↓reduceDIte]
    have hm2 : toWeierstrassPoint vesta_three_lt_q vesta_b_ne_zero U1.commE.toCurvePoint
        (onCurve_toCurvePoint hE1) = toMathlib U1.commE := by
      unfold toMathlib toWeierstrassOrZero; simp only [hE1, ↓reduceDIte]
    have hm3 : toWeierstrassPoint vesta_three_lt_q vesta_b_ne_zero commT.toCurvePoint
        (onCurve_toCurvePoint hT) = toMathlib commT := by
      unfold toMathlib toWeierstrassOrZero; simp only [hT, ↓reduceDIte]
    rw [hm1, hm2, hm3, hE'_math]
  have hu_eq : VestaFp.ofNat U'.u.toNat =
      VestaFp.ofNat U1.u.toNat + ((bitsToNat rBits : Nat) : VestaFp) := by
    rw [hU'_u, hbitsNat]
    exact Nat.cast_add (R := VestaFp) U1.u.toNat r.toNat
  have hx_eq :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := VestaFp) 4 64 (U'.x.getD j.val PallasFp.zero).toNat) =
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := VestaFp) 4 nifsLimbWidth
          ((limbsToNat nifsLimbWidth (toCycleNIFSInputWith arity ppDigest U1 u2 commT).running.x[j] +
            limbsToNat nifsLimbWidth (natToLimbs (F := VestaFp) 4 nifsLimbWidth (PrimeField.toNat rFull % 2 ^ nifsChallBits)) *
            limbsToNat nifsLimbWidth (toCycleNIFSInputWith arity ppDigest U1 u2 commT).fresh.x[j]) %
            limbsToNat nifsLimbWidth pLimbsVesta)) :=
    fold_x_toCycle_eq U1 u2 rFull r hrNat
  unfold RelaxedR1CSInstance.toCycleInstanceWith
  dsimp only
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hcommW_eq) hcommE_eq) hu_eq) hx_eq

/-- Exact iff characterization of `Vesta.NIFS.verify`. -/
theorem verify_eq_ok_iff (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧
      U1.commE.isOnCurve = true ∧
      u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧
      U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  unfold verify
  cases hW1 : U1.commW.isOnCurve
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hE1 : U1.commE.isOnCurve
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hW2 : u2.commW.isOnCurve
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        cases hT : proof.commT.isOnCurve
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hX : U1.x.size = u2.x.size
          · simp only [hX, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hU : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q
            · have hUge : ¬ U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by omega
              simp only [hUge, ↓reduceIte, hU, true_and, pure, Except.pure, Except.ok.injEq]
              exact eq_comm
            · have hUge : U1.u.toNat + 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by omega
              simp only [hUge, ↓reduceIte, hU, false_and,
                throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
          · simp only [bne_iff_ne.mpr hX, ↓reduceIte, hX, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]

/-- Any accepting `Vesta.NIFS.verify` call produces an on-curve folded instance matching
`cycleNovaNIFSVerifyWith` bit-for-bit. -/
theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : VestaFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

/-! ### `Vesta.NIFS.prove`, `proveChecked`, and `verify` Completeness -/

/-- Exact iff characterization of `Vesta.NIFS.proveChecked`: succeeds iff all shape/key/length
checks pass, returning `Vesta.NIFS.prove`. -/
theorem proveChecked_eq_ok_iff (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧
      shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧
      W1.E.size = shape.numCons ∧
      W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧
      u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  unfold proveChecked prove
  cases hwf : shape.isWellFormed
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hck : shape.minGenerators ≤ ck.gens.size
    · have hckf : ¬ shape.minGenerators > ck.gens.size := by omega
      simp only [hckf, ↓reduceIte, hck, true_and]
      by_cases hW1 : W1.W.size = shape.numAux
      · simp only [hW1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hE1 : W1.E.size = shape.numCons
        · simp only [hE1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hW2 : W2.W.size = shape.numAux
          · simp only [hW2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hX1 : U1.x.size = shape.numPub
            · simp only [hX1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
              by_cases hX2 : u2.x.size = shape.numPub
              · simp only [hX2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
                have hCT : commitTChecked shape ck U1 W1 u2 W2 rT =
                    .ok (commitT shape ck U1 W1 u2 W2 rT) :=
                  (commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩
                rw [hCT]
                have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
                  unfold commitT
                  split_ifs
                  · simp
                  · dsimp only; rw [computeCrossTermFast_eq, computeCrossTerm_size]
                have hFoldW : W1.foldChecked W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
                    (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) =
                    .ok (W1.fold W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)) :=
                  (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr
                    ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
                have hFoldU : U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
                    (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) =
                    .ok (U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)) :=
                  (RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hX1.trans hX2.symm, rfl⟩
                have hTask :
                    (Task.spawn fun _ => U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
                    U1.foldChecked u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
                have hTaskU :
                    (Task.spawn fun _ => U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2)).get =
                    U1.fold u2 (commitT shape ck U1 W1 u2 W2 rT).2
                      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) := rfl
                simp only [bind, Except.bind, pure, Except.pure]
                rw [hFoldW, hTask, hFoldU, hTaskU]
                simp only [Except.ok.injEq]
                exact eq_comm
              · simp only [bne_iff_ne.mpr hX2, ↓reduceIte, hX2, false_and,
                  throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
            · simp only [bne_iff_ne.mpr hX1, ↓reduceIte, hX1, false_and,
                throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
          · simp only [bne_iff_ne.mpr hW2, ↓reduceIte, hW2, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
        · simp only [bne_iff_ne.mpr hE1, ↓reduceIte, hE1, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
      · simp only [bne_iff_ne.mpr hW1, ↓reduceIte, hW1, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]
    · have hckt : shape.minGenerators > ck.gens.size := by omega
      simp only [hckt, ↓reduceIte, hck, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind_nifs, reduceCtorEq]

/-- **Full Vesta NIFS completeness**: under `PedersenHomomorphic ck`, if `(U1, W1)` satisfies
`Vesta.isSatRelaxed`, `(u2, W2)` satisfies `Vesta.isSat`, and `U1.u` satisfies the `D39` no-wrap
bound, then `NIFS.prove` / `NIFS.proveChecked` / `NIFS.verify` all succeed and agree, preserve
`isSatRelaxed`, preserve `isOnCurve`, advance `u` without wrapping, and match the in-circuit
verifier `cycleNovaNIFSVerifyWith` bit-for-bit. -/
theorem prove_verify_complete {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true)
    (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rT : PallasFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧
    isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧
    U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧
    U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  have h1' := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  have h2' := (isSat_eq_true_iff shape ck u2 W2).mp h2
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := h1'
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := h2'
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1
  set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTaskU : (Task.spawn fun _ => U1.fold u2 commT r).get = U1.fold u2 commT r := rfl
  rw [hTaskU]
  have hfold := isSatRelaxed_fold hPed shape h1 h2 rT r
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hTeq : T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assemble W2.W u2.x) := hTspec.1
  have hcommTeq : commT = Lurk.Vesta.commitBlindedAffine ck T rT := hTspec.2
  have hTsz : T.size = shape.numCons := by rw [hTeq, computeCrossTerm_size]
  have hpW1 : U1.commW.isOnCurve = true := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux)
  have hpE1 : U1.commE.isOnCurve = true := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons)
  have hpW2 : u2.commW.isOnCurve = true := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux)
  have hpT : commT.isOnCurve = true := hcommTeq ▸ hPed.commitBlindedAffine_isOnCurve T rT (hTsz ▸ hCons)
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) :=
    (verify_eq_ok_iff ..).mpr ⟨hpW1, hpE1, hpW2, hpT, hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  have hprovChk : proveChecked ppDigest shape ck U1 W1 u2 W2 rT =
      .ok (⟨commT⟩, U1.fold u2 commT r, W1.fold W2 T rT r) := by
    refine (proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, ?_⟩
    unfold prove
    rfl
  exact ⟨hprovChk, hver, hfold.2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS

end Vesta

end Lurk.Nova
