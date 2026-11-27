module

public import LurkProofs.Curve.Pasta
public import LurkProofs.Nova.RelaxedR1CS
public import LurkProofs.Nova.Augmented
public import Lurk.Nova.NIFS

/-!
# Formal Verification of Native Nova NIFS & Native ↔ In-Circuit Equivalence (AUD-23)

Formally verifies `Lurk/Nova/NIFS.lean` on both sides of the Pallas/Vesta cycle (`Lurk.Nova.Pallas`
and `Lurk.Nova.Vesta`) with zero `sorry` and standard Lean axioms only, factoring all shared
cycle-folding, canonical-limb, and completeness proofs polymorphically across both sides.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk
open scoped Std.WP

/-! ## Section 1: Polymorphic Helpers for Bits, Limbs, Curve Folding, and NIFS Completeness -/

section PolymorphicHelpers

private theorem getD_of_lt {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, h]

private theorem two_pow_128_lt_p : 2 ^ nifsChallBits < Pasta.p := by change 2 ^ 128 < Pasta.p; decide
private theorem two_pow_128_lt_q : 2 ^ nifsChallBits < Pasta.q := by change 2 ^ 128 < Pasta.q; decide
private theorem pasta_p_lt_2_256 : Pasta.p < (2 ^ 64) ^ 4 := by decide
private theorem pasta_q_lt_2_256 : Pasta.q < (2 ^ 64) ^ 4 := by decide

private theorem bitsToNat_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    bitsToNat (Vector.ofFn fun i : Fin k => if n.testBit i.val then (1 : F) else 0) = n % 2 ^ k :=
  bitsToNat_of_testBit (F := F) (n % 2 ^ k) (Nat.mod_lt n (Nat.two_pow_pos k)) _ fun i hi => by
    simp [Nat.testBit_mod_two_pow, hi]

private theorem isBool_ofFn_testBit {F : Type} [FieldModel F] (n k : Nat) :
    ∀ (i : Nat) (hi : i < k),
      IsBool ((Vector.ofFn fun j : Fin k => if n.testBit j.val then (1 : F) else 0)[i]) := fun i hi => by
  simp only [Vector.getElem_ofFn]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem natToLimbs_zero_eq_default {F : Type} [FieldModel F] (k w : Nat) :
    natToLimbs (F := F) k w 0 = defaultZeroLimbs k := by
  unfold natToLimbs defaultZeroLimbs; congr 1; ext i hi; simp

private theorem xLimbs_default_generic {F B : Type} [FieldModel F] [FieldModel B] (arity : Nat) :
    (Vector.ofFn fun j : Fin arity =>
      natToLimbs (F := B) 4 64 (FieldModel.toNat ((Array.replicate arity (0 : F)).getD j.val 0))) =
    Vector.replicate arity (defaultZeroLimbs (F := B) 4) := by
  ext j hj; simp [Array.getD, FieldModel.toNat_zero, natToLimbs_zero_eq_default]

private theorem xLimbs_canonical_generic {F B : Type} [FieldModel F] [FieldModel B]
    (h64 : 2 ^ 64 ≤ FieldModel.modulus B) (hF : FieldModel.modulus F < (2 ^ 64) ^ 4)
    (xs : Array F) (j : Nat) :
    limbsBounded 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (xs.getD j 0))) ∧
    limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (xs.getD j 0))) < FieldModel.modulus F := by
  have hlt := FieldModel.toNat_lt (F := F) (xs.getD j 0)
  exact ⟨limbsBounded_natToLimbs h64 _, by rw [limbsToNat_natToLimbs h64 (lt_trans hlt hF)]; exact hlt⟩

private theorem ofCycle_toCycle_x_generic {F B : Type} [FieldModel F] [FieldModel B]
    (h64 : 2 ^ 64 ≤ FieldModel.modulus B) (hF : FieldModel.modulus F < (2 ^ 64) ^ 4)
    {arity : Nat} {xs : Array F} (hx : xs.size = arity) :
    Array.map (fun ls => ((limbsToNat 64 ls : Nat) : F))
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64 (FieldModel.toNat (xs.getD j.val 0))).toArray = xs := by
  apply Array.ext (by simp [hx]); intro i _ hi2
  simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn, getD_of_lt _ _ hi2]
  rw [limbsToNat_natToLimbs h64 (lt_trans (FieldModel.toNat_lt (F := F) xs[i]) hF)]
  exact FieldModel.cast_toNat xs[i]

private theorem fold_curvePoint_eq_inCircuit {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0) {p q res : CurvePoint F}
    (hp : onCurve b p) (hq : onCurve b q) (hres : onCurve b res)
    {chBits : Nat} (rBits : Vector F chBits) (hbits : ∀ (i : Nat) (hi : i < chBits), IsBool rBits[i])
    (rNat : Nat) (hr : rNat = bitsToNat rBits)
    (hmath : toWeierstrassPoint h3 hb res hres =
      toWeierstrassPoint h3 hb p hp + rNat • toWeierstrassPoint h3 hb q hq) :
    res = pointAdd p (scalarMulBits q rBits) := by
  have hsc : onCurve b (scalarMulBits q rBits) := onCurve_scalarMulBits hq
  apply toWeierstrassPoint_injective h3 hb hres (onCurve_pointAdd hp hsc)
  rw [hmath, hr, toWeierstrassPoint_add h3 hb hp hsc, toWeierstrassPoint_scalarMulBits h3 hb q hq rBits hbits]

private theorem foldPair_spec_generic {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (P1 Q1 P2 Q2 : Comm) (r : F)
    (hP1 : C.ipaOps.affineIsOnCurve P1 = true) (hQ1 : C.ipaOps.affineIsOnCurve Q1 = true)
    (hP2 : C.ipaOps.affineIsOnCurve P2 = true) (hQ2 : C.ipaOps.affineIsOnCurve Q2 = true) :
    let j1 := if r == 0 then C.ipaOps.affineToJac P1 else C.ipaOps.jacAdd (C.ipaOps.affineToJac P1) (C.ipaOps.affineScalarMul Q1 r)
    let j2 := if r == 0 then C.ipaOps.affineToJac P2 else C.ipaOps.jacAdd (C.ipaOps.affineToJac P2) (C.ipaOps.affineScalarMul Q2 r)
    let aff := C.ipaOps.batchToAffine #[j1, j2]
    C.ipaOps.affineIsOnCurve (aff.getD 0 C.ipaOps.affineInf) = true ∧
    C.ipaOps.affineIsOnCurve (aff.getD 1 C.ipaOps.affineInf) = true ∧
    C.toG (aff.getD 0 C.ipaOps.affineInf) = C.toG P1 + (FieldModel.toNat r) • C.toG Q1 ∧
    C.toG (aff.getD 1 C.ipaOps.affineInf) = C.toG P2 + (FieldModel.toNat r) • C.toG Q2 := by
  intro j1 j2 aff
  have h1 := CommitmentModel.foldSingle_spec (C := C) P1 Q1 r hP1 hQ1
  have h2 := CommitmentModel.foldSingle_spec (C := C) P2 Q2 r hP2 hQ2
  have hsz : aff.size = 2 := C.batchToAffine_size #[j1, j2]
  have ha0 : aff.getD 0 C.ipaOps.affineInf = C.ipaOps.jacToAffine j1 := by
    rw [getD_of_lt _ _ (by omega)]; simpa [aff] using C.batchToAffine_getElem #[j1, j2] 0 (by simp)
  have ha1 : aff.getD 1 C.ipaOps.affineInf = C.ipaOps.jacToAffine j2 := by
    rw [getD_of_lt _ _ (by omega)]; simpa [aff] using C.batchToAffine_getElem #[j1, j2] 1 (by simp)
  rw [ha0, ha1]; exact ⟨C.jacToAffine_onCurve j1 h1.1, C.jacToAffine_onCurve j2 h2.1, h1.2, h2.2⟩

private theorem toCycleFold_eq_generic {F B Comm Jac CK StdInst RelInst : Type}
    [FieldModel F] [FieldModel B] [TranscriptField F] {b : B}
    (h3 : 3 < FieldModel.modulus B) (hb : b ≠ 0)
    (h64 : 2 ^ 64 ≤ FieldModel.modulus B) (hF : FieldModel.modulus F < (2 ^ 64) ^ 4)
    (h128 : 2 ^ nifsChallBits < FieldModel.modulus F)
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst ((shortWeierstrass b).toAffine.Point)]
    (toCP : Comm → CurvePoint B) (hOnCP : ∀ P, C.ipaOps.affineIsOnCurve P = true → onCurve b (toCP P))
    (hToW : ∀ P (hP : C.ipaOps.affineIsOnCurve P = true), C.toG P = toWeierstrassPoint h3 hb (toCP P) (hOnCP P hP))
    {modLimbs : Limbs 4 B} (hMod : limbsToNat 64 modLimbs = FieldModel.modulus F)
    {arity : Nat} (W1 E1 W2 T W' E' : Comm) (u1 : F) (x1 x2 : Array F) (rFull : B) (r : F)
    (hW1 : C.ipaOps.affineIsOnCurve W1 = true) (hE1 : C.ipaOps.affineIsOnCurve E1 = true)
    (hW2 : C.ipaOps.affineIsOnCurve W2 = true) (hT : C.ipaOps.affineIsOnCurve T = true)
    (hW' : C.ipaOps.affineIsOnCurve W' = true) (hE' : C.ipaOps.affineIsOnCurve E' = true)
    (hW'g : C.toG W' = C.toG W1 + (FieldModel.toNat r) • C.toG W2)
    (hE'g : C.toG E' = C.toG E1 + (FieldModel.toNat r) • C.toG T)
    (hrNat : FieldModel.toNat r = FieldModel.toNat rFull % 2 ^ nifsChallBits)
    (huAdd : FieldModel.toNat (u1 + r) = FieldModel.toNat u1 + FieldModel.toNat r) :
    let rBits : Vector B nifsChallBits :=
      Vector.ofFn fun i : Fin nifsChallBits => if (FieldModel.toNat rFull).testBit i.val then 1 else 0
    CycleRelaxedR1CSInstance.mk (toCP W') (toCP E') ((FieldModel.toNat (u1 + r) : Nat) : B)
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64 (FieldModel.toNat ((vecAddScaled x1 x2 r).getD j.val 0))) =
    cycleNovaFold nifsLimbWidth modLimbs
      ⟨CycleRelaxedR1CSInstance.mk (toCP W1) (toCP E1) ((FieldModel.toNat u1 : Nat) : B)
          (Vector.ofFn fun j : Fin arity => natToLimbs (F := B) 4 64 (FieldModel.toNat (x1.getD j.val 0))),
       CycleR1CSInstance.mk (toCP W2)
          (Vector.ofFn fun j : Fin arity => natToLimbs (F := B) 4 64 (FieldModel.toNat (x2.getD j.val 0))),
       toCP T, ((bitsToNat rBits : Nat) : B), rBits,
       natToLimbs 4 nifsLimbWidth (FieldModel.toNat rFull % 2 ^ nifsChallBits)⟩ := by
  intro rBits; unfold cycleNovaFold nifsLimbWidth; dsimp only
  have hbitsNat : bitsToNat rBits = FieldModel.toNat r := by
    rw [hrNat]; exact bitsToNat_ofFn_testBit (F := B) (FieldModel.toNat rFull) nifsChallBits
  have hbitsBool := isBool_ofFn_testBit (F := B) (FieldModel.toNat rFull) nifsChallBits
  have hW_eq : toCP W' = pointAdd (toCP W1) (scalarMulBits (toCP W2) rBits) :=
    fold_curvePoint_eq_inCircuit h3 hb (hOnCP W1 hW1) (hOnCP W2 hW2) (hOnCP W' hW')
      rBits hbitsBool (FieldModel.toNat r) hbitsNat.symm (by rwa [← hToW W' hW', ← hToW W1 hW1, ← hToW W2 hW2])
  have hE_eq : toCP E' = pointAdd (toCP E1) (scalarMulBits (toCP T) rBits) :=
    fold_curvePoint_eq_inCircuit h3 hb (hOnCP E1 hE1) (hOnCP T hT) (hOnCP E' hE')
      rBits hbitsBool (FieldModel.toNat r) hbitsNat.symm (by rwa [← hToW E' hE', ← hToW E1 hE1, ← hToW T hT])
  have hu_eq : ((FieldModel.toNat (u1 + r) : Nat) : B) = ((FieldModel.toNat u1 : Nat) : B) + ((bitsToNat rBits : Nat) : B) := by
    rw [huAdd, hbitsNat, Nat.cast_add]
  have hx_eq :
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64 (FieldModel.toNat ((vecAddScaled x1 x2 r).getD j.val 0))) =
      (Vector.ofFn fun j : Fin arity =>
        natToLimbs (F := B) 4 64
          ((limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (x1.getD j.val 0))) +
            limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat rFull % 2 ^ nifsChallBits)) *
            limbsToNat 64 (natToLimbs (F := B) 4 64 (FieldModel.toNat (x2.getD j.val 0)))) %
            limbsToNat 64 modLimbs)) := by
    refine Vector.ext fun j _ => ?_; simp only [Vector.getElem_ofFn, hMod]
    rw [limbsToNat_natToLimbs h64 (lt_trans (FieldModel.toNat_lt (F := F) _) hF),
        limbsToNat_natToLimbs h64 (lt_trans (FieldModel.toNat_lt (F := F) _) hF),
        limbsToNat_natToLimbs h64 (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (lt_trans h128 hF)),
        vecAddScaled_getD, FieldModel.toNat_add, FieldModel.toNat_mul, Nat.add_mod_mod, hrNat]
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using
    congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hW_eq) hE_eq) hu_eq) hx_eq

private theorem task_get_spawn {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem triple_top_of_except {α : Type} (e : Except String α) :
    Std.WP.Triple e True (fun _ => True) ⊤ := ⟨fun _ => by cases e <;> trivial⟩

end PolymorphicHelpers

/-! ## Section 2: Pallas-Side Native ↔ In-Circuit NIFS & Completeness -/

namespace Pallas

/-- Unconditional 2-point batch folding spec on Pallas via `LawfulCommitmentCurve`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : Lurk.Pallas.Affine) (r : VestaFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == VestaFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == VestaFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Pallas.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Pallas.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Pallas.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 :=
  foldPair_spec_generic (C := instLawfulCommitmentCurvePallas) P1 Q1 P2 Q2 r hP1 hQ1 hP2 hQ2

/-- `Pallas.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := PallasFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith defaultCycleRelaxedInstance
  have hinf : Lurk.Pallas.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [Lurk.Pallas.Affine.toCurvePoint, Lurk.Pallas.Affine.inf]
  have hu0 : PallasFp.ofNat VestaFp.zero.toNat = 0 := by
    rw [show VestaFp.zero.toNat = 0 from FieldModel.toNat_zero (F := VestaFp)]; rfl
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0)
    (xLimbs_default_generic (F := VestaFp) (B := PallasFp) arity)

/-- Every on-curve `Pallas.RelaxedR1CSInstance` satisfies `CycleRunningValid Pallas.b 64`. -/
theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid Lurk.Pallas.b 64 (U.toCycleInstanceWith arity) :=
  ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun _ _ => by
    simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
    exact limbsBounded_natToLimbs pallas_two_pow_64_le _⟩

theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 u.x j

theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.q := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 U.x j

theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  exact congrArg₂ R1CSInstance.mk (Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hW)
    (ofCycle_toCycle_x_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 hx)

theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true)
    (hu : U.u.toNat < Pasta.p) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hu hx ⊢
  refine congr (congr (congr (congrArg RelaxedR1CSInstance.mk
    (Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hW))
    (Lurk.Pallas.Affine.ofCurvePoint_toCurvePoint hE)) ?_)
    (ofCycle_toCycle_x_generic (F := VestaFp) (B := PallasFp) pallas_two_pow_64_le pasta_q_lt_2_256 hx)
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hu]; exact FieldModel.cast_toNat (F := VestaFp) u

namespace NIFS

theorem challengeFull_eq {arity : Nat} (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx; rfl

theorem challenge_toNat (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat = (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge; rw [VestaFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_q)

theorem challenge_lt (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only; set r := challenge ppDigest U1 u2 commT; set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.q := FieldModel.toNat_add U1.u r
    change (U1.u + r).toNat = _; rw [hadd, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hPair.1, hPair.2.1, hU'_u, by change (vecAddScaled U1.x u2.x r).size = arity; rw [vecAddScaled_size, hX1, hX2, max_self], ?_⟩
  unfold cycleNovaNIFSVerifyWith; rw [← challengeFull_eq ppDigest U1 u2 commT hX1]
  exact toCycleFold_eq_generic (C := instLawfulCommitmentCurvePallas)
    pallas_three_lt_p pallas_b_ne_zero pallas_two_pow_64_le pasta_q_lt_2_256 two_pow_128_lt_q
    Lurk.Pallas.Affine.toCurvePoint (fun _ => onCurve_toCurvePoint)
    (fun P hP => by change P.isOnCurve = true at hP; unfold LawfulCommitmentCurve.toG instLawfulCommitmentCurvePallas toMathlib toWeierstrassOrZero; simp only [hP, ↓reduceDIte])
    limbsToNat_qLimbsPallas U1.commW U1.commE u2.commW commT U'.commW U'.commE U1.u U1.x u2.x
    (challengeFull ppDigest U1 u2 commT) r hW1 hE1 hW2 hT hPair.1 hPair.2.1 hPair.2.2.1 hPair.2.2.2
    (challenge_toNat ppDigest U1 u2 commT) hU'_u

/-- Exact iff characterization of `Pallas.NIFS.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  refine except_eq_ok_iff_of_triples (prog := verify ppDigest U1 u2 proof)
    (Q := fun v => U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧ U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      v = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)) ?_ ?_ U'
  · unfold verify; vcgen <;> simp_all
  · rintro _ ⟨hW1, hE1, hW2, hT, hX, hU, rfl⟩; unfold verify; vcgen <;> simp_all; omega

theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : PallasFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

/-- Exact iff characterization of `Pallas.NIFS.proveChecked` (via `Std.WP` `vcgen`). -/
theorem proveChecked_eq_ok_iff (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    (ck : Lurk.Pallas.GeneratorParams) (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  have hfwd : shape.isWellFormed = true → shape.minGenerators ≤ ck.gens.size →
      W1.W.size = shape.numAux → W1.E.size = shape.numCons → W2.W.size = shape.numAux →
      U1.x.size = shape.numPub → u2.x.size = shape.numPub →
      proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (prove ppDigest shape ck U1 W1 u2 W2 rT) := by
    intro hwf hck hW1 hE1 hW2 hX1 hX2
    have hCT := (commitTChecked_eq_ok_iff shape ck U1 W1 u2 W2 rT _).mpr
      ⟨hwf, le_trans (Nat.le_max_right _ _) hck, hW1, hW2, hX1, hX2, rfl⟩
    have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
      unfold commitT; split_ifs <;> simp [computeCrossTermFast_eq, computeCrossTerm_size]
    have hFoldW := (RelaxedR1CSWitness.foldChecked_eq_ok_iff W1 W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
    have hFoldU := (RelaxedR1CSInstance.foldChecked_eq_ok_iff U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hX1.trans hX2.symm, rfl⟩
    unfold proveChecked prove
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ shape.minGenerators > ck.gens.size by omega,
      hW1, hE1, hW2, hX1, hX2, bne_self_eq_false, bind, Except.bind, pure, Except.pure, hCT, task_get_spawn, hFoldW, hFoldU]
  refine ⟨fun hok => ?_, fun ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, hr⟩ => hr ▸ hfwd hwf hck hW1 hE1 hW2 hX1 hX2⟩
  have hP := except_of_triple_top (prog := proveChecked ppDigest shape ck U1 W1 u2 W2 rT) (P := True)
    (Q := fun _ => shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub) (by
        have hct := triple_top_of_except (commitTChecked shape ck U1 W1 u2 W2 rT)
        have hfw := fun T' r' => triple_top_of_except (W1.foldChecked W2 T' rT r')
        have hfu := fun t : Task (Except String RelaxedR1CSInstance) => triple_top_of_except t.get
        unfold proveChecked; vcgen [hct, hfw, hfu] <;> simp_all) trivial hok
  obtain ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2⟩ := hP
  rw [hfwd hwf hck hW1 hE1 hW2 hX1 hX2] at hok; cases hok
  exact ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩

theorem prove_verify_complete {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true) (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) (rT : VestaFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧ isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := (isSat_eq_true_iff shape ck u2 W2).mp h2
  have hAux := le_trans (Nat.le_max_left _ _) hck; have hCons := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]; rw [task_get_spawn]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1; set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) := (verify_eq_ok_iff ..).mpr
    ⟨hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux),
     hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons),
     hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux),
     by change commT.isOnCurve = true; rw [show commT = _ from hTspec.2]
        exact hPed.commitBlindedAffine_isOnCurve T rT (by rw [show T = _ from hTspec.1, computeCrossTerm_size]; exact hCons),
     hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  exact ⟨(proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩,
    hver, (isSatRelaxed_fold hPed shape h1 h2 rT r).2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS
end Pallas

/-! ## Section 3: Vesta-Side Native ↔ In-Circuit NIFS & Completeness -/

namespace Vesta

/-- Unconditional 2-point batch folding spec on Vesta via `LawfulCommitmentCurve`. -/
theorem foldPair_spec_of_pasta (P1 Q1 P2 Q2 : Lurk.Vesta.Affine) (r : PallasFp)
    (hP1 : P1.isOnCurve = true) (hQ1 : Q1.isOnCurve = true)
    (hP2 : P2.isOnCurve = true) (hQ2 : Q2.isOnCurve = true) :
    let j1 := if r == PallasFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == PallasFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Vesta.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Vesta.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Vesta.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2 :=
  foldPair_spec_generic (C := instLawfulCommitmentCurveVesta) P1 Q1 P2 Q2 r hP1 hQ1 hP2 hQ2

/-- `Vesta.RelaxedR1CSInstance.default` maps to `defaultCycleRelaxedInstance`. -/
theorem toCycleInstanceWith_default (arity : Nat) :
    (RelaxedR1CSInstance.default arity).toCycleInstanceWith arity =
      defaultCycleRelaxedInstance (F := VestaFp) arity 4 := by
  unfold RelaxedR1CSInstance.default RelaxedR1CSInstance.toCycleInstanceWith defaultCycleRelaxedInstance
  have hinf : Lurk.Vesta.Affine.inf.toCurvePoint = CurvePoint.inf := by
    simp [Lurk.Vesta.Affine.toCurvePoint, Lurk.Vesta.Affine.inf]
  have hu0 : VestaFp.ofNat PallasFp.zero.toNat = 0 := by
    rw [show PallasFp.zero.toNat = 0 from FieldModel.toNat_zero (F := PallasFp)]; rfl
  exact congr (congr (congr (congrArg CycleRelaxedR1CSInstance.mk hinf) hinf) hu0)
    (xLimbs_default_generic (F := PallasFp) (B := VestaFp) arity)

theorem cycleRunningValid_toCycleInstanceWith {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) :
    CycleRunningValid Lurk.Vesta.b 64 (U.toCycleInstanceWith arity) :=
  ⟨onCurve_toCurvePoint hW, onCurve_toCurvePoint hE, fun _ _ => by
    simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
    exact limbsBounded_natToLimbs vesta_two_pow_64_le _⟩

theorem toCycleInstanceWith_r1cs_x_canonical {arity : Nat} (u : R1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (u.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (u.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 u.x j

theorem toCycleInstanceWith_relaxed_x_canonical {arity : Nat} (U : RelaxedR1CSInstance) (j : Nat) (hj : j < arity) :
    limbsBounded 64 (U.toCycleInstanceWith arity).x[j] ∧
    limbsToNat 64 (U.toCycleInstanceWith arity).x[j] < Pasta.p := by
  simp only [RelaxedR1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn]
  exact xLimbs_canonical_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 U.x j

theorem ofCycleInstance_toCycleInstanceWith_r1cs {arity : Nat} {u : R1CSInstance}
    (hW : u.commW.isOnCurve = true) (hx : u.x.size = arity) :
    R1CSInstance.ofCycleInstance (u.toCycleInstanceWith arity) = u := by
  cases u with | mk cW xs =>
  simp only [R1CSInstance.ofCycleInstance, R1CSInstance.toCycleInstanceWith] at hx ⊢
  exact congrArg₂ R1CSInstance.mk (Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hW)
    (ofCycle_toCycle_x_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 hx)

theorem ofCycleInstance_toCycleInstanceWith_relaxed {arity : Nat} {U : RelaxedR1CSInstance}
    (hW : U.commW.isOnCurve = true) (hE : U.commE.isOnCurve = true) (hx : U.x.size = arity) :
    RelaxedR1CSInstance.ofCycleInstance (U.toCycleInstanceWith arity) = U := by
  cases U with | mk cW cE u xs =>
  simp only [RelaxedR1CSInstance.ofCycleInstance, RelaxedR1CSInstance.toCycleInstanceWith] at hx ⊢
  refine congr (congr (congr (congrArg RelaxedR1CSInstance.mk
    (Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hW))
    (Lurk.Vesta.Affine.ofCurvePoint_toCurvePoint hE)) ?_)
    (ofCycle_toCycle_x_generic (F := PallasFp) (B := VestaFp) vesta_two_pow_64_le pasta_p_lt_2_256 hx)
  have huQ : u.toNat < Pasta.q := lt_trans (FieldModel.toNat_lt (F := PallasFp) u) pasta_p_lt_vesta_modulus
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt huQ]; exact FieldModel.cast_toNat (F := PallasFp) u

namespace NIFS

theorem challengeFull_eq {arity : Nat} (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) (hx : U1.x.size = arity) :
    challengeFull ppDigest U1 u2 commT =
      cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  subst hx; rfl

theorem challenge_toNat (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat = (challengeFull ppDigest U1 u2 commT).toNat % 2 ^ nifsChallBits := by
  unfold challenge; rw [PallasFp.toNat_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_128_lt_p)

theorem challenge_lt (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    (challenge ppDigest U1 u2 commT).toNat < 2 ^ nifsChallBits := by
  rw [challenge_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith {arity : Nat}
    (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : u2.commW.isOnCurve = true) (hT : commT.isOnCurve = true)
    (hX1 : U1.x.size = arity) (hX2 : u2.x.size = arity)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    let r := challenge ppDigest U1 u2 commT
    let U' := RelaxedR1CSInstance.fold U1 u2 commT r
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + r.toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 commT) := by
  dsimp only; set r := challenge ppDigest U1 u2 commT; set U' := RelaxedR1CSInstance.fold U1 u2 commT r
  have hrLt : r.toNat < 2 ^ nifsChallBits := challenge_lt ppDigest U1 u2 commT
  have hPair := foldPair_spec_of_pasta U1.commW u2.commW U1.commE commT r hW1 hW2 hE1 hT
  have hU'_u : U'.u.toNat = U1.u.toNat + r.toNat := by
    have hadd : (U1.u + r).toNat = (U1.u.toNat + r.toNat) % Pasta.p := FieldModel.toNat_add U1.u r
    change (U1.u + r).toNat = _; rw [hadd, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hPair.1, hPair.2.1, hU'_u, by change (vecAddScaled U1.x u2.x r).size = arity; rw [vecAddScaled_size, hX1, hX2, max_self], ?_⟩
  unfold cycleNovaNIFSVerifyWith; rw [← challengeFull_eq ppDigest U1 u2 commT hX1]
  exact toCycleFold_eq_generic (C := instLawfulCommitmentCurveVesta)
    vesta_three_lt_q vesta_b_ne_zero vesta_two_pow_64_le pasta_p_lt_2_256 two_pow_128_lt_p
    Lurk.Vesta.Affine.toCurvePoint (fun _ => onCurve_toCurvePoint)
    (fun P hP => by change P.isOnCurve = true at hP; unfold LawfulCommitmentCurve.toG instLawfulCommitmentCurveVesta toMathlib toWeierstrassOrZero; simp only [hP, ↓reduceDIte])
    limbsToNat_pLimbsVesta U1.commW U1.commE u2.commW commT U'.commW U'.commE U1.u U1.x u2.x
    (challengeFull ppDigest U1 u2 commT) r hW1 hE1 hW2 hT hPair.1 hPair.2.1 hPair.2.2.1 hPair.2.2.2
    (challenge_toNat ppDigest U1 u2 commT) hU'_u

/-- Exact iff characterization of `Vesta.NIFS.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) (U' : RelaxedR1CSInstance) :
    verify ppDigest U1 u2 proof = .ok U' ↔
      U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧
      U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      U' = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT) := by
  refine except_eq_ok_iff_of_triples (prog := verify ppDigest U1 u2 proof)
    (Q := fun v => U1.commW.isOnCurve = true ∧ U1.commE.isOnCurve = true ∧ u2.commW.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧ U1.x.size = u2.x.size ∧ U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
      v = RelaxedR1CSInstance.fold U1 u2 proof.commT (challenge ppDigest U1 u2 proof.commT)) ?_ ?_ U'
  · unfold verify; vcgen <;> simp_all
  · rintro _ ⟨hW1, hE1, hW2, hT, hX, hU, rfl⟩; unfold verify; vcgen <;> simp_all; omega

theorem toCycleInstanceWith_of_verify_ok {arity : Nat} {ppDigest : VestaFp}
    {U1 U' : RelaxedR1CSInstance} {u2 : R1CSInstance} {proof : NIFSProof}
    (hX : U1.x.size = arity) (hver : verify ppDigest U1 u2 proof = .ok U') :
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = arity ∧
    U'.toCycleInstanceWith arity =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith arity ppDigest U1 u2 proof.commT) := by
  obtain ⟨hW1, hE1, hW2, hT, hXeq, hNoWrap, rfl⟩ := (verify_eq_ok_iff ..).mp hver
  exact toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith ppDigest U1 u2 proof.commT
    hW1 hE1 hW2 hT hX (hXeq.symm.trans hX) hNoWrap

/-- Exact iff characterization of `Vesta.NIFS.proveChecked` (via `Std.WP` `vcgen`). -/
theorem proveChecked_eq_ok_iff (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    (ck : Lurk.Vesta.GeneratorParams) (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (res : NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) :
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub ∧
      res = prove ppDigest shape ck U1 W1 u2 W2 rT := by
  have hfwd : shape.isWellFormed = true → shape.minGenerators ≤ ck.gens.size →
      W1.W.size = shape.numAux → W1.E.size = shape.numCons → W2.W.size = shape.numAux →
      U1.x.size = shape.numPub → u2.x.size = shape.numPub →
      proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (prove ppDigest shape ck U1 W1 u2 W2 rT) := by
    intro hwf hck hW1 hE1 hW2 hX1 hX2
    have hCT := (commitTChecked_eq_ok_iff shape ck U1 W1 u2 W2 rT _).mpr
      ⟨hwf, le_trans (Nat.le_max_right _ _) hck, hW1, hW2, hX1, hX2, rfl⟩
    have hTsz : (commitT shape ck U1 W1 u2 W2 rT).1.size = shape.numCons := by
      unfold commitT; split_ifs <;> simp [computeCrossTermFast_eq, computeCrossTerm_size]
    have hFoldW := (RelaxedR1CSWitness.foldChecked_eq_ok_iff W1 W2 (commitT shape ck U1 W1 u2 W2 rT).1 rT
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hW1.trans hW2.symm, hE1.trans hTsz.symm, rfl⟩
    have hFoldU := (RelaxedR1CSInstance.foldChecked_eq_ok_iff U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2
      (challenge ppDigest U1 u2 (commitT shape ck U1 W1 u2 W2 rT).2) _).mpr ⟨hX1.trans hX2.symm, rfl⟩
    unfold proveChecked prove
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ shape.minGenerators > ck.gens.size by omega,
      hW1, hE1, hW2, hX1, hX2, bne_self_eq_false, bind, Except.bind, pure, Except.pure, hCT, task_get_spawn, hFoldW, hFoldU]
  refine ⟨fun hok => ?_, fun ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, hr⟩ => hr ▸ hfwd hwf hck hW1 hE1 hW2 hX1 hX2⟩
  have hP := except_of_triple_top (prog := proveChecked ppDigest shape ck U1 W1 u2 W2 rT) (P := True)
    (Q := fun _ => shape.isWellFormed = true ∧ shape.minGenerators ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W1.E.size = shape.numCons ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ u2.x.size = shape.numPub) (by
        have hct := triple_top_of_except (commitTChecked shape ck U1 W1 u2 W2 rT)
        have hfw := fun T' r' => triple_top_of_except (W1.foldChecked W2 T' rT r')
        have hfu := fun t : Task (Except String RelaxedR1CSInstance) => triple_top_of_except t.get
        unfold proveChecked; vcgen [hct, hfw, hfu] <;> simp_all) trivial hok
  obtain ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2⟩ := hP
  rw [hfwd hwf hck hW1 hE1 hW2 hX1 hX2] at hok; cases hok
  exact ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩

theorem prove_verify_complete {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true) (h2 : isSat shape ck u2 W2 = true)
    (hNoWrap : U1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q) (rT : PallasFp := 0) :
    let (proof, U', W') := prove ppDigest shape ck U1 W1 u2 W2 rT
    proveChecked ppDigest shape ck U1 W1 u2 W2 rT = .ok (proof, U', W') ∧
    verify ppDigest U1 u2 proof = .ok U' ∧ isSatRelaxed shape ck U' W' = true ∧
    U'.commW.isOnCurve = true ∧ U'.commE.isOnCurve = true ∧
    U'.u.toNat = U1.u.toNat + (challenge ppDigest U1 u2 proof.commT).toNat ∧ U'.x.size = shape.numPub ∧
    U'.toCycleInstanceWith shape.numPub =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Lurk.Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (toCycleNIFSInputWith shape.numPub ppDigest U1 u2 proof.commT) := by
  obtain ⟨hck, ⟨hwf, hW1, hE1, hX1, _⟩, hcW1, hcE1⟩ := (isSatRelaxed_eq_true_iff hPed shape U1 W1).mp h1
  obtain ⟨_, ⟨_, hW2, hX2, _⟩, hcW2⟩ := (isSat_eq_true_iff shape ck u2 W2).mp h2
  have hAux := le_trans (Nat.le_max_left _ _) hck; have hCons := le_trans (Nat.le_max_right _ _) hck
  dsimp only [prove]; rw [task_get_spawn]
  set T := (commitT shape ck U1 W1 u2 W2 rT).1; set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  set r := challenge ppDigest U1 u2 commT
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  have hver : verify ppDigest U1 u2 ⟨commT⟩ = .ok (U1.fold u2 commT r) := (verify_eq_ok_iff ..).mpr
    ⟨hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux),
     hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons),
     hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux),
     by change commT.isOnCurve = true; rw [show commT = _ from hTspec.2]
        exact hPed.commitBlindedAffine_isOnCurve T rT (by rw [show T = _ from hTspec.1, computeCrossTerm_size]; exact hCons),
     hX1.trans hX2.symm, hNoWrap, rfl⟩
  have hcyc := toCycleInstanceWith_of_verify_ok hX1 hver
  exact ⟨(proveChecked_eq_ok_iff ..).mpr ⟨hwf, hck, hW1, hE1, hW2, hX1, hX2, rfl⟩,
    hver, (isSatRelaxed_fold hPed shape h1 h2 rT r).2.2.2, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end NIFS
end Vesta
end Lurk.Nova
